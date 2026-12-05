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
public import Papers.arxiv_2402_10467.CharacterTableOdd
import Mathlib.Tactic
import Papers.arxiv_2402_10467.RootsOfUnitySums

/-!
# Character Covering Number of $\mathrm{PSL}_2(q)$ When $q \equiv 1 \pmod{4}$

Character-power multiplicities, covering exponents, and `characterCoveringNumber PSL(2, F) = 3`
for `Fintype.card F % 4 = 1`, proved under standard Lean axioms.

## Main declarations

* Pairings and covering exponents: `coveringExponent_pslOddPsiQ_of_one_mod_four`,
  `coveringExponent_pslOddPsiPlus_of_one_mod_four`,
  `coveringExponent_pslOddPsiMinus_of_one_mod_four`,
  `coveringExponent_pslOddXi1_of_one_mod_four`, `coveringExponent_pslOddXi2_of_one_mod_four`, and
  `characterCoveringNumber_psl_of_one_mod_four`.
* Counterexamples on `ZMod 13`, `ZMod 17`, and `GaloisField 3 2`:
  `characterPairing_pslOddPsiPlus_sq_psiPlus_literal_counterexample`,
  `characterPairing_pslOddPsiPlus_sq_xi_literal_counterexample`,
  `characterPairing_pslOddPsiMinus_sq_psiMinus_literal_counterexample`, and
  `characterPairing_pslOddXi2_cube_literal_counterexample`.

## Source correspondence

* `arXiv:2402.10467`, `odd.tex` (`\label{sec:q-odd}`, Section 3.2.2, Table 3-2, lines 188–305).
-/

public section
open scoped MatrixGroups
open CategoryTheory
namespace Papers.arxiv_2402_10467

section Helpers
private lemma ringChar_ne_two_of_one_mod_four {F : Type} [Field F] [Fintype F]
    (hq1 : Fintype.card F % 4 = 1) : ringChar F ≠ 2 := fun h ↦ by
  obtain ⟨_, _⟩ := ringChar_eq_two_iff_even_card.mp h; omega
private lemma card_psl_complex_ne_zero (F : Type) [Field F] [Fintype F] :
    (Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ) ≠ 0 := by
  have hq := Fintype.one_lt_card (α := F); have hq3 : Fintype.card F < Fintype.card F ^ 3 := by
    rw [show Fintype.card F ^ 3 = Fintype.card F * (Fintype.card F * Fintype.card F) by ring]
    nlinarith
  have hc := Nat.cast_ne_zero (R := ℂ).mpr (Nat.sub_ne_zero_of_lt hq3)
  rwa [Nat.cast_sub hq3.le, Nat.cast_pow] at hc
private lemma int_quarter_sub_one_eq (F : Type) [Field F] [Fintype F]
    (hq1 : Fintype.card F % 4 = 1) : ((Fintype.card F : ℤ) - 1) / 4 =
      (((Fintype.card F - 1) / 4 : ℕ) : ℤ) := by have := Fintype.one_lt_card (α := F); omega
private lemma four_mul_card_Icc_sub_five {q : ℕ} (hq1 : q % 4 = 1) (hq5 : 5 ≤ q) :
    4 * ((Finset.Icc 1 ((q - 5) / 4)).card : ℂ) = (q : ℂ) - 5 := by
  have hc := congrArg (Nat.cast (R := ℂ))
    (by rw [Nat.card_Icc]; omega : 4 * (Finset.Icc 1 ((q - 5) / 4)).card = q - 5)
  rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hq5] at hc
private lemma four_mul_card_Icc_sub_one {q : ℕ} (hq1 : q % 4 = 1) :
    4 * ((Finset.Icc 1 ((q - 1) / 4)).card : ℂ) = (q : ℂ) - 1 := by
  have hc := congrArg (Nat.cast (R := ℂ))
    (by rw [Nat.card_Icc]; omega : 4 * (Finset.Icc 1 ((q - 1) / 4)).card = q - 1)
  rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hc
private lemma two_mul_sum_Icc_neg_one_pow_add (m : ℕ) (hm : 1 ≤ m) :
    2 * (∑ a ∈ Finset.Icc 1 (m - 1), (-1 : ℂ) ^ a) + (-1 : ℂ) ^ m = -1 := by
  induction m with | zero => omega | succ k ih =>
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk; · simp
  have hs : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp only [Nat.add_sub_cancel, hs, Finset.sum_insert (by simp; omega :
    k ∉ Finset.Icc 1 (k - 1)), pow_succ]; linear_combination ih hk
private lemma pow_add_inv_sq {ζ : ℂ} (hζ : ζ ≠ 0) (k a : ℕ) :
    (ζ ^ (a * k) + (ζ ^ (a * k))⁻¹) ^ 2 = ((ζ ^ (2 * k)) ^ a + ((ζ ^ (2 * k)) ^ a)⁻¹) + 2 := by
  rw [show (ζ ^ (2 * k)) ^ a = (ζ ^ (a * k)) ^ 2 by simp only [← pow_mul]; congr 1; ring,
    ← inv_pow]; linear_combination 2 * mul_inv_cancel₀ (pow_ne_zero (a * k) hζ)
private lemma pow_add_inv_mul {ζ : ℂ} (hζ : ζ ≠ 0) (m n a : ℕ) : ((ζ ^ m) ^ a + ((ζ ^ m) ^ a)⁻¹) *
    (ζ ^ (a * n) + (ζ ^ (a * n))⁻¹) = ((ζ ^ (m + n)) ^ a + ((ζ ^ (m + n)) ^ a)⁻¹) +
      ((ζ ^ (if n ≤ m then m - n else n - m)) ^ a +
        ((ζ ^ (if n ≤ m then m - n else n - m)) ^ a)⁻¹) := by
  have hsub {x y : ℕ} (hle : y ≤ x) : ((ζ ^ a) ^ x + ((ζ ^ a) ^ x)⁻¹) * ((ζ ^ a) ^ y +
      ((ζ ^ a) ^ y)⁻¹) = ((ζ ^ a) ^ (x + y) + ((ζ ^ a) ^ (x + y))⁻¹) +
      ((ζ ^ a) ^ (x - y) + ((ζ ^ a) ^ (x - y))⁻¹) := by
    set d := x - y; have hn := mul_inv_cancel₀ (pow_ne_zero y (pow_ne_zero a hζ))
    rw [show x + y = d + 2 * y by omega, show x = d + y by omega, pow_add, pow_add, pow_mul,
      mul_inv_rev, mul_inv_rev, ← inv_pow]; linear_combination ((ζ ^ a) ^ d + ((ζ ^ a) ^ d)⁻¹) * hn
  have hrw (x : ℕ) : (ζ ^ x) ^ a = (ζ ^ a) ^ x := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [show ζ ^ (a * n) = (ζ ^ n) ^ a by rw [← pow_mul, mul_comm]]; simp only [hrw]
  split_ifs with hle; · exact hsub hle
  · rw [mul_comm, add_comm m n]; exact hsub (by omega)
private lemma sum_odd_one_eta_eq {q : ℕ} (hq1 : q % 4 = 1) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (q + 1)) {m : ℕ} (hm : Even m) :
    ∑ b ∈ Finset.Icc 1 ((q - 1) / 4), ((η₀ ^ m) ^ b + ((η₀ ^ m) ^ b)⁻¹) =
      if q + 1 ∣ m then ((q : ℂ) - 1) / 2 else -1 := by
  simpa [pow_zpow_natCast_add_neg, one_mul, Nat.gcd_eq_right_iff_dvd, ite_not] using
    sum_roots_odd_one_eta_zpow hq1 hη₀ 1 hm
private lemma sum_odd_one_eta_mul {q : ℕ} (hq1 : q % 4 = 1) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (q + 1)) {m n : ℕ} (hm : Even m) (hn : Even n) :
    ∑ b ∈ Finset.Icc 1 ((q - 1) / 4), (((η₀ ^ m) ^ b + ((η₀ ^ m) ^ b)⁻¹) *
        (η₀ ^ (b * n) + (η₀ ^ (b * n))⁻¹)) = (if q + 1 ∣ m + n then ((q : ℂ) - 1) / 2 else -1) +
        (if q + 1 ∣ (if n ≤ m then m - n else n - m) then ((q : ℂ) - 1) / 2 else -1) := by
  have hd : Even (if n ≤ m then m - n else n - m) := by
    obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := hn
    split_ifs <;> [exact ⟨a - b, by omega⟩; exact ⟨b - a, by omega⟩]
  simp_rw [pow_add_inv_mul (hη₀.ne_zero (Nat.succ_ne_zero _)) m n]
  rw [Finset.sum_add_distrib (f := fun b ↦ (η₀ ^ (m + n)) ^ b + ((η₀ ^ (m + n)) ^ b)⁻¹),
    sum_odd_one_eta_eq hq1 hη₀ (hm.add hn), sum_odd_one_eta_eq hq1 hη₀ hd]
private lemma sum_odd_one_eps_add_one_eq {q : ℕ} (hq1 : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) {m : ℕ} (hm : Even m) :
    (∑ a ∈ Finset.Icc 1 ((q - 5) / 4), ((ε ^ m) ^ a + ((ε ^ m) ^ a)⁻¹)) + ε ^ ((q - 1) / 4 * m) =
      if q - 1 ∣ m then ((q : ℂ) - 3) / 2 else -1 := by
  have hs := sum_roots_odd_one_eps_add_one hq1 hq5 hε 1 hm
  simp only [one_mul, Nat.gcd_eq_right_iff_dvd, ite_not] at hs; rw [hs]; split_ifs
  · have hc := congrArg (Nat.cast (R := ℂ)) (by omega : 2 * ((q - 3) / 2) = q - 3)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega)] at hc; linear_combination hc / 2
  · rfl
private lemma sum_Icc_alt_eps_eq {q : ℕ} (hq1 : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) {m : ℕ} (hm : Even m) :
    (∑ a ∈ Finset.Icc 1 ((q - 5) / 4), (-1 : ℂ) ^ a * ((ε ^ m) ^ a + ((ε ^ m) ^ a)⁻¹)) +
        (-1 : ℂ) ^ ((q - 1) / 4) * ε ^ ((q - 1) / 4 * m) =
      if -(ε ^ m) = 1 then ((q : ℂ) - 3) / 2 else -1 := by
  set M := (q - 5) / 4; set ζ := -(ε ^ m)
  have hpow : ζ ^ (2 * M + 2) = 1 := by
    obtain ⟨r, rfl⟩ := hm; have hev : Even ((q - 1) / 2) := ⟨(q - 1) / 4, by omega⟩
    rw [show 2 * M + 2 = (q - 1) / 2 by omega, show ζ = (-1 : ℂ) * ε ^ (r + r) by ring, mul_pow,
      hev.neg_one_pow, one_mul, ← pow_mul, ← two_mul, mul_assoc, mul_comm r, ← mul_assoc,
      (by omega : 2 * ((q - 1) / 2) = q - 1), pow_mul, hε.pow_eq_one, one_pow]
  have hpt (a : ℕ) : (-1 : ℂ) ^ a * ((ε ^ m) ^ a + ((ε ^ m) ^ a)⁻¹) = ζ ^ a + (ζ ^ a)⁻¹ := by
    have hn1 : (-1 : ℂ) ^ a = ((-1 : ℂ) ^ a)⁻¹ := eq_inv_of_mul_eq_one_left <| by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [mul_add, ← mul_pow, neg_one_mul]; congr 1
    conv_lhs => rw [hn1, ← mul_inv, ← mul_pow, neg_one_mul]
  have hmid : (-1 : ℂ) ^ ((q - 1) / 4) * ε ^ ((q - 1) / 4 * m) = ζ ^ (M + 1) := by
    rw [show (q - 1) / 4 = M + 1 by omega, mul_comm (M + 1) m, pow_mul, ← mul_pow, neg_one_mul]
  simp_rw [hpt]; rw [hmid, sum_Icc_pow_add_inv_add_mid_of_pow_even hpow]; split_ifs
  · have hc := four_mul_card_Icc_sub_five hq1 hq5; rw [Nat.card_Icc] at hc
    change 4 * ((M : ℕ) : ℂ) = (q : ℂ) - 5 at hc; linear_combination hc / 2
  · rfl
private lemma neg_pow_two_mul_eq_one_iff {q k : ℕ} {ε : ℂ} (hε : IsPrimitiveRoot ε (q - 1))
    (hk1 : 2 ≤ k) (hk2 : 2 * k < q - 1) : -(ε ^ (2 * k)) = 1 ↔ 4 * k = q - 1 := by
  refine ⟨fun h ↦ ?_, fun h4 ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hε.dvd_of_pow_eq_one (4 * k) (by rw [show 4 * k = 2 * k * 2 by ring,
      pow_mul, show ε ^ (2 * k) = -1 by linear_combination -h, neg_one_sq])
    rw [hc, (by nlinarith : c = 1), mul_one]
  · have hsq : (ε ^ (2 * k) - 1) * (ε ^ (2 * k) + 1) = 0 := by
      calc (ε ^ (2 * k) - 1) * (ε ^ (2 * k) + 1) = ε ^ (4 * k) - 1 := by ring
        _ = 0 := by rw [h4, hε.pow_eq_one, sub_self]
    linear_combination -(mul_eq_zero.mp hsq).resolve_left
      (sub_ne_zero.mpr (hε.pow_ne_one_of_pos_of_lt (by omega) hk2))
private lemma dvd_iff_eq_of_pos_of_lt_two_mul {m N : ℕ} (hm : 0 < m) (hlt : m < 2 * N) : N ∣ m ↔
    m = N := ⟨fun ⟨c, hc⟩ ↦ by rw [hc, (by nlinarith : c = 1), mul_one], fun h ↦ h ▸ dvd_rfl⟩
private lemma dvd_sub_symm_iff_eq (a b N : ℕ) (ha : a < N) (hb : b < N) :
    N ∣ (if b ≤ a then a - b else b - a) ↔ a = b := by
  refine ⟨fun hd ↦ ?_, fun h ↦ by subst h; simp⟩
  by_cases h0 : (if b ≤ a then a - b else b - a) = 0; · split_ifs at h0 <;> omega
  · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by split_ifs <;> omega) hd).elim
private lemma eps_quarter_pow_eq {q m₁ m₂ : ℕ} (hq1 : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (hm₁ : Even m₁) (hm₂ : Even m₂)
    (hpar : m₁ / 2 % 2 = m₂ / 2 % 2) : ε ^ ((q - 1) / 4 * m₁) = ε ^ ((q - 1) / 4 * m₂) := by
  have h1 := eps_pow_quarter_odd_one hq1 hq5 hε 1 hm₁
  have h2 := eps_pow_quarter_odd_one hq1 hq5 hε 1 hm₂
  simp only [one_mul] at h1 h2; rw [h1, h2, ← Nat.div_add_mod (m₁ / 2) 2,
    ← Nat.div_add_mod (m₂ / 2) 2, pow_add, pow_add, pow_mul, pow_mul, neg_one_sq]
  simp only [one_pow, one_mul, hpar]
private lemma pairing_psl_of_one_mod_four_eq {F : Type} [Field F] [Fintype F] [Fintype PSL(2, F)]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq1 : Fintype.card F % 4 = 1) {f ψ : PSL(2, F) → ℂ}
    (hf : ∀ x y, IsConj x y → f x = f y) (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F))
    {c : ℂ} (hnum : 2 * (f pslRepI * ψ pslRepI) + ((Fintype.card F : ℂ) ^ 2 - 1) *
        (f pslRepN * ψ pslRepN + f (pslRepNPrime F E) * ψ (pslRepNPrime F E)) +
      2 * (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
        (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4), f (pslRepS F E a) * ψ (pslRepS F E a)) +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) * (f (pslRepS F E (((Fintype.card F - 1)
          / 4 : ℕ) : ℤ)) * ψ (pslRepS F E (((Fintype.card F - 1) / 4 : ℕ) : ℤ))) +
      2 * (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
        (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4), f (pslRepT F E b) * ψ (pslRepT F E b)) =
      ((Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ)) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g : PSL(2, F), f g * ψ g⁻¹ = c := by
  have hq := Fintype.one_lt_card (α := F)
  have hε := Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)
  have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega)
  have hstar : star ψ = ψ := by
    rcases (mem_irreducibleCharacters_psl_of_one_mod_four_iff F (QuadraticExt F) hq1 hε hη₀).mp
        hψ with rfl | rfl | ⟨k, hk, hk1, hk2, rfl⟩ | ⟨j, hj, hj1, hj2, rfl⟩ | rfl | rfl
    exacts [by ext; simp, star_character_pslOddPsiQ F,
      star_character_pslOddPsiPlus F (QuadraticExt F) hε hk hk1 hk2,
      star_character_pslOddPsiMinus F (QuadraticExt F) hη₀ hj hj1 hj2,
      star_character_pslOddXi1 F (QuadraticExt F) hq1 hε,
      star_character_pslOddXi2 F (QuadraticExt F) hq1 hε]
  have hstar' : ∀ x, star (ψ x) = ψ x := fun x ↦ congrFun hstar x
  rw [characterPairing_psl_of_one_mod_four_eq F E hq1 hf hψ, int_quarter_sub_one_eq F hq1]
  simp_rw [hstar']; apply mul_left_cancel₀ (card_psl_complex_ne_zero F)
  rw [← mul_assoc, mul_div_cancel₀ _ (card_psl_complex_ne_zero F)]; linear_combination hnum
private lemma fdRep_pow_isConj {G : Type*} [Group G] (V : FDRep ℂ G) (n : ℕ) :
    ∀ x y : G, IsConj x y → V.character x ^ n = V.character y ^ n := fun _ _ hxy ↦ by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hxy; rw [V.char_conj]
private lemma not_isPowerCovering_one_psl_of_one_mod_four {F : Type} [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hq1 : Fintype.card F % 4 = 1) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) : ¬ IsPowerCovering χ 1 := by
  have hq := Fintype.one_lt_card (α := F)
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ).mpr (Nat.card_pos (α := PSL(2, F))).ne')
  intro hcov; rw [isPowerCovering_def, pow_one] at hcov
  have h1 := TauCeti.card_irreducibleConstituents_of_mem hχ
  rw [hcov, Nat.card_congr (pslOddIrreducibleCharactersEquivOneModFour F (QuadraticExt F) hq1
      (Complex.isPrimitiveRoot_exp _ (by omega)) (Complex.isPrimitiveRoot_exp _ (by omega))).symm,
    Nat.card_eq_fintype_card, fintypeCard_psl2OddCharOneModFourParam hq1 (by omega)] at h1; omega
private lemma isPowerCovering_psl_of_ne_zero_of_one_mod_four {F : Type} [Field F] [Fintype F]
    [Fintype PSL(2, F)] (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq1 : Fintype.card F % 4 = 1) {ε η₀ : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {χ : PSL(2, F) → ℂ} {n : ℕ}
    (h1 : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (1 : PSL(2, F) → ℂ) g⁻¹ ≠ 0)
    (hq : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (pslOddPsiQ F).character g⁻¹ ≠ 0)
    (hp : ∀ (k : ℕ) (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1),
      (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹
        ≠ 0) (hm : ∀ (j : ℕ) (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1),
      (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n *
        (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ ≠ 0)
    (hx1 : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (pslOddXi1 F E hq1 hε).character g⁻¹ ≠ 0)
    (hx2 : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (pslOddXi2 F E hq1 hε).character g⁻¹ ≠ 0) :
    IsPowerCovering χ n := by
  rw [isPowerCovering_iff]; intro ψ hψ
  rcases (mem_irreducibleCharacters_psl_of_one_mod_four_iff F E hq1 hε hη₀).mp hψ with
    rfl | rfl | ⟨k, hk, hk1, hk2, rfl⟩ | ⟨j, hj, hj1, hj2, rfl⟩ | rfl | rfl
  exacts [h1, hq, hp k hk hk1 hk2, hm j hj hj1 hj2, hx1, hx2]
private noncomputable def xiSgn (F : Type) [Fintype F] (b : Bool) : ℂ :=
  if b then Real.sqrt (Fintype.card F) else -Real.sqrt (Fintype.card F)
private lemma xiSgn_sq (F : Type) [Fintype F] (b : Bool) : xiSgn F b ^ 2 = (Fintype.card F : ℂ) :=
  by cases b <;> dsimp [xiSgn] <;> [rw [neg_sq]; skip] <;> norm_cast <;>
    exact Real.sq_sqrt (Nat.cast_nonneg _)
section XiRep
variable {F : Type} [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1) {ε : ℂ}
  (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
private noncomputable def xiRep (b : Bool) : FDRep ℂ PSL(2, F) :=
  if b then pslOddXi1 F E hq1 hε else pslOddXi2 F E hq1 hε
private lemma simple_xiRep (b : Bool) : Simple (xiRep E hq1 hε b) := by
  cases b <;> [exact simple_pslOddXi2 F E hq1 hε; exact simple_pslOddXi1 F E hq1 hε]
private lemma xiRep_I (b : Bool) : (xiRep E hq1 hε b).character pslRepI =
    ((Fintype.card F : ℂ) + 1) / 2 := by
  cases b <;> [exact character_pslOddXi2_pslRepI F E hq1 hε;
    exact character_pslOddXi1_pslRepI F E hq1 hε]
private lemma xiRep_N (b : Bool) : (xiRep E hq1 hε b).character pslRepN = (1 + xiSgn F b) / 2 :=
  by cases b <;> simp [xiRep, xiSgn]; ring
private lemma xiRep_NP (b : Bool) : (xiRep E hq1 hε b).character (pslRepNPrime F E) =
    (1 - xiSgn F b) / 2 := by cases b <;> simp [xiRep, xiSgn]
private lemma xiRep_S (b : Bool) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ (Fintype.card F - 1) / 4) :
    (xiRep E hq1 hε b).character (pslRepS F E a) = (-1 : ℂ) ^ a := by
  cases b <;> [exact character_pslOddXi2_pslRepS_of_one_mod_four F E hq1 hε ha1 ha2;
    exact character_pslOddXi1_pslRepS_of_one_mod_four F E hq1 hε ha1 ha2]
private lemma xiRep_T (b : Bool) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ (Fintype.card F - 1) / 4) :
    (xiRep E hq1 hε b).character (pslRepT F E c) = 0 := by
  cases b <;> [exact character_pslOddXi2_pslRepT_of_one_mod_four F E hq1 hε hc1 hc2;
    exact character_pslOddXi1_pslRepT_of_one_mod_four F E hq1 hε hc1 hc2]
end XiRep
end Helpers

section Steinberg
variable (F : Type) [Field F] [Fintype F] [Fintype PSL(2, F)]
private lemma pairing_psiQ_sq_aux (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : 2 * ((Fintype.card F : ℂ) ^ 2 * ψ pslRepI) + 2 * (Fintype.card F : ℂ) *
        ((Fintype.card F : ℂ) + 1) * (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4),
          ψ (pslRepS F E a)) + (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
        ψ (pslRepS F E (((Fintype.card F - 1) / 4 : ℕ) : ℤ)) + 2 * (Fintype.card F : ℂ) *
        ((Fintype.card F : ℂ) - 1) * (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4),
          ψ (pslRepT F E b)) = ((Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ)) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddPsiQ F).character g ^ 2 * ψ g⁻¹ = c := by
  have hq := Fintype.one_lt_card (α := F)
  have hS (a : ℕ) (ha : a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4)) :
      (pslOddPsiQ F).character (pslRepS F E a) ^ 2 * ψ (pslRepS F E a) = ψ (pslRepS F E a) := by
    rw [character_pslOddPsiQ_pslRepS_of_one_mod_four F E (Finset.mem_Icc.mp ha).1
      (by have := (Finset.mem_Icc.mp ha).2; omega)]; ring
  have hT (b : ℕ) (hb : b ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4)) :
      (pslOddPsiQ F).character (pslRepT F E b) ^ 2 * ψ (pslRepT F E b) = ψ (pslRepT F E b) := by
    rw [character_pslOddPsiQ_pslRepT_of_one_mod_four F E (Finset.mem_Icc.mp hb).1
      (Finset.mem_Icc.mp hb).2]; ring
  refine pairing_psl_of_one_mod_four_eq E hq1 (fdRep_pow_isConj (pslOddPsiQ F) 2) hψ ?_
  simp only [character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN,
    character_pslOddPsiQ_pslRepNPrime, zero_pow (by omega : 2 ≠ 0), zero_mul, add_zero, mul_zero]
  rw [Finset.sum_congr rfl hS, Finset.sum_congr rfl hT,
    character_pslOddPsiQ_pslRepS_of_one_mod_four F E (by omega) le_rfl, one_pow, one_mul]
  exact hnum
/-- Normalized pairing of `(pslOddPsiQ F).character ^ 2` with `1` (`q % 4 = 1`): `1`. -/
theorem characterPairing_pslOddPsiQ_sq_one_of_one_mod_four (hq1 : Fintype.card F % 4 = 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiQ F).character g ^ 2 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 := by
  have hq := Fintype.one_lt_card (α := F)
  refine pairing_psiQ_sq_aux F (QuadraticExt F) hq1
    (character_pslOddPsiOne_eq_one F ▸ character_pslOddPsiOne_mem_irreducibleCharacters F) ?_
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  linear_combination (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2 *
    four_mul_card_Icc_sub_five hq1 (by omega) +
    (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2 * four_mul_card_Icc_sub_one hq1
/-- Normalized pairing of `(pslOddPsiQ F).character ^ 2` with `ψ_q` (`q % 4 = 1`): `2`. -/
theorem characterPairing_pslOddPsiQ_sq_psiQ_of_one_mod_four (hq1 : Fintype.card F % 4 = 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiQ F).character g ^ 2 * (pslOddPsiQ F).character g⁻¹ = 2 := by
  have hq := Fintype.one_lt_card (α := F)
  refine pairing_psiQ_sq_aux F (QuadraticExt F) hq1
    (character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_one_mod_four hq1)) ?_
  rw [character_pslOddPsiQ_pslRepI, Finset.sum_congr rfl fun a ha ↦
      character_pslOddPsiQ_pslRepS_of_one_mod_four F (QuadraticExt F) (Finset.mem_Icc.mp ha).1
        (by have := (Finset.mem_Icc.mp ha).2; omega),
    character_pslOddPsiQ_pslRepS_of_one_mod_four F (QuadraticExt F) (by omega) le_rfl,
    Finset.sum_congr rfl fun b hb ↦ character_pslOddPsiQ_pslRepT_of_one_mod_four F (QuadraticExt F)
      (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  linear_combination (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2 *
    four_mul_card_Icc_sub_five hq1 (by omega) -
    (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2 * four_mul_card_Icc_sub_one hq1
private lemma pairing_psiQ_sq_xi_aux (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (b : Bool) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiQ F).character g ^ 2 * (xiRep E hq1 hε b).character g⁻¹ = 1 := by
  have hq := Fintype.one_lt_card (α := F)
  have : Simple (xiRep E hq1 hε b) := simple_xiRep E hq1 hε b
  refine pairing_psiQ_sq_aux F E hq1 (FDRep.character_mem_irreducibleCharacters _) ?_
  rw [xiRep_I, show (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4), (xiRep E hq1 hε b).character
      (pslRepS F E a)) = ∑ a ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4 - 1), (-1 : ℂ) ^ a from by
      rw [show (Fintype.card F - 5) / 4 = (Fintype.card F - 1) / 4 - 1 by omega]
      exact Finset.sum_congr rfl fun a ha ↦ xiRep_S E hq1 hε b (Finset.mem_Icc.mp ha).1
        (by have := (Finset.mem_Icc.mp ha).2; omega),
    xiRep_S E hq1 hε b (by omega) le_rfl, Finset.sum_eq_zero fun c hc ↦ xiRep_T E hq1 hε b
      (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hc).2]
  linear_combination (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
    two_mul_sum_Icc_neg_one_pow_add ((Fintype.card F - 1) / 4) (by omega)
/-- Normalized pairing of `(pslOddPsiQ F).character ^ 2` with `ξ₁` (`q % 4 = 1`): `1`. -/
theorem characterPairing_pslOddPsiQ_sq_xi1_of_one_mod_four (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiQ F).character g ^ 2 * (pslOddXi1 F E hq1 hε).character g⁻¹ = 1 :=
  pairing_psiQ_sq_xi_aux F E hq1 hε true
/-- Normalized pairing of `(pslOddPsiQ F).character ^ 2` with `ξ₂` (`q % 4 = 1`): `1`. -/
theorem characterPairing_pslOddPsiQ_sq_xi2_of_one_mod_four (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiQ F).character g ^ 2 * (pslOddXi2 F E hq1 hε).character g⁻¹ = 1 :=
  pairing_psiQ_sq_xi_aux F E hq1 hε false
/-- Pairing of `(pslOddPsiQ F).character ^ 2` with `ψ_{q+1}^{(k)}` (`q % 4 = 1`): `2`. -/
theorem characterPairing_pslOddPsiQ_sq_psiPlus_of_one_mod_four (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiQ F).character g ^ 2 * (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ = 2 := by
  have hq := Fintype.one_lt_card (α := F)
  refine pairing_psiQ_sq_aux F E hq1 (character_pslOddPsiPlus_mem_irreducibleCharacters F E
    (ringChar_ne_two_of_one_mod_four hq1) hε hk hk1 hk2) ?_
  have hS : ∀ a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4),
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) = (ε ^ k) ^ a + ((ε ^ k) ^ a)⁻¹ :=
    fun a ha ↦ by rw [character_pslOddPsiPlus_pslRepS_of_one_mod_four F E hε hk hk1 hk2
      (Finset.mem_Icc.mp ha).1 (by have := (Finset.mem_Icc.mp ha).2; omega), ← pow_mul, mul_comm]
  rw [character_pslOddPsiPlus_pslRepI, Finset.sum_congr rfl hS, ← int_quarter_sub_one_eq F hq1,
    character_pslOddPsiPlus_pslRepS_quarter_of_one_mod_four F E hq1 hε hk hk1 hk2,
    Finset.sum_eq_zero fun b hb ↦ character_pslOddPsiPlus_pslRepT_of_one_mod_four F E hε hk hk1 hk2
      (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2]
  obtain ⟨r, rfl⟩ := hk; have hsum := sum_roots_odd_one_eps_add_one_eq_neg_one hq1 hε (t := 1)
    le_rfl (by omega) ⟨r, rfl⟩ hk1 (by omega); simp only [one_mul] at hsum
  linear_combination 2 * (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) * hsum
/-- Pairing of `(pslOddPsiQ F).character ^ 2` with `ψ_{q-1}^{(j)}` (`q % 4 = 1`): `2`. -/
theorem characterPairing_pslOddPsiQ_sq_psiMinus_of_one_mod_four (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiQ F).character g ^ 2 * (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ = 2 := by
  have hq := Fintype.one_lt_card (α := F)
  refine pairing_psiQ_sq_aux F E hq1 (character_pslOddPsiMinus_mem_irreducibleCharacters F E
    (ringChar_ne_two_of_one_mod_four hq1) hη₀ hj hj1 hj2) ?_
  have hT : ∀ b ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4),
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) =
        -((η₀ ^ j) ^ b + ((η₀ ^ j) ^ b)⁻¹) := fun b hb ↦ by
    rw [character_pslOddPsiMinus_pslRepT_of_one_mod_four F E hη₀ hj hj1 hj2
      (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2, ← pow_mul, mul_comm]
  rw [character_pslOddPsiMinus_pslRepI, Finset.sum_eq_zero fun a ha ↦
      character_pslOddPsiMinus_pslRepS_of_one_mod_four F E hη₀ hj hj1 hj2 (Finset.mem_Icc.mp ha).1
        (by have := (Finset.mem_Icc.mp ha).2; omega),
    character_pslOddPsiMinus_pslRepS_of_one_mod_four F E hη₀ hj hj1 hj2 (by omega) le_rfl,
    Finset.sum_congr rfl hT, Finset.sum_neg_distrib]
  have hsum := sum_roots_odd_one_eta_eq_neg_one hq1 hη₀ (t := 1) le_rfl (by omega) hj hj1 (by omega)
  simp only [one_mul] at hsum
  linear_combination -2 * (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * hsum
/-- When `q % 4 = 1`, `(pslOddPsiQ F).character ^ 2` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddPsiQ_two_of_one_mod_four (hq1 : Fintype.card F % 4 = 1) :
    IsPowerCovering (pslOddPsiQ F).character 2 :=
  have hq := Fintype.one_lt_card (α := F)
  isPowerCovering_psl_of_ne_zero_of_one_mod_four (QuadraticExt F) hq1
    (Complex.isPrimitiveRoot_exp _ (by omega)) (Complex.isPrimitiveRoot_exp _ (by omega))
    (by rw [characterPairing_pslOddPsiQ_sq_one_of_one_mod_four F hq1]; norm_num)
    (by rw [characterPairing_pslOddPsiQ_sq_psiQ_of_one_mod_four F hq1]; norm_num)
    (fun k hk hk1 hk2 ↦ by
      rw [characterPairing_pslOddPsiQ_sq_psiPlus_of_one_mod_four F (QuadraticExt F) hq1 _
        hk hk1 hk2]
      norm_num)
    (fun j hj hj1 hj2 ↦ by
      rw [characterPairing_pslOddPsiQ_sq_psiMinus_of_one_mod_four F (QuadraticExt F) hq1 _
        hj hj1 hj2]
      norm_num)
    (by rw [characterPairing_pslOddPsiQ_sq_xi1_of_one_mod_four F (QuadraticExt F) hq1 _]; norm_num)
    (by rw [characterPairing_pslOddPsiQ_sq_xi2_of_one_mod_four F (QuadraticExt F) hq1 _]; norm_num)
/-- When `q % 4 = 1`, `(pslOddPsiQ F).character` has covering exponent `2`. -/
theorem coveringExponent_pslOddPsiQ_of_one_mod_four (hq1 : Fintype.card F % 4 = 1) :
    coveringExponent (pslOddPsiQ F).character = 2 :=
  have hm := character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_one_mod_four hq1)
  coveringExponent_eq_of_isPowerCovering_of_not_pred hm le_rfl
    (isPowerCovering_pslOddPsiQ_two_of_one_mod_four F hq1)
    (not_isPowerCovering_one_psl_of_one_mod_four hq1 hm)
end Steinberg

section PrincipalSeries
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
private lemma psiPlus_quarter (hq1 : Fintype.card F % 4 = 1) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (pslOddPsiPlus F E hε hk hk1 hk2).character
      (pslRepS F E (((Fintype.card F - 1) / 4 : ℕ) : ℤ)) =
      2 * ε ^ ((Fintype.card F - 1) / 4 * k) := by
  rw [← int_quarter_sub_one_eq F hq1]
  exact character_pslOddPsiPlus_pslRepS_quarter_of_one_mod_four F E hq1 hε hk hk1 hk2
private lemma psiPlus_sq_quarter (hq1 : Fintype.card F % 4 = 1) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (pslOddPsiPlus F E hε hk hk1 hk2).character
      (pslRepS F E (((Fintype.card F - 1) / 4 : ℕ) : ℤ)) ^ 2 = 4 := by
  have hq := Fintype.one_lt_card (α := F)
  have heps := eps_pow_quarter_odd_one hq1 (by omega) hε 1 hk; rw [one_mul] at heps
  rw [psiPlus_quarter F E hε hq1 hk hk1 hk2, heps, mul_pow, ← pow_mul, mul_comm (k / 2) 2,
    pow_mul, neg_one_sq, one_pow]; norm_num
private lemma sum_psiPlus_sq_S (hq1 : Fintype.card F % 4 = 1) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : 2 * (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4),
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2) +
      (pslOddPsiPlus F E hε hk hk1 hk2).character
        (pslRepS F E (((Fintype.card F - 1) / 4 : ℕ) : ℤ)) ^ 2 = (Fintype.card F : ℂ) - 5 := by
  have hq := Fintype.one_lt_card (α := F); have hq5 : 5 ≤ Fintype.card F := by omega
  have hpt (a : ℕ) (ha : a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4)) :
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2 =
        ((ε ^ (2 * k)) ^ a + ((ε ^ (2 * k)) ^ a)⁻¹) + 2 := by
    rw [character_pslOddPsiPlus_pslRepS_of_one_mod_four F E hε hk hk1 hk2 (Finset.mem_Icc.mp ha).1
      (by have := (Finset.mem_Icc.mp ha).2; omega), pow_add_inv_sq (hε.ne_zero (by omega)) k a]
  obtain ⟨r, rfl⟩ := hk
  have hsum := sum_roots_odd_one_eps_add_one_eq_neg_one hq1 hε (t := 2) (by omega) le_rfl
    ⟨r, rfl⟩ hk1 (by omega)
  have hqtr : ε ^ ((Fintype.card F - 1) / 4 * (2 * (r + r))) = 1 := by
    rw [eps_pow_quarter_odd_one hq1 hq5 hε 2 ⟨r, rfl⟩, show 2 * (r + r) / 2 = r + r by omega,
      (by exact ⟨r, rfl⟩ : Even (r + r)).neg_one_pow]
  rw [hqtr] at hsum; rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, psiPlus_sq_quarter F E hε hq1 ⟨r, rfl⟩ hk1 hk2]
  linear_combination 2 * hsum + four_mul_card_Icc_sub_five hq1 hq5
variable [Fintype PSL(2, F)]
private lemma pairing_psiPlus_sq_eq (hq1 : Fintype.card F % 4 = 1) {k : ℕ} (hk : Even k)
    (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : 2 * (((Fintype.card F : ℂ) + 1) ^ 2 * ψ pslRepI) +
      ((Fintype.card F : ℂ) ^ 2 - 1) * (ψ pslRepN + ψ (pslRepNPrime F E)) +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
        (2 * (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4),
          (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2 * ψ (pslRepS F E a)) +
          (pslOddPsiPlus F E hε hk hk1 hk2).character
            (pslRepS F E (((Fintype.card F - 1) / 4 : ℕ) : ℤ)) ^ 2 *
              ψ (pslRepS F E (((Fintype.card F - 1) / 4 : ℕ) : ℤ))) =
      ((Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ)) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 * ψ g⁻¹ =
      c := by
  have hT : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4),
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepT F E b) ^ 2 *
        ψ (pslRepT F E b)) = 0 := Finset.sum_eq_zero fun b hb ↦ by
    rw [character_pslOddPsiPlus_pslRepT_of_one_mod_four F E hε hk hk1 hk2
      (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2, zero_pow (by omega), zero_mul]
  refine pairing_psl_of_one_mod_four_eq E hq1
    (fdRep_pow_isConj (pslOddPsiPlus F E hε hk hk1 hk2) 2) hψ ?_
  simp only [character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN,
    character_pslOddPsiPlus_pslRepNPrime, one_pow, one_mul, hT, mul_zero, add_zero]
  linear_combination hnum
/-- Normalized pairing of `ψ_{q+1}^{(k)} ^ 2` with `1` (`q % 4 = 1`): `1`. -/
theorem characterPairing_pslOddPsiPlus_sq_one_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_psiPlus_sq_eq F E hε hq1 hk hk1 hk2
    (character_pslOddPsiOne_eq_one F ▸ character_pslOddPsiOne_mem_irreducibleCharacters F)
    (by simp only [Pi.one_apply, mul_one]; rw [sum_psiPlus_sq_S F E hε hq1 hk hk1 hk2]; ring)
/-- Normalized pairing of `ψ_{q+1}^{(k)} ^ 2` with `ψ_q` (`q % 4 = 1`): `3`. -/
theorem characterPairing_pslOddPsiPlus_sq_psiQ_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 * (pslOddPsiQ F).character g⁻¹ = 3 := by
  have hq := Fintype.one_lt_card (α := F)
  refine pairing_psiPlus_sq_eq F E hε hq1 hk hk1 hk2
    (character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_one_mod_four hq1)) ?_
  rw [character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN,
    character_pslOddPsiQ_pslRepNPrime, Finset.sum_congr rfl fun a ha ↦ by
      rw [character_pslOddPsiQ_pslRepS_of_one_mod_four F E (Finset.mem_Icc.mp ha).1
        (by have := (Finset.mem_Icc.mp ha).2; omega), mul_one],
    character_pslOddPsiQ_pslRepS_of_one_mod_four F E (by omega) le_rfl, mul_one,
    sum_psiPlus_sq_S F E hε hq1 hk hk1 hk2]; ring
/-- Normalized pairing of `ψ_{q+1}^{(k)} ^ 2` with `ψ_{q-1}^{(j)}` (`q % 4 = 1`): `2`. -/
theorem characterPairing_pslOddPsiPlus_sq_psiMinus_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 *
        (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ = 2 := by
  have hq := Fintype.one_lt_card (α := F)
  refine pairing_psiPlus_sq_eq F E hε hq1 hk hk1 hk2
    (character_pslOddPsiMinus_mem_irreducibleCharacters F E
      (ringChar_ne_two_of_one_mod_four hq1) hη₀ hj hj1 hj2) ?_
  rw [character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
    character_pslOddPsiMinus_pslRepNPrime, Finset.sum_eq_zero fun a ha ↦ by
      rw [character_pslOddPsiMinus_pslRepS_of_one_mod_four F E hη₀ hj hj1 hj2
        (Finset.mem_Icc.mp ha).1 (by have := (Finset.mem_Icc.mp ha).2; omega), mul_zero],
    character_pslOddPsiMinus_pslRepS_of_one_mod_four F E hη₀ hj hj1 hj2 (by omega) le_rfl,
    mul_zero]; ring
/-- Repaired pairing of `ψ_{q+1}^{(k)} ^ 2` with `ψ_{q+1}^{(k')}` (`q % 4 = 1`). -/
theorem characterPairing_pslOddPsiPlus_sq_psiPlus_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {k k' : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1)
    (hk' : Even k') (hk'1 : 2 ≤ k') (hk'2 : 2 * k' < Fintype.card F - 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 *
      (pslOddPsiPlus F E hε hk' hk'1 hk'2).character g⁻¹ =
      if 2 * k + k' = Fintype.card F - 1 ∨ 2 * k = k' then 3 else 2 := by
  have hq := Fintype.one_lt_card (α := F); have hq5 : 5 ≤ Fintype.card F := by omega
  refine pairing_psiPlus_sq_eq F E hε hq1 hk hk1 hk2
    (character_pslOddPsiPlus_mem_irreducibleCharacters F E
      (ringChar_ne_two_of_one_mod_four hq1) hε hk' hk'1 hk'2) ?_
  set d := if k' ≤ 2 * k then 2 * k - k' else k' - 2 * k
  have hd_even : Even d := by
    obtain ⟨r, rfl⟩ := hk; obtain ⟨s, rfl⟩ := hk'; dsimp only [d]
    split_ifs <;> [exact ⟨2 * r - s, by omega⟩; exact ⟨s - 2 * r, by omega⟩]
  have hpt (a : ℕ) (ha : a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4)) :
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2 *
          (pslOddPsiPlus F E hε hk' hk'1 hk'2).character (pslRepS F E a) =
        (((ε ^ (2 * k + k')) ^ a + ((ε ^ (2 * k + k')) ^ a)⁻¹) + ((ε ^ d) ^ a + ((ε ^ d) ^ a)⁻¹))
          + 2 * ((ε ^ k') ^ a + ((ε ^ k') ^ a)⁻¹) := by
    rw [character_pslOddPsiPlus_pslRepS_of_one_mod_four F E hε hk hk1 hk2 (Finset.mem_Icc.mp ha).1
        (by have := (Finset.mem_Icc.mp ha).2; omega),
      character_pslOddPsiPlus_pslRepS_of_one_mod_four F E hε hk' hk'1 hk'2 (Finset.mem_Icc.mp ha).1
        (by have := (Finset.mem_Icc.mp ha).2; omega), pow_add_inv_sq (hε.ne_zero (by omega)) k a,
      add_mul, pow_add_inv_mul (hε.ne_zero (by omega)) (2 * k) k' a,
      show ε ^ (a * k') = (ε ^ k') ^ a by rw [← pow_mul, mul_comm]]
  have hq_2kk := eps_quarter_pow_eq hq1 hq5 hε ((even_two_mul k).add hk') hk'
    (by obtain ⟨r, rfl⟩ := hk; obtain ⟨s, rfl⟩ := hk'; omega)
  have hq_d := eps_quarter_pow_eq hq1 hq5 hε hd_even hk'
    (by obtain ⟨r, rfl⟩ := hk; obtain ⟨s, rfl⟩ := hk'; dsimp only [d]; split_ifs <;> omega)
  have hS1 := sum_odd_one_eps_add_one_eq hq1 hq5 hε ((even_two_mul k).add hk')
  have hS2 := sum_odd_one_eps_add_one_eq hq1 hq5 hε hd_even
  have hS3 := sum_odd_one_eps_add_one_eq hq1 hq5 hε hk'
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))] at hS3
  rw [if_congr (dvd_iff_eq_of_pos_of_lt_two_mul (by omega) (by omega)) rfl rfl] at hS1
  rw [if_congr (by
      simpa [d] using dvd_sub_symm_iff_eq (2 * k) k' (Fintype.card F - 1) (by omega)
        (by omega)) rfl rfl] at hS2
  rw [character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN,
    character_pslOddPsiPlus_pslRepNPrime, Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, psiPlus_sq_quarter F E hε hq1 hk hk1 hk2,
    psiPlus_quarter F E hε hq1 hk' hk'1 hk'2, eq_sub_of_add_eq hS1, eq_sub_of_add_eq hS2,
    eq_sub_of_add_eq hS3, hq_2kk, hq_d]; split_ifs <;> first | omega | ring
private lemma pairing_psiPlus_sq_xi_aux (hq1 : Fintype.card F % 4 = 1) {k : ℕ} (hk : Even k)
    (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) (b : Bool) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 * (xiRep E hq1 hε b).character g⁻¹ =
      if 4 * k = Fintype.card F - 1 then 2 else 1 := by
  have hq := Fintype.one_lt_card (α := F); have hq5 : 5 ≤ Fintype.card F := by omega
  have : Simple (xiRep E hq1 hε b) := simple_xiRep E hq1 hε b
  refine pairing_psiPlus_sq_eq F E hε hq1 hk hk1 hk2
    (FDRep.character_mem_irreducibleCharacters _) ?_
  have hpt (a : ℕ) (ha : a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4)) :
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2 *
          (xiRep E hq1 hε b).character (pslRepS F E a) =
        (-1 : ℂ) ^ a * ((ε ^ (2 * k)) ^ a + ((ε ^ (2 * k)) ^ a)⁻¹) + 2 * (-1 : ℂ) ^ a := by
    rw [character_pslOddPsiPlus_pslRepS_of_one_mod_four F E hε hk hk1 hk2 (Finset.mem_Icc.mp ha).1
        (by have := (Finset.mem_Icc.mp ha).2; omega), pow_add_inv_sq (hε.ne_zero (by omega)) k a,
      xiRep_S E hq1 hε b (Finset.mem_Icc.mp ha).1 (by have := (Finset.mem_Icc.mp ha).2; omega)]
    ring
  have halt := sum_Icc_alt_eps_eq hq1 hq5 hε (even_two_mul k)
  rw [if_congr (neg_pow_two_mul_eq_one_iff hε hk1 hk2) rfl rfl,
    eps_pow_quarter_odd_one hq1 hq5 hε 2 hk,
    show 2 * k / 2 = k by obtain ⟨r, rfl⟩ := hk; omega, hk.neg_one_pow, mul_one] at halt
  have hneg := two_mul_sum_Icc_neg_one_pow_add ((Fintype.card F - 1) / 4) (by omega)
  rw [show (Fintype.card F - 1) / 4 - 1 = (Fintype.card F - 5) / 4 by omega] at hneg
  rw [xiRep_I, xiRep_N, xiRep_NP, Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
    ← Finset.mul_sum, psiPlus_sq_quarter F E hε hq1 hk hk1 hk2,
    xiRep_S E hq1 hε b (by omega) le_rfl, eq_sub_of_add_eq halt]
  have hpow : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4), (-1 : ℂ) ^ a) =
      (-1 - (-1 : ℂ) ^ ((Fintype.card F - 1) / 4)) / 2 := by linear_combination hneg / 2
  rw [hpow]; split_ifs <;> ring
/-- Repaired pairing of `ψ_{q+1}^{(k)} ^ 2` with `ξ₁` (`2` if `4 * k = #F - 1`, else `1`). -/
theorem characterPairing_pslOddPsiPlus_sq_xi1_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 * (pslOddXi1 F E hq1 hε).character g⁻¹ =
      if 4 * k = Fintype.card F - 1 then 2 else 1 :=
  pairing_psiPlus_sq_xi_aux F E hε hq1 hk hk1 hk2 true
/-- Repaired pairing of `ψ_{q+1}^{(k)} ^ 2` with `ξ₂` (`2` if `4 * k = #F - 1`, else `1`). -/
theorem characterPairing_pslOddPsiPlus_sq_xi2_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 * (pslOddXi2 F E hq1 hε).character g⁻¹ =
      if 4 * k = Fintype.card F - 1 then 2 else 1 :=
  pairing_psiPlus_sq_xi_aux F E hε hq1 hk hk1 hk2 false
/-- When `q % 4 = 1`, `ψ_{q+1}^{(k)} ^ 2` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddPsiPlus_two_of_one_mod_four (hq1 : Fintype.card F % 4 = 1) {k : ℕ}
    (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    IsPowerCovering (pslOddPsiPlus F E hε hk hk1 hk2).character 2 :=
  have hq := Fintype.one_lt_card (α := F)
  isPowerCovering_psl_of_ne_zero_of_one_mod_four E hq1 hε (Complex.isPrimitiveRoot_exp _ (by omega))
    (by rw [characterPairing_pslOddPsiPlus_sq_one_of_one_mod_four F E hε hq1 hk hk1 hk2]; norm_num)
    (by rw [characterPairing_pslOddPsiPlus_sq_psiQ_of_one_mod_four F E hε hq1 hk hk1 hk2]; norm_num)
    (fun k' hk' hk'1 hk'2 ↦ by
      rw [characterPairing_pslOddPsiPlus_sq_psiPlus_of_one_mod_four F E hε hq1 hk hk1 hk2
        hk' hk'1 hk'2]
      split_ifs <;> norm_num)
    (fun j hj hj1 hj2 ↦ by
      rw [characterPairing_pslOddPsiPlus_sq_psiMinus_of_one_mod_four F E hε hq1 hk hk1 hk2
        _ hj hj1 hj2]
      norm_num)
    (by rw [characterPairing_pslOddPsiPlus_sq_xi1_of_one_mod_four F E hε hq1 hk hk1 hk2]
        split_ifs <;> norm_num)
    (by rw [characterPairing_pslOddPsiPlus_sq_xi2_of_one_mod_four F E hε hq1 hk hk1 hk2]
        split_ifs <;> norm_num)
/-- When `q % 4 = 1`, `ψ_{q+1}^{(k)} ^ 3` also covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddPsiPlus_three_of_one_mod_four (hq1 : Fintype.card F % 4 = 1) {k : ℕ}
    (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    IsPowerCovering (pslOddPsiPlus F E hε hk hk1 hk2).character 3 :=
  (isPowerCovering_pslOddPsiPlus_two_of_one_mod_four F E hε hq1 hk hk1 hk2)
    |>.mono_of_mem_irreducibleCharacters (character_pslOddPsiPlus_mem_irreducibleCharacters F E
      (ringChar_ne_two_of_one_mod_four hq1) hε hk hk1 hk2) (by omega)
/-- When `q % 4 = 1`, every principal-series character `ψ_{q+1}^{(k)}` has covering exponent `2`.
-/
theorem coveringExponent_pslOddPsiPlus_of_one_mod_four (hq1 : Fintype.card F % 4 = 1) {k : ℕ}
    (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    coveringExponent (pslOddPsiPlus F E hε hk hk1 hk2).character = 2 :=
  have hm := character_pslOddPsiPlus_mem_irreducibleCharacters F E
    (ringChar_ne_two_of_one_mod_four hq1) hε hk hk1 hk2
  coveringExponent_eq_of_isPowerCovering_of_not_pred hm le_rfl
    (isPowerCovering_pslOddPsiPlus_two_of_one_mod_four F E hε hq1 hk hk1 hk2)
    (not_isPowerCovering_one_psl_of_one_mod_four hq1 hm)
end PrincipalSeries

/-- Unique multiplicity-`3` partner `k'` of `ψ_{q+1}^{(k)} ^ 2` exists iff `4 * k ≠ q - 1`. -/
theorem existsUnique_pslOddPsiPlus_sq_three_of_one_mod_four {q k : ℕ} (hq1 : q % 4 = 1)
    (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < q - 1) :
    (∃! k' : ℕ, Even k' ∧ 2 ≤ k' ∧ 2 * k' < q - 1 ∧ (2 * k + k' = q - 1 ∨ 2 * k = k')) ↔
      4 * k ≠ q - 1 := by
  obtain ⟨r, rfl⟩ := hk; constructor
  · rintro ⟨k', ⟨⟨s, rfl⟩, _, hk'2, hdisj⟩, _⟩ h4; rcases hdisj with hsum | heq <;> omega
  · intro hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨2 * (r + r), ⟨even_two_mul _, by omega, by omega, Or.inr rfl⟩, ?_⟩
      rintro k' ⟨⟨s, rfl⟩, _, _, h⟩; rcases h with h | h <;> omega
    · refine ⟨q - 1 - 2 * (r + r), ⟨⟨(q - 1) / 2 - (r + r), by omega⟩, by omega, by omega,
        Or.inl (by omega)⟩, ?_⟩; rintro k' ⟨⟨s, rfl⟩, _, _, h⟩; rcases h with h | h <;> omega

section Cuspidal
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
private lemma sum_psiMinus_sq_T (hq1 : Fintype.card F % 4 = 1) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : ∑ b ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4),
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2 =
      ((Fintype.card F : ℂ) - 3) / 2 := by
  have hpt (b : ℕ) (hb : b ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4)) :
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2 =
        ((η₀ ^ (2 * j)) ^ b + ((η₀ ^ (2 * j)) ^ b)⁻¹) + 2 := by
    rw [character_pslOddPsiMinus_pslRepT_of_one_mod_four F E hη₀ hj hj1 hj2
      (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2, neg_sq,
      pow_add_inv_sq (hη₀.ne_zero (Nat.succ_ne_zero _)) j b]
  have hsum := sum_roots_odd_one_eta_eq_neg_one hq1 hη₀ (t := 2) (by omega) le_rfl hj hj1 (by omega)
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
  linear_combination four_mul_card_Icc_sub_one hq1 / 2
variable [Fintype PSL(2, F)]
private lemma pairing_psiMinus_sq_eq (hq1 : Fintype.card F % 4 = 1) {j : ℕ} (hj : Even j)
    (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : 2 * (((Fintype.card F : ℂ) - 1) ^ 2 * ψ pslRepI) +
      ((Fintype.card F : ℂ) ^ 2 - 1) * (ψ pslRepN + ψ (pslRepNPrime F E)) +
      2 * (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * (∑ b ∈ Finset.Icc 1
        ((Fintype.card F - 1) / 4), (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b)
        ^ 2 * ψ (pslRepT F E b)) = ((Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ)) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 * ψ g⁻¹
      = c := by
  have hq := Fintype.one_lt_card (α := F)
  have hS : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4),
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepS F E a) ^ 2 *
        ψ (pslRepS F E a)) = 0 := Finset.sum_eq_zero fun a ha ↦ by
    rw [character_pslOddPsiMinus_pslRepS_of_one_mod_four F E hη₀ hj hj1 hj2 (Finset.mem_Icc.mp ha).1
      (by have := (Finset.mem_Icc.mp ha).2; omega), zero_pow (by omega), zero_mul]
  have hSq := character_pslOddPsiMinus_pslRepS_of_one_mod_four F E hη₀ hj hj1 hj2 (by omega) le_rfl
  refine pairing_psl_of_one_mod_four_eq E hq1
    (fdRep_pow_isConj (pslOddPsiMinus F E hη₀ hj hj1 hj2) 2) hψ ?_
  simp only [character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
    character_pslOddPsiMinus_pslRepNPrime, neg_sq, hS, mul_zero, add_zero, hSq,
    zero_pow (by omega : 2 ≠ 0), zero_mul]; linear_combination hnum
/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `1` (`q % 4 = 1`): `1`. -/
theorem characterPairing_pslOddPsiMinus_sq_one_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_psiMinus_sq_eq F E hη₀ hq1 hj hj1 hj2
    (character_pslOddPsiOne_eq_one F ▸ character_pslOddPsiOne_mem_irreducibleCharacters F)
    (by simp only [Pi.one_apply, mul_one]; rw [sum_psiMinus_sq_T F E hη₀ hq1 hj hj1 hj2]; ring)
/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `ψ_q` (`q % 4 = 1`): `1`. -/
theorem characterPairing_pslOddPsiMinus_sq_psiQ_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 * (pslOddPsiQ F).character g⁻¹ = 1 := by
  refine pairing_psiMinus_sq_eq F E hη₀ hq1 hj hj1 hj2
    (character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_one_mod_four hq1)) ?_
  rw [character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN,
    character_pslOddPsiQ_pslRepNPrime, Finset.sum_congr rfl fun b hb ↦ by
      rw [character_pslOddPsiQ_pslRepT_of_one_mod_four F E (Finset.mem_Icc.mp hb).1
        (Finset.mem_Icc.mp hb).2, mul_neg, mul_one],
    Finset.sum_neg_distrib, sum_psiMinus_sq_T F E hη₀ hq1 hj hj1 hj2]; ring
/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `ψ_{q+1}^{(k)}` (`q % 4 = 1`): `2`. -/
theorem characterPairing_pslOddPsiMinus_sq_psiPlus_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 *
        (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ = 2 := by
  refine pairing_psiMinus_sq_eq F E hη₀ hq1 hj hj1 hj2
    (character_pslOddPsiPlus_mem_irreducibleCharacters F E
      (ringChar_ne_two_of_one_mod_four hq1) hε hk hk1 hk2) ?_
  rw [character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN,
    character_pslOddPsiPlus_pslRepNPrime, Finset.sum_eq_zero fun b hb ↦ by
      rw [character_pslOddPsiPlus_pslRepT_of_one_mod_four F E hε hk hk1 hk2
        (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2, mul_zero]]; ring
/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `ξ₁` (`q % 4 = 1`): `1`. -/
theorem characterPairing_pslOddPsiMinus_sq_xi1_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 * (pslOddXi1 F E hq1 hε).character g⁻¹ =
      1 :=
  have : Simple (pslOddXi1 F E hq1 hε) := simple_pslOddXi1 F E hq1 hε
  pairing_psiMinus_sq_eq F E hη₀ hq1 hj hj1 hj2 (FDRep.character_mem_irreducibleCharacters _) <| by
    rw [character_pslOddXi1_pslRepI, character_pslOddXi1_pslRepN, character_pslOddXi1_pslRepNPrime,
      Finset.sum_eq_zero fun b hb ↦ by rw [character_pslOddXi1_pslRepT_of_one_mod_four F E hq1 hε
        (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2, mul_zero]]; ring
/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `ξ₂` (`q % 4 = 1`): `1`. -/
theorem characterPairing_pslOddPsiMinus_sq_xi2_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 * (pslOddXi2 F E hq1 hε).character g⁻¹ =
      1 :=
  have : Simple (pslOddXi2 F E hq1 hε) := simple_pslOddXi2 F E hq1 hε
  pairing_psiMinus_sq_eq F E hη₀ hq1 hj hj1 hj2 (FDRep.character_mem_irreducibleCharacters _) <| by
    rw [character_pslOddXi2_pslRepI, character_pslOddXi2_pslRepN, character_pslOddXi2_pslRepNPrime,
      Finset.sum_eq_zero fun b hb ↦ by rw [character_pslOddXi2_pslRepT_of_one_mod_four F E hq1 hε
        (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2, mul_zero]]; ring
/-- Repaired pairing of `ψ_{q-1}^{(j)} ^ 2` with `ψ_{q-1}^{(j')}` (`q % 4 = 1`). -/
theorem characterPairing_pslOddPsiMinus_sq_psiMinus_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {j j' : ℕ} (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1)
    (hj' : Even j') (hj'1 : 2 ≤ j') (hj'2 : 2 * j' < Fintype.card F + 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 *
      (pslOddPsiMinus F E hη₀ hj' hj'1 hj'2).character g⁻¹ =
      if 2 * j + j' = Fintype.card F + 1 ∨ 2 * j = j' then 1 else 2 := by
  refine pairing_psiMinus_sq_eq F E hη₀ hq1 hj hj1 hj2
    (character_pslOddPsiMinus_mem_irreducibleCharacters F E
      (ringChar_ne_two_of_one_mod_four hq1) hη₀ hj' hj'1 hj'2) ?_
  have hpt (b : ℕ) (hb : b ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4)) :
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2 *
          (pslOddPsiMinus F E hη₀ hj' hj'1 hj'2).character (pslRepT F E b) =
        -(((((η₀ ^ (2 * j)) ^ b + ((η₀ ^ (2 * j)) ^ b)⁻¹) * (η₀ ^ (b * j') + (η₀ ^ (b * j'))⁻¹))
          + 2 * ((η₀ ^ j') ^ b + ((η₀ ^ j') ^ b)⁻¹))) := by
    rw [character_pslOddPsiMinus_pslRepT_of_one_mod_four F E hη₀ hj hj1 hj2 (Finset.mem_Icc.mp hb).1
        (Finset.mem_Icc.mp hb).2, character_pslOddPsiMinus_pslRepT_of_one_mod_four F E hη₀ hj' hj'1
        hj'2 (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2, neg_sq,
      pow_add_inv_sq (hη₀.ne_zero (Nat.succ_ne_zero _)) j b,
      show η₀ ^ (b * j') = (η₀ ^ j') ^ b by rw [← pow_mul, mul_comm]]; ring
  have hmul := sum_odd_one_eta_mul hq1 hη₀ (even_two_mul j) hj'
  have hsingle := sum_odd_one_eta_eq hq1 hη₀ hj'
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))] at hsingle
  have hdvd1 : Fintype.card F + 1 ∣ 2 * j + j' ↔ 2 * j + j' = Fintype.card F + 1 :=
    dvd_iff_eq_of_pos_of_lt_two_mul (by omega) (by omega)
  have hdvd2 := dvd_sub_symm_iff_eq (2 * j) j' (Fintype.card F + 1) (by omega) (by omega)
  simp only [hdvd1, hdvd2] at hmul
  rw [character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
    character_pslOddPsiMinus_pslRepNPrime, Finset.sum_congr rfl hpt, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hmul, hsingle]
  obtain ⟨s, rfl⟩ := hj; obtain ⟨t, rfl⟩ := hj'
  by_cases h1 : 2 * (s + s) + (t + t) = Fintype.card F + 1
  · have h2 : 2 * (s + s) ≠ t + t := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]; ring
  · by_cases h2 : 2 * (s + s) = t + t
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]; ring
/-- When `q % 4 = 1`, every cuspidal character `ψ_{q-1}^{(j)} ^ 2` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddPsiMinus_two_of_one_mod_four (hq1 : Fintype.card F % 4 = 1)
    {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1) :
    IsPowerCovering (pslOddPsiMinus F E hη₀ hj hj1 hj2).character 2 :=
  have hq := Fintype.one_lt_card (α := F)
  isPowerCovering_psl_of_ne_zero_of_one_mod_four E hq1
    (Complex.isPrimitiveRoot_exp _ (by omega)) hη₀
    (by rw [characterPairing_pslOddPsiMinus_sq_one_of_one_mod_four F E hη₀ hq1 hj hj1 hj2]
        norm_num)
    (by rw [characterPairing_pslOddPsiMinus_sq_psiQ_of_one_mod_four F E hη₀ hq1 hj hj1 hj2]
        norm_num)
    (fun k hk hk1 hk2 ↦ by
      rw [characterPairing_pslOddPsiMinus_sq_psiPlus_of_one_mod_four F E hη₀ hq1 hj hj1 hj2
        _ hk hk1 hk2]
      norm_num)
    (fun j' hj' hj'1 hj'2 ↦ by
      rw [characterPairing_pslOddPsiMinus_sq_psiMinus_of_one_mod_four F E hη₀ hq1 hj hj1 hj2
        hj' hj'1 hj'2]
      split_ifs <;> norm_num)
    (by rw [characterPairing_pslOddPsiMinus_sq_xi1_of_one_mod_four F E hη₀ hq1 hj hj1 hj2 _]
        norm_num)
    (by rw [characterPairing_pslOddPsiMinus_sq_xi2_of_one_mod_four F E hη₀ hq1 hj hj1 hj2 _]
        norm_num)
/-- When `q % 4 = 1`, every cuspidal character `ψ_{q-1}^{(j)}` has covering exponent `2`. -/
theorem coveringExponent_pslOddPsiMinus_of_one_mod_four (hq1 : Fintype.card F % 4 = 1) {j : ℕ}
    (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1) :
    coveringExponent (pslOddPsiMinus F E hη₀ hj hj1 hj2).character = 2 :=
  have hm := character_pslOddPsiMinus_mem_irreducibleCharacters F E
    (ringChar_ne_two_of_one_mod_four hq1) hη₀ hj hj1 hj2
  coveringExponent_eq_of_isPowerCovering_of_not_pred hm le_rfl
    (isPowerCovering_pslOddPsiMinus_two_of_one_mod_four F E hη₀ hq1 hj hj1 hj2)
    (not_isPowerCovering_one_psl_of_one_mod_four hq1 hm)
end Cuspidal

/-- Unique multiplicity-`1` partner `j'` of `ψ_{q-1}^{(j)} ^ 2` when `q ≡ 1 (mod 4)`. -/
theorem existsUnique_pslOddPsiMinus_sq_one_of_one_mod_four {q j : ℕ} (hq1 : q % 4 = 1)
    (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < q + 1) :
    ∃! j' : ℕ, Even j' ∧ 2 ≤ j' ∧ 2 * j' < q + 1 ∧ (2 * j + j' = q + 1 ∨ 2 * j = j') := by
  obtain ⟨s, rfl⟩ := hj; rcases lt_or_gt_of_ne (by omega : 4 * (s + s) ≠ q + 1) with hlt | hgt
  · refine ⟨2 * (s + s), ⟨even_two_mul _, by omega, by omega, Or.inr rfl⟩, ?_⟩
    rintro j' ⟨⟨t, rfl⟩, _, _, h⟩; rcases h with h | h <;> omega
  · refine ⟨q + 1 - 2 * (s + s), ⟨⟨(q + 1) / 2 - (s + s), by omega⟩, by omega, by omega,
      Or.inl (by omega)⟩, ?_⟩; rintro j' ⟨⟨t, rfl⟩, _, _, h⟩; rcases h with h | h <;> omega

section SplitPrincipalSeries
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1) {ε : ℂ}
  (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) [Fintype PSL(2, F)]
private lemma xi_sq_other_eq_zero (b : Bool) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (xiRep E hq1 hε b).character g ^ 2 * (xiRep E hq1 hε (!b)).character g⁻¹ = 0 := by
  have hq := Fintype.one_lt_card (α := F)
  have : Simple (xiRep E hq1 hε (!b)) := simple_xiRep E hq1 hε (!b)
  refine pairing_psl_of_one_mod_four_eq E hq1 (fdRep_pow_isConj _ 2)
    (FDRep.character_mem_irreducibleCharacters _) ?_
  have hS : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 5) / 4), (xiRep E hq1 hε b).character
      (pslRepS F E a) ^ 2 * (xiRep E hq1 hε (!b)).character (pslRepS F E a)) =
      ∑ a ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4 - 1), (-1 : ℂ) ^ a := by
    rw [show (Fintype.card F - 5) / 4 = (Fintype.card F - 1) / 4 - 1 by omega]
    exact Finset.sum_congr rfl fun a ha ↦ by
      have ha' := Finset.mem_Icc.mp ha
      rw [xiRep_S E hq1 hε b ha'.1 (by omega), xiRep_S E hq1 hε (!b) ha'.1 (by omega),
        ← pow_mul, mul_comm a 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hT : (∑ c ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4), (xiRep E hq1 hε b).character
      (pslRepT F E c) ^ 2 * (xiRep E hq1 hε (!b)).character (pslRepT F E c)) = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by
      rw [xiRep_T E hq1 hε b (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hc).2,
        zero_pow (by omega), zero_mul]
  have hNs : xiSgn F (!b) = -xiSgn F b := by cases b <;> simp [xiSgn]
  rw [xiRep_I, xiRep_I, xiRep_N, xiRep_NP, xiRep_N, xiRep_NP, hNs, hS,
    xiRep_S E hq1 hε b (by omega) le_rfl, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow,
    one_mul, xiRep_S E hq1 hε (!b) (by omega) le_rfl, hT, mul_zero, add_zero, mul_zero]
  linear_combination (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
    two_mul_sum_Icc_neg_one_pow_add ((Fintype.card F - 1) / 4) (by omega) -
    ((Fintype.card F : ℂ) ^ 2 - 1) / 4 * xiSgn_sq F b
/-- Normalized pairing of `(pslOddXi1 F E hq1 hε).character ^ 2` with `ξ₂`: `0`. -/
theorem characterPairing_pslOddXi1_sq_xi2_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi1 F E hq1 hε).character g ^ 2 * (pslOddXi2 F E hq1 hε).character g⁻¹ = 0 :=
  xi_sq_other_eq_zero F E hq1 hε true
/-- Normalized pairing of `(pslOddXi2 F E hq1 hε).character ^ 2` with `ξ₁`: `0`. -/
theorem characterPairing_pslOddXi2_sq_xi1_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi2 F E hq1 hε).character g ^ 2 * (pslOddXi1 F E hq1 hε).character g⁻¹ = 0 :=
  xi_sq_other_eq_zero F E hq1 hε false
/-- When `q % 4 = 1`, `ξ₁ ^ 2` does not cover `Irr(PSL(2, F))`. -/
theorem not_isPowerCovering_pslOddXi1_two_of_one_mod_four :
    ¬ IsPowerCovering (pslOddXi1 F E hq1 hε).character 2 := fun hcov ↦
  have : Simple (pslOddXi2 F E hq1 hε) := simple_pslOddXi2 F E hq1 hε
  isPowerCovering_iff.mp hcov _ (FDRep.character_mem_irreducibleCharacters _)
    (characterPairing_pslOddXi1_sq_xi2_of_one_mod_four F E hq1 hε)
/-- When `q % 4 = 1`, `ξ₂ ^ 2` does not cover `Irr(PSL(2, F))`. -/
theorem not_isPowerCovering_pslOddXi2_two_of_one_mod_four :
    ¬ IsPowerCovering (pslOddXi2 F E hq1 hε).character 2 := fun hcov ↦
  have : Simple (pslOddXi1 F E hq1 hε) := simple_pslOddXi1 F E hq1 hε
  isPowerCovering_iff.mp hcov _ (FDRep.character_mem_irreducibleCharacters _)
    (characterPairing_pslOddXi2_sq_xi1_of_one_mod_four F E hq1 hε)
private lemma pairing_xi_cube_aux (b : Bool) {W : FDRep ℂ PSL(2, F)} [Simple W] {c δ : ℂ}
    (hδ : (δ = 1 ∧ Nonempty (W ≅ xiRep E hq1 hε b)) ∨
      (δ = 0 ∧ ¬ Nonempty (W ≅ xiRep E hq1 hε b)))
    (hnum : 2 * (((((Fintype.card F : ℂ) + 1) / 2) ^ 3 - ((Fintype.card F : ℂ) + 1) / 2) *
        W.character pslRepI) + ((Fintype.card F : ℂ) ^ 2 - 1) * (((Fintype.card F : ℂ) - 1) / 8 *
        ((3 + xiSgn F b) * W.character pslRepN + (3 - xiSgn F b) * W.character (pslRepNPrime F E)))
      = ((Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ)) * (c - δ)) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (xiRep E hq1 hε b).character g ^ 3 * W.character g⁻¹ = c := by
  classical
  have hq := Fintype.one_lt_card (α := F); let ξ := xiRep E hq1 hε b
  have : Simple ξ := simple_xiRep E hq1 hε b
  let Δ : PSL(2, F) → ℂ := fun g ↦ ξ.character g ^ 3 - ξ.character g
  have hΔ_conj : ∀ x y : PSL(2, F), IsConj x y → Δ x = Δ y := fun x y h ↦ by
    obtain ⟨u, rfl⟩ := isConj_iff.mp h; simp [Δ, ξ.char_conj]
  have hΔ_S : ∀ a ∈ Finset.Icc 1 ((Fintype.card F - 1) / 4), Δ (pslRepS F E a) = 0 := fun a ha ↦ by
    dsimp only [Δ]; rw [xiRep_S E hq1 hε b (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2,
      ← pow_mul, show a * 3 = a + 2 * a by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one,
      sub_self]
  have hΔ_pair : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, Δ g * W.character g⁻¹ = c - δ := by
    refine pairing_psl_of_one_mod_four_eq E hq1 hΔ_conj
      (FDRep.character_mem_irreducibleCharacters W) ?_
    rw [Finset.sum_eq_zero fun a ha ↦ by rw [hΔ_S a (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1,
        by have := (Finset.mem_Icc.mp ha).2; omega⟩), zero_mul],
      hΔ_S _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), zero_mul, Finset.sum_eq_zero fun c hc ↦ by
        dsimp only [Δ]; rw [xiRep_T E hq1 hε b (Finset.mem_Icc.mp hc).1
          (Finset.mem_Icc.mp hc).2]; ring,
      show Δ pslRepI = (((Fintype.card F : ℂ) + 1) / 2) ^ 3 - ((Fintype.card F : ℂ) + 1) / 2 from
        by dsimp only [Δ]; rw [xiRep_I],
      show Δ pslRepN = ((Fintype.card F : ℂ) - 1) / 8 * (3 + xiSgn F b) from by
        dsimp only [Δ]; rw [xiRep_N]; linear_combination (3 + xiSgn F b) / 8 * xiSgn_sq F b,
      show Δ (pslRepNPrime F E) = ((Fintype.card F : ℂ) - 1) / 8 * (3 - xiSgn F b) from by
        dsimp only [Δ]; rw [xiRep_NP]; linear_combination (3 - xiSgn F b) / 8 * xiSgn_sq F b]
    linear_combination hnum
  have hξ_pair : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, ξ.character g * W.character g⁻¹ = δ := by
    rw [FDRep.scalar_product_char_eq_finrank_equivariant W ξ, FDRep.finrank_hom_simple_simple W ξ]
    rcases hδ with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simp [show Nonempty (W ≅ ξ) from h]
    · simp [show ¬ Nonempty (W ≅ ξ) from h]
  have hsplit : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, ξ.character g ^ 3 * W.character g⁻¹ =
      (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, Δ g * W.character g⁻¹ +
        (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, ξ.character g * W.character g⁻¹ := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun g _ ↦ by dsimp only [Δ]; ring)
  rw [hsplit, hΔ_pair, hξ_pair]; ring
private lemma pairing_xi_cube_constN (b : Bool) {W : FDRep ℂ PSL(2, F)} [Simple W]
    (hfr : 2 ≤ Fintype.card F → Module.finrank ℂ W ≠ (Fintype.card F + 1) / 2)
    (hNP : W.character (pslRepNPrime F E) = W.character pslRepN) {c : ℂ}
    (hnum : 2 * (((((Fintype.card F : ℂ) + 1) / 2) ^ 3 - ((Fintype.card F : ℂ) + 1) / 2) *
        W.character pslRepI) + ((Fintype.card F : ℂ) ^ 2 - 1) * (((Fintype.card F : ℂ) - 1) / 8 *
        (6 * W.character pslRepN)) = ((Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ)) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (xiRep E hq1 hε b).character g ^ 3 * W.character g⁻¹ = c :=
  have hne : Module.finrank ℂ W ≠ Module.finrank ℂ (xiRep E hq1 hε b) := by
    cases b
    · rw [xiRep, ite_eq_right Bool.false_ne_true, finrank_pslOddXi2]; exact hfr Fintype.one_lt_card
    · rw [xiRep, ite_eq_left rfl, finrank_pslOddXi1]; exact hfr Fintype.one_lt_card
  pairing_xi_cube_aux F E hq1 hε b (Or.inr ⟨rfl, fun ⟨e⟩ ↦
    hne (LinearEquiv.finrank_eq (FDRep.isoToLinearEquiv e))⟩) <| by
    rw [hNP]; linear_combination hnum
private lemma pairing_xi_cube_self (b : Bool) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (xiRep E hq1 hε b).character g ^ 3 * (xiRep E hq1 hε b).character g⁻¹ =
      ((Fintype.card F : ℂ) + 7) / 4 :=
  have : Simple (xiRep E hq1 hε b) := simple_xiRep E hq1 hε b
  pairing_xi_cube_aux F E hq1 hε b (Or.inl ⟨rfl, ⟨Iso.refl _⟩⟩) <| by
    rw [xiRep_I, xiRep_N, xiRep_NP]
    linear_combination ((Fintype.card F : ℂ) ^ 2 - 1) * ((Fintype.card F : ℂ) - 1) / 8 *
      xiSgn_sq F b
private lemma pairing_xi_cube_other (b : Bool) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (xiRep E hq1 hε b).character g ^ 3 * (xiRep E hq1 hε (!b)).character g⁻¹ = 1 :=
  have : Simple (xiRep E hq1 hε (!b)) := simple_xiRep E hq1 hε (!b)
  have hni : ¬ Nonempty (xiRep E hq1 hε (!b) ≅ xiRep E hq1 hε b) := by
    cases b; · exact not_nonempty_iso_pslOddXi1_pslOddXi2 F E hq1 hε
    · exact fun ⟨e⟩ ↦ not_nonempty_iso_pslOddXi1_pslOddXi2 F E hq1 hε ⟨e.symm⟩
  have hNs : xiSgn F (!b) = -xiSgn F b := by cases b <;> simp [xiSgn]
  pairing_xi_cube_aux F E hq1 hε b (Or.inr ⟨rfl, hni⟩) <| by
    rw [xiRep_I, xiRep_N, xiRep_NP, hNs]
    linear_combination -((Fintype.card F : ℂ) ^ 2 - 1) * ((Fintype.card F : ℂ) - 1) / 8 *
      xiSgn_sq F b
private lemma pairing_xi_cube_one_aux (b : Bool) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (xiRep E hq1 hε b).character g ^ 3 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 := by
  have : Simple (pslOddPsiOne F) := simple_pslOddPsiOne F
  simpa [character_pslOddPsiOne] using pairing_xi_cube_constN F E hq1 hε b
    (W := pslOddPsiOne F) (c := 1) (fun _ ↦ by simp; omega) (by simp) (by simp; ring)
private lemma pairing_xi_cube_psiQ_aux (b : Bool) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (xiRep E hq1 hε b).character g ^ 3 * (pslOddPsiQ F).character g⁻¹ =
      ((Fintype.card F : ℂ) + 3) / 4 :=
  have : Simple (pslOddPsiQ F) := simple_pslOddPsiQ F (ringChar_ne_two_of_one_mod_four hq1)
  pairing_xi_cube_constN F E hq1 hε b (W := pslOddPsiQ F) (fun _ ↦ by simp; omega) (by simp)
    (by rw [character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN]; ring)
private lemma pairing_xi_cube_psiPlus_aux (b : Bool) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (xiRep E hq1 hε b).character g ^ 3 * (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ =
      ((Fintype.card F : ℂ) + 7) / 4 :=
  have : Simple (pslOddPsiPlus F E hε hk hk1 hk2) :=
    simple_pslOddPsiPlus F E (ringChar_ne_two_of_one_mod_four hq1) hε hk hk1 hk2
  pairing_xi_cube_constN F E hq1 hε b (W := pslOddPsiPlus F E hε hk hk1 hk2)
    (fun _ ↦ by simp; omega) (by simp)
    (by rw [character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN]; ring)
private lemma pairing_xi_cube_psiMinus_aux (b : Bool) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (xiRep E hq1 hε b).character g ^ 3 * (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ =
      ((Fintype.card F : ℂ) - 1) / 4 :=
  have : Simple (pslOddPsiMinus F E hη₀ hj hj1 hj2) :=
    simple_pslOddPsiMinus F E (ringChar_ne_two_of_one_mod_four hq1) hη₀ hj hj1 hj2
  pairing_xi_cube_constN F E hq1 hε b (W := pslOddPsiMinus F E hη₀ hj hj1 hj2)
    (fun _ ↦ by simp; omega) (by simp)
    (by rw [character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN]; ring)
/-- Normalized pairing of `(pslOddXi1 F E hq1 hε).character ^ 3` with `1`: `1`. -/
theorem characterPairing_pslOddXi1_cube_one_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi1 F E hq1 hε).character g ^ 3 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_xi_cube_one_aux F E hq1 hε true
/-- Normalized pairing of `(pslOddXi1 F E hq1 hε).character ^ 3` with `ψ_q`: `(#F + 3) / 4`. -/
theorem characterPairing_pslOddXi1_cube_psiQ_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi1 F E hq1 hε).character g ^ 3 * (pslOddPsiQ F).character g⁻¹ =
      ((Fintype.card F : ℂ) + 3) / 4 := pairing_xi_cube_psiQ_aux F E hq1 hε true
/-- Pairing of `(pslOddXi1 F E hq1 hε).character ^ 3` with `ψ_{q+1}^{(k)}`: `(#F + 7) / 4`. -/
theorem characterPairing_pslOddXi1_cube_psiPlus_of_one_mod_four {k : ℕ} (hk : Even k)
    (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddXi1 F E hq1 hε).character g ^ 3 *
        (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ = ((Fintype.card F : ℂ) + 7) / 4 :=
  pairing_xi_cube_psiPlus_aux F E hq1 hε true hk hk1 hk2
/-- Pairing of `(pslOddXi1 F E hq1 hε).character ^ 3` with `ψ_{q-1}^{(j)}`: `(#F - 1) / 4`. -/
theorem characterPairing_pslOddXi1_cube_psiMinus_of_one_mod_four {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddXi1 F E hq1 hε).character g ^ 3 * (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ =
      ((Fintype.card F : ℂ) - 1) / 4 := pairing_xi_cube_psiMinus_aux F E hq1 hε true hη₀ hj hj1 hj2
/-- Normalized pairing of `(pslOddXi1 F E hq1 hε).character ^ 3` with `ξ₁`: `(#F + 7) / 4`. -/
theorem characterPairing_pslOddXi1_cube_xi1_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi1 F E hq1 hε).character g ^ 3 * (pslOddXi1 F E hq1 hε).character g⁻¹ =
      ((Fintype.card F : ℂ) + 7) / 4 := pairing_xi_cube_self F E hq1 hε true
/-- Normalized pairing of `(pslOddXi1 F E hq1 hε).character ^ 3` with `ξ₂`: `1`. -/
theorem characterPairing_pslOddXi1_cube_xi2_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi1 F E hq1 hε).character g ^ 3 * (pslOddXi2 F E hq1 hε).character g⁻¹ = 1 :=
  pairing_xi_cube_other F E hq1 hε true
/-- Normalized pairing of `(pslOddXi2 F E hq1 hε).character ^ 3` with `1`: `1`. -/
theorem characterPairing_pslOddXi2_cube_one_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi2 F E hq1 hε).character g ^ 3 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_xi_cube_one_aux F E hq1 hε false
/-- Normalized pairing of `(pslOddXi2 F E hq1 hε).character ^ 3` with `ψ_q`: `(#F + 3) / 4`. -/
theorem characterPairing_pslOddXi2_cube_psiQ_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi2 F E hq1 hε).character g ^ 3 * (pslOddPsiQ F).character g⁻¹ =
      ((Fintype.card F : ℂ) + 3) / 4 := pairing_xi_cube_psiQ_aux F E hq1 hε false
/-- Pairing of `(pslOddXi2 F E hq1 hε).character ^ 3` with `ψ_{q+1}^{(k)}`: `(#F + 7) / 4`. -/
theorem characterPairing_pslOddXi2_cube_psiPlus_of_one_mod_four {k : ℕ} (hk : Even k)
    (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddXi2 F E hq1 hε).character g ^ 3 *
        (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ = ((Fintype.card F : ℂ) + 7) / 4 :=
  pairing_xi_cube_psiPlus_aux F E hq1 hε false hk hk1 hk2
/-- Pairing of `(pslOddXi2 F E hq1 hε).character ^ 3` with `ψ_{q-1}^{(j)}`: `(#F - 1) / 4`. -/
theorem characterPairing_pslOddXi2_cube_psiMinus_of_one_mod_four {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddXi2 F E hq1 hε).character g ^ 3 * (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ =
      ((Fintype.card F : ℂ) - 1) / 4 := pairing_xi_cube_psiMinus_aux F E hq1 hε false hη₀ hj hj1 hj2
/-- Repaired normalized pairing of `(pslOddXi2 F E hq1 hε).character ^ 3` with `ξ₁`: `1`. -/
theorem characterPairing_pslOddXi2_cube_xi1_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi2 F E hq1 hε).character g ^ 3 * (pslOddXi1 F E hq1 hε).character g⁻¹ = 1 :=
  pairing_xi_cube_other F E hq1 hε false
/-- Repaired pairing of `(pslOddXi2 F E hq1 hε).character ^ 3` with `ξ₂`: `(#F + 7) / 4`. -/
theorem characterPairing_pslOddXi2_cube_xi2_of_one_mod_four : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddXi2 F E hq1 hε).character g ^ 3 * (pslOddXi2 F E hq1 hε).character g⁻¹ =
      ((Fintype.card F : ℂ) + 7) / 4 := pairing_xi_cube_self F E hq1 hε false
private lemma isPowerCovering_xi_three_aux (b : Bool) :
    IsPowerCovering (xiRep E hq1 hε b).character 3 :=
  have hq := Fintype.one_lt_card (α := F); have hq5 : 5 ≤ Fintype.card F := by omega
  have hpos (a : ℤ) (ha : 0 < (Fintype.card F : ℤ) + a) : ((Fintype.card F : ℂ) + a) / 4 ≠ 0 :=
    div_ne_zero (by exact_mod_cast (by omega : (Fintype.card F : ℤ) + a ≠ 0)) (by norm_num)
  isPowerCovering_psl_of_ne_zero_of_one_mod_four E hq1 hε (Complex.isPrimitiveRoot_exp _ (by omega))
    (by rw [pairing_xi_cube_one_aux]; exact one_ne_zero)
    (by rw [pairing_xi_cube_psiQ_aux]; exact hpos 3 (by omega))
    (fun _ _ _ _ ↦ by rw [pairing_xi_cube_psiPlus_aux]; exact hpos 7 (by omega))
    (fun _ _ _ _ ↦ by
      rw [pairing_xi_cube_psiMinus_aux]; simpa [sub_eq_add_neg] using hpos (-1) (by omega))
    (by cases b
        · rw [show pslOddXi1 F E hq1 hε = xiRep E hq1 hε (!false) from rfl,
            pairing_xi_cube_other]; exact one_ne_zero
        · rw [show pslOddXi1 F E hq1 hε = xiRep E hq1 hε true from rfl, pairing_xi_cube_self]
          exact hpos 7 (by omega))
    (by cases b
        · rw [show pslOddXi2 F E hq1 hε = xiRep E hq1 hε false from rfl, pairing_xi_cube_self]
          exact hpos 7 (by omega)
        · rw [show pslOddXi2 F E hq1 hε = xiRep E hq1 hε (!true) from rfl, pairing_xi_cube_other]
          exact one_ne_zero)
/-- When `q % 4 = 1`, `ξ₁ ^ 3` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddXi1_three_of_one_mod_four :
    IsPowerCovering (pslOddXi1 F E hq1 hε).character 3 :=
  isPowerCovering_xi_three_aux F E hq1 hε true
/-- When `q % 4 = 1`, `ξ₂ ^ 3` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddXi2_three_of_one_mod_four :
    IsPowerCovering (pslOddXi2 F E hq1 hε).character 3 :=
  isPowerCovering_xi_three_aux F E hq1 hε false
/-- When `q % 4 = 1`, `ξ₁` has covering exponent `3`. -/
theorem coveringExponent_pslOddXi1_of_one_mod_four :
    coveringExponent (pslOddXi1 F E hq1 hε).character = 3 :=
  have : Simple (pslOddXi1 F E hq1 hε) := simple_pslOddXi1 F E hq1 hε
  coveringExponent_eq_of_isPowerCovering_of_not_pred (FDRep.character_mem_irreducibleCharacters _)
    (by omega) (isPowerCovering_pslOddXi1_three_of_one_mod_four F E hq1 hε)
    (not_isPowerCovering_pslOddXi1_two_of_one_mod_four F E hq1 hε)
/-- When `q % 4 = 1`, `ξ₂` has covering exponent `3`. -/
theorem coveringExponent_pslOddXi2_of_one_mod_four :
    coveringExponent (pslOddXi2 F E hq1 hε).character = 3 :=
  have : Simple (pslOddXi2 F E hq1 hε) := simple_pslOddXi2 F E hq1 hε
  coveringExponent_eq_of_isPowerCovering_of_not_pred (FDRep.character_mem_irreducibleCharacters _)
    (by omega) (isPowerCovering_pslOddXi2_three_of_one_mod_four F E hq1 hε)
    (not_isPowerCovering_pslOddXi2_two_of_one_mod_four F E hq1 hε)
end SplitPrincipalSeries

section Counterexamples
/-- Scoped primality witness `Fact (Nat.Prime 13)` for `ZMod 13` counterexamples. -/
scoped instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩
/-- Scoped primality witness `Fact (Nat.Prime 17)` for `ZMod 17` counterexamples. -/
scoped instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩
/-- Scoped `Fintype` instance on `PSL(2, ZMod 13)` for `q = 13` counterexamples. -/
noncomputable scoped instance instFintypePSLZModThirteen : Fintype PSL(2, ZMod 13) :=
  Fintype.ofFinite _
/-- Scoped `Fintype` instance on `PSL(2, ZMod 17)` for `q = 17` counterexamples. -/
noncomputable scoped instance instFintypePSLZModSeventeen : Fintype PSL(2, ZMod 17) :=
  Fintype.ofFinite _
/-- Scoped `Fintype` instance on `GaloisField 3 2` for `q = 9` counterexamples. -/
noncomputable scoped instance instFintypeGaloisFieldThreeTwo : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite _
/-- Scoped `Fintype` instance on `PSL(2, GaloisField 3 2)` for `q = 9` counterexamples. -/
noncomputable scoped instance instFintypePSLGaloisFieldThreeTwo :
    Fintype PSL(2, GaloisField 3 2) := Fintype.ofFinite _
/-- Counterexample on `PSL(2, ZMod 13)` (`q = 13, k = 2, k' = 4`) for `2k = k'` and `e = 2 ≠ 3`.
-/
theorem characterPairing_pslOddPsiPlus_sq_psiPlus_literal_counterexample {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card (ZMod 13) - 1)) :
    let F₁₃ := ZMod 13; let hk : Even 2 := (by decide); let hk' : Even 4 := (by decide)
    let pair := (Nat.card PSL(2, F₁₃) : ℂ)⁻¹ * ∑ g : PSL(2, F₁₃),
      (pslOddPsiPlus F₁₃ (QuadraticExt F₁₃) hε hk (by omega) (by rw [ZMod.card]; omega)).character g
          ^ 2 * (pslOddPsiPlus F₁₃ (QuadraticExt F₁₃) hε hk' (by omega)
          (by rw [ZMod.card]; omega)).character g⁻¹
    2 * (2 : ℤ) + 4 ≠ (Fintype.card F₁₃ : ℤ) - 1 ∧ 2 * (2 : ℤ) - 4 ≠ (Fintype.card F₁₃ : ℤ) - 1 ∧
      pair = 3 ∧ pair ≠ (if 2 * (2 : ℤ) + 4 = (Fintype.card F₁₃ : ℤ) - 1 ∨
        2 * (2 : ℤ) - 4 = (Fintype.card F₁₃ : ℤ) - 1 then (3 : ℂ) else 2) ∧ coveringExponent
      (pslOddPsiPlus F₁₃ (QuadraticExt F₁₃) hε hk (by omega) (by rw [ZMod.card]; omega)).character
        = 2 := by
  have hc : Fintype.card (ZMod 13) = 13 := ZMod.card 13
  have hp := characterPairing_pslOddPsiPlus_sq_psiPlus_of_one_mod_four (ZMod 13)
    (QuadraticExt (ZMod 13)) hε (by rw [hc]) (k := 2) (k' := 4) (by decide) (by omega)
    (by rw [hc]; omega) (by decide) (by omega) (by rw [hc]; omega)
  rw [ite_eq_left (Or.inr rfl)] at hp
  exact ⟨by rw [hc]; omega, by rw [hc]; omega, hp, by dsimp; rw [hp]; norm_num,
    coveringExponent_pslOddPsiPlus_of_one_mod_four (ZMod 13) (QuadraticExt (ZMod 13)) hε
      (by rw [hc]) (k := 2) (by decide) (by omega) (by rw [hc]; omega)⟩
/-- Counterexample on `PSL(2, ZMod 17)` (`q = 17, k = 4`) showing `⟨ψ₁₈^{(4)} ^ 2, ξᵢ⟩ = 2 ≠ 1`.
-/
theorem characterPairing_pslOddPsiPlus_sq_xi_literal_counterexample {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card (ZMod 17) - 1)) :
    let F₁₇ := ZMod 17; have hq1 : Fintype.card F₁₇ % 4 = 1 := (by rw [ZMod.card])
    let hk : Even 4 := (by decide)
    let ψ := pslOddPsiPlus F₁₇ (QuadraticExt F₁₇) hε hk (by omega) (by rw [ZMod.card]; omega)
    let p₁ := (Nat.card PSL(2, F₁₇) : ℂ)⁻¹ * ∑ g : PSL(2, F₁₇),
      ψ.character g ^ 2 * (pslOddXi1 F₁₇ (QuadraticExt F₁₇) hq1 hε).character g⁻¹
    let p₂ := (Nat.card PSL(2, F₁₇) : ℂ)⁻¹ * ∑ g : PSL(2, F₁₇),
      ψ.character g ^ 2 * (pslOddXi2 F₁₇ (QuadraticExt F₁₇) hq1 hε).character g⁻¹
    4 * 4 = Fintype.card F₁₇ - 1 ∧ p₁ = 2 ∧ p₁ ≠ 1 ∧ p₂ = 2 ∧ p₂ ≠ 1 := by
  have hc : Fintype.card (ZMod 17) = 17 := ZMod.card 17
  have hq1 : Fintype.card (ZMod 17) % 4 = 1 := by rw [hc]
  have hp1 := characterPairing_pslOddPsiPlus_sq_xi1_of_one_mod_four (ZMod 17)
    (QuadraticExt (ZMod 17)) hε hq1 (k := 4) (by decide) (by omega) (by rw [hc]; omega)
  have hp2 := characterPairing_pslOddPsiPlus_sq_xi2_of_one_mod_four (ZMod 17)
    (QuadraticExt (ZMod 17)) hε hq1 (k := 4) (by decide) (by omega) (by rw [hc]; omega)
  rw [ite_eq_left (by rw [hc])] at hp1 hp2
  exact ⟨by rw [hc], hp1, by rw [hp1]; norm_num, hp2, by rw [hp2]; norm_num⟩
/-- Counterexample on `PSL(2, ZMod 13)` (`q = 13, j = 2, j' = 4`) for omitted `2j = j'`. -/
theorem characterPairing_pslOddPsiMinus_sq_psiMinus_literal_counterexample {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card (ZMod 13) + 1)) :
    let F₁₃ := ZMod 13; let hj : Even 2 := (by decide); let hj' : Even 4 := (by decide)
    let pair := (Nat.card PSL(2, F₁₃) : ℂ)⁻¹ * ∑ g : PSL(2, F₁₃),
      (pslOddPsiMinus F₁₃ (QuadraticExt F₁₃) hη₀ hj (by omega)
        (by rw [ZMod.card]; omega)).character g ^ 2 * (pslOddPsiMinus F₁₃ (QuadraticExt F₁₃) hη₀
          hj' (by omega) (by rw [ZMod.card]; omega)).character g⁻¹
    2 * (2 : ℤ) + 4 ≠ (Fintype.card F₁₃ : ℤ) + 1 ∧ 2 * (2 : ℤ) - 4 ≠ (Fintype.card F₁₃ : ℤ) + 1 ∧
      pair = 1 ∧ pair ≠ (if 2 * (2 : ℤ) + 4 = (Fintype.card F₁₃ : ℤ) + 1 ∨
        2 * (2 : ℤ) - 4 = (Fintype.card F₁₃ : ℤ) + 1 then (1 : ℂ) else 2) := by
  have hc : Fintype.card (ZMod 13) = 13 := ZMod.card 13
  have hp := characterPairing_pslOddPsiMinus_sq_psiMinus_of_one_mod_four (ZMod 13)
    (QuadraticExt (ZMod 13)) hη₀ (by rw [hc]) (j := 2) (j' := 4) (by decide) (by omega)
    (by rw [hc]; omega) (by decide) (by omega) (by rw [hc]; omega)
  rw [ite_eq_left (Or.inr rfl)] at hp
  exact ⟨by rw [hc]; omega, by rw [hc]; omega, hp, by dsimp; rw [hp]; norm_num⟩
/-- Counterexample on `PSL(2, GaloisField 3 2)` (`q = 9`) showing `⟨ξ₂^3, ξ₁⟩ = 1 ≠ (q + 7) / 4`
and `⟨ξ₂^3, ξ₂⟩ = (q + 7) / 4 ≠ 1`. -/
theorem characterPairing_pslOddXi2_cube_literal_counterexample {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card (GaloisField 3 2) - 1)) :
    let F₉ := GaloisField 3 2
    have hq1 : Fintype.card F₉ % 4 = 1 := by
      have hc : Fintype.card F₉ = 9 :=
        Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 (n := 2) (by decide))
      rw [hc]
    let p₁ := (Nat.card PSL(2, F₉) : ℂ)⁻¹ * ∑ g : PSL(2, F₉),
      (pslOddXi2 F₉ (QuadraticExt F₉) hq1 hε).character g ^ 3 *
        (pslOddXi1 F₉ (QuadraticExt F₉) hq1 hε).character g⁻¹
    let p₂ := (Nat.card PSL(2, F₉) : ℂ)⁻¹ * ∑ g : PSL(2, F₉),
      (pslOddXi2 F₉ (QuadraticExt F₉) hq1 hε).character g ^ 3 *
        (pslOddXi2 F₉ (QuadraticExt F₉) hq1 hε).character g⁻¹
    p₁ = 1 ∧ p₁ ≠ ((Fintype.card F₉ : ℂ) + 7) / 4 ∧
      p₂ = ((Fintype.card F₉ : ℂ) + 7) / 4 ∧ p₂ ≠ 1 := by
  have hc : Fintype.card (GaloisField 3 2) = 9 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 (n := 2) (by decide))
  have hq1 : Fintype.card (GaloisField 3 2) % 4 = 1 := by rw [hc]
  have hp1 := characterPairing_pslOddXi2_cube_xi1_of_one_mod_four (GaloisField 3 2)
    (QuadraticExt (GaloisField 3 2)) hq1 hε
  have hp2 := characterPairing_pslOddXi2_cube_xi2_of_one_mod_four (GaloisField 3 2)
    (QuadraticExt (GaloisField 3 2)) hq1 hε
  exact ⟨hp1, by dsimp; rw [hp1, hc]; norm_num, hp2, by dsimp; rw [hp2, hc]; norm_num⟩
end Counterexamples

section MainOneModFour
/-- Every faithful irreducible character of `PSL(2, F)` covers at exponent `3` (`#F ≡ 1 mod 4`).
-/
theorem isPowerCovering_psl_of_one_mod_four_three (F : Type) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hq1 : Fintype.card F % 4 = 1) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) (hfaith : IsFaithfulCharacter χ) :
    IsPowerCovering χ 3 := by
  have hq := Fintype.one_lt_card (α := F)
  have hne1 := (isFaithfulCharacter_iff_ne_one_of_four_le F (by omega) hχ).mp hfaith
  have hε := Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)
  have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega)
  rcases (mem_irreducibleCharacters_psl_of_one_mod_four_iff F (QuadraticExt F) hq1 hε hη₀).mp hχ
      with rfl | rfl | ⟨k, hk, hk1, hk2, rfl⟩ | ⟨j, hj, hj1, hj2, rfl⟩ | rfl | rfl
  exacts [(hne1 rfl).elim,
    (isPowerCovering_pslOddPsiQ_two_of_one_mod_four F hq1).mono_of_mem_irreducibleCharacters hχ
      (by omega),
    (isPowerCovering_pslOddPsiPlus_two_of_one_mod_four F (QuadraticExt F) hε hq1 hk hk1
      hk2).mono_of_mem_irreducibleCharacters hχ (by omega),
    (isPowerCovering_pslOddPsiMinus_two_of_one_mod_four F (QuadraticExt F) hη₀ hq1 hj hj1
      hj2).mono_of_mem_irreducibleCharacters hχ (by omega),
    isPowerCovering_pslOddXi1_three_of_one_mod_four F (QuadraticExt F) hq1 hε,
    isPowerCovering_pslOddXi2_three_of_one_mod_four F (QuadraticExt F) hq1 hε]
/-- Character covering number of `PSL(2, F)` when `#F ≡ 1 (mod 4)`: `3`. -/
theorem characterCoveringNumber_psl_of_one_mod_four (F : Type) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hq1 : Fintype.card F % 4 = 1) :
    characterCoveringNumber PSL(2, F) = 3 := by
  have hq := Fintype.one_lt_card (α := F)
  have hε := Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)
  let ξ₁ := pslOddXi1 F (QuadraticExt F) hq1 hε
  have : Simple ξ₁ := simple_pslOddXi1 F (QuadraticExt F) hq1 hε
  have hmem := FDRep.character_mem_irreducibleCharacters ξ₁
  have hne1 : ξ₁.character ≠ 1 := fun heq ↦ by
    have hval := congrFun heq pslRepI; rw [character_pslOddXi1_pslRepI, Pi.one_apply] at hval
    have hcard1 : (Fintype.card F : ℂ) = 1 := by linear_combination 2 * hval
    have : Fintype.card F = 1 := by exact_mod_cast hcard1
    omega
  refine characterCoveringNumber_eq_of_forall_of_exists (by omega)
    (fun χ hχ hf ↦ isPowerCovering_psl_of_one_mod_four_three F hq1 hχ hf)
    ⟨ξ₁.character, hmem, (isFaithfulCharacter_iff_ne_one_of_four_le F (by omega) hmem).mpr hne1,
      not_isPowerCovering_pslOddXi1_two_of_one_mod_four F (QuadraticExt F) hq1 hε⟩
end MainOneModFour

end Papers.arxiv_2402_10467
