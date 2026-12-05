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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_10467.CharacterTableOdd
import Mathlib.Tactic
import Papers.arxiv_2402_10467.RootsOfUnitySums

/-!
# Character Covering Number of $\mathrm{PSL}_2(q)$ When $q \equiv 3 \pmod{4}$

Character-power multiplicities, covering exponents, and repaired covering number `4` for
`Fintype.card F % 4 = 3` (`8 ≤ #F`), proved under standard Lean axioms.

## Main declarations
* `coveringExponent_pslOddPsiQ_of_three_mod_four`, `coveringExponent_pslOddEta1_of_three_mod_four`
* `characterCoveringNumber_psl_of_three_mod_four`, `ZMod 11` and `ZMod 23` counterexamples.

## Source correspondence
* `arXiv:2402.10467`, `odd.tex` (Section 3.2.1, Case I, Table 3-1, lines 4–186).
-/
public section
namespace Papers.arxiv_2402_10467
open scoped MatrixGroups
open CategoryTheory CategoryTheory.MonoidalCategory

section Helpers
private lemma ringChar_ne_two_of_mod4 (F : Type) [Field F] [Fintype F]
    (hq3 : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := fun h ↦ by
  obtain ⟨_, _⟩ := ringChar_eq_two_iff_even_card.mp h; omega

private lemma card_psl_complex_ne_zero (F : Type) [Field F] [Fintype F] :
    (Fintype.card F : ℂ) ^ 3 - (Fintype.card F : ℂ) ≠ 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hlt : Fintype.card F < Fintype.card F ^ 3 := by rw [pow_succ, pow_two]; nlinarith
  have hc := Nat.cast_ne_zero (R := ℂ).mpr (Nat.sub_ne_zero_of_lt hlt)
  rwa [Nat.cast_sub hlt.le, Nat.cast_pow] at hc

private lemma four_mul_card_Icc_fst {q : ℕ} (hq3 : q % 4 = 3) :
    4 * ((Finset.Icc 1 ((q - 3) / 4)).card : ℂ) = (q : ℂ) - 3 := by
  have h := congrArg (Nat.cast (R := ℂ))
    (by rw [Nat.card_Icc]; omega : 4 * (Finset.Icc 1 ((q - 3) / 4)).card = q - 3)
  rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega)] at h

private lemma int_quarter_cast {q : ℕ} (hq3 : q % 4 = 3) :
    (((q + 1) / 4 : ℕ) : ℤ) = ((q : ℤ) + 1) / 4 := by omega

private lemma I_mul_sqrt_sq (F : Type) [Fintype F] :
    (Complex.I * (Real.sqrt (Fintype.card F) : ℂ)) ^ 2 = -(Fintype.card F : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]; ring
private lemma star_eta1_repI (F : Type) [Fintype F] :
    star (((Fintype.card F : ℂ) - 1) / 2) = ((Fintype.card F : ℂ) - 1) / 2 := by simp
private lemma star_eta1_repN (F : Type) [Fintype F] :
    star ((-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2) =
      (-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2 := by
  simp [RCLike.star_def, Complex.conj_I]; ring
private lemma star_eta1_repNPrime (F : Type) [Fintype F] :
    star ((-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2) =
      (-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2 := by
  simp [RCLike.star_def, Complex.conj_I]
private lemma star_apply_self {G : Type*} {f : G → ℂ} (h : star f = f) (x : G) :
    star (f x) = f x := congrFun h x

private lemma pow_add_inv_sq {ζ : ℂ} (hζ : ζ ≠ 0) (k a : ℕ) :
    ((ζ ^ k) ^ a + ((ζ ^ k) ^ a)⁻¹) ^ 2 = ((ζ ^ (2 * k)) ^ a + ((ζ ^ (2 * k)) ^ a)⁻¹) + 2 := by
  rw [show (ζ ^ (2 * k)) ^ a = ((ζ ^ k) ^ a) ^ 2 by simp only [← pow_mul]; congr 1; ring, ← inv_pow]
  linear_combination 2 * mul_inv_cancel₀ (pow_ne_zero a (pow_ne_zero k hζ))

private lemma pow_add_inv_mul {ζ : ℂ} (hζ : ζ ≠ 0) (m n a : ℕ) :
    ((ζ ^ m) ^ a + ((ζ ^ m) ^ a)⁻¹) * ((ζ ^ n) ^ a + ((ζ ^ n) ^ a)⁻¹) =
      ((ζ ^ (m + n)) ^ a + ((ζ ^ (m + n)) ^ a)⁻¹) +
        ((ζ ^ (if n ≤ m then m - n else n - m)) ^ a +
          ((ζ ^ (if n ≤ m then m - n else n - m)) ^ a)⁻¹) := by
  have sub_mul {w : ℂ} (hw : w ≠ 0) {x y : ℕ} (hle : y ≤ x) :
      (w ^ x + (w ^ x)⁻¹) * (w ^ y + (w ^ y)⁻¹) =
        (w ^ (x + y) + (w ^ (x + y))⁻¹) + (w ^ (x - y) + (w ^ (x - y))⁻¹) := by
    set d := x - y; have hy := mul_inv_cancel₀ (pow_ne_zero y hw)
    rw [show x + y = d + 2 * y by omega, (Nat.sub_add_cancel hle).symm, pow_add, pow_add,
      pow_mul, mul_inv_rev, mul_inv_rev, ← inv_pow]; linear_combination (w ^ d + (w ^ d)⁻¹) * hy
  have hrw (x : ℕ) : (ζ ^ x) ^ a = (ζ ^ a) ^ x := by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [hrw]; split_ifs with hle
  · exact sub_mul (pow_ne_zero a hζ) hle
  · rw [mul_comm, add_comm m n]; exact sub_mul (pow_ne_zero a hζ) (by omega)

private lemma even_abs_diff {m n : ℕ} (hm : Even m) (hn : Even n) :
    Even (if n ≤ m then m - n else n - m) := by
  obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := hn
  split_ifs <;> [exact ⟨a - b, by omega⟩; exact ⟨b - a, by omega⟩]

private lemma dvd_iff_eq_of_pos_of_lt_two_mul {m N : ℕ} (hm : 0 < m) (hlt : m < 2 * N) :
    N ∣ m ↔ m = N :=
  ⟨fun ⟨c, hc⟩ ↦ by rw [hc, (by nlinarith : c = 1), mul_one], fun h ↦ h ▸ dvd_rfl⟩

private lemma dvd_sub_symm_iff_eq (a b N : ℕ) (ha : a < N) (hb : b < N) :
    N ∣ (if b ≤ a then a - b else b - a) ↔ a = b := by
  refine ⟨fun hd ↦ ?_, fun h ↦ by subst h; simp⟩
  by_cases h0 : (if b ≤ a then a - b else b - a) = 0
  · split_ifs at h0 <;> omega
  · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by split_ifs <;> omega) hd).elim

private lemma sum_three_fst_eq {q : ℕ} (hq3 : q % 4 = 3) {ε : ℂ} (hε : IsPrimitiveRoot ε (q - 1))
    {m : ℕ} (hm : Even m) : ∑ a ∈ Finset.Icc 1 ((q - 3) / 4), ((ε ^ m) ^ a + ((ε ^ m) ^ a)⁻¹) =
      if q - 1 ∣ m then ((q : ℂ) - 3) / 2 else -1 := by
  simpa [one_mul, pow_zpow_natCast_add_neg, Nat.gcd_eq_right_iff_dvd, ite_not] using
    sum_roots_odd_three_fst_zpow hq3 hε 1 hm

private lemma sum_three_fst_mul {q : ℕ} (hq3 : q % 4 = 3) {ε : ℂ} (hε : IsPrimitiveRoot ε (q - 1))
    {m n : ℕ} (hm : Even m) (hn : Even n) : ∑ a ∈ Finset.Icc 1 ((q - 3) / 4),
        (((ε ^ m) ^ a + ((ε ^ m) ^ a)⁻¹) * ((ε ^ n) ^ a + ((ε ^ n) ^ a)⁻¹)) =
      (if q - 1 ∣ m + n then ((q : ℂ) - 3) / 2 else -1) +
        (if q - 1 ∣ (if n ≤ m then m - n else n - m) then ((q : ℂ) - 3) / 2 else -1) := by
  simp_rw [pow_add_inv_mul (hε.ne_zero (by omega)) m n]
  rw [Finset.sum_add_distrib (f := fun a ↦ (ε ^ (m + n)) ^ a + ((ε ^ (m + n)) ^ a)⁻¹),
    sum_three_fst_eq hq3 hε (hm.add hn), sum_three_fst_eq hq3 hε (even_abs_diff hm hn)]

private lemma sum_three_snd_add_quarter_eq {q : ℕ} (hq3 : q % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (q + 1)) {m : ℕ} (hm : Even m) :
    (∑ b ∈ Finset.Icc 1 ((q - 3) / 4), ((η₀ ^ m) ^ b + ((η₀ ^ m) ^ b)⁻¹)) +
      η₀ ^ ((q + 1) / 4 * m) = if q + 1 ∣ m then ((q : ℂ) - 1) / 2 else -1 := by
  have h2 := congrArg (Nat.cast (R := ℂ)) (by omega : 2 * ((q - 1) / 2) + 1 = q)
  push_cast at h2
  have hc : (((q - 1) / 2 : ℕ) : ℂ) = ((q : ℂ) - 1) / 2 := by linear_combination h2 / 2
  simpa [one_mul, hc, Nat.gcd_eq_right_iff_dvd, ite_not] using
    sum_roots_odd_three_snd_add_quarter hq3 hη₀ 1 hm

private lemma sum_three_snd_add_quarter_mul {q : ℕ} (hq3 : q % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (q + 1)) {m n : ℕ} (hm : Even m) (hn : Even n) :
    (∑ b ∈ Finset.Icc 1 ((q - 3) / 4),
        (((η₀ ^ m) ^ b + ((η₀ ^ m) ^ b)⁻¹) * ((η₀ ^ n) ^ b + ((η₀ ^ n) ^ b)⁻¹))) +
      2 * η₀ ^ ((q + 1) / 4 * m) * η₀ ^ ((q + 1) / 4 * n) =
      (if q + 1 ∣ m + n then ((q : ℂ) - 1) / 2 else -1) +
        (if q + 1 ∣ (if n ≤ m then m - n else n - m) then ((q : ℂ) - 1) / 2 else -1) := by
  have hqtr : 2 * η₀ ^ ((q + 1) / 4 * m) * η₀ ^ ((q + 1) / 4 * n) = η₀ ^ ((q + 1) / 4 * (m + n)) +
      η₀ ^ ((q + 1) / 4 * (if n ≤ m then m - n else n - m)) := by
    obtain ⟨r, rfl⟩ := hm; obtain ⟨s, rfl⟩ := hn
    have he (k : ℕ) : η₀ ^ ((q + 1) / 4 * (2 * k)) = (-1 : ℂ) ^ k := by
      simpa [one_mul, Nat.mul_div_cancel_left k two_pos] using
        eta_pow_quarter_odd_three hq3 hη₀ 1 (even_two_mul k)
    have hd {x y : ℕ} (h : y ≤ x) : (-1 : ℂ) ^ (x - y) = (-1 : ℂ) ^ x * (-1 : ℂ) ^ y := by
      have hy : (-1 : ℂ) ^ (2 * y) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℂ) ^ (x - y)
          = (-1 : ℂ) ^ (x - y) * (-1 : ℂ) ^ (2 * y) := by rw [hy, mul_one]
        _ = (-1 : ℂ) ^ (x - y + 2 * y) := (pow_add _ _ _).symm
        _ = (-1 : ℂ) ^ (x + y) := by rw [show x - y + 2 * y = x + y by omega]
        _ = (-1 : ℂ) ^ x * (-1 : ℂ) ^ y := pow_add _ _ _
    rw [← two_mul r, ← two_mul s, ← mul_add]; split_ifs
    · rw [show 2 * r - 2 * s = 2 * (r - s) by omega, he, he, he, he, hd (by omega)]; ring
    · rw [show 2 * s - 2 * r = 2 * (s - r) by omega, he, he, he, he, hd (by omega)]; ring
  simp_rw [pow_add_inv_mul (hη₀.ne_zero (Nat.succ_ne_zero _)) m n]
  rw [Finset.sum_add_distrib (f := fun b ↦ (η₀ ^ (m + n)) ^ b + ((η₀ ^ (m + n)) ^ b)⁻¹), hqtr,
    ← sum_three_snd_add_quarter_eq hq3 hη₀ (hm.add hn),
    ← sum_three_snd_add_quarter_eq hq3 hη₀ (even_abs_diff hm hn)]; ring

private lemma sum_alt_sign_three_mod_four {q : ℕ} (hq3 : q % 4 = 3) :
    2 * (∑ b ∈ Finset.Icc 1 ((q - 3) / 4), (-1 : ℂ) ^ (b + 1)) +
      (-1 : ℂ) ^ ((q + 1) / 4 + 1) = 1 := by
  have hs := sum_Icc_pow_add_inv_add_mid_of_pow_even (ζ := (-1 : ℂ)) (M := (q - 3) / 4)
    (by rw [show 2 * ((q - 3) / 4) + 2 = 2 * ((q + 1) / 4) by omega, pow_mul, neg_one_sq, one_pow])
  rw [ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1)] at hs
  have hpt (b : ℕ) : 2 * (-1 : ℂ) ^ (b + 1) = -((-1 : ℂ) ^ b + ((-1 : ℂ) ^ b)⁻¹) := by
    rw [← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num, pow_succ]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ ↦ hpt b, Finset.sum_neg_distrib,
    show (-1 : ℂ) ^ ((q + 1) / 4 + 1) = -((-1 : ℂ) ^ ((q - 3) / 4 + 1)) by
      rw [show (q + 1) / 4 = (q - 3) / 4 + 1 by omega, pow_succ]; ring]
  linear_combination -hs

private lemma fdRep_char_pow_isConj {G : Type*} [Group G] (V : FDRep ℂ G) (n : ℕ) {x y : G}
    (hxy : IsConj x y) : V.character x ^ n = V.character y ^ n := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hxy; rw [V.char_conj]

private lemma not_isPowerCovering_one_psl_of_three_mod_four {F : Type} [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hq3 : Fintype.card F % 4 = 3) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) : ¬ IsPowerCovering χ 1 := by
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ).mpr (Nat.card_pos (α := PSL(2, F))).ne')
  intro hcov; rw [isPowerCovering_def, pow_one] at hcov
  have h1 := TauCeti.card_irreducibleConstituents_of_mem hχ
  rw [hcov, Nat.card_congr (pslOddIrreducibleCharactersEquivThreeModFour F (QuadraticExt F) hq3
      (Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega))
      (Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega))).symm,
    Nat.card_eq_fintype_card, fintypeCard_psl2OddCharThreeModFourParam hq3] at h1; omega

private lemma isPowerCovering_psl_of_ne_zero_three_mod_four {F : Type} [Field F] [Fintype F]
    [Fintype PSL(2, F)] {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq3 : Fintype.card F % 4 = 3) {ε η₀ : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {χ : PSL(2, F) → ℂ} {n : ℕ}
    (h1 : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (1 : PSL(2, F) → ℂ) g⁻¹ ≠ 0)
    (hq : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (pslOddPsiQ F).character g⁻¹ ≠ 0)
    (hp : ∀ {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1),
      (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n *
        (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ ≠ 0)
    (hm : ∀ {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1),
      (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n *
        (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ ≠ 0)
    (he1 : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (pslOddEta1 F E hq3 hη₀).character g⁻¹ ≠ 0)
    (he2 : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, χ g ^ n * (pslOddEta2 F E hq3 hη₀).character g⁻¹ ≠ 0) :
    IsPowerCovering χ n := by
  rw [isPowerCovering_iff]; intro ψ hψ
  rcases (mem_irreducibleCharacters_psl_of_three_mod_four_iff F E hq3 hε hη₀).mp hψ with
    rfl | rfl | ⟨k, hk, hk1, hk2, rfl⟩ | ⟨j, hj, hj1, hj2, rfl⟩ | rfl | rfl
  exacts [h1, hq, hp hk hk1 hk2, hm hj hj1 hj2, he1, he2]

private lemma pairing_simple_self {F : Type} [Field F] [Fintype PSL(2, F)]
    (V : FDRep ℂ PSL(2, F)) [Simple V] {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g : PSL(2, F), V.character g * ψ g⁻¹ =
      if ψ = V.character then 1 else 0 := by
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ).mpr (Nat.card_pos (α := PSL(2, F))).ne')
  obtain ⟨d, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hψ
  let W : FDRep ℂ PSL(2, F) := FDRep.of ρ
  have : Simple W := (FDRep.simple_iff_isIrreducible W).mpr hρ
  split_ifs with heq
  · change (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, V.character g * W.character g⁻¹ = 1
    rw [show W.character = V.character from heq,
      ← TauCeti.ClassFunction.characterPairing_ofFDRep V V]
    exact TauCeti.ClassFunction.characterPairing_ofFDRep_self V
  · change (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, V.character g * W.character g⁻¹ = 0
    rw [← TauCeti.ClassFunction.characterPairing_ofFDRep V W]
    exact TauCeti.ClassFunction.characterPairing_ofFDRep_eq_zero V W
      ⟨fun e ↦ heq (FDRep.char_iso e).symm⟩

private lemma pairing_star_of_pow_eq {G : Type*} [Group G] [Fintype G]
    {χ χ' ψ ψ' : G → ℂ} {n : ℕ} {c : ℂ} (hχ : star χ = χ') (hψ : star ψ = ψ') (hc : star c = c)
    (h : (Nat.card G : ℂ)⁻¹ * ∑ g, χ g ^ n * ψ' g⁻¹ = c) :
    (Nat.card G : ℂ)⁻¹ * ∑ g, χ' g ^ n * ψ g⁻¹ = c := by
  subst hχ hψ
  have hstar : star ((Nat.card G : ℂ)⁻¹ * ∑ g, χ g ^ n * (star ψ) g⁻¹) =
      (Nat.card G : ℂ)⁻¹ * ∑ g, (star χ) g ^ n * ψ g⁻¹ := by
    rw [star_mul', star_inv₀, RCLike.star_def, map_natCast, ← RCLike.star_def, star_sum]
    congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [star_mul', star_pow, Pi.star_apply, Pi.star_apply, star_star]
  exact hstar.symm.trans ((congrArg star h).trans hc)

private lemma pairing_supported_IN {F : Type} [Field F] [Fintype F] [Fintype PSL(2, F)]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq3 : Fintype.card F % 4 = 3) {f ψ : PSL(2, F) → ℂ} (hf : ∀ x y, IsConj x y → f x = f y)
    (hS : ∀ a, 1 ≤ a → a ≤ (Fintype.card F - 3) / 4 → f (pslRepS F E a) = 0)
    (hT : ∀ b, 1 ≤ b → b ≤ (Fintype.card F + 1) / 4 → f (pslRepT F E b) = 0)
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : 2 * f pslRepI * star (ψ pslRepI) + ((Fintype.card F : ℂ) ^ 2 - 1) *
        (f pslRepN * star (ψ pslRepN) + f (pslRepNPrime F E) * star (ψ (pslRepNPrime F E))) =
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, f g * ψ g⁻¹ = c := by
  have hSs : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      f (pslRepS F E a) * star (ψ (pslRepS F E a))) = 0 := Finset.sum_eq_zero fun a ha ↦ by
    rw [hS a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, zero_mul]
  have hTs : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      f (pslRepT F E b) * star (ψ (pslRepT F E b))) = 0 := Finset.sum_eq_zero fun b hb ↦ by
    rw [hT b (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega), zero_mul]
  rw [characterPairing_psl_of_three_mod_four_eq F E hq3 hf hψ, hSs, hTs, ← int_quarter_cast hq3,
    hT _ (by omega) le_rfl]
  simp only [mul_zero, zero_mul, add_zero]
  apply mul_left_cancel₀ (card_psl_complex_ne_zero F)
  rw [← mul_assoc, mul_div_cancel₀ _ (card_psl_complex_ne_zero F)]; linear_combination hnum

private lemma pairing_cube_of_sub_IN {F : Type} [Field F] [Fintype F] [Fintype PSL(2, F)]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq3 : Fintype.card F % 4 = 3) (V : FDRep ℂ PSL(2, F)) [Simple V] (m : ℂ)
    (hS : ∀ a, 1 ≤ a → a ≤ (Fintype.card F - 3) / 4 →
      V.character (pslRepS F E a) ^ 3 - m * V.character (pslRepS F E a) = 0)
    (hT : ∀ b, 1 ≤ b → b ≤ (Fintype.card F + 1) / 4 →
      V.character (pslRepT F E b) ^ 3 - m * V.character (pslRepT F E b) = 0)
    {ψ : PSL(2, F) → ℂ} (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : 2 * (V.character pslRepI ^ 3 - m * V.character pslRepI) * star (ψ pslRepI) +
      ((Fintype.card F : ℂ) ^ 2 - 1) * ((V.character pslRepN ^ 3 - m * V.character pslRepN) *
        star (ψ pslRepN) + (V.character (pslRepNPrime F E) ^ 3 -
          m * V.character (pslRepNPrime F E)) * star (ψ (pslRepNPrime F E))) +
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) * (m * (if ψ = V.character then 1 else 0)) =
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, V.character g ^ 3 * ψ g⁻¹ = c := by
  have hsplit : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, V.character g ^ 3 * ψ g⁻¹ =
      ((Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (V.character g ^ 3 - m * V.character g) * ψ g⁻¹) +
        m * ((Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, V.character g * ψ g⁻¹) := by
    simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]; congr 1; ext g; ring
  have h1 := pairing_supported_IN E hq3 (f := fun g ↦ V.character g ^ 3 - m * V.character g)
    (fun _ _ hxy ↦ by obtain ⟨c, rfl⟩ := isConj_iff.mp hxy; simp only [V.char_conj])
    hS hT hψ (c := c - m * (if ψ = V.character then 1 else 0)) (by linear_combination hnum)
  rw [hsplit, pairing_simple_self V hψ, h1]; ring
end Helpers

section Steinberg
variable (F : Type) [Field F] [Fintype F] [Fintype PSL(2, F)]
private lemma pairing_psiQ_sq_eq (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : (Fintype.card F : ℂ) ^ 2 * star (ψ pslRepI) + (Fintype.card F : ℂ) *
        ((Fintype.card F : ℂ) + 1) * (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
          star (ψ (pslRepS F E a))) + (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
        (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4), star (ψ (pslRepT F E b))) +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2 *
        star (ψ (pslRepT F E ((Fintype.card F + 1) / 4))) =
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) / 2 * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddPsiQ F).character g ^ 2 * ψ g⁻¹ = c := by
  have hS : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiQ F).character (pslRepS F E a) ^ 2 * star (ψ (pslRepS F E a))) =
      ∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4), star (ψ (pslRepS F E a)) :=
    Finset.sum_congr rfl fun a ha ↦ by rw [character_pslOddPsiQ_pslRepS_of_three_mod_four F E
      (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, one_pow, one_mul]
  have hT : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiQ F).character (pslRepT F E b) ^ 2 * star (ψ (pslRepT F E b))) =
      ∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4), star (ψ (pslRepT F E b)) :=
    Finset.sum_congr rfl fun b hb ↦ by rw [character_pslOddPsiQ_pslRepT_of_three_mod_four F E
      (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
      neg_sq, one_pow, one_mul]
  rw [characterPairing_psl_of_three_mod_four_eq F E hq3 (fun _ _ ↦ fdRep_char_pow_isConj _ 2) hψ,
    character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN, character_pslOddPsiQ_pslRepNPrime,
    hS, hT, ← int_quarter_cast hq3,
    character_pslOddPsiQ_pslRepT_of_three_mod_four F E (by omega) le_rfl, int_quarter_cast hq3]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, mul_zero,
    neg_sq, one_pow, mul_one]
  apply mul_left_cancel₀ (card_psl_complex_ne_zero F)
  rw [← mul_assoc, mul_div_cancel₀ _ (card_psl_complex_ne_zero F)]; linear_combination 2 * hnum

/-- Normalized pairing of `(pslOddPsiQ F).character ^ 2` with `1` when `q ≡ 3 (mod 4)`: `1`. -/
theorem characterPairing_pslOddPsiQ_sq_one (hq3 : Fintype.card F % 4 = 3) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiQ F).character g ^ 2 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_psiQ_sq_eq F (QuadraticExt F) hq3
    (character_pslOddPsiOne_eq_one F ▸ character_pslOddPsiOne_mem_irreducibleCharacters F) (by
      simp only [Pi.one_apply, star_one, Finset.sum_const, nsmul_eq_mul, mul_one]
      linear_combination (Fintype.card F : ℂ) ^ 2 / 2 * four_mul_card_Icc_fst hq3)

/-- Normalized pairing of `(pslOddPsiQ F).character ^ 2` with `ψ_q` when `q ≡ 3 (mod 4)`: `2`. -/
theorem characterPairing_pslOddPsiQ_sq_psiQ (hq3 : Fintype.card F % 4 = 3) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiQ F).character g ^ 2 * (pslOddPsiQ F).character g⁻¹ = 2 := by
  apply pairing_psiQ_sq_eq F (QuadraticExt F) hq3
    (character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_mod4 F hq3))
  rw [character_pslOddPsiQ_pslRepI, Finset.sum_congr rfl fun a ha ↦ congrArg star
      (character_pslOddPsiQ_pslRepS_of_three_mod_four F (QuadraticExt F)
        (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2),
    Finset.sum_congr rfl fun b hb ↦ congrArg star (character_pslOddPsiQ_pslRepT_of_three_mod_four F
      (QuadraticExt F) (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega)),
    ← int_quarter_cast hq3,
    character_pslOddPsiQ_pslRepT_of_three_mod_four F (QuadraticExt F) (by omega) le_rfl]
  simp only [star_natCast, star_neg, star_one, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  linear_combination (Fintype.card F : ℂ) / 2 * four_mul_card_Icc_fst hq3

/-- Normalized pairing of `(pslOddPsiQ F).character ^ 2` with `η₁` (`q ≡ 3 (mod 4)`): `1`. -/
theorem characterPairing_pslOddPsiQ_sq_eta1 (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiQ F).character g ^ 2 * (pslOddEta1 F E hq3 hη₀).character g⁻¹ = 1 := by
  apply pairing_psiQ_sq_eq F E hq3 (character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀)
  have hT : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      star ((pslOddEta1 F E hq3 hη₀).character (pslRepT F E b))) =
      ∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4), (-1 : ℂ) ^ (b + 1) :=
    Finset.sum_congr rfl fun b hb ↦ by
      rw [character_pslOddEta1_pslRepT_of_three_mod_four F E hq3 hη₀ (Finset.mem_Icc.mp hb).1
        (by have := (Finset.mem_Icc.mp hb).2; omega), star_pow, star_neg, star_one]
  rw [character_pslOddEta1_pslRepI, star_eta1_repI, Finset.sum_eq_zero fun a ha ↦ by
      rw [character_pslOddEta1_pslRepS_of_three_mod_four F E hq3 hη₀
        (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, star_zero],
    hT, ← int_quarter_cast hq3,
    character_pslOddEta1_pslRepT_of_three_mod_four F E hq3 hη₀ (by omega) le_rfl,
    star_pow, star_neg, star_one]
  linear_combination (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2 *
    sum_alt_sign_three_mod_four hq3

/-- Normalized pairing of `(pslOddPsiQ F).character ^ 2` with `η₂` (`q ≡ 3 (mod 4)`): `1`. -/
theorem characterPairing_pslOddPsiQ_sq_eta2 (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiQ F).character g ^ 2 * (pslOddEta2 F E hq3 hη₀).character g⁻¹ = 1 :=
  pairing_star_of_pow_eq (star_character_pslOddPsiQ F) (star_character_pslOddEta2 F E hq3 hη₀)
    (by simp) (characterPairing_pslOddPsiQ_sq_eta1 F E hq3 hη₀)

/-- Normalized pairing of `ψ_q ^ 2` with `ψ_{q+1}^{(k)}` (`q ≡ 3 (mod 4)`): `2`. -/
theorem characterPairing_pslOddPsiQ_sq_psiPlus (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiQ F).character g ^ 2 * (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ = 2 := by
  apply pairing_psiQ_sq_eq F E hq3
    (character_pslOddPsiPlus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hε hk hk1 hk2)
  have hS : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      star ((pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a))) = -1 := by
    have hs : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
        star ((pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a))) =
        ∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
          ((ε ^ (1 * k)) ^ a + ((ε ^ (1 * k)) ^ a)⁻¹) :=
      Finset.sum_congr rfl fun (a : ℕ) ha ↦ by
        rw [star_apply_self (star_character_pslOddPsiPlus F E hε hk hk1 hk2),
          character_pslOddPsiPlus_pslRepS_of_three_mod_four F E hε hk hk1 hk2
            (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2,
          show a * k = 1 * k * a by ring, pow_mul]
    rw [hs, sum_roots_odd_three_fst_eq_neg_one hq3 hε le_rfl (by omega) hk hk1 (by omega)]
  rw [character_pslOddPsiPlus_pslRepI, hS, Finset.sum_eq_zero fun b hb ↦ by
      rw [character_pslOddPsiPlus_pslRepT_of_three_mod_four F E hε hk hk1 hk2
        (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega), star_zero],
    ← int_quarter_cast hq3,
    character_pslOddPsiPlus_pslRepT_of_three_mod_four F E hε hk hk1 hk2 (by omega) le_rfl]
  simp; ring

/-- Normalized pairing of `ψ_q ^ 2` with `ψ_{q-1}^{(j)}` (`q ≡ 3 (mod 4)`): `2`. -/
theorem characterPairing_pslOddPsiQ_sq_psiMinus (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiQ F).character g ^ 2 * (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ = 2 := by
  apply pairing_psiQ_sq_eq F E hq3
    (character_pslOddPsiMinus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hη₀ hj hj1 hj2)
  have hT : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      star ((pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b))) =
      -(∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
        ((η₀ ^ (1 * j)) ^ b + ((η₀ ^ (1 * j)) ^ b)⁻¹)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun (b : ℕ) hb ↦ by
      rw [star_apply_self (star_character_pslOddPsiMinus F E hη₀ hj hj1 hj2),
        character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj hj1 hj2
          (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
        show b * j = 1 * j * b by ring, pow_mul]
  rw [character_pslOddPsiMinus_pslRepI, Finset.sum_eq_zero fun a ha ↦ by
      rw [character_pslOddPsiMinus_pslRepS_of_three_mod_four F E hη₀ hj hj1 hj2
        (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, star_zero],
    hT, star_apply_self (star_character_pslOddPsiMinus F E hη₀ hj hj1 hj2),
    character_pslOddPsiMinus_pslRepT_quarter_of_three_mod_four F E hq3 hη₀ hj hj1 hj2]
  have hs := sum_roots_odd_three_snd_add_quarter_eq_neg_one hq3 hη₀ le_rfl (by omega) hj hj1
    (by obtain ⟨r, _⟩ := hj; omega)
  simp only [star_sub, star_natCast, star_one, mul_zero, add_zero, one_mul] at hs ⊢
  linear_combination -(Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * hs

/-- When `q ≡ 3 (mod 4)`, `(pslOddPsiQ F).character ^ 2` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddPsiQ_two_of_three_mod_four (hq3 : Fintype.card F % 4 = 3) :
    IsPowerCovering (pslOddPsiQ F).character 2 :=
  isPowerCovering_psl_of_ne_zero_three_mod_four hq3 (Complex.isPrimitiveRoot_exp _ (by omega))
    (Complex.isPrimitiveRoot_exp _ (by omega))
    (by rw [characterPairing_pslOddPsiQ_sq_one F hq3]; exact one_ne_zero)
    (by rw [characterPairing_pslOddPsiQ_sq_psiQ F hq3]; exact two_ne_zero)
    (fun hk hk1 hk2 ↦ by
      rw [characterPairing_pslOddPsiQ_sq_psiPlus F (QuadraticExt F) hq3 _ hk hk1 hk2]
      exact two_ne_zero)
    (fun hj hj1 hj2 ↦ by
      rw [characterPairing_pslOddPsiQ_sq_psiMinus F (QuadraticExt F) hq3 _ hj hj1 hj2]
      exact two_ne_zero)
    (by rw [characterPairing_pslOddPsiQ_sq_eta1 F (QuadraticExt F) hq3]; exact one_ne_zero)
    (by rw [characterPairing_pslOddPsiQ_sq_eta2 F (QuadraticExt F) hq3]; exact one_ne_zero)

/-- When `q ≡ 3 (mod 4)`, `(pslOddPsiQ F).character` has covering exponent `2`. -/
theorem coveringExponent_pslOddPsiQ_of_three_mod_four (hq3 : Fintype.card F % 4 = 3) :
    coveringExponent (pslOddPsiQ F).character = 2 :=
  have hm := character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_mod4 F hq3)
  coveringExponent_eq_of_isPowerCovering_of_not_pred hm le_rfl
    (isPowerCovering_pslOddPsiQ_two_of_three_mod_four F hq3)
    (not_isPowerCovering_one_psl_of_three_mod_four hq3 hm)
end Steinberg

section PrincipalSeries
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
private lemma sum_psiPlus_sq_pslRepS (hq3 : Fintype.card F % 4 = 3) {k : ℕ} (hk : Even k)
    (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2) =
      ((Fintype.card F : ℂ) - 5) / 2 := by
  have hpt : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2) =
      ∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
        (((ε ^ (2 * k)) ^ a + ((ε ^ (2 * k)) ^ a)⁻¹) + 2) := Finset.sum_congr rfl fun a ha ↦ by
    rw [character_pslOddPsiPlus_pslRepS_of_three_mod_four F E hε hk hk1 hk2
      (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, show a * k = k * a by ring, pow_mul,
      pow_add_inv_sq (hε.ne_zero (by omega)) k a]
  rw [hpt, Finset.sum_add_distrib, sum_roots_odd_three_fst_eq_neg_one hq3 hε (by omega) le_rfl
    hk hk1 (by omega), Finset.sum_const, nsmul_eq_mul]
  linear_combination (1 / 2 : ℂ) * four_mul_card_Icc_fst hq3

variable [Fintype PSL(2, F)]
private lemma pairing_psiPlus_sq_eq (hq3 : Fintype.card F % 4 = 3) {k : ℕ} (hk : Even k)
    (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : ((Fintype.card F : ℂ) + 1) ^ 2 * star (ψ pslRepI) +
      ((Fintype.card F : ℂ) ^ 2 - 1) / 2 * (star (ψ pslRepN) + star (ψ (pslRepNPrime F E))) +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
        (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
          (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2 *
            star (ψ (pslRepS F E a))) = ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) / 2 * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 * ψ g⁻¹ = c := by
  have hT : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepT F E b) ^ 2 *
        star (ψ (pslRepT F E b))) = 0 := Finset.sum_eq_zero fun b hb ↦ by
    rw [character_pslOddPsiPlus_pslRepT_of_three_mod_four F E hε hk hk1 hk2
      (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
      zero_pow two_ne_zero, zero_mul]
  rw [characterPairing_psl_of_three_mod_four_eq F E hq3 (fun _ _ ↦ fdRep_char_pow_isConj _ 2) hψ,
    character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN,
    character_pslOddPsiPlus_pslRepNPrime, hT, ← int_quarter_cast hq3,
    character_pslOddPsiPlus_pslRepT_of_three_mod_four F E hε hk hk1 hk2 (by omega) le_rfl]
  simp only [one_pow, one_mul, zero_pow two_ne_zero, mul_zero, add_zero]
  apply mul_left_cancel₀ (card_psl_complex_ne_zero F)
  rw [← mul_assoc, mul_div_cancel₀ _ (card_psl_complex_ne_zero F)]; linear_combination 2 * hnum

/-- Normalized pairing of `(pslOddPsiPlus ...).character ^ 2` with `1` (`q ≡ 3 (mod 4)`): `1`. -/
theorem characterPairing_pslOddPsiPlus_sq_one (hq3 : Fintype.card F % 4 = 3) {k : ℕ} (hk : Even k)
    (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_psiPlus_sq_eq F E hε hq3 hk hk1 hk2
    (character_pslOddPsiOne_eq_one F ▸ character_pslOddPsiOne_mem_irreducibleCharacters F)
    (by simp only [Pi.one_apply, star_one, mul_one]; rw [sum_psiPlus_sq_pslRepS F E hε hq3]; ring)

/-- Normalized pairing of `(pslOddPsiPlus ...).character ^ 2` with `ψ_q` (`q ≡ 3 (mod 4)`): `3`. -/
theorem characterPairing_pslOddPsiPlus_sq_psiQ (hq3 : Fintype.card F % 4 = 3) {k : ℕ} (hk : Even k)
    (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 * (pslOddPsiQ F).character g⁻¹ = 3 := by
  apply pairing_psiPlus_sq_eq F E hε hq3 hk hk1 hk2
    (character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_mod4 F hq3))
  have hS : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2 *
        star ((pslOddPsiQ F).character (pslRepS F E a))) =
      ∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
        (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2 :=
    Finset.sum_congr rfl fun a ha ↦ by rw [character_pslOddPsiQ_pslRepS_of_three_mod_four F E
      (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, star_one, mul_one]
  rw [character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN, character_pslOddPsiQ_pslRepNPrime,
    hS, sum_psiPlus_sq_pslRepS F E hε hq3 hk hk1 hk2]; simp; ring

/-- Normalized pairing of `ψ_{q+1}^{(k)} ^ 2` with `ψ_{q-1}^{(j)}` (`q ≡ 3 (mod 4)`): `2`. -/
theorem characterPairing_pslOddPsiPlus_sq_psiMinus (hq3 : Fintype.card F % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {k j : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 *
        (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ = 2 :=
  pairing_psiPlus_sq_eq F E hε hq3 hk hk1 hk2
    (character_pslOddPsiMinus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hη₀ hj hj1 hj2)
    (by rw [character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
          character_pslOddPsiMinus_pslRepNPrime, Finset.sum_eq_zero fun a ha ↦ by
            rw [character_pslOddPsiMinus_pslRepS_of_three_mod_four F E hη₀ hj hj1 hj2
              (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, star_zero, mul_zero]]; simp; ring)

/-- Normalized pairing of `ψ_{q+1}^{(k)} ^ 2` with `η₁` (`q ≡ 3 (mod 4)`): `1`. -/
theorem characterPairing_pslOddPsiPlus_sq_eta1 (hq3 : Fintype.card F % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 *
        (pslOddEta1 F E hq3 hη₀).character g⁻¹ = 1 :=
  pairing_psiPlus_sq_eq F E hε hq3 hk hk1 hk2
    (character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀)
    (by rw [character_pslOddEta1_pslRepI, character_pslOddEta1_pslRepN,
          character_pslOddEta1_pslRepNPrime, Finset.sum_eq_zero fun a ha ↦ by
            rw [character_pslOddEta1_pslRepS_of_three_mod_four F E hq3 hη₀
              (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, star_zero, mul_zero],
          star_eta1_repI, star_eta1_repN, star_eta1_repNPrime]; ring)

/-- Normalized pairing of `ψ_{q+1}^{(k)} ^ 2` with `η₂` (`q ≡ 3 (mod 4)`): `1`. -/
theorem characterPairing_pslOddPsiPlus_sq_eta2 (hq3 : Fintype.card F % 4 = 3) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 *
        (pslOddEta2 F E hq3 hη₀).character g⁻¹ = 1 :=
  pairing_star_of_pow_eq (star_character_pslOddPsiPlus F E hε hk hk1 hk2)
    (star_character_pslOddEta2 F E hq3 hη₀) (by simp)
    (characterPairing_pslOddPsiPlus_sq_eta1 F E hε hq3 hη₀ hk hk1 hk2)

/-- Repaired pairing of `ψ_{q+1}^{(k)} ^ 2` with `ψ_{q+1}^{(k')}` (`q ≡ 3 (mod 4)`). -/
theorem characterPairing_pslOddPsiPlus_sq_psiPlus (hq3 : Fintype.card F % 4 = 3) {k k' : ℕ}
    (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) (hk' : Even k') (hk'1 : 2 ≤ k')
    (hk'2 : 2 * k' < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiPlus F E hε hk hk1 hk2).character g ^ 2 *
        (pslOddPsiPlus F E hε hk' hk'1 hk'2).character g⁻¹ =
      if 2 * k + k' = Fintype.card F - 1 ∨ 2 * k = k' then 3 else 2 := by
  apply pairing_psiPlus_sq_eq F E hε hq3 hk hk1 hk2
    (character_pslOddPsiPlus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hε hk' hk'1 hk'2)
  have hk'_ndvd : ¬ (Fintype.card F - 1 ∣ k') := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hdvd1 : Fintype.card F - 1 ∣ 2 * k + k' ↔ 2 * k + k' = Fintype.card F - 1 :=
    dvd_iff_eq_of_pos_of_lt_two_mul (by omega) (by omega)
  have hdvd2 := dvd_sub_symm_iff_eq (2 * k) k' (Fintype.card F - 1) (by omega) (by omega)
  have hs1 := sum_three_fst_mul hq3 hε (even_two_mul k) hk'
  have hs2 := sum_three_fst_eq hq3 hε hk'
  rw [ite_eq_right hk'_ndvd] at hs2
  rw [if_congr hdvd1 rfl rfl, if_congr hdvd2 rfl rfl] at hs1
  have hpt : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiPlus F E hε hk hk1 hk2).character (pslRepS F E a) ^ 2 *
        (pslOddPsiPlus F E hε hk' hk'1 hk'2).character (pslRepS F E a)) =
      ∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
        ((((ε ^ (2 * k)) ^ a + ((ε ^ (2 * k)) ^ a)⁻¹) * ((ε ^ k') ^ a + ((ε ^ k') ^ a)⁻¹)) +
          2 * ((ε ^ k') ^ a + ((ε ^ k') ^ a)⁻¹)) := Finset.sum_congr rfl fun (a : ℕ) ha ↦ by
    rw [character_pslOddPsiPlus_pslRepS_of_three_mod_four F E hε hk hk1 hk2
        (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2,
      character_pslOddPsiPlus_pslRepS_of_three_mod_four F E hε hk' hk'1 hk'2
        (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2,
      mul_comm a k, mul_comm a k', pow_mul, pow_mul,
      pow_add_inv_sq (hε.ne_zero (by omega)) k a, add_mul]
  simp_rw [star_apply_self (star_character_pslOddPsiPlus F E hε hk' hk'1 hk'2)]
  rw [character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN,
    character_pslOddPsiPlus_pslRepNPrime, hpt,
    Finset.sum_add_distrib (g := fun a ↦ 2 * ((ε ^ k') ^ a + ((ε ^ k') ^ a)⁻¹)),
    ← Finset.mul_sum, hs1, hs2]
  obtain ⟨r, rfl⟩ := hk; obtain ⟨s, rfl⟩ := hk'; split_ifs <;> first | omega | ring

/-- When `q ≡ 3 (mod 4)`, `(pslOddPsiPlus ...).character ^ 2` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddPsiPlus_two_of_three_mod_four (hq3 : Fintype.card F % 4 = 3)
    {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    IsPowerCovering (pslOddPsiPlus F E hε hk hk1 hk2).character 2 :=
  isPowerCovering_psl_of_ne_zero_three_mod_four hq3 hε (Complex.isPrimitiveRoot_exp _ (by omega))
    (by rw [characterPairing_pslOddPsiPlus_sq_one F E hε hq3 hk hk1 hk2]; exact one_ne_zero)
    (by rw [characterPairing_pslOddPsiPlus_sq_psiQ F E hε hq3 hk hk1 hk2]; norm_num)
    (fun hk' hk'1 hk'2 ↦ by
      rw [characterPairing_pslOddPsiPlus_sq_psiPlus F E hε hq3 hk hk1 hk2 hk' hk'1 hk'2]
      split_ifs <;> norm_num)
    (fun hj hj1 hj2 ↦ by
      rw [characterPairing_pslOddPsiPlus_sq_psiMinus F E hε hq3 _ hk hk1 hk2 hj hj1 hj2]
      exact two_ne_zero)
    (by rw [characterPairing_pslOddPsiPlus_sq_eta1 F E hε hq3 _ hk hk1 hk2]; exact one_ne_zero)
    (by rw [characterPairing_pslOddPsiPlus_sq_eta2 F E hε hq3 _ hk hk1 hk2]; exact one_ne_zero)

/-- When `q ≡ 3 (mod 4)`, `(pslOddPsiPlus ...).character` has covering exponent `2`. -/
theorem coveringExponent_pslOddPsiPlus_of_three_mod_four (hq3 : Fintype.card F % 4 = 3)
    {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < Fintype.card F - 1) :
    coveringExponent (pslOddPsiPlus F E hε hk hk1 hk2).character = 2 :=
  have hm := character_pslOddPsiPlus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
    hε hk hk1 hk2
  coveringExponent_eq_of_isPowerCovering_of_not_pred hm le_rfl
    (isPowerCovering_pslOddPsiPlus_two_of_three_mod_four F E hε hq3 hk hk1 hk2)
    (not_isPowerCovering_one_psl_of_three_mod_four hq3 hm)
end PrincipalSeries

/-- Unique multiplicity-`3` partner `k'` for `ψ_{q+1}^{(k)} ^ 2` when `q ≡ 3 (mod 4)`. -/
theorem existsUnique_pslOddPsiPlus_sq_three_of_three_mod_four {q k : ℕ} (hq3 : q % 4 = 3)
    (hk : Even k) (hk1 : 2 ≤ k) (hk2 : 2 * k < q - 1) :
    ∃! k' : ℕ, Even k' ∧ 2 ≤ k' ∧ 2 * k' < q - 1 ∧ (2 * k + k' = q - 1 ∨ 2 * k = k') := by
  obtain ⟨r, rfl⟩ := hk; by_cases hle : 2 * (r + r) < (q - 1) / 2
  · exact ⟨2 * (r + r), ⟨⟨r + r, by ring⟩, by omega, by omega, Or.inr rfl⟩,
      fun _ ⟨_, _, _, _⟩ ↦ by omega⟩
  · exact ⟨q - 1 - 2 * (r + r), ⟨⟨(q - 1) / 2 - (r + r), by omega⟩, by omega, by omega,
      Or.inl (by omega)⟩, fun _ ⟨_, _, _, _⟩ ↦ by omega⟩

/-- Scoped prime instance on `11` for concrete `PSL(2, ZMod 11)` counterexamples. -/
scoped instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
/-- Scoped `Fintype` instance on `PSL(2, ZMod 11)` for concrete `q = 11` counterexamples. -/
noncomputable scoped instance instFintypePSLZModEleven :
    Fintype PSL(2, ZMod 11) := Fintype.ofFinite _

/-- Counterexample on `PSL(2, ZMod 11)` (`q = 11`) for `2k + k' = q + 1` vs `2k = k'`/`q - 1`. -/
theorem characterPairing_pslOddPsiPlus_sq_literal_counterexample
    {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card (ZMod 11) - 1)) :
    let F₁₁ := ZMod 11
    let p44 := (Nat.card PSL(2, F₁₁) : ℂ)⁻¹ * ∑ g : PSL(2, F₁₁),
      (pslOddPsiPlus F₁₁ (QuadraticExt F₁₁) hε (k := 4)
        (by decide) (by decide) (by rw [ZMod.card]; decide)).character g ^ 2 *
        (pslOddPsiPlus F₁₁ (QuadraticExt F₁₁) hε (k := 4)
          (by decide) (by decide) (by rw [ZMod.card]; decide)).character g⁻¹
    let p24 := (Nat.card PSL(2, F₁₁) : ℂ)⁻¹ * ∑ g : PSL(2, F₁₁),
      (pslOddPsiPlus F₁₁ (QuadraticExt F₁₁) hε (k := 2)
        (by decide) (by decide) (by rw [ZMod.card]; decide)).character g ^ 2 *
        (pslOddPsiPlus F₁₁ (QuadraticExt F₁₁) hε (k := 4)
          (by decide) (by decide) (by rw [ZMod.card]; decide)).character g⁻¹
    (2 * 4 + 4 = Fintype.card F₁₁ + 1 ∧ p44 = 2 ∧ p44 ≠ 3) ∧
      (2 * 2 + 4 ≠ Fintype.card F₁₁ - 1 ∧ 2 * 2 - 4 ≠ Fintype.card F₁₁ - 1 ∧
        4 - 2 * 2 ≠ Fintype.card F₁₁ - 1 ∧ p24 = 3 ∧ p24 ≠ 2) := by
  have hc : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hp44 := characterPairing_pslOddPsiPlus_sq_psiPlus (ZMod 11) (QuadraticExt (ZMod 11)) hε
    (by rw [hc]) (k := 4) (k' := 4) (by decide) (by decide) (by rw [hc]; decide)
    (by decide) (by decide) (by rw [hc]; decide)
  have hp24 := characterPairing_pslOddPsiPlus_sq_psiPlus (ZMod 11) (QuadraticExt (ZMod 11)) hε
    (by rw [hc]) (k := 2) (k' := 4) (by decide) (by decide) (by rw [hc]; decide)
    (by decide) (by decide) (by rw [hc]; decide)
  rw [ite_eq_right (by omega)] at hp44; rw [ite_eq_left (Or.inr rfl)] at hp24
  exact ⟨⟨by omega, hp44, by dsimp; rw [hp44]; norm_num⟩,
    ⟨by omega, by omega, by omega, hp24, by dsimp; rw [hp24]; norm_num⟩⟩

section Cuspidal
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
  (j : ℕ) (hj : Even j) (hj1 : 2 ≤ j) (hj2 : 2 * j < Fintype.card F + 1)
private lemma sum_psiMinus_sq_pslRepT (hq3 : Fintype.card F % 4 = 3) :
    (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2) + 2 =
      ((Fintype.card F : ℂ) - 3) / 2 := by
  have hpt : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2) =
      ∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
        (((η₀ ^ (2 * j)) ^ b + ((η₀ ^ (2 * j)) ^ b)⁻¹) + 2) := Finset.sum_congr rfl fun b hb ↦ by
    rw [character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj hj1 hj2
      (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
      neg_sq, mul_comm b j, pow_mul, pow_add_inv_sq (hη₀.ne_zero (by omega)) j b]
  have hs := sum_roots_odd_three_snd_add_quarter_eq_neg_one hq3 hη₀ (by omega) le_rfl hj hj1
    (by obtain ⟨r, _⟩ := hj; omega)
  rw [eta_pow_quarter_odd_three hq3 hη₀ 2 hj, show 2 * j / 2 = j by omega, hj.neg_one_pow] at hs
  rw [hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linear_combination hs + (1 / 2 : ℂ) * four_mul_card_Icc_fst hq3

private lemma psiMinus_quarter_sq (hq3 : Fintype.card F % 4 = 3) :
    (pslOddPsiMinus F E hη₀ hj hj1 hj2).character
      (pslRepT F E ((Fintype.card F + 1) / 4)) ^ 2 = 4 := by
  rw [character_pslOddPsiMinus_pslRepT_quarter_of_three_mod_four F E hq3 hη₀ hj hj1 hj2,
    mul_pow, ← pow_mul, show (Fintype.card F + 1) / 4 * j * 2 = (Fintype.card F + 1) / 4 * (2 * j)
      by ring, eta_pow_quarter_odd_three hq3 hη₀ 2 hj, show 2 * j / 2 = j by omega, hj.neg_one_pow]
  norm_num
private lemma psiMinus_cube_sub_four_self_pslRepT (h4 : 4 * j = Fintype.card F + 1)
    {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ (Fintype.card F + 1) / 4) :
    (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 3 -
      4 * (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) = 0 := by
  rw [character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj hj1 hj2 hb1 hb2,
    mul_comm b j, pow_mul]
  set u : ℂ := (η₀ ^ j) ^ b
  have hu4 : u ^ 4 = 1 := by
    dsimp [u]; rw [← pow_mul, ← pow_mul, show j * (b * 4) = (4 * j) * b by ring, h4, pow_mul,
      hη₀.pow_eq_one, one_pow]
  rcases mul_eq_zero.mp (by linear_combination hu4 : (u ^ 2 - 1) * (u ^ 2 + 1) = 0) with hu2 | hu2
  · have hu2' : u ^ 2 = 1 := sub_eq_zero.mp hu2
    rw [inv_eq_of_mul_eq_one_right (by rwa [← sq])]
    linear_combination -8 * (by rw [pow_succ, hu2', one_mul] : u ^ 3 = u)
  · rw [inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, eq_neg_of_add_eq_zero_left hu2, neg_neg]),
      add_neg_cancel, neg_zero, zero_pow (by omega), mul_zero, sub_zero]

variable [Fintype PSL(2, F)]
private lemma pairing_psiMinus_sq_eq (hq3 : Fintype.card F % 4 = 3) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : ((Fintype.card F : ℂ) - 1) ^ 2 * star (ψ pslRepI) +
      ((Fintype.card F : ℂ) ^ 2 - 1) / 2 * (star (ψ pslRepN) + star (ψ (pslRepNPrime F E))) +
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
        (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
          (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2 *
            star (ψ (pslRepT F E b))) + 2 * (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
        star (ψ (pslRepT F E ((Fintype.card F + 1) / 4))) =
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F) / 2 * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 * ψ g⁻¹ = c := by
  have hS : (∑ a ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepS F E a) ^ 2 *
        star (ψ (pslRepS F E a))) = 0 := Finset.sum_eq_zero fun a ha ↦ by
    rw [character_pslOddPsiMinus_pslRepS_of_three_mod_four F E hη₀ hj hj1 hj2
      (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2, zero_pow (by omega), zero_mul]
  rw [characterPairing_psl_of_three_mod_four_eq F E hq3 (fun _ _ ↦ fdRep_char_pow_isConj _ 2) hψ,
    character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
    character_pslOddPsiMinus_pslRepNPrime, hS, psiMinus_quarter_sq F E hη₀ j hj hj1 hj2 hq3]
  simp only [neg_sq, one_pow, one_mul, mul_zero, add_zero]
  apply mul_left_cancel₀ (card_psl_complex_ne_zero F)
  rw [← mul_assoc, mul_div_cancel₀ _ (card_psl_complex_ne_zero F)]
  linear_combination 2 * hnum

/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `1` (`q ≡ 3 (mod 4)`): `1`. -/
theorem characterPairing_pslOddPsiMinus_sq_one (hq3 : Fintype.card F % 4 = 3) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_psiMinus_sq_eq F E hη₀ j hj hj1 hj2 hq3
    (character_pslOddPsiOne_eq_one F ▸ character_pslOddPsiOne_mem_irreducibleCharacters F)
    (by
      simp only [Pi.one_apply, star_one, mul_one]
      linear_combination (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
        sum_psiMinus_sq_pslRepT F E hη₀ j hj hj1 hj2 hq3)

/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `ψ_q` (`q ≡ 3 (mod 4)`): `1`. -/
theorem characterPairing_pslOddPsiMinus_sq_psiQ (hq3 : Fintype.card F % 4 = 3) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 * (pslOddPsiQ F).character g⁻¹ = 1 := by
  apply pairing_psiMinus_sq_eq F E hη₀ j hj hj1 hj2 hq3
    (character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_mod4 F hq3))
  have hT : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2 *
        star ((pslOddPsiQ F).character (pslRepT F E b))) =
      -(∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
        (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b hb ↦ by
      rw [character_pslOddPsiQ_pslRepT_of_three_mod_four F E (Finset.mem_Icc.mp hb).1
        (by have := (Finset.mem_Icc.mp hb).2; omega), star_neg, star_one, mul_neg, mul_one]
  rw [character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN, character_pslOddPsiQ_pslRepNPrime,
    ← int_quarter_cast hq3,
    character_pslOddPsiQ_pslRepT_of_three_mod_four F E (by omega) le_rfl, hT]
  simp only [star_natCast, star_zero, add_zero, star_neg, star_one]
  linear_combination -(Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
    sum_psiMinus_sq_pslRepT F E hη₀ j hj hj1 hj2 hq3

/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `ψ_{q+1}^{(k)}` (`q ≡ 3 (mod 4)`): `2`. -/
theorem characterPairing_pslOddPsiMinus_sq_psiPlus (hq3 : Fintype.card F % 4 = 3) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 *
        (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ = 2 :=
  pairing_psiMinus_sq_eq F E hη₀ j hj hj1 hj2 hq3
    (character_pslOddPsiPlus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hε hk hk1 hk2)
    (by
      rw [character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN,
        character_pslOddPsiPlus_pslRepNPrime, ← int_quarter_cast hq3,
        character_pslOddPsiPlus_pslRepT_of_three_mod_four F E hε hk hk1 hk2 (by omega) le_rfl,
        Finset.sum_eq_zero fun b hb ↦ by
          rw [character_pslOddPsiPlus_pslRepT_of_three_mod_four F E hε hk hk1 hk2
            (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
            star_zero, mul_zero]]
      simp; ring)

/-- Normalized pairing of `ψ_{q-1}^{(j)} ^ 2` with `ψ_{q-1}^{(j')}` (`q ≡ 3 (mod 4)`). -/
theorem characterPairing_pslOddPsiMinus_sq_psiMinus (hq3 : Fintype.card F % 4 = 3) {j' : ℕ}
    (hj' : Even j') (hj'1 : 2 ≤ j') (hj'2 : 2 * j' < Fintype.card F + 1) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 *
        (pslOddPsiMinus F E hη₀ hj' hj'1 hj'2).character g⁻¹ =
      if 2 * j + j' = Fintype.card F + 1 ∨ 2 * j = j' then 1 else 2 := by
  apply pairing_psiMinus_sq_eq F E hη₀ j hj hj1 hj2 hq3
    (character_pslOddPsiMinus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hη₀ hj' hj'1 hj'2)
  have hdvd1 : Fintype.card F + 1 ∣ 2 * j + j' ↔ 2 * j + j' = Fintype.card F + 1 :=
    dvd_iff_eq_of_pos_of_lt_two_mul (by omega) (by omega)
  have hdvd2 := dvd_sub_symm_iff_eq (2 * j) j' (Fintype.card F + 1) (by omega) (by omega)
  have hs1 := sum_three_snd_add_quarter_mul hq3 hη₀ (even_two_mul j) hj'
  have hs2 := sum_three_snd_add_quarter_eq hq3 hη₀ hj'
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))] at hs2
  rw [eta_pow_quarter_odd_three hq3 hη₀ 2 hj, show 2 * j / 2 = j by omega, hj.neg_one_pow,
    mul_one, if_congr hdvd1 rfl rfl, if_congr hdvd2 rfl rfl] at hs1
  have hpt : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2 *
        (pslOddPsiMinus F E hη₀ hj' hj'1 hj'2).character (pslRepT F E b)) =
      ∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
        (-(((η₀ ^ (2 * j)) ^ b + ((η₀ ^ (2 * j)) ^ b)⁻¹) * ((η₀ ^ j') ^ b + ((η₀ ^ j') ^ b)⁻¹)) -
          2 * ((η₀ ^ j') ^ b + ((η₀ ^ j') ^ b)⁻¹)) := Finset.sum_congr rfl fun (b : ℕ) hb ↦ by
    rw [character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj hj1 hj2
        (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
      character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj' hj'1 hj'2
        (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
      neg_sq, mul_comm b j, mul_comm b j', pow_mul, pow_mul,
      pow_add_inv_sq (hη₀.ne_zero (by omega)) j b]; ring
  simp_rw [star_apply_self (star_character_pslOddPsiMinus F E hη₀ hj' hj'1 hj'2)]
  rw [character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
    character_pslOddPsiMinus_pslRepNPrime, hpt, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum,
    character_pslOddPsiMinus_pslRepT_quarter_of_three_mod_four F E hq3 hη₀ hj' hj'1 hj'2]
  obtain ⟨r, rfl⟩ := hj; split_ifs with hcond
  · have hno : ¬ (2 * (r + r) + j' = Fintype.card F + 1 ∧ 2 * (r + r) = j') := by omega
    rcases hcond with h1 | h2
    · rw [ite_eq_left h1, ite_eq_right fun h2 ↦ hno ⟨h1, h2⟩] at hs1
      linear_combination -(Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * (hs1 + 2 * hs2)
    · rw [ite_eq_right fun h1 ↦ hno ⟨h1, h2⟩, ite_eq_left h2] at hs1
      linear_combination -(Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * (hs1 + 2 * hs2)
  · have ⟨hn1, hn2⟩ := not_or.mp hcond
    rw [ite_eq_right hn1, ite_eq_right hn2] at hs1
    linear_combination -(Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * (hs1 + 2 * hs2)

/-- Repaired pairing of `ψ_{q-1}^{(j)} ^ 2` with `η₁` (`0` if `4 * j = #F + 1`, else `1`). -/
theorem characterPairing_pslOddPsiMinus_sq_eta1 (hq3 : Fintype.card F % 4 = 3) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 *
        (pslOddEta1 F E hq3 hη₀).character g⁻¹ =
      if 4 * j = Fintype.card F + 1 then 0 else 1 := by
  apply pairing_psiMinus_sq_eq F E hη₀ j hj hj1 hj2 hq3
    (character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀)
  set ζ : ℂ := -(η₀ ^ (2 * j))
  have hζ_pow : ζ ^ (2 * ((Fintype.card F - 3) / 4) + 2) = 1 := by
    obtain ⟨s, rfl⟩ := hj
    have hq2 : 2 * ((Fintype.card F + 1) / 2) = Fintype.card F + 1 := by omega
    dsimp [ζ]; rw [show 2 * ((Fintype.card F - 3) / 4) + 2 = (Fintype.card F + 1) / 2 by omega,
      neg_pow, Even.neg_one_pow ⟨(Fintype.card F + 1) / 4, by omega⟩, one_mul, ← pow_mul,
      show 2 * (s + s) * ((Fintype.card F + 1) / 2) = (Fintype.card F + 1) * (2 * s) by
        linear_combination 2 * s * hq2, pow_mul, hη₀.pow_eq_one, one_pow]
  have hζ_mid : ζ ^ ((Fintype.card F - 3) / 4 + 1) = (-1 : ℂ) ^ ((Fintype.card F + 1) / 4) := by
    dsimp [ζ]; rw [show (Fintype.card F - 3) / 4 + 1 = (Fintype.card F + 1) / 4 by omega, neg_pow,
      ← pow_mul, mul_comm (2 * j), eta_pow_quarter_odd_three hq3 hη₀ 2 hj,
      show 2 * j / 2 = j by omega, hj.neg_one_pow, mul_one]
  have hζ_iff : ζ = 1 ↔ 4 * j = Fintype.card F + 1 := by
    have h1 : η₀ ^ (2 * j) = -1 ↔ η₀ ^ (4 * j) = 1 :=
      ⟨fun h ↦ by rw [show 4 * j = 2 * j * 2 by ring, pow_mul, h, neg_one_sq], fun h ↦
        (sq_eq_one_iff.mp (by rwa [← pow_mul, show 2 * j * 2 = 4 * j by ring])).resolve_left
          (hη₀.pow_ne_one_of_pos_of_lt (by omega) hj2)⟩
    rw [show (ζ = 1) ↔ η₀ ^ (2 * j) = -1 from ⟨fun h ↦ by linear_combination -h,
      fun h ↦ by dsimp [ζ]; rw [h, neg_neg]⟩, h1, hη₀.pow_eq_one_iff_dvd,
      dvd_iff_eq_of_pos_of_lt_two_mul (by omega) (by omega)]
  have hs1 := sum_Icc_pow_add_inv_add_mid_of_pow_even hζ_pow
  rw [hζ_mid, if_congr hζ_iff rfl rfl, show 2 * (((Fintype.card F - 3) / 4 : ℕ) : ℂ) + 1 =
      ((Fintype.card F : ℂ) - 1) / 2 by
      have h4 := congrArg (Nat.cast (R := ℂ))
        (by omega : 4 * ((Fintype.card F - 3) / 4) + 3 = Fintype.card F)
      push_cast at h4; linear_combination h4 / 2] at hs1
  have halt := sum_alt_sign_three_mod_four hq3
  rw [show (-1 : ℂ) ^ ((Fintype.card F + 1) / 4 + 1) = -((-1 : ℂ) ^ ((Fintype.card F + 1) / 4)) by
    rw [pow_succ]; ring] at halt
  have halt' : 2 * (-∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4), (-1 : ℂ) ^ b) -
      (-1 : ℂ) ^ ((Fintype.card F + 1) / 4) = 1 := by
    have hs : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4), (-1 : ℂ) ^ (b + 1)) =
        -∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4), (-1 : ℂ) ^ b := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by rw [pow_succ]; ring
    linear_combination halt - 2 * hs
  have hT : (∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character (pslRepT F E b) ^ 2 *
        star ((pslOddEta1 F E hq3 hη₀).character (pslRepT F E b))) =
      ∑ b ∈ Finset.Icc 1 ((Fintype.card F - 3) / 4), -((ζ ^ b + (ζ ^ b)⁻¹) + 2 * (-1 : ℂ) ^ b) :=
    Finset.sum_congr rfl fun b hb ↦ by
      rw [character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj hj1 hj2
          (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
        character_pslOddEta1_pslRepT_of_three_mod_four F E hq3 hη₀
          (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
        star_pow, star_neg, star_one, neg_sq, mul_comm b j, pow_mul,
        pow_add_inv_sq (hη₀.ne_zero (by omega)) j b]
      have hzn : ζ ^ b + (ζ ^ b)⁻¹ =
          (-1 : ℂ) ^ b * ((η₀ ^ (2 * j)) ^ b + ((η₀ ^ (2 * j)) ^ b)⁻¹) := by
        dsimp [ζ]; rw [neg_pow, mul_inv_rev, ← inv_pow (-1 : ℂ) b, inv_neg, inv_one]; ring
      rw [hzn, pow_succ]; ring
  rw [character_pslOddEta1_pslRepI, character_pslOddEta1_pslRepN, character_pslOddEta1_pslRepNPrime,
    hT, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← int_quarter_cast hq3,
    character_pslOddEta1_pslRepT_of_three_mod_four F E hq3 hη₀ (by omega) le_rfl,
    star_pow, star_neg, star_one, star_eta1_repI, star_eta1_repN, star_eta1_repNPrime]
  split_ifs with h4 <;> [rw [ite_eq_left h4] at hs1; rw [ite_eq_right h4] at hs1] <;>
    linear_combination -(Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) * (hs1 - halt')

/-- Repaired pairing of `ψ_{q-1}^{(j)} ^ 2` with `η₂` (`0` if `4 * j = #F + 1`, else `1`). -/
theorem characterPairing_pslOddPsiMinus_sq_eta2 (hq3 : Fintype.card F % 4 = 3) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 2 *
        (pslOddEta2 F E hq3 hη₀).character g⁻¹ =
      if 4 * j = Fintype.card F + 1 then 0 else 1 :=
  pairing_star_of_pow_eq (star_character_pslOddPsiMinus F E hη₀ hj hj1 hj2)
    (star_character_pslOddEta2 F E hq3 hη₀) (by split_ifs <;> simp)
    (characterPairing_pslOddPsiMinus_sq_eta1 F E hη₀ j hj hj1 hj2 hq3)

/-- When `4 * j ≠ #F + 1` (`q ≡ 3 (mod 4)`), `ψ_{q-1}^{(j)} ^ 2` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddPsiMinus_two_of_ne (hq3 : Fintype.card F % 4 = 3)
    (h4 : 4 * j ≠ Fintype.card F + 1) :
    IsPowerCovering (pslOddPsiMinus F E hη₀ hj hj1 hj2).character 2 :=
  isPowerCovering_psl_of_ne_zero_three_mod_four hq3 (Complex.isPrimitiveRoot_exp _ (by omega)) hη₀
    (by rw [characterPairing_pslOddPsiMinus_sq_one F E hη₀ j hj hj1 hj2 hq3]; exact one_ne_zero)
    (by rw [characterPairing_pslOddPsiMinus_sq_psiQ F E hη₀ j hj hj1 hj2 hq3]; exact one_ne_zero)
    (fun hk hk1 hk2 ↦ by
      rw [characterPairing_pslOddPsiMinus_sq_psiPlus F E hη₀ j hj hj1 hj2 hq3 _ hk hk1 hk2]
      exact two_ne_zero)
    (fun hj' hj'1 hj'2 ↦ by
      rw [characterPairing_pslOddPsiMinus_sq_psiMinus F E hη₀ j hj hj1 hj2 hq3 hj' hj'1 hj'2]
      split_ifs <;> norm_num)
    (by rw [characterPairing_pslOddPsiMinus_sq_eta1 F E hη₀ j hj hj1 hj2 hq3, ite_eq_right h4]
        exact one_ne_zero)
    (by rw [characterPairing_pslOddPsiMinus_sq_eta2 F E hη₀ j hj hj1 hj2 hq3, ite_eq_right h4]
        exact one_ne_zero)

/-- When `4 * j = #F + 1` (`q % 8 = 7, j = (q + 1) / 4`), `ψ_{q-1}^{(j)} ^ 2` does NOT cover. -/
theorem not_isPowerCovering_pslOddPsiMinus_two_of_four_mul_eq (hq3 : Fintype.card F % 4 = 3)
    (h4 : 4 * j = Fintype.card F + 1) :
    ¬ IsPowerCovering (pslOddPsiMinus F E hη₀ hj hj1 hj2).character 2 :=
  fun hcov ↦ isPowerCovering_iff.mp hcov (pslOddEta1 F E hq3 hη₀).character
    (character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀)
    ((characterPairing_pslOddPsiMinus_sq_eta1 F E hη₀ j hj hj1 hj2 hq3).trans (ite_eq_left h4))

private lemma pairing_psiMinus_cube_of_four_mul_eq (hq3 : Fintype.card F % 4 = 3)
    (h4 : 4 * j = Fintype.card F + 1) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : 2 * ((Fintype.card F : ℂ) - 3) * star (ψ pslRepI) +
        3 * (star (ψ pslRepN) + star (ψ (pslRepNPrime F E))) + 4 * (Fintype.card F : ℂ) *
        (if ψ = (pslOddPsiMinus F E hη₀ hj hj1 hj2).character then 1 else 0) =
        (Fintype.card F : ℂ) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 3 * ψ g⁻¹ = c := by
  have : Simple (pslOddPsiMinus F E hη₀ hj hj1 hj2) :=
    simple_pslOddPsiMinus F E (ringChar_ne_two_of_mod4 F hq3) hη₀ hj hj1 hj2
  refine pairing_cube_of_sub_IN E hq3 _ 4
    (fun a ha1 ha2 ↦ by
      rw [character_pslOddPsiMinus_pslRepS_of_three_mod_four F E hη₀ hj hj1 hj2 ha1 ha2]; ring)
    (fun b hb1 hb2 ↦ psiMinus_cube_sub_four_self_pslRepT F E hη₀ j hj hj1 hj2 h4 hb1 hb2) hψ ?_
  rw [character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
    character_pslOddPsiMinus_pslRepNPrime]
  linear_combination ((Fintype.card F : ℂ) ^ 2 - 1) * hnum

private lemma pairing_psiMinus_cube_ne (hq3 : Fintype.card F % 4 = 3)
    (h4 : 4 * j = Fintype.card F + 1) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F))
    (hne : ψ pslRepI ≠ (Fintype.card F : ℂ) - 1) {c : ℂ}
    (hnum : 2 * ((Fintype.card F : ℂ) - 3) * star (ψ pslRepI) +
        3 * (star (ψ pslRepN) + star (ψ (pslRepNPrime F E))) = (Fintype.card F : ℂ) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 3 * ψ g⁻¹ = c :=
  pairing_psiMinus_cube_of_four_mul_eq F E hη₀ j hj hj1 hj2 hq3 h4 hψ <| by
    rw [ite_eq_right fun h ↦ hne (by rw [h, character_pslOddPsiMinus_pslRepI]), mul_zero, add_zero]
    exact hnum

/-- When `4 * j = #F + 1`, pairing of `ψ_{q-1}^{(j)} ^ 3` with `1` is `2`. -/
theorem characterPairing_pslOddPsiMinus_cube_one_of_four_mul_eq (hq3 : Fintype.card F % 4 = 3)
    (h4 : 4 * j = Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 3 * (1 : PSL(2, F) → ℂ) g⁻¹ = 2 :=
  pairing_psiMinus_cube_ne F E hη₀ j hj hj1 hj2 hq3 h4
    (character_pslOddPsiOne_eq_one F ▸ character_pslOddPsiOne_mem_irreducibleCharacters F)
    (fun h ↦ by
      rw [Pi.one_apply] at h
      have h2 : (Fintype.card F : ℂ) = ((2 : ℕ) : ℂ) := by linear_combination -h
      have := Nat.cast_injective h2; omega)
    (by simp only [Pi.one_apply, star_one]; ring)

/-- When `4 * j = #F + 1`, pairing of `ψ_{q-1}^{(j)} ^ 3` with `ψ_q` is `2 * (#F - 3)`. -/
theorem characterPairing_pslOddPsiMinus_cube_psiQ_of_four_mul_eq (hq3 : Fintype.card F % 4 = 3)
    (h4 : 4 * j = Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 3 * (pslOddPsiQ F).character g⁻¹ =
      2 * ((Fintype.card F : ℂ) - 3) :=
  pairing_psiMinus_cube_ne F E hη₀ j hj hj1 hj2 hq3 h4
    (character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_mod4 F hq3))
    (fun h ↦ by
      rw [character_pslOddPsiQ_pslRepI] at h
      have h0 : (0 : ℂ) = -1 := by linear_combination h
      norm_num at h0)
    (by rw [character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN,
      character_pslOddPsiQ_pslRepNPrime]; simp; ring)

/-- When `4 * j = #F + 1`, pairing of `ψ_{q-1}^{(j)} ^ 3` with `ψ_{q+1}^{(k)}` is `2 * (#F - 2)`. -/
theorem characterPairing_pslOddPsiMinus_cube_psiPlus_of_four_mul_eq
    (hq3 : Fintype.card F % 4 = 3) (h4 : 4 * j = Fintype.card F + 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 3 *
        (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ = 2 * ((Fintype.card F : ℂ) - 2) :=
  pairing_psiMinus_cube_ne F E hη₀ j hj hj1 hj2 hq3 h4
    (character_pslOddPsiPlus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hε hk hk1 hk2)
    (fun h ↦ by
      rw [character_pslOddPsiPlus_pslRepI] at h
      have h2 : (2 : ℂ) = 0 := by linear_combination h
      norm_num at h2)
    (by rw [character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN,
      character_pslOddPsiPlus_pslRepNPrime]; simp; ring)

/-- When `4 * j = #F + 1`, pairing of `ψ_{q-1}^{(j)} ^ 3` with `ψ_{q-1}^{(j')}`. -/
theorem characterPairing_pslOddPsiMinus_cube_psiMinus_of_four_mul_eq
    (hq3 : Fintype.card F % 4 = 3) (h4 : 4 * j = Fintype.card F + 1) {j' : ℕ} (hj' : Even j')
    (hj'1 : 2 ≤ j') (hj'2 : 2 * j' < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 3 *
        (pslOddPsiMinus F E hη₀ hj' hj'1 hj'2).character g⁻¹ =
      if j' = j then 2 * (Fintype.card F : ℂ) - 4 else 2 * ((Fintype.card F : ℂ) - 4) := by
  apply pairing_psiMinus_cube_of_four_mul_eq F E hη₀ j hj hj1 hj2 hq3 h4
    (character_pslOddPsiMinus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hη₀ hj' hj'1 hj'2)
  have heq : (pslOddPsiMinus F E hη₀ hj' hj'1 hj'2).character =
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character ↔ j' = j := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    have hT := congrFun h (pslRepT F E (1 : ℕ))
    rw [character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj' hj'1 hj'2 le_rfl (by omega),
      character_pslOddPsiMinus_pslRepT_of_three_mod_four F E hη₀ hj hj1 hj2 le_rfl (by omega),
      one_mul, one_mul] at hT
    have hη0 := hη₀.ne_zero (Nat.succ_ne_zero _)
    have hmul : (η₀ ^ j' - η₀ ^ j) * (η₀ ^ j' * η₀ ^ j - 1) = 0 := by
      have h1 := mul_inv_cancel₀ (pow_ne_zero j' hη0)
      have h2 := mul_inv_cancel₀ (pow_ne_zero j hη0)
      linear_combination η₀ ^ j' * η₀ ^ j * neg_inj.mp hT - η₀ ^ j * h1 + η₀ ^ j' * h2
    exact (mul_eq_zero.mp hmul).elim
      (fun h1 ↦ hη₀.pow_inj (by omega) (by omega) (sub_eq_zero.mp h1))
      fun h2 ↦ absurd (pow_add η₀ j' j ▸ sub_eq_zero.mp h2)
        (hη₀.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  rw [if_congr heq rfl rfl, character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
    character_pslOddPsiMinus_pslRepNPrime]
  simp only [star_sub, star_natCast, star_one, star_neg]; split_ifs <;> ring

/-- When `4 * j = #F + 1`, pairing of `ψ_{q-1}^{(j)} ^ 3` with `η₁` is `#F - 4`. -/
theorem characterPairing_pslOddPsiMinus_cube_eta1_of_four_mul_eq (hq3 : Fintype.card F % 4 = 3)
    (h4 : 4 * j = Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 3 *
        (pslOddEta1 F E hq3 hη₀).character g⁻¹ = (Fintype.card F : ℂ) - 4 :=
  pairing_psiMinus_cube_ne F E hη₀ j hj hj1 hj2 hq3 h4
    (character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀)
    (fun h ↦ by
      rw [character_pslOddEta1_pslRepI] at h
      have h1 : (Fintype.card F : ℂ) = ((1 : ℕ) : ℂ) := by linear_combination -2 * h
      have := Nat.cast_injective h1; omega)
    (by rw [character_pslOddEta1_pslRepI, character_pslOddEta1_pslRepN,
      character_pslOddEta1_pslRepNPrime, star_eta1_repI, star_eta1_repN, star_eta1_repNPrime]; ring)

/-- When `4 * j = #F + 1`, pairing of `ψ_{q-1}^{(j)} ^ 3` with `η₂` is `#F - 4`. -/
theorem characterPairing_pslOddPsiMinus_cube_eta2_of_four_mul_eq (hq3 : Fintype.card F % 4 = 3)
    (h4 : 4 * j = Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
      (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g ^ 3 *
        (pslOddEta2 F E hq3 hη₀).character g⁻¹ = (Fintype.card F : ℂ) - 4 :=
  pairing_star_of_pow_eq (star_character_pslOddPsiMinus F E hη₀ hj hj1 hj2)
    (star_character_pslOddEta2 F E hq3 hη₀) (by simp)
    (characterPairing_pslOddPsiMinus_cube_eta1_of_four_mul_eq F E hη₀ j hj hj1 hj2 hq3 h4)

/-- Every cuspidal character `ψ_{q-1}^{(j)}` (`q ≡ 3 (mod 4)`) covers `Irr(PSL(2, F))` at `3`. -/
theorem isPowerCovering_pslOddPsiMinus_three_of_three_mod_four (hq3 : Fintype.card F % 4 = 3) :
    IsPowerCovering (pslOddPsiMinus F E hη₀ hj hj1 hj2).character 3 := by
  by_cases h4 : 4 * j = Fintype.card F + 1
  · have hq7 : 7 ≤ Fintype.card F := by omega
    have hne (a : ℕ) (ha : a ≤ 4) : (Fintype.card F : ℂ) - (a : ℂ) ≠ 0 := by
      rw [← Nat.cast_sub (by omega)]; exact Nat.cast_ne_zero.mpr (by omega)
    refine isPowerCovering_psl_of_ne_zero_three_mod_four hq3
      (Complex.isPrimitiveRoot_exp _ (by omega)) hη₀
      (by rw [characterPairing_pslOddPsiMinus_cube_one_of_four_mul_eq F E hη₀ j hj hj1 hj2 hq3 h4]
          exact two_ne_zero)
      (by rw [characterPairing_pslOddPsiMinus_cube_psiQ_of_four_mul_eq F E hη₀ j hj hj1 hj2 hq3 h4]
          exact mul_ne_zero two_ne_zero (by simpa using hne 3 (by omega)))
      (fun hk hk1 hk2 ↦ by
        rw [characterPairing_pslOddPsiMinus_cube_psiPlus_of_four_mul_eq
          F E hη₀ j hj hj1 hj2 hq3 h4 _ hk hk1 hk2]
        exact mul_ne_zero two_ne_zero (by simpa using hne 2 (by omega)))
      (fun hj' hj'1 hj'2 ↦ by
        rw [characterPairing_pslOddPsiMinus_cube_psiMinus_of_four_mul_eq
          F E hη₀ j hj hj1 hj2 hq3 h4 hj' hj'1 hj'2]
        split_ifs
        · rw [show 2 * (Fintype.card F : ℂ) - 4 = 2 * ((Fintype.card F : ℂ) - 2) by ring]
          exact mul_ne_zero two_ne_zero (by simpa using hne 2 (by omega))
        · exact mul_ne_zero two_ne_zero (by simpa using hne 4 le_rfl))
      (by rw [characterPairing_pslOddPsiMinus_cube_eta1_of_four_mul_eq F E hη₀ j hj hj1 hj2 hq3 h4]
          simpa using hne 4 le_rfl)
      (by rw [characterPairing_pslOddPsiMinus_cube_eta2_of_four_mul_eq F E hη₀ j hj hj1 hj2 hq3 h4]
          simpa using hne 4 le_rfl)
  · exact (isPowerCovering_pslOddPsiMinus_two_of_ne F E hη₀ j hj hj1 hj2 hq3
      h4).mono_of_mem_irreducibleCharacters (character_pslOddPsiMinus_mem_irreducibleCharacters
      F E (ringChar_ne_two_of_mod4 F hq3) hη₀ hj hj1 hj2) (by omega)

/-- Exact covering exponent of `ψ_{q-1}^{(j)}` when `q ≡ 3 (mod 4)`. -/
theorem coveringExponent_pslOddPsiMinus_of_three_mod_four (hq3 : Fintype.card F % 4 = 3) :
    coveringExponent (pslOddPsiMinus F E hη₀ hj hj1 hj2).character =
      if 4 * j = Fintype.card F + 1 then 3 else 2 := by
  have hm := character_pslOddPsiMinus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
    hη₀ hj hj1 hj2
  split_ifs with h4
  · exact coveringExponent_eq_of_isPowerCovering_of_not_pred hm (by omega)
      (isPowerCovering_pslOddPsiMinus_three_of_three_mod_four F E hη₀ j hj hj1 hj2 hq3)
      (not_isPowerCovering_pslOddPsiMinus_two_of_four_mul_eq F E hη₀ j hj hj1 hj2 hq3 h4)
  · exact coveringExponent_eq_of_isPowerCovering_of_not_pred hm le_rfl
      (isPowerCovering_pslOddPsiMinus_two_of_ne F E hη₀ j hj hj1 hj2 hq3 h4)
      (not_isPowerCovering_one_psl_of_three_mod_four hq3 hm)
end Cuspidal
/-- Counterexample on `PSL(2, ZMod 11)` (`j = 2`): `⟨ψ₁₀^{(2)} ^ 2, η₁⟩ = 1 ≠ 2`. -/
theorem characterPairing_pslOddPsiMinus_sq_eta1_zmod_eleven_counterexample
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card (ZMod 11) + 1)) :
    let F₁₁ := ZMod 11
    let pair := (Nat.card PSL(2, F₁₁) : ℂ)⁻¹ * ∑ g : PSL(2, F₁₁),
      (pslOddPsiMinus F₁₁ (QuadraticExt F₁₁) hη₀ (j := 2) (by decide) (by decide)
        (by rw [ZMod.card]; decide)).character g ^ 2 *
        (pslOddEta1 F₁₁ (QuadraticExt F₁₁) (by rw [ZMod.card]) hη₀).character g⁻¹
    pair = 1 ∧ pair ≠ 2 := by
  have hc : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hp := characterPairing_pslOddPsiMinus_sq_eta1 (ZMod 11) (QuadraticExt (ZMod 11)) hη₀ 2
    (by decide) (by decide) (by rw [hc]; decide) (by rw [hc])
  rw [ite_eq_right (by omega)] at hp; exact ⟨hp, by dsimp; rw [hp]; norm_num⟩
/-- Counterexample on `PSL(2, ZMod 11)` (`q = 11, j = 2, j' = 4`) for omitted `2 * j = j'`. -/
theorem characterPairing_pslOddPsiMinus_sq_psiMinus_zmod_eleven_counterexample
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card (ZMod 11) + 1)) :
    let F₁₁ := ZMod 11
    let pair := (Nat.card PSL(2, F₁₁) : ℂ)⁻¹ * ∑ g : PSL(2, F₁₁),
      (pslOddPsiMinus F₁₁ (QuadraticExt F₁₁) hη₀ (j := 2) (by decide) (by decide)
        (by rw [ZMod.card]; decide)).character g ^ 2 *
        (pslOddPsiMinus F₁₁ (QuadraticExt F₁₁) hη₀ (j := 4) (by decide) (by decide)
          (by rw [ZMod.card]; decide)).character g⁻¹
    2 * 2 + 4 ≠ Fintype.card F₁₁ + 1 ∧ 2 * 2 - 4 ≠ Fintype.card F₁₁ + 1 ∧
      4 - 2 * 2 ≠ Fintype.card F₁₁ + 1 ∧ pair = 1 ∧ pair ≠ 2 := by
  have hc : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hp := characterPairing_pslOddPsiMinus_sq_psiMinus (ZMod 11) (QuadraticExt (ZMod 11)) hη₀
    2 (by decide) (by decide) (by rw [hc]; decide) (by rw [hc]) (j' := 4)
    (by decide) (by decide) (by rw [hc]; decide)
  rw [ite_eq_left (Or.inr rfl)] at hp
  exact ⟨by omega, by omega, by omega, hp, by dsimp; rw [hp]; norm_num⟩
/-- Scoped prime instance on `23` for concrete `PSL(2, ZMod 23)` counterexamples. -/
scoped instance instFactPrimeTwentyThree : Fact (Nat.Prime 23) := ⟨by decide⟩
/-- Scoped `Fintype` instance on `PSL(2, ZMod 23)` for concrete `q = 23` counterexamples. -/
noncomputable scoped instance instFintypePSLZModTwentyThree :
    Fintype PSL(2, ZMod 23) := Fintype.ofFinite _
/-- Counterexample on `PSL(2, ZMod 23)` (`q = 23`, `j = 6`): `⟨ψ₂₂^{(6)} ^ 2, η₁⟩ = 0 ≠ 1`. -/
theorem characterPairing_pslOddPsiMinus_sq_eta1_zmod_twenty_three_counterexample
    {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card (ZMod 23) + 1)) :
    let F₂₃ := ZMod 23
    let ψ := pslOddPsiMinus F₂₃ (QuadraticExt F₂₃) hη₀ (j := 6) (by decide) (by decide)
      (by rw [ZMod.card]; decide)
    let pair := (Nat.card PSL(2, F₂₃) : ℂ)⁻¹ * ∑ g : PSL(2, F₂₃),
      ψ.character g ^ 2 * (pslOddEta1 F₂₃ (QuadraticExt F₂₃) (by rw [ZMod.card]) hη₀).character g⁻¹
    4 * 6 = Fintype.card F₂₃ + 1 ∧ pair = 0 ∧ pair ≠ 1 ∧ ¬ IsPowerCovering ψ.character 2 := by
  have hc : Fintype.card (ZMod 23) = 23 := ZMod.card 23
  have hp := characterPairing_pslOddPsiMinus_sq_eta1 (ZMod 23) (QuadraticExt (ZMod 23)) hη₀ 6
    (by decide) (by decide) (by rw [hc]; decide) (by rw [hc])
  rw [ite_eq_left (by omega)] at hp
  exact ⟨by omega, hp, by dsimp; rw [hp]; norm_num,
    not_isPowerCovering_pslOddPsiMinus_two_of_four_mul_eq (ZMod 23) (QuadraticExt (ZMod 23)) hη₀ 6
      (by decide) (by decide) (by rw [hc]; decide) (by rw [hc]) (by omega)⟩

section SplitCuspidal
variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3) {η₀ : ℂ}
  (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) [Fintype PSL(2, F)]
omit [Fintype PSL(2, F)] in
private lemma eta1_ne_of_im_nonpos {ψ : PSL(2, F) → ℂ} (h : (ψ pslRepN).im ≤ 0) :
    ψ ≠ (pslOddEta1 F E hq3 hη₀).character := fun heq ↦ by
  have him := congrArg Complex.im (congrFun heq pslRepN); rw [character_pslOddEta1_pslRepN] at him
  simp only [Complex.div_ofNat_im, Complex.add_im, Complex.neg_im, Complex.one_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    zero_add, neg_zero] at him
  linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := F)))]

private lemma pairing_eta1_cube_eq {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℂ}
    (hnum : ((Fintype.card F : ℂ) - 3) / 4 * star (ψ pslRepI) + ((Fintype.card F : ℂ) + 1) / 8 *
        ((3 - Complex.I * Real.sqrt (Fintype.card F)) * star (ψ pslRepN) +
          (3 + Complex.I * Real.sqrt (Fintype.card F)) * star (ψ (pslRepNPrime F E))) +
      (Fintype.card F : ℂ) * (if ψ = (pslOddEta1 F E hq3 hη₀).character then 1 else 0) =
      (Fintype.card F : ℂ) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddEta1 F E hq3 hη₀).character g ^ 3 * ψ g⁻¹ = c := by
  have : Simple (pslOddEta1 F E hq3 hη₀) := simple_pslOddEta1 F E hq3 hη₀
  refine pairing_cube_of_sub_IN E hq3 _ 1
    (fun a ha1 ha2 ↦ by
      rw [character_pslOddEta1_pslRepS_of_three_mod_four F E hq3 hη₀ ha1 ha2]; ring)
    (fun b hb1 hb2 ↦ by
      rw [character_pslOddEta1_pslRepT_of_three_mod_four F E hq3 hη₀ hb1 hb2]
      have hsq : ((-1 : ℂ) ^ (b + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      linear_combination (-1 : ℂ) ^ (b + 1) * hsq) hψ ?_
  rw [character_pslOddEta1_pslRepI, character_pslOddEta1_pslRepN, character_pslOddEta1_pslRepNPrime]
  linear_combination ((Fintype.card F : ℂ) ^ 2 - 1) * hnum +
    ((Fintype.card F : ℂ) ^ 2 - 1) *
      ((-3 + Complex.I * Real.sqrt (Fintype.card F)) * star (ψ pslRepN) +
        (-3 - Complex.I * Real.sqrt (Fintype.card F)) * star (ψ (pslRepNPrime F E))) / 8 *
      I_mul_sqrt_sq F

private lemma pairing_eta1_cube_of_im_nonpos {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) (him : (ψ pslRepN).im ≤ 0) {c : ℂ}
    (hnum : ((Fintype.card F : ℂ) - 3) / 4 * star (ψ pslRepI) + ((Fintype.card F : ℂ) + 1) / 8 *
        ((3 - Complex.I * Real.sqrt (Fintype.card F)) * star (ψ pslRepN) +
          (3 + Complex.I * Real.sqrt (Fintype.card F)) * star (ψ (pslRepNPrime F E))) =
      (Fintype.card F : ℂ) * c) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (pslOddEta1 F E hq3 hη₀).character g ^ 3 * ψ g⁻¹ = c :=
  pairing_eta1_cube_eq F E hq3 hη₀ hψ <| by
    rw [ite_eq_right (eta1_ne_of_im_nonpos F E hq3 hη₀ him), mul_zero, add_zero]; exact hnum

/-- Normalized pairing of `(pslOddEta1 ...).character ^ 3` with `1`: `1`. -/
theorem characterPairing_pslOddEta1_cube_one : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddEta1 F E hq3 hη₀).character g ^ 3 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_eta1_cube_of_im_nonpos F E hq3 hη₀
    (character_pslOddPsiOne_eq_one F ▸ character_pslOddPsiOne_mem_irreducibleCharacters F)
    (by simp) (by simp only [Pi.one_apply, star_one]; ring)
/-- Normalized pairing of `(pslOddEta1 ...).character ^ 3` with `ψ_q`: `(#F - 3) / 4`. -/
theorem characterPairing_pslOddEta1_cube_psiQ : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddEta1 F E hq3 hη₀).character g ^ 3 * (pslOddPsiQ F).character g⁻¹ =
      ((Fintype.card F : ℂ) - 3) / 4 :=
  pairing_eta1_cube_of_im_nonpos F E hq3 hη₀
    (character_pslOddPsiQ_mem_irreducibleCharacters F (ringChar_ne_two_of_mod4 F hq3))
    (by simp) (by rw [character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN,
      character_pslOddPsiQ_pslRepNPrime]; simp; ring)
/-- Normalized pairing of `η₁ ^ 3` with `ψ_{q+1}^{(k)}`: `(#F + 1) / 4`. -/
theorem characterPairing_pslOddEta1_cube_psiPlus {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddEta1 F E hq3 hη₀).character g ^ 3 *
        (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ = ((Fintype.card F : ℂ) + 1) / 4 :=
  pairing_eta1_cube_of_im_nonpos F E hq3 hη₀
    (character_pslOddPsiPlus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hε hk hk1 hk2)
    (by simp) (by rw [character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN,
      character_pslOddPsiPlus_pslRepNPrime]; simp; ring)
/-- Normalized pairing of `η₁ ^ 3` with `ψ_{q-1}^{(j)}`: `(#F - 7) / 4`. -/
theorem characterPairing_pslOddEta1_cube_psiMinus {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddEta1 F E hq3 hη₀).character g ^ 3 *
        (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ = ((Fintype.card F : ℂ) - 7) / 4 :=
  pairing_eta1_cube_of_im_nonpos F E hq3 hη₀
    (character_pslOddPsiMinus_mem_irreducibleCharacters F E (ringChar_ne_two_of_mod4 F hq3)
      hη₀ hj hj1 hj2)
    (by simp) (by rw [character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
      character_pslOddPsiMinus_pslRepNPrime]; simp; ring)
/-- Normalized self-pairing of `η₁ ^ 3` with `η₁` (`q ≡ 3 (mod 4)`): `0`. -/
theorem characterPairing_pslOddEta1_cube_eta1 : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g,
    (pslOddEta1 F E hq3 hη₀).character g ^ 3 * (pslOddEta1 F E hq3 hη₀).character g⁻¹ = 0 := by
  apply pairing_eta1_cube_eq F E hq3 hη₀
    (character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀)
  rw [ite_eq_left rfl, character_pslOddEta1_pslRepI, character_pslOddEta1_pslRepN,
    character_pslOddEta1_pslRepNPrime, star_eta1_repI, star_eta1_repN, star_eta1_repNPrime]
  linear_combination ((Fintype.card F : ℂ) + 1) / 8 * I_mul_sqrt_sq F
/-- Normalized pairing of `η₁ ^ 3` with `η₂` (`q ≡ 3 (mod 4)`): `(#F - 3) / 4`. -/
theorem characterPairing_pslOddEta1_cube_eta2 : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddEta1 F E hq3 hη₀).character g ^ 3 * (pslOddEta2 F E hq3 hη₀).character g⁻¹ =
      ((Fintype.card F : ℂ) - 3) / 4 := by
  apply pairing_eta1_cube_of_im_nonpos F E hq3 hη₀
    (character_pslOddEta2_mem_irreducibleCharacters F E hq3 hη₀)
  · rw [character_pslOddEta2_pslRepN]; simp [Complex.div_ofNat_im]
    linarith [Real.sqrt_nonneg (Fintype.card F)]
  · rw [character_pslOddEta2_pslRepI, character_pslOddEta2_pslRepN,
      character_pslOddEta2_pslRepNPrime, star_eta1_repI, star_eta1_repN, star_eta1_repNPrime]
    linear_combination -(((Fintype.card F : ℂ) + 1) / 8) * I_mul_sqrt_sq F
/-- Normalized pairing of `η₂ ^ 3` with `1`: `1`. -/
theorem characterPairing_pslOddEta2_cube_one : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddEta2 F E hq3 hη₀).character g ^ 3 * (1 : PSL(2, F) → ℂ) g⁻¹ = 1 :=
  pairing_star_of_pow_eq (star_character_pslOddEta1 F E hq3 hη₀)
    (star_one (PSL(2, F) → ℂ)) (by simp)
    (characterPairing_pslOddEta1_cube_one F E hq3 hη₀)
/-- Normalized pairing of `η₂ ^ 3` with `ψ_q`: `(#F - 3) / 4`. -/
theorem characterPairing_pslOddEta2_cube_psiQ : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddEta2 F E hq3 hη₀).character g ^ 3 * (pslOddPsiQ F).character g⁻¹ =
      ((Fintype.card F : ℂ) - 3) / 4 :=
  pairing_star_of_pow_eq (star_character_pslOddEta1 F E hq3 hη₀) (star_character_pslOddPsiQ F)
    (by simp) (characterPairing_pslOddEta1_cube_psiQ F E hq3 hη₀)
/-- Normalized pairing of `η₂ ^ 3` with `ψ_{q+1}^{(k)}`: `(#F + 1) / 4`. -/
theorem characterPairing_pslOddEta2_cube_psiPlus {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk : Even k) (hk1 : 2 ≤ k)
    (hk2 : 2 * k < Fintype.card F - 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddEta2 F E hq3 hη₀).character g ^ 3 *
        (pslOddPsiPlus F E hε hk hk1 hk2).character g⁻¹ = ((Fintype.card F : ℂ) + 1) / 4 :=
  pairing_star_of_pow_eq (star_character_pslOddEta1 F E hq3 hη₀)
    (star_character_pslOddPsiPlus F E hε hk hk1 hk2) (by simp)
    (characterPairing_pslOddEta1_cube_psiPlus F E hq3 hη₀ hε hk hk1 hk2)
/-- Normalized pairing of `η₂ ^ 3` with `ψ_{q-1}^{(j)}`: `(#F - 7) / 4`. -/
theorem characterPairing_pslOddEta2_cube_psiMinus {j : ℕ} (hj : Even j) (hj1 : 2 ≤ j)
    (hj2 : 2 * j < Fintype.card F + 1) : (Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, (pslOddEta2 F E hq3 hη₀).character g ^ 3 *
        (pslOddPsiMinus F E hη₀ hj hj1 hj2).character g⁻¹ = ((Fintype.card F : ℂ) - 7) / 4 :=
  pairing_star_of_pow_eq (star_character_pslOddEta1 F E hq3 hη₀)
    (star_character_pslOddPsiMinus F E hη₀ hj hj1 hj2) (by simp)
    (characterPairing_pslOddEta1_cube_psiMinus F E hq3 hη₀ hj hj1 hj2)
/-- Normalized pairing of `η₂ ^ 3` with `η₁`: `(#F - 3) / 4`. -/
theorem characterPairing_pslOddEta2_cube_eta1 : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddEta2 F E hq3 hη₀).character g ^ 3 * (pslOddEta1 F E hq3 hη₀).character g⁻¹ =
      ((Fintype.card F : ℂ) - 3) / 4 :=
  pairing_star_of_pow_eq (star_character_pslOddEta1 F E hq3 hη₀)
    (star_character_pslOddEta1 F E hq3 hη₀) (by simp)
    (characterPairing_pslOddEta1_cube_eta2 F E hq3 hη₀)
/-- Repaired self-pairing of `η₂ ^ 3` with `η₂` (`q ≡ 3 (mod 4)`): `0`. -/
theorem characterPairing_pslOddEta2_cube_eta2 : (Nat.card PSL(2, F) : ℂ)⁻¹ *
    ∑ g, (pslOddEta2 F E hq3 hη₀).character g ^ 3 * (pslOddEta2 F E hq3 hη₀).character g⁻¹ = 0 :=
  pairing_star_of_pow_eq (star_character_pslOddEta1 F E hq3 hη₀)
    (star_character_pslOddEta2 F E hq3 hη₀) (by simp)
    (characterPairing_pslOddEta1_cube_eta1 F E hq3 hη₀)
/-- For every `q ≡ 3 (mod 4)`, `η₁ ^ 3` fails to cover `Irr(PSL(2, F))`. -/
theorem not_isPowerCovering_pslOddEta1_three :
    ¬ IsPowerCovering (pslOddEta1 F E hq3 hη₀).character 3 :=
  fun hcov ↦ isPowerCovering_iff.mp hcov (pslOddEta1 F E hq3 hη₀).character
    (character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀)
    (characterPairing_pslOddEta1_cube_eta1 F E hq3 hη₀)
/-- For every `q ≡ 3 (mod 4)`, `η₂ ^ 3` fails to cover `Irr(PSL(2, F))`. -/
theorem not_isPowerCovering_pslOddEta2_three :
    ¬ IsPowerCovering (pslOddEta2 F E hq3 hη₀).character 3 :=
  fun hcov ↦ isPowerCovering_iff.mp hcov (pslOddEta2 F E hq3 hη₀).character
    (character_pslOddEta2_mem_irreducibleCharacters F E hq3 hη₀)
    (characterPairing_pslOddEta2_cube_eta2 F E hq3 hη₀)

private lemma eta1_pow_four_sub_sq_eq {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) {c : ℝ}
    (hnum : ((Fintype.card F : ℂ) - 1) * ((Fintype.card F : ℂ) - 3) / 8 * star (ψ pslRepI) +
      ((Fintype.card F : ℂ) + 1) / 16 *
        (((Fintype.card F : ℂ) - 3 + 4 * Complex.I * Real.sqrt (Fintype.card F)) *
          star (ψ pslRepN) +
        ((Fintype.card F : ℂ) - 3 - 4 * Complex.I * Real.sqrt (Fintype.card F)) *
          star (ψ (pslRepNPrime F E))) = (Fintype.card F : ℂ) * (c : ℂ)) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, ((pslOddEta1 F E hq3 hη₀).character g ^ 4 -
      (pslOddEta1 F E hq3 hη₀).character g ^ 2) * ψ g⁻¹ = (c : ℂ) := by
  apply pairing_supported_IN E hq3
    (fun _ _ hxy ↦ by rw [fdRep_char_pow_isConj _ 4 hxy, fdRep_char_pow_isConj _ 2 hxy])
    (fun a ha1 ha2 ↦ by
      rw [character_pslOddEta1_pslRepS_of_three_mod_four F E hq3 hη₀ ha1 ha2]; ring)
    (fun b hb1 hb2 ↦ by
      rw [character_pslOddEta1_pslRepT_of_three_mod_four F E hq3 hη₀ hb1 hb2]
      have hsq : ((-1 : ℂ) ^ (b + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, one_pow, sub_self]) hψ
  rw [character_pslOddEta1_pslRepI, character_pslOddEta1_pslRepN, character_pslOddEta1_pslRepNPrime]
  have hs := I_mul_sqrt_sq F
  have h2 : ((-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2) ^ 4 -
      ((-1 + Complex.I * Real.sqrt (Fintype.card F)) / 2) ^ 2 =
      ((Fintype.card F : ℂ) + 1) * ((Fintype.card F : ℂ) - 3 +
        4 * Complex.I * Real.sqrt (Fintype.card F)) / 16 := by
    linear_combination (2 - 4 * Complex.I * Real.sqrt (Fintype.card F)) / 16 * hs +
      (1 / 16 : ℂ) * congrArg (· ^ 2) hs
  have h3 : ((-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2) ^ 4 -
      ((-1 - Complex.I * Real.sqrt (Fintype.card F)) / 2) ^ 2 =
      ((Fintype.card F : ℂ) + 1) * ((Fintype.card F : ℂ) - 3 -
        4 * Complex.I * Real.sqrt (Fintype.card F)) / 16 := by
    linear_combination (2 + 4 * Complex.I * Real.sqrt (Fintype.card F)) / 16 * hs +
      (1 / 16 : ℂ) * congrArg (· ^ 2) hs
  rw [h2, h3]; linear_combination ((Fintype.card F : ℂ) ^ 2 - 1) * hnum

/-- For `11 ≤ #F` (`q ≡ 3 (mod 4)`), `η₁ ^ 4` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddEta1_four (hq11 : 11 ≤ Fintype.card F) :
    IsPowerCovering (pslOddEta1 F E hq3 hη₀).character 4 := by
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ).mpr (Nat.card_pos (α := PSL(2, F))).ne')
  have hε := Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)
  have hre_pos : ∀ ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F), 0 < ((Nat.card PSL(2, F) : ℂ)⁻¹ *
      ∑ g, ((pslOddEta1 F E hq3 hη₀).character g ^ 4 -
        (pslOddEta1 F E hq3 hη₀).character g ^ 2) * ψ g⁻¹).re := by
    intro ψ hψ; have hqR : (11 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq11
    rcases (mem_irreducibleCharacters_psl_of_three_mod_four_iff F E hq3 hε hη₀).mp hψ with
      rfl | rfl | ⟨k, hk, hk1, hk2, rfl⟩ | ⟨j, hj, hj1, hj2, rfl⟩ | rfl | rfl
    · rw [eta1_pow_four_sub_sq_eq F E hq3 hη₀ hψ (c := ((Fintype.card F : ℝ) - 3) / 4)
        (by push_cast; simp; ring)]
      simp only [Complex.ofReal_re]; nlinarith
    · rw [eta1_pow_four_sub_sq_eq F E hq3 hη₀ hψ
        (c := ((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) - 3) / 8)
        (by push_cast; rw [character_pslOddPsiQ_pslRepI, character_pslOddPsiQ_pslRepN,
          character_pslOddPsiQ_pslRepNPrime]; simp; ring)]
      simp only [Complex.ofReal_re]; nlinarith
    · rw [eta1_pow_four_sub_sq_eq F E hq3 hη₀ hψ
        (c := ((Fintype.card F : ℝ) + 1) * ((Fintype.card F : ℝ) - 3) / 8)
        (by push_cast; rw [character_pslOddPsiPlus_pslRepI, character_pslOddPsiPlus_pslRepN,
          character_pslOddPsiPlus_pslRepNPrime]; simp; ring)]
      simp only [Complex.ofReal_re]; nlinarith
    · rw [eta1_pow_four_sub_sq_eq F E hq3 hη₀ hψ (c := ((Fintype.card F : ℝ) - 3) ^ 2 / 8)
        (by push_cast; rw [character_pslOddPsiMinus_pslRepI, character_pslOddPsiMinus_pslRepN,
          character_pslOddPsiMinus_pslRepNPrime]; simp; ring)]
      simp only [Complex.ofReal_re]; nlinarith
    · rw [eta1_pow_four_sub_sq_eq F E hq3 hη₀ hψ
        (c := ((Fintype.card F : ℝ) ^ 2 - 2 * Fintype.card F + 13) / 16)
        (by
          push_cast
          rw [character_pslOddEta1_pslRepI, character_pslOddEta1_pslRepN,
            character_pslOddEta1_pslRepNPrime, star_eta1_repI, star_eta1_repN, star_eta1_repNPrime]
          linear_combination -(((Fintype.card F : ℂ) + 1) / 4) * I_mul_sqrt_sq F)]
      simp only [Complex.ofReal_re]; nlinarith
    · rw [eta1_pow_four_sub_sq_eq F E hq3 hη₀ hψ
        (c := ((Fintype.card F : ℝ) ^ 2 - 10 * Fintype.card F + 5) / 16)
        (by
          push_cast
          rw [character_pslOddEta2_pslRepI, character_pslOddEta2_pslRepN,
            character_pslOddEta2_pslRepNPrime, star_eta1_repI, star_eta1_repN, star_eta1_repNPrime]
          linear_combination ((Fintype.card F : ℂ) + 1) / 4 * I_mul_sqrt_sq F)]
      simp only [Complex.ofReal_re]; nlinarith
  rw [isPowerCovering_iff]; intro ψ hψ
  obtain ⟨d, ρ, _, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hψ
  let V := pslOddEta1 F E hq3 hη₀; let W : FDRep ℂ PSL(2, F) := FDRep.of ρ
  have hsq : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, V.character g ^ 2 * W.character g⁻¹ =
      (Module.finrank ℂ (W ⟶ V ⊗ V) : ℂ) := by
    simpa [FDRep.char_tensor, sq] using FDRep.scalar_product_char_eq_finrank_equivariant W (V ⊗ V)
  have hsum : (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, V.character g ^ 4 * W.character g⁻¹ =
      ((Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, (V.character g ^ 4 - V.character g ^ 2) * W.character g⁻¹)
        + ((Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, V.character g ^ 2 * W.character g⁻¹) := by
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 2; ext g; ring
  have hre : 0 < ((Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g, V.character g ^ 4 * W.character g⁻¹).re := by
    rw [hsum, Complex.add_re, hsq, Complex.natCast_re]
    linarith [hre_pos W.character hψ, Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ (W ⟶ V ⊗ V))]
  exact fun h0 ↦ hre.ne' (by simpa [W] using congrArg Complex.re h0)

/-- For `11 ≤ #F` (`q ≡ 3 (mod 4)`), `η₂ ^ 4` covers `Irr(PSL(2, F))`. -/
theorem isPowerCovering_pslOddEta2_four (hq11 : 11 ≤ Fintype.card F) :
    IsPowerCovering (pslOddEta2 F E hq3 hη₀).character 4 := by
  rw [← star_character_pslOddEta1 F E hq3 hη₀, isPowerCovering_star_iff]
  exact isPowerCovering_pslOddEta1_four F E hq3 hη₀ hq11

/-- For `11 ≤ #F` (`q ≡ 3 (mod 4)`), `η₁` has covering exponent `4`. -/
theorem coveringExponent_pslOddEta1_of_three_mod_four (hq11 : 11 ≤ Fintype.card F) :
    coveringExponent (pslOddEta1 F E hq3 hη₀).character = 4 :=
  coveringExponent_eq_of_isPowerCovering_of_not_pred
    (character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀) (by omega)
    (isPowerCovering_pslOddEta1_four F E hq3 hη₀ hq11)
    (not_isPowerCovering_pslOddEta1_three F E hq3 hη₀)

/-- For `11 ≤ #F` (`q ≡ 3 (mod 4)`), `η₂` has covering exponent `4`. -/
theorem coveringExponent_pslOddEta2_of_three_mod_four (hq11 : 11 ≤ Fintype.card F) :
    coveringExponent (pslOddEta2 F E hq3 hη₀).character = 4 := by
  rw [← star_character_pslOddEta1 F E hq3 hη₀, coveringExponent_star]
  exact coveringExponent_pslOddEta1_of_three_mod_four F E hq3 hη₀ hq11
end SplitCuspidal

section MainThreeModFour
/-- Faithful characters in `Irr(PSL(2, F))` cover at `4` when `8 ≤ #F` and `#F % 4 = 3`. -/
theorem isPowerCovering_psl_of_three_mod_four_four (F : Type) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hq3 : Fintype.card F % 4 = 3) (hq8 : 8 ≤ Fintype.card F)
    {χ : PSL(2, F) → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F))
    (hfaith : IsFaithfulCharacter χ) : IsPowerCovering χ 4 := by
  have hne1 := (isFaithfulCharacter_iff_ne_one_of_four_le F (by omega) hχ).mp hfaith
  have hε := Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)
  have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega)
  rcases (mem_irreducibleCharacters_psl_of_three_mod_four_iff
      F (QuadraticExt F) hq3 hε hη₀).mp hχ with
    rfl | rfl | ⟨k, hk, hk1, hk2, rfl⟩ | ⟨j, hj, hj1, hj2, rfl⟩ | rfl | rfl
  exacts [(hne1 rfl).elim,
    (isPowerCovering_pslOddPsiQ_two_of_three_mod_four F hq3).mono_of_mem_irreducibleCharacters
      hχ (by omega),
    (isPowerCovering_pslOddPsiPlus_two_of_three_mod_four F (QuadraticExt F) hε hq3
      hk hk1 hk2).mono_of_mem_irreducibleCharacters hχ (by omega),
    (isPowerCovering_pslOddPsiMinus_three_of_three_mod_four F (QuadraticExt F) hη₀
      j hj hj1 hj2 hq3).mono_of_mem_irreducibleCharacters hχ (by omega),
    isPowerCovering_pslOddEta1_four F (QuadraticExt F) hq3 hη₀ (by omega),
    isPowerCovering_pslOddEta2_four F (QuadraticExt F) hq3 hη₀ (by omega)]
/-- When `#F ≡ 3 (mod 4)` and `8 ≤ #F`, `characterCoveringNumber PSL(2, F) = 4`. -/
theorem characterCoveringNumber_psl_of_three_mod_four (F : Type) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hq3 : Fintype.card F % 4 = 3) (hq8 : 8 ≤ Fintype.card F) :
    characterCoveringNumber PSL(2, F) = 4 := by
  let E := QuadraticExt F; have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega)
  refine characterCoveringNumber_eq_of_forall_of_exists (by omega)
    (fun χ hχ hf ↦ isPowerCovering_psl_of_three_mod_four_four F hq3 hq8 hχ hf) ?_
  have hne1 : (pslOddEta1 F E hq3 hη₀).character ≠ 1 := fun h ↦ by
    have hv := congrFun h pslRepI; rw [Pi.one_apply, character_pslOddEta1_pslRepI] at hv
    have h3 : (Fintype.card F : ℂ) = ((3 : ℕ) : ℂ) := by linear_combination 2 * hv
    have := Nat.cast_injective h3; omega
  exact ⟨(pslOddEta1 F E hq3 hη₀).character,
    character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀,
    (isFaithfulCharacter_iff_ne_one_of_four_le F (by omega)
      (character_pslOddEta1_mem_irreducibleCharacters F E hq3 hη₀)).mpr hne1,
    not_isPowerCovering_pslOddEta1_three F E hq3 hη₀⟩
/-- Counterexample on `PSL(2, ZMod 11)`: `11 ≠ 2^(2m+1)` yet `characterCoveringNumber = 4 ≠ 3`. -/
theorem characterCoveringNumber_psl_zmod_eleven_counterexample :
    Fintype.card (ZMod 11) = 11 ∧ 8 ≤ Fintype.card (ZMod 11) ∧
      ¬ (∃ m : ℕ, Fintype.card (ZMod 11) = 2 ^ (2 * m + 1)) ∧
      characterCoveringNumber PSL(2, ZMod 11) = 4 ∧
      characterCoveringNumber PSL(2, ZMod 11) ≠ 3 := by
  have hcard : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hcov :=
    characterCoveringNumber_psl_of_three_mod_four (ZMod 11) (by rw [hcard]) (by rw [hcard]; omega)
  refine ⟨hcard, by rw [hcard]; omega, fun ⟨m, hm⟩ ↦ ?_, hcov, by omega⟩
  have h2 : 2 ^ (2 * m + 1) % 2 = 0 := by rw [pow_succ]; omega
  omega
end MainThreeModFour
end Papers.arxiv_2402_10467
