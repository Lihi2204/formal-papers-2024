module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas, Christoph Koutschan,
   Arne Winterhof, "Quaternary Legendre pairs II", arXiv:2408.16318,
   https://arxiv.org/abs/2408.16318v2, DOI: https://doi.org/10.1016/j.disc.2025.114501. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.LegendrePair
public import TauCeti.Data.Rat.SquarefreePart
public import Papers.arxiv_2408_16318.EvenLength
public import Papers.arxiv_2408_16318.ProductConditions
public import Papers.arxiv_2408_16318.SpectralProducts
public import Papers.arxiv_2408_16318.Constructions

/-!
# Section 5 Spectral Product Tests and Existence for Lengths 28, 30, 32, and 34

Formalization of the cyclotomic spectral product-test prime congruences and sum-of-two-squares
conditions in Sections 5.1–5.4, together with the unified existence theorem for even-length
quaternary Legendre pairs of lengths `ℓ ∈ {28, 30, 32, 34}`, from Kotsireas, Koutschan, and
Winterhof, *Quaternary Legendre pairs II* (`arXiv:2408.16318v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_16318.IsEligiblePrimeMod28`,
  `Papers.arxiv_2408_16318.eligiblePrimeMod28_iff_cyclotomic`,
  `Papers.arxiv_2408_16318.prod_test_28_mul_four`,
  `Papers.arxiv_2408_16318.prod_test_28_four_mul_add_two`,
  `Papers.arxiv_2408_16318.prod_test_28_odd_one_mod_four`,
  `Papers.arxiv_2408_16318.prod_test_28_odd_three_mod_four`: Section 5.1 (`ℓ = 28`) direct and
  complementary PSD product obstructions modulo `28`.
- `Papers.arxiv_2408_16318.prod_test_30_mod_twelve`,
  `Papers.arxiv_2408_16318.prod_test_30_mod_twenty`,
  `Papers.arxiv_2408_16318.prod_test_30_mod_sixty`: Section 5.2 (`ℓ = 30`) direct and
  complementary PSD product obstructions modulo `12`, `20`, and `60`.
- `Papers.arxiv_2408_16318.prod_test_32_all`: Section 5.3 (`ℓ = 32`) sum-of-two-squares and
  `p ≢ 3 (mod 4)` obstructions for all six PSD products (including the repaired `12, 28` product).
- `Papers.arxiv_2408_16318.prod_test_34_even`,
  `Papers.arxiv_2408_16318.prod_test_34_odd`: Section 5.4 (`ℓ = 34`) direct and complementary
  PSD product obstructions modulo `68`.
- `Papers.arxiv_2408_16318.exists_balanced_quaternaryLegendrePair_28_30_32_34`,
  `Papers.arxiv_2408_16318.exists_quaternaryLegendrePair_28_30_32_34`: unified existence of
  balanced and general quaternary Legendre pairs for `ℓ ∈ {28, 30, 32, 34}`.

## Source correspondence

- `main.tex`:
  - Abstract & Section 1 (`main.tex:50, 104`):
    `exists_balanced_quaternaryLegendrePair_28_30_32_34`,
    `exists_quaternaryLegendrePair_28_30_32_34`.
  - Section 5.1 (`main.tex:505-524`): `IsEligiblePrimeMod28`,
    `eligiblePrimeMod28_iff_cyclotomic`, `prod_test_28_mul_four`,
    `prod_test_28_four_mul_add_two`, `prod_test_28_odd_one_mod_four`,
    `prod_test_28_odd_three_mod_four`.
  - Section 5.2 (`main.tex:576-603`): `prod_test_30_mod_twelve`, `prod_test_30_mod_twenty`,
    `prod_test_30_mod_sixty`.
  - Section 5.3 (`main.tex:647-662`): `prod_test_32_all`.
  - Section 5.4 (`main.tex:688-691`): `prod_test_34_even`, `prod_test_34_odd`.
-/

public section

namespace Papers.arxiv_2408_16318

open LegendrePair

/-! ### Finset product reindexing helper -/

private lemma prod_image_eq_of_injOn {M : Type*} [CommMonoid M]
    {S T : Finset ℕ} {g h : ℕ → ℕ} (F : ℕ → M)
    (hg : Set.InjOn g S) (hh : Set.InjOn h T) (him : S.image g = T.image h) :
    (∏ i ∈ S, F (g i)) = ∏ j ∈ T, F (h j) := by
  rw [← Finset.prod_image hg, ← Finset.prod_image hh, him]

/-! ### Section 5.1: Product-test congruences for $\ell = 28$ -/

/-- Prime congruence predicate for length $\ell = 28$: $p = 2$ or $p \equiv 1, 9, 25 \pmod{28}$. -/
def IsEligiblePrimeMod28 (p : ℕ) : Prop :=
  p = 2 ∨ p % 28 = 1 ∨ p % 28 = 9 ∨ p % 28 = 25

/-- Definitional unfolding of `IsEligiblePrimeMod28`. -/
theorem isEligiblePrimeMod28_def (p : ℕ) :
    IsEligiblePrimeMod28 p = (p = 2 ∨ p % 28 = 1 ∨ p % 28 = 9 ∨ p % 28 = 25) := by rfl

@[simp, grind =]
theorem isEligiblePrimeMod28_iff {p : ℕ} :
    IsEligiblePrimeMod28 p ↔ p = 2 ∨ p % 28 = 1 ∨ p % 28 = 9 ∨ p % 28 = 25 := Iff.rfl

private lemma orderOf_zmod_seven_two : orderOf (2 : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm1 hm3 ↦ ?_⟩
  interval_cases m <;> decide

private lemma orderOf_zmod_seven_three : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm1 hm6 ↦ ?_⟩
  interval_cases m <;> decide

private lemma orderOf_zmod_seven_four : orderOf (4 : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm1 hm3 ↦ ?_⟩
  interval_cases m <;> decide

private lemma orderOf_zmod_seven_five : orderOf (5 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm1 hm6 ↦ ?_⟩
  interval_cases m <;> decide

private lemma orderOf_zmod_seven_six : orderOf (6 : ZMod 7) = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
  interval_cases m; decide

private lemma orderOf_zmod_seven_cases (x : ZMod 7) (hx : x ≠ 0) :
    Odd (orderOf x) ↔ x = 1 ∨ x = 2 ∨ x = 4 := by
  have hx_lt : x.val < 7 := ZMod.val_lt x
  have hx_ne : x.val ≠ 0 := fun h0 ↦ hx (by rw [← ZMod.natCast_zmod_val x, h0]; rfl)
  rw [← ZMod.natCast_zmod_val x]
  interval_cases hv : x.val
  · exact absurd rfl hx_ne
  · simp [orderOf_one]
  · simp only [Nat.cast_ofNat, orderOf_zmod_seven_two]; decide
  · simp only [Nat.cast_ofNat, orderOf_zmod_seven_three]; decide
  · simp only [Nat.cast_ofNat, orderOf_zmod_seven_four]; decide
  · simp only [Nat.cast_ofNat, orderOf_zmod_seven_five]; decide
  · simp only [Nat.cast_ofNat, orderOf_zmod_seven_six]; decide

/-- For a prime $p$, the cyclotomic conditions at $n = 28$ (`p = 2 ∨ p % 4 = 1` and
`p = 7 ∨ Odd (orderOf (p : ZMod 7))`) hold if and only if $p = 2$ or
$p \equiv 1, 9, 25 \pmod{28}$. -/
theorem eligiblePrimeMod28_iff_cyclotomic {p : ℕ} (hp : p.Prime) :
    ((p = 2 ∨ p % 4 = 1) ∧ (p = 7 ∨ Odd (orderOf (p : ZMod 7)))) ↔ IsEligiblePrimeMod28 p := by
  rw [isEligiblePrimeMod28_iff]
  rcases eq_or_ne p 2 with rfl | hp2
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨Or.inl rfl, Or.inr ?_⟩⟩
    simp only [Nat.cast_ofNat, orderOf_zmod_seven_two]; decide
  · rcases eq_or_ne p 7 with rfl | hp7
    · constructor
      · rintro ⟨h4, _⟩; omega
      · intro h; omega
    · have hp_ne0 : (p : ZMod 7) ≠ 0 := by
        intro h0
        have hdvd : 7 ∣ p := (ZMod.natCast_eq_zero_iff p 7).mp h0
        exact hp7 ((Nat.prime_dvd_prime_iff_eq Nat.prime_seven hp).mp hdvd).symm
      have hcast : (p : ZMod 7) = ((p % 7 : ℕ) : ZMod 7) := (ZMod.natCast_mod p 7).symm
      have hmod7 : p % 7 < 7 := Nat.mod_lt p (by norm_num)
      constructor
      · rintro ⟨h4, h7⟩
        have h4' : p % 4 = 1 := h4.resolve_left hp2
        have hodd : Odd (orderOf (p : ZMod 7)) := h7.resolve_left hp7
        have hvals := (orderOf_zmod_seven_cases (p : ZMod 7) hp_ne0).mp hodd
        rw [hcast] at hvals
        have h7_cases : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
          rcases hvals with h | h | h
          · left; have := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt hmod7] at this; exact this
          · right; left; have := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt hmod7] at this; exact this
          · right; right; have := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt hmod7] at this; exact this
        omega
      · intro helig
        have h4' : p % 4 = 1 := by omega
        have h7_cases : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by omega
        refine ⟨Or.inr h4', Or.inr ((orderOf_zmod_seven_cases (p : ZMod 7) hp_ne0).mpr ?_)⟩
        rw [hcast]
        rcases h7_cases with h | h | h <;> rw [h] <;> simp

private lemma prod_test_28_extract {n : ℕ} (h7n : 7 ∣ n) {M : ℤ}
    (hprimes : M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
      (p = 2 ∨ p % 4 = 1) ∧
      ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → p = q ∨ Odd (orderOf (p : ZMod q))) :
    M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → IsEligiblePrimeMod28 p := by
  intro hm0 p hp hdvd
  rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
  exact (eligiblePrimeMod28_iff_cyclotomic hp).mp
    ⟨h4, hq 7 Nat.prime_seven (by norm_num) h7n⟩

/-- Section 5.1 product test at multiples of `4` for length `28`: both the direct product
$\prod_{j=1}^6 \mathrm{PSD}(A, 4j)$ (for any quaternary sequence $A$) and the complementary product
$\prod_{j=1}^6 (58 - \mathrm{PSD}(A, 4j))$ (for any quaternary Legendre pair $(A, B)$) equal unique
nonnegative integers whose nonzero square-free parts have only prime divisors $p = 2$ or
$p \equiv 1, 9, 25 \pmod{28}$. -/
theorem prod_test_28_mul_four {A : Fin 28 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! M : ℤ, (∏ j ∈ Finset.Icc 1 6, psd A (4 * j)) = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → IsEligiblePrimeMod28 p)) ∧
    (∀ {B : Fin 28 → ℂ}, IsQuaternaryLegendrePair A B →
      ∃! M : ℤ, (∏ j ∈ Finset.Icc 1 6, (58 - psd A (4 * j))) = (M : ℝ) ∧ 0 ≤ M ∧
        (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
          IsEligiblePrimeMod28 p)) := by
  have hre : ∀ f : ℕ → ℝ,
      (∏ j ∈ Finset.Icc 1 6, f (4 * j)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 7 / 4)).filter (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 7)),
          f (((4 * j + 1) % 7) * (28 / 7)) := by
    intro f
    refine prod_image_eq_of_injOn f (fun a _ b _ h ↦ by omega) (fun a ha b hb h ↦ ?_) (by decide)
    have ha' : a < 7 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  constructor
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 28) (d := 7) (by norm_num) (by norm_num) (by norm_num) hA
    have heq := (hre (psd A)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_28_extract (by decide) hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩
  · intro B hAB
    obtain ⟨M, ⟨hrange, hnonneg, hprimes⟩, _⟩ :=
      complementary_prod_one (ℓ := 28) (d := 7) (by norm_num) (by norm_num) (by norm_num) hAB
    have h58 : (58 : ℝ) = 2 * (28 : ℕ) + 2 := by norm_num
    have heq : (∏ j ∈ Finset.Icc 1 6, (58 - psd A (4 * j))) = (M : ℝ) := by
      simp_rw [h58]; exact (hre (fun k ↦ 2 * (28 : ℕ) + 2 - psd A k)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_28_extract (by decide) hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩

/-- Section 5.1 product test at `4j + 2` (`j ≠ 3`) for length `28`: both the direct product
$\prod_{j=0, j \ne 3}^6 \mathrm{PSD}(A, 4j+2)$ and the complementary product
$\prod_{j=0, j \ne 3}^6 (58 - \mathrm{PSD}(A, 4j+2))$ satisfy the modulo-`28` prime condition. -/
theorem prod_test_28_four_mul_add_two {A : Fin 28 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! M : ℤ, (∏ j ∈ (Finset.range 7).erase 3, psd A (4 * j + 2)) = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → IsEligiblePrimeMod28 p)) ∧
    (∀ {B : Fin 28 → ℂ}, IsQuaternaryLegendrePair A B →
      ∃! M : ℤ, (∏ j ∈ (Finset.range 7).erase 3, (58 - psd A (4 * j + 2))) = (M : ℝ) ∧ 0 ≤ M ∧
        (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
          IsEligiblePrimeMod28 p)) := by
  have hre : ∀ f : ℕ → ℝ,
      (∏ j ∈ (Finset.range 7).erase 3, f (4 * j + 2)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 14 / 4)).filter
            (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 14)),
          f (((4 * j + 1) % 14) * (28 / 14)) := by
    intro f
    refine prod_image_eq_of_injOn f (fun a _ b _ h ↦ by omega) (fun a ha b hb h ↦ ?_) (by decide)
    have ha' : a < 7 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  constructor
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 28) (d := 14) (by norm_num) (by norm_num) (by norm_num) hA
    have heq := (hre (psd A)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_28_extract (by decide) hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩
  · intro B hAB
    obtain ⟨M, ⟨hrange, hnonneg, hprimes⟩, _⟩ :=
      complementary_prod_one (ℓ := 28) (d := 14) (by norm_num) (by norm_num) (by norm_num) hAB
    have h58 : (58 : ℝ) = 2 * (28 : ℕ) + 2 := by norm_num
    have heq : (∏ j ∈ (Finset.range 7).erase 3, (58 - psd A (4 * j + 2))) = (M : ℝ) := by
      simp_rw [h58]; exact (hre (fun k ↦ 2 * (28 : ℕ) + 2 - psd A k)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_28_extract (by decide) hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩

/-- Section 5.1 product test over `{1, 5, 9, 13, 17, 25}` for length `28`: both the direct product
and the complementary `58 - PSD` product satisfy the modulo-`28` prime condition. -/
theorem prod_test_28_odd_one_mod_four {A : Fin 28 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! M : ℤ, (∏ j ∈ ({1, 5, 9, 13, 17, 25} : Finset ℕ), psd A j) = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → IsEligiblePrimeMod28 p)) ∧
    (∀ {B : Fin 28 → ℂ}, IsQuaternaryLegendrePair A B →
      ∃! M : ℤ, (∏ j ∈ ({1, 5, 9, 13, 17, 25} : Finset ℕ), (58 - psd A j)) = (M : ℝ) ∧ 0 ≤ M ∧
        (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
          IsEligiblePrimeMod28 p)) := by
  have hre : ∀ f : ℕ → ℝ,
      (∏ j ∈ ({1, 5, 9, 13, 17, 25} : Finset ℕ), f j) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 28 / 4)).filter
            (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 28)),
          f (((4 * j + 1) % 28) * (28 / 28)) := by
    intro f
    refine prod_image_eq_of_injOn f (fun a _ b _ h ↦ h) (fun a ha b hb h ↦ ?_) (by decide)
    have ha' : a < 7 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  constructor
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 28) (d := 28) (by norm_num) (by norm_num) (by norm_num) hA
    have heq := (hre (psd A)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_28_extract (by decide) hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩
  · intro B hAB
    obtain ⟨M, ⟨hrange, hnonneg, hprimes⟩, _⟩ :=
      complementary_prod_one (ℓ := 28) (d := 28) (by norm_num) (by norm_num) (by norm_num) hAB
    have h58 : (58 : ℝ) = 2 * (28 : ℕ) + 2 := by norm_num
    have heq : (∏ j ∈ ({1, 5, 9, 13, 17, 25} : Finset ℕ), (58 - psd A j)) = (M : ℝ) := by
      simp_rw [h58]; exact (hre (fun k ↦ 2 * (28 : ℕ) + 2 - psd A k)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_28_extract (by decide) hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩

/-- Section 5.1 product test over `{3, 11, 15, 19, 23, 27}` for length `28`: both the direct product
and the complementary `58 - PSD` product satisfy the modulo-`28` prime condition. -/
theorem prod_test_28_odd_three_mod_four {A : Fin 28 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! M : ℤ, (∏ j ∈ ({3, 11, 15, 19, 23, 27} : Finset ℕ), psd A j) = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → IsEligiblePrimeMod28 p)) ∧
    (∀ {B : Fin 28 → ℂ}, IsQuaternaryLegendrePair A B →
      ∃! M : ℤ, (∏ j ∈ ({3, 11, 15, 19, 23, 27} : Finset ℕ), (58 - psd A j)) = (M : ℝ) ∧ 0 ≤ M ∧
        (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
          IsEligiblePrimeMod28 p)) := by
  have hre : ∀ f : ℕ → ℝ,
      (∏ j ∈ ({3, 11, 15, 19, 23, 27} : Finset ℕ), f j) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 28 / 4)).filter
            (fun j ↦ (4 * j + 3).Coprime (Nat.lcm 4 28)),
          f (((4 * j + 3) % 28) * (28 / 28)) := by
    intro f
    refine prod_image_eq_of_injOn f (fun a _ b _ h ↦ h) (fun a ha b hb h ↦ ?_) (by decide)
    have ha' : a < 7 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < 7 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  constructor
  · obtain ⟨M, ⟨_, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_three_rhs (ℓ := 28) (d := 28) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hA
    have heq := (hre (psd A)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_28_extract (by decide) hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩
  · intro B hAB
    obtain ⟨M, ⟨hrange, hnonneg, hprimes⟩, _⟩ :=
      complementary_prod_three (ℓ := 28) (d := 28) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hAB
    have h58 : (58 : ℝ) = 2 * (28 : ℕ) + 2 := by norm_num
    have heq : (∏ j ∈ ({3, 11, 15, 19, 23, 27} : Finset ℕ), (58 - psd A j)) = (M : ℝ) := by
      simp_rw [h58]; exact (hre (fun k ↦ 2 * (28 : ℕ) + 2 - psd A k)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_28_extract (by decide) hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩

/-! ### Section 5.2: Product-test congruences for $\ell = 30$ -/

/-- Section 5.2 item 1 product test for length `30`: for any quaternary sequence
$A : \mathrm{Fin}\,30 \to \mathbb{C}$, both $\mathrm{PSD}(A, 10)\,\mathrm{PSD}(A, 20)$ and
$\mathrm{PSD}(A, 5)\,\mathrm{PSD}(A, 25)$ are nonnegative integers whose nonzero square-free
parts have only prime divisors $p \equiv 1 \pmod{12}$. -/
theorem prod_test_30_mod_twelve {A : Fin 30 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! M : ℤ, psd A 10 * psd A 20 = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p % 12 = 1)) ∧
    (∃! M : ℤ, psd A 5 * psd A 25 = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p % 12 = 1)) := by
  have hfilt : (Finset.range (12 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 12) = {0, 1} := by
    decide
  constructor
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 30) (d := 3) (by norm_num) (by norm_num) (by norm_num) hA
    change (∏ j ∈ (Finset.range (12 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 12),
      psd A (((4 * j + 1) % 3) * 10)) = (M : ℝ) at hrange
    rw [hfilt, Finset.prod_pair (by decide)] at hrange
    norm_num at hrange
    refine ⟨M, ⟨hrange, hnonneg, fun hm0 p hp hdvd ↦ ?_⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans hrange)⟩
    rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
    have h3 := prime_eq_or_mod_eq_one_of_fermat (q := 3) (s := 1) Nat.prime_three (by norm_num)
      hp (hq 3 Nat.prime_three (by norm_num) (by norm_num))
    exact (example_eight_prime_mod_twelve hp).mp ⟨h4, h3⟩
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 30) (d := 6) (by norm_num) (by norm_num) (by norm_num) hA
    change (∏ j ∈ (Finset.range (12 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 12),
      psd A (((4 * j + 1) % 6) * 5)) = (M : ℝ) at hrange
    rw [hfilt, Finset.prod_pair (by decide)] at hrange
    norm_num at hrange
    refine ⟨M, ⟨hrange, hnonneg, fun hm0 p hp hdvd ↦ ?_⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans hrange)⟩
    rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
    have h3 := prime_eq_or_mod_eq_one_of_fermat (q := 3) (s := 1) Nat.prime_three (by norm_num)
      hp (hq 3 Nat.prime_three (by norm_num) (by norm_num))
    exact (example_eight_prime_mod_twelve hp).mp ⟨h4, h3⟩

/-- Section 5.2 item 2 product test for length `30`: both
$\mathrm{PSD}(A, 6)\,\mathrm{PSD}(A, 12)\,\mathrm{PSD}(A, 18)\,\mathrm{PSD}(A, 24)$ and
$\mathrm{PSD}(A, 3)\,\mathrm{PSD}(A, 9)\,\mathrm{PSD}(A, 21)\,\mathrm{PSD}(A, 27)$ are nonnegative
integers whose nonzero square-free parts have only prime divisors $p = 5$ or
$p \equiv 1 \pmod{20}$. -/
theorem prod_test_30_mod_twenty {A : Fin 30 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! M : ℤ, psd A 6 * psd A 12 * psd A 18 * psd A 24 = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p = 5 ∨ p % 20 = 1)) ∧
    (∃! M : ℤ, psd A 3 * psd A 9 * psd A 21 * psd A 27 = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p = 5 ∨ p % 20 = 1)) := by
  have h5_prime : Nat.Prime 5 := by decide
  have hfilt : (Finset.range (20 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 20) =
      {0, 2, 3, 4} := by decide
  have hmod20 : ∀ p : ℕ, (p = 2 ∨ p % 4 = 1) → (p = 5 ∨ p % 5 = 1) → (p = 5 ∨ p % 20 = 1) := by
    intro p h4 h5; omega
  constructor
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 30) (d := 5) (by norm_num) (by norm_num) (by norm_num) hA
    change (∏ j ∈ (Finset.range (20 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 20),
      psd A (((4 * j + 1) % 5) * 6)) = (M : ℝ) at hrange
    rw [hfilt] at hrange
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton] at hrange
    norm_num at hrange
    have hprod : psd A 6 * psd A 12 * psd A 18 * psd A 24 = (M : ℝ) := by
      linarith [show psd A 6 * (psd A 18 * (psd A 12 * psd A 24)) =
        psd A 6 * psd A 12 * psd A 18 * psd A 24 by ring]
    refine ⟨M, ⟨hprod, hnonneg, fun hm0 p hp hdvd ↦ ?_⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans hprod)⟩
    rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
    exact hmod20 p h4 (prime_eq_or_mod_eq_one_of_fermat (q := 5) (s := 2) h5_prime (by norm_num)
      hp (hq 5 h5_prime (by norm_num) (by norm_num)))
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 30) (d := 10) (by norm_num) (by norm_num) (by norm_num) hA
    change (∏ j ∈ (Finset.range (20 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 20),
      psd A (((4 * j + 1) % 10) * 3)) = (M : ℝ) at hrange
    rw [hfilt] at hrange
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton] at hrange
    norm_num at hrange
    have hprod : psd A 3 * psd A 9 * psd A 21 * psd A 27 = (M : ℝ) := by
      linarith [show psd A 3 * (psd A 27 * (psd A 9 * psd A 21)) =
        psd A 3 * psd A 9 * psd A 21 * psd A 27 by ring]
    refine ⟨M, ⟨hprod, hnonneg, fun hm0 p hp hdvd ↦ ?_⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans hprod)⟩
    rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
    exact hmod20 p h4 (prime_eq_or_mod_eq_one_of_fermat (q := 5) (s := 2) h5_prime (by norm_num)
      hp (hq 5 h5_prime (by norm_num) (by norm_num)))

/-- Section 5.2 item 3 product test for length `30`: both
$\prod_{j=1, \gcd(j, 15)=1}^{14} \mathrm{PSD}(A, 2j)$ and
$\prod_{j=0, \gcd(2j+1, 15)=1}^{14} \mathrm{PSD}(A, 2j+1)$ are nonnegative integers whose nonzero
square-free parts have only prime divisors $p \equiv 1 \pmod{60}$. -/
theorem prod_test_30_mod_sixty {A : Fin 30 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! M : ℤ,
      (∏ j ∈ (Finset.Icc 1 14).filter (fun j ↦ Nat.Coprime j 15), psd A (2 * j)) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p % 60 = 1)) ∧
    (∃! M : ℤ,
      (∏ j ∈ (Finset.range 15).filter (fun j ↦ Nat.Coprime (2 * j + 1) 15),
        psd A (2 * j + 1)) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p % 60 = 1)) := by
  have h5_prime : Nat.Prime 5 := by decide
  have hmod60 : ∀ p : ℕ, (p = 2 ∨ p % 4 = 1) → (p = 3 ∨ p % 3 = 1) → (p = 5 ∨ p % 5 = 1) →
      p % 60 = 1 := by intro p h4 h3 h5; omega
  constructor
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 30) (d := 15) (by norm_num) (by norm_num) (by norm_num) hA
    have hre : (∏ j ∈ (Finset.Icc 1 14).filter (fun j ↦ Nat.Coprime j 15), psd A (2 * j)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 15 / 4)).filter
            (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 15)),
          psd A (((4 * j + 1) % 15) * (30 / 15)) := by
      refine prod_image_eq_of_injOn (psd A) (fun a _ b _ h ↦ by omega)
        (fun a ha b hb h ↦ ?_) (by decide)
      have ha' : a < 15 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' : b < 15 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    have heq := hre.trans hrange
    refine ⟨M, ⟨heq, hnonneg, fun hm0 p hp hdvd ↦ ?_⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩
    rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
    exact hmod60 p h4
      (prime_eq_or_mod_eq_one_of_fermat (q := 3) (s := 1) Nat.prime_three (by norm_num) hp
        (hq 3 Nat.prime_three (by norm_num) (by decide)))
      (prime_eq_or_mod_eq_one_of_fermat (q := 5) (s := 2) h5_prime (by norm_num) hp
        (hq 5 h5_prime (by norm_num) (by decide)))
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 30) (d := 30) (by norm_num) (by norm_num) (by norm_num) hA
    have hre : (∏ j ∈ (Finset.range 15).filter (fun j ↦ Nat.Coprime (2 * j + 1) 15),
          psd A (2 * j + 1)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 30 / 4)).filter
            (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 30)),
          psd A (((4 * j + 1) % 30) * (30 / 30)) := by
      refine prod_image_eq_of_injOn (psd A) (fun a _ b _ h ↦ by omega)
        (fun a ha b hb h ↦ ?_) (by decide)
      have ha' : a < 15 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' : b < 15 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    have heq := hre.trans hrange
    refine ⟨M, ⟨heq, hnonneg, fun hm0 p hp hdvd ↦ ?_⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩
    rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
    exact hmod60 p h4
      (prime_eq_or_mod_eq_one_of_fermat (q := 3) (s := 1) Nat.prime_three (by norm_num) hp
        (hq 3 Nat.prime_three (by norm_num) (by decide)))
      (prime_eq_or_mod_eq_one_of_fermat (q := 5) (s := 2) h5_prime (by norm_num) hp
        (hq 5 h5_prime (by norm_num) (by decide)))

/-! ### Section 5.3: Sum-of-two-squares product conditions for $\ell = 32$ -/

private lemma exists_sq_add_sq_of_cyclotomic_int {M : ℤ} (hnonneg : 0 ≤ M)
    (hprimes : M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p = 2 ∨ p % 4 = 1) :
    ∃ x y : ℕ, M.toNat = x ^ 2 + y ^ 2 := by
  rcases eq_or_ne M 0 with rfl | hm0
  · exact ⟨0, 0, rfl⟩
  · have hnat_ne : M.toNat ≠ 0 := by omega
    have hcast : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hnonneg
    have hcast_q : ((M.toNat : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hcast
    refine (eq_sq_add_sq_iff_not_dvd_squarefreePart hnat_ne).mpr fun p hp hp3 hdvd ↦ ?_
    rw [hcast_q] at hdvd
    rcases hprimes hm0 p hp hdvd with h2 | h1 <;> omega

private lemma prod_test_32_bundle {x : ℝ} {M : ℤ} (hx : x = (M : ℝ)) (hnonneg : 0 ≤ M)
    (hprimes : M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p = 2 ∨ p % 4 = 1) :
    ∃! n : ℕ, x = (n : ℝ) ∧ (∃ u v : ℕ, n = u ^ 2 + v ^ 2) ∧
      (n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (n : ℚ).squarefreePart)) := by
  have hcast : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hnonneg
  have hcast_q : ((M.toNat : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hcast
  have hx' : x = (M.toNat : ℝ) := by rw [hx, ← Int.cast_natCast, hcast]
  obtain ⟨u, v, huv⟩ := exists_sq_add_sq_of_cyclotomic_int hnonneg hprimes
  refine ⟨M.toNat, ⟨hx', ⟨u, v, huv⟩, fun hn0 p hp hp3 hdvd ↦ ?_⟩,
    fun n' ⟨hn', _, _⟩ ↦ Nat.cast_injective (R := ℝ) (hn'.symm.trans hx')⟩
  rw [hcast_q] at hdvd
  rcases hprimes (by omega) p hp hdvd with h2 | h1 <;> omega

/-- Section 5.3 product tests for length `32`: for any quaternary sequence
$A : \mathrm{Fin}\,32 \to \mathbb{C}$, all six PSD products (including the repaired product
$\mathrm{PSD}(A, 12)\,\mathrm{PSD}(A, 28)$) equal natural numbers that are sums of two squares
and whose nonzero square-free parts have no prime divisor $p \equiv 3 \pmod{4}$. -/
theorem prod_test_32_all {A : Fin 32 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! n : ℕ, psd A 4 * psd A 20 = (n : ℝ) ∧ (∃ u v : ℕ, n = u ^ 2 + v ^ 2) ∧
      (n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (n : ℚ).squarefreePart))) ∧
    (∃! n : ℕ, psd A 12 * psd A 28 = (n : ℝ) ∧ (∃ u v : ℕ, n = u ^ 2 + v ^ 2) ∧
      (n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (n : ℚ).squarefreePart))) ∧
    (∃! n : ℕ, (∏ j ∈ Finset.range 4, psd A (8 * j + 2)) = (n : ℝ) ∧
      (∃ u v : ℕ, n = u ^ 2 + v ^ 2) ∧
      (n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (n : ℚ).squarefreePart))) ∧
    (∃! n : ℕ, (∏ j ∈ Finset.range 4, psd A (8 * j + 6)) = (n : ℝ) ∧
      (∃ u v : ℕ, n = u ^ 2 + v ^ 2) ∧
      (n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (n : ℚ).squarefreePart))) ∧
    (∃! n : ℕ, (∏ j ∈ Finset.range 8, psd A (4 * j + 1)) = (n : ℝ) ∧
      (∃ u v : ℕ, n = u ^ 2 + v ^ 2) ∧
      (n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (n : ℚ).squarefreePart))) ∧
    (∃! n : ℕ, (∏ j ∈ Finset.range 8, psd A (4 * j + 3)) = (n : ℝ) ∧
      (∃ u v : ℕ, n = u ^ 2 + v ^ 2) ∧
      (n ≠ 0 → ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ ((p : ℤ) ∣ (n : ℚ).squarefreePart))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 32) (d := 8) (by norm_num) (by norm_num) (by norm_num) hA
    have hfilt : (Finset.range (8 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 8) = {0, 1} := by
      decide
    change (∏ j ∈ (Finset.range (8 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 8),
      psd A (((4 * j + 1) % 8) * 4)) = (M : ℝ) at hrange
    rw [hfilt, Finset.prod_pair (by decide)] at hrange
    norm_num at hrange
    exact prod_test_32_bundle hrange hnonneg fun hm0 p hp hdvd ↦ (hprimes hm0 p hp hdvd).1
  · obtain ⟨M, ⟨_, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_three_rhs (ℓ := 32) (d := 8) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hA
    have hfilt : (Finset.range (8 / 4)).filter (fun j ↦ (4 * j + 3).Coprime 8) = {0, 1} := by
      decide
    change (∏ j ∈ (Finset.range (8 / 4)).filter (fun j ↦ (4 * j + 3).Coprime 8),
      psd A (((4 * j + 3) % 8) * 4)) = (M : ℝ) at hrange
    rw [hfilt, Finset.prod_pair (by decide)] at hrange
    norm_num at hrange
    exact prod_test_32_bundle hrange hnonneg fun hm0 p hp hdvd ↦ (hprimes hm0 p hp hdvd).1
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 32) (d := 16) (by norm_num) (by norm_num) (by norm_num) hA
    have hre : (∏ j ∈ Finset.range 4, psd A (8 * j + 2)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 16 / 4)).filter
            (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 16)),
          psd A (((4 * j + 1) % 16) * (32 / 16)) := by
      refine prod_image_eq_of_injOn (psd A) (fun a _ b _ h ↦ by omega)
        (fun a ha b hb h ↦ ?_) (by decide)
      have ha' : a < 4 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' : b < 4 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    exact prod_test_32_bundle (hre.trans hrange) hnonneg
      fun hm0 p hp hdvd ↦ (hprimes hm0 p hp hdvd).1
  · obtain ⟨M, ⟨_, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_three_rhs (ℓ := 32) (d := 16) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hA
    have hre : (∏ j ∈ Finset.range 4, psd A (8 * j + 6)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 16 / 4)).filter
            (fun j ↦ (4 * j + 3).Coprime (Nat.lcm 4 16)),
          psd A (((4 * j + 3) % 16) * (32 / 16)) := by
      refine prod_image_eq_of_injOn (psd A) (fun a _ b _ h ↦ by omega)
        (fun a ha b hb h ↦ ?_) (by decide)
      have ha' : a < 4 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' : b < 4 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    exact prod_test_32_bundle (hre.trans hrange) hnonneg
      fun hm0 p hp hdvd ↦ (hprimes hm0 p hp hdvd).1
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 32) (d := 32) (by norm_num) (by norm_num) (by norm_num) hA
    have hre : (∏ j ∈ Finset.range 8, psd A (4 * j + 1)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 32 / 4)).filter
            (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 32)),
          psd A (((4 * j + 1) % 32) * (32 / 32)) := by
      refine prod_image_eq_of_injOn (psd A) (fun a _ b _ h ↦ by omega)
        (fun a ha b hb h ↦ ?_) (by decide)
      have ha' : a < 8 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' : b < 8 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    exact prod_test_32_bundle (hre.trans hrange) hnonneg
      fun hm0 p hp hdvd ↦ (hprimes hm0 p hp hdvd).1
  · obtain ⟨M, ⟨_, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_three_rhs (ℓ := 32) (d := 32) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hA
    have hre : (∏ j ∈ Finset.range 8, psd A (4 * j + 3)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 32 / 4)).filter
            (fun j ↦ (4 * j + 3).Coprime (Nat.lcm 4 32)),
          psd A (((4 * j + 3) % 32) * (32 / 32)) := by
      refine prod_image_eq_of_injOn (psd A) (fun a _ b _ h ↦ by omega)
        (fun a ha b hb h ↦ ?_) (by decide)
      have ha' : a < 8 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' : b < 8 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    exact prod_test_32_bundle (hre.trans hrange) hnonneg
      fun hm0 p hp hdvd ↦ (hprimes hm0 p hp hdvd).1

/-! ### Section 5.4: Product-test congruences for $\ell = 34$ -/

private lemma prod_test_34_extract {M : ℤ}
    (hprimes : M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
      (p = 2 ∨ p % 4 = 1) ∧
      ∀ q : ℕ, q.Prime → 2 < q → q ∣ Nat.lcm 4 17 → p = q ∨ Odd (orderOf (p : ZMod q))) :
    M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p = 17 ∨ p % 68 = 1 := by
  intro hm0 p hp hdvd
  rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
  have h17_prime : Nat.Prime 17 := by decide
  have h17 := prime_eq_or_mod_eq_one_of_fermat (q := 17) (s := 4) h17_prime (by norm_num)
    hp (hq 17 h17_prime (by norm_num) (by decide))
  omega

/-- Section 5.4 even-frequency product test for length `34`: both the direct product
$\prod_{j=1}^{16} \mathrm{PSD}(A, 2j)$ and the complementary product
$\prod_{j=1}^{16} (70 - \mathrm{PSD}(A, 2j))$ equal unique nonnegative integers whose nonzero
square-free parts have only prime divisors $p = 17$ or $p \equiv 1 \pmod{68}$. -/
theorem prod_test_34_even {A : Fin 34 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! M : ℤ, (∏ j ∈ Finset.Icc 1 16, psd A (2 * j)) = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p = 17 ∨ p % 68 = 1)) ∧
    (∀ {B : Fin 34 → ℂ}, IsQuaternaryLegendrePair A B →
      ∃! M : ℤ, (∏ j ∈ Finset.Icc 1 16, (70 - psd A (2 * j))) = (M : ℝ) ∧ 0 ≤ M ∧
        (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
          p = 17 ∨ p % 68 = 1)) := by
  have hre : ∀ f : ℕ → ℝ,
      (∏ j ∈ Finset.Icc 1 16, f (2 * j)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 17 / 4)).filter
            (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 17)),
          f (((4 * j + 1) % 17) * (34 / 17)) := by
    intro f
    refine prod_image_eq_of_injOn f (fun a _ b _ h ↦ by omega)
      (fun a ha b hb h ↦ ?_) (by decide)
    have ha' : a < 17 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < 17 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  constructor
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 34) (d := 17) (by norm_num) (by norm_num) (by norm_num) hA
    have heq := (hre (psd A)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_34_extract hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩
  · intro B hAB
    obtain ⟨M, ⟨hrange, hnonneg, hprimes⟩, _⟩ :=
      complementary_prod_one (ℓ := 34) (d := 17) (by norm_num) (by norm_num) (by norm_num) hAB
    have h70 : (70 : ℝ) = 2 * (34 : ℕ) + 2 := by norm_num
    have heq : (∏ j ∈ Finset.Icc 1 16, (70 - psd A (2 * j))) = (M : ℝ) := by
      simp_rw [h70]; exact (hre (fun k ↦ 2 * (34 : ℕ) + 2 - psd A k)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_34_extract hprimes⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩

/-- Section 5.4 odd-frequency product test for length `34`: both the direct product
$\prod_{j=0, j \ne 8}^{16} \mathrm{PSD}(A, 2j+1)$ and the complementary product
$\prod_{j=0, j \ne 8}^{16} (70 - \mathrm{PSD}(A, 2j+1))$ equal unique nonnegative integers whose
nonzero square-free parts have only prime divisors $p = 17$ or $p \equiv 1 \pmod{68}$. -/
theorem prod_test_34_odd {A : Fin 34 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! M : ℤ, (∏ j ∈ (Finset.range 17).erase 8, psd A (2 * j + 1)) = (M : ℝ) ∧ 0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart → p = 17 ∨ p % 68 = 1)) ∧
    (∀ {B : Fin 34 → ℂ}, IsQuaternaryLegendrePair A B →
      ∃! M : ℤ, (∏ j ∈ (Finset.range 17).erase 8, (70 - psd A (2 * j + 1))) = (M : ℝ) ∧ 0 ≤ M ∧
        (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
          p = 17 ∨ p % 68 = 1)) := by
  have hre : ∀ f : ℕ → ℝ,
      (∏ j ∈ (Finset.range 17).erase 8, f (2 * j + 1)) =
        ∏ j ∈ (Finset.range (Nat.lcm 4 34 / 4)).filter
            (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 34)),
          f (((4 * j + 1) % 34) * (34 / 34)) := by
    intro f
    refine prod_image_eq_of_injOn f (fun a _ b _ h ↦ by omega)
      (fun a ha b hb h ↦ ?_) (by decide)
    have ha' : a < 17 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < 17 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  have hlcm_eq : Nat.lcm 4 34 = Nat.lcm 4 17 := by decide
  constructor
  · obtain ⟨M, ⟨_, _, _, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 34) (d := 34) (by norm_num) (by norm_num) (by norm_num) hA
    have heq := (hre (psd A)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_34_extract (fun hm0 p hp hdvd ↦ ?_)⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩
    rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
    exact ⟨h4, fun q hq_prime hq2 hq_dvd ↦ hq q hq_prime hq2 (hlcm_eq ▸ hq_dvd)⟩
  · intro B hAB
    obtain ⟨M, ⟨hrange, hnonneg, hprimes⟩, _⟩ :=
      complementary_prod_one (ℓ := 34) (d := 34) (by norm_num) (by norm_num) (by norm_num) hAB
    have h70 : (70 : ℝ) = 2 * (34 : ℕ) + 2 := by norm_num
    have heq : (∏ j ∈ (Finset.range 17).erase 8, (70 - psd A (2 * j + 1))) = (M : ℝ) := by
      simp_rw [h70]; exact (hre (fun k ↦ 2 * (34 : ℕ) + 2 - psd A k)).trans hrange
    refine ⟨M, ⟨heq, hnonneg, prod_test_34_extract (fun hm0 p hp hdvd ↦ ?_)⟩,
      fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans heq)⟩
    rcases hprimes hm0 p hp hdvd with ⟨h4, hq⟩
    exact ⟨h4, fun q hq_prime hq2 hq_dvd ↦ hq q hq_prime hq2 (hlcm_eq ▸ hq_dvd)⟩

/-! ### Unified existence for $\ell \in \{28, 30, 32, 34\}$ -/

/-- Balanced quaternary Legendre pairs exist for each of the four previously open lengths
$\ell \in \{28, 30, 32, 34\}$. -/
theorem exists_balanced_quaternaryLegendrePair_28_30_32_34 {ℓ : ℕ}
    (hℓ : ℓ ∈ ({28, 30, 32, 34} : Set ℕ)) :
    ∃ A B : Fin ℓ → ℂ, IsBalancedQuaternaryLegendrePair A B := by
  rcases hℓ with rfl | rfl | rfl | rfl
  · exact ⟨seqA28, seqB28, isBalancedQuaternaryLegendrePair_seq28⟩
  · exact ⟨seqA30First, seqB30First, isBalancedQuaternaryLegendrePair_seq30First⟩
  · exact ⟨seqA32First, seqB32First, isBalancedQuaternaryLegendrePair_seq32First⟩
  · exact ⟨seqA34, seqB34, isBalancedQuaternaryLegendrePair_seq34⟩

/-- Quaternary Legendre pairs exist for each of the four previously open lengths
$\ell \in \{28, 30, 32, 34\}$. -/
theorem exists_quaternaryLegendrePair_28_30_32_34 {ℓ : ℕ}
    (hℓ : ℓ ∈ ({28, 30, 32, 34} : Set ℕ)) :
    ∃ A B : Fin ℓ → ℂ, IsQuaternaryLegendrePair A B := by
  obtain ⟨A, B, hAB⟩ := exists_balanced_quaternaryLegendrePair_28_30_32_34 hℓ
  exact ⟨A, B, hAB.isQuaternaryLegendrePair⟩

end Papers.arxiv_2408_16318
