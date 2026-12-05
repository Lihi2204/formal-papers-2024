module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Bradley Fox, Nathan H. Fox, Helen G.
   Grundman, Rachel Lynn, Changningphaabi Namoijam, Mary Vanderschoot, "Elated Numbers",
   arXiv:2409.09863, https://arxiv.org/abs/2409.09863. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09863.Base10Height13_14

/-!
# Base-10 Minimal Elated Numbers of Heights 15 and 16

This module formalizes Theorems 22 and 23 of Section 5 of
Fox–Fox–Grundman–Lynn–Namoijam–Vanderschoot, *Elated Numbers* (`arXiv:2409.09863`), determining
the exact minimal base-10 elated numbers $\varepsilon_{15}$ and $\varepsilon_{16}$ together with
the uniqueness of basic base-10 elated numbers of height $15$ below $7 \cdot 10^{n_{15} + 4}$.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2409_09863

public section

private lemma ten_pow_ge_one_15 (q : ℕ) : 1 ≤ 10 ^ q :=
  Nat.one_le_pow q 10 (Nat.zero_lt_succ 9)

private lemma digits_length_mul_pow_sub_one {p q : ℕ} (hp : 2 ≤ p) :
    (Nat.digits 10 (p * 10 ^ q - 1)).length = q + (Nat.digits 10 (p - 1)).length := by
  rw [digits_mul_pow_sub_one (b := 10) (by omega) hp, List.length_append, List.length_replicate]

private lemma pos_and_ne_one_mul_pow_sub_one {p n : ℕ} (hp : 3 ≤ p) :
    0 < p * 10 ^ n - 1 ∧ p * 10 ^ n - 1 ≠ 1 := by
  have h1 : 1 ≤ 10 ^ n := ten_pow_ge_one_15 n
  have hmul : 3 * 1 ≤ p * 10 ^ n := Nat.mul_le_mul hp h1
  generalize p * 10 ^ n = X at hmul ⊢
  omega

private lemma mul_pow_sub_one_lt_mul_pow_add_four {p d n : ℕ} (hd : 1 ≤ d) (hpd : p ≤ d * 10000) :
    p * 10 ^ n - 1 < d * 10 ^ (n + 4) := by
  have h1 : 1 ≤ 10 ^ n := ten_pow_ge_one_15 n
  have hpow : 10 ^ (n + 4) = 10000 * 10 ^ n := by rw [pow_add]; ring
  rw [hpow]
  have hle : p * 10 ^ n ≤ d * (10000 * 10 ^ n) := by
    have := Nat.mul_le_mul_right (10 ^ n) hpd
    rwa [mul_assoc] at this
  have hpos : 1 ≤ d * (10000 * 10 ^ n) := Nat.mul_pos hd (Nat.mul_pos (by decide) h1)
  generalize p * 10 ^ n = A at hle ⊢
  generalize d * (10000 * 10 ^ n) = B at hle hpos ⊢
  omega

private lemma mul_pow_sub_five_eq {p c n : ℕ} (hn : 5 ≤ n) (hc : c = p * 10 ^ 5) :
    c * 10 ^ (n - 5) - 1 = p * 10 ^ n - 1 := by
  have hpow5 : 10 ^ n = 10 ^ 5 * 10 ^ (n - 5) := by
    rw [← pow_add, show 5 + (n - 5) = n by omega]
  rw [hc, hpow5, mul_assoc]

/-! ### Theorem 22: Base-10 height 15 -/

/-- Exponent $n_{15} = (\varepsilon_{14}/7 - 7^2 - 144)/9^2$ of
$\varepsilon_{15} = 7489 \cdot 10^{n_{15}} - 1$. -/
noncomputable def n15 : ℕ := (minElated 10 14 / 7 - 7 ^ 2 - 144) / 9 ^ 2

/-- Definitional unfolding of `n15`. -/
lemma n15_def : n15 = (minElated 10 14 / 7 - 7 ^ 2 - 144) / 9 ^ 2 := by
  unfold n15; rfl

private lemma pow10_1458_mod_45927 : 10 ^ 1458 % 45927 = 1 := by
  rw [← powModFuel_eq 11 10 1458 45927 (by decide)]; rfl

private lemma pow10_566_mod_45927 : 10 ^ 566 % 45927 = 4447 := by
  rw [← powModFuel_eq 10 10 566 45927 (by decide)]; rfl

private lemma minElated_14_mod_45927 : minElated 10 14 % 45927 = 31402 := by
  rw [minElated_ten_14]
  have hpow : 10 ^ n14 % 45927 = 4447 := by
    rw [mod_pow_of_pow_mod_one pow10_1458_mod_45927 n14, n14_mod_1458, pow10_566_mod_45927]
  set q := 10 ^ n14 / 45927
  have hdiv : 10 ^ n14 = 45927 * q + 4447 := by
    have := (Nat.div_add_mod (10 ^ n14) 45927).symm
    rwa [hpow] at this
  rw [hdiv]; omega

private lemma n15_arith_bundle :
    7 ∣ minElated 10 14 ∧
    9 ^ 2 ∣ (minElated 10 14 / 7 - 7 ^ 2 - 144) ∧
    7 * (7 ^ 2 + 144 + 9 ^ 2 * n15) = minElated 10 14 ∧
    n15 % 81 = 53 := by
  set k := minElated 10 14 / 45927
  have hdiv : minElated 10 14 = 45927 * k + 31402 := by
    have := (Nat.div_add_mod (minElated 10 14) 45927).symm
    rwa [minElated_14_mod_45927] at this
  have hnum : minElated 10 14 = 7 * (6561 * k + 4486) := by rw [hdiv]; ring
  have hdvd7 : 7 ∣ minElated 10 14 := ⟨6561 * k + 4486, hnum⟩
  have hdiv7 : minElated 10 14 / 7 = 6561 * k + 4486 := by
    rw [hnum, Nat.mul_div_cancel_left _ (by decide)]
  have hsub : minElated 10 14 / 7 - 7 ^ 2 - 144 = 9 ^ 2 * (81 * k + 53) := by rw [hdiv7]; omega
  have hdvd81 : 9 ^ 2 ∣ (minElated 10 14 / 7 - 7 ^ 2 - 144) := ⟨81 * k + 53, hsub⟩
  have hn15 : n15 = 81 * k + 53 := by
    rw [n15_def, hsub, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨hdvd7, hdvd81, ?_, ?_⟩
  · rw [hn15, hnum]; ring
  · rw [hn15]; omega

/-- Exact divisibility of $\varepsilon_{14}$ by $7$. -/
theorem dvd_seven_minElated_ten_14 : 7 ∣ minElated 10 14 := n15_arith_bundle.1

/-- Exact divisibility of $\varepsilon_{14}/7 - 7^2 - 144$ by $9^2$. -/
theorem dvd_81_n15_num : 9 ^ 2 ∣ (minElated 10 14 / 7 - 7 ^ 2 - 144) := n15_arith_bundle.2.1

/-- Exact integrality identity $7(7^2 + 144 + 9^2 n_{15}) = \varepsilon_{14}$. -/
theorem n15_exact : 7 * (7 ^ 2 + 144 + 9 ^ 2 * n15) = minElated 10 14 := n15_arith_bundle.2.2.1

private lemma n15_mod_81 : n15 % 81 = 53 := n15_arith_bundle.2.2.2

private lemma ten_le_n15 : 10 ≤ n15 := by
  have hex := n15_exact
  rw [minElated_ten_14] at hex
  have hpow : 10 ^ 5 ≤ 10 ^ n14 :=
    pow_le_pow_right₀ (by decide : 1 ≤ 10) (by have := ten_le_n14; omega)
  generalize 10 ^ n14 = P at hex hpow
  omega

/-- Classification of basic base-10 elated numbers of height $15$ below $7 \cdot 10^{n_{15}+4}$.
-/
theorem isBasic_height_15_lt_iff {x : ℕ} :
    (IsBasic 10 x ∧ IsElatedHeight 10 x 15 ∧ x < 7 * 10 ^ (n15 + 4)) ↔
      x = 7489 * 10 ^ n15 - 1 := by
  constructor
  · rintro ⟨hbas, hht, hlt⟩
    have hx0 : 0 < x := ((isElatedHeight_iff 10 x 15).mp hht).1
    have hEx_ht : IsElatedHeight 10 (E₂ 10 x) 14 := (isElatedHeight_succ_iff.mp hht).2.2
    have hex := n15_exact
    have h14_ge : 8578 ≤ minElated 10 14 := by
      rw [minElated_ten_14]
      have h1 : 1 ≤ 10 ^ n14 := ten_pow_ge_one_15 n14
      generalize 10 ^ n14 = P at h1 ⊢
      omega
    have hlead7 : 7 ≤ leadingDigit 10 x := by
      by_contra hlt7
      have hbd := E₂_ten_le_of_leadingDigit_lt hx0 (by decide : 7 ≤ 9) hlt (Nat.lt_of_not_ge hlt7)
      have hmin : minElated 10 14 ≤ E₂ 10 x := minElated_le (by decide) hEx_ht
      omega
    have hlen : (Nat.digits 10 x).length ≤ n15 + 4 :=
      digits_length_le_of_leadingDigit_ge hx0 hlt hlead7
    have hlead_lt10 : leadingDigit 10 x < 10 := leadingDigit_lt (by decide) hx0
    have hEx_lt : E₂ 10 x < 8 * 10 ^ (n14 + 4) := by
      have hbd := E₂_ten_le_of_length_le hx0 hlen
      have hsub : n15 + 4 - 1 = n15 + 3 := by omega
      rw [hsub] at hbd
      have hle9 : leadingDigit 10 x ≤ 9 := by omega
      have hsq : leadingDigit 10 x ^ 2 ≤ 81 := by nlinarith
      have hbd9 : E₂ 10 x ≤ 9 * (81 + (n15 + 3) * 81) := by nlinarith
      have h1 : 1 ≤ 10 ^ n14 := ten_pow_ge_one_15 n14
      have hpow : 10 ^ (n14 + 4) = 10000 * 10 ^ n14 := by rw [pow_add]; ring
      rw [minElated_ten_14] at hex
      rw [hpow]
      generalize 10 ^ n14 = P at hex h1 ⊢
      omega
    have hdeq : DigitEquiv (E₂ 10 x) (8579 * 10 ^ n14 - 1) := by
      rcases exists_basic_digitEquiv_of_lt (k := 14) (d₀ := 8) (M := n14 + 4) (by decide)
        hEx_ht hEx_lt (fun y' hy'_bas hy'_ht hy'_lt => by
          have hy'_eq : y' = 8579 * 10 ^ n14 - 1 :=
            isBasic_height_14_lt_iff.mp ⟨hy'_bas, hy'_ht, hy'_lt⟩
          subst hy'_eq
          refine ⟨?_, ?_⟩
          · rw [leadingDigit_mul_pow_sub_one (b := 10) (by decide) (by decide), leadingDigit_def,
              ← digitsFuel_eq_digits (b := 10) (fuel := 4) (by decide) (by decide)]; rfl
          · rw [digits_length_mul_pow_sub_one (by decide),
              ← digitsFuel_eq_digits (b := 10) (fuel := 4) (by decide) (by decide)]; rfl) with
        ⟨y', hy'_bas, hy'_ht, hy'_lt, hy'_deq⟩
      rwa [isBasic_height_14_lt_iff.mp ⟨hy'_bas, hy'_ht, hy'_lt⟩] at hy'_deq
    have hlead_eq : leadingDigit 10 x = 7 := by
      have hcases : leadingDigit 10 x = 7 ∨ leadingDigit 10 x = 8 ∨ leadingDigit 10 x = 9 := by
        omega
      rcases hcases with h7 | h8 | h9
      · exact h7
      · exfalso
        have hdvd8 : 8 ∣ E₂ 10 x := ⟨S₂ 10 x, by rw [E₂_def, h8]⟩
        have hdig : Nat.digits 10 (8579 * 10 ^ n14 - 1) =
            List.replicate n14 9 ++ [8, 7, 5, 8] := by
          rw [digits_mul_pow_sub_one (b := 10) (by decide) (by decide)]
          have hd : Nat.digits 10 (8579 - 1) = [8, 7, 5, 8] := by
            rw [← digitsFuel_eq_digits (b := 10) (fuel := 4) (by decide) (by decide)]; rfl
          rw [hd]
        have hBE_tail : (digitsBE 10 (8579 * 10 ^ n14 - 1)).tail =
            5 :: 7 :: 8 :: List.replicate n14 9 := by
          simp [digitsBE_def, hdig]
        have hperm : (digitsBE 10 (E₂ 10 x)).tail.Perm (8 :: (5 :: 7 :: List.replicate n14 9)) := by
          have hp1 := hdeq.digitsBE_tail_perm
          rw [hBE_tail] at hp1
          exact hp1.trans ((List.Perm.swap 8 7 _).cons 5 |>.trans (List.Perm.swap 8 5 _))
        have hodd : ∀ d ∈ (5 :: 7 :: List.replicate n14 9), d % 2 = 1 := by
          intro d hd
          simp only [List.mem_cons, List.mem_replicate] at hd
          rcases hd with rfl | rfl | ⟨_, rfl⟩ <;> decide
        exact not_dvd_eight_of_tail_perm_single_eight (E₂_pos hx0) (by simp) hodd hperm hdvd8
      · exfalso
        have hdvd9 : 9 ∣ E₂ 10 x := ⟨S₂ 10 x, by rw [E₂_def, h9]⟩
        have hmod9 : (8579 * 10 ^ n14 - 1) % 9 ≠ 0 := by
          rw [mod_nine_mul_pow_sub_one (by decide)]; decide
        exact not_dvd_nine_of_digitEquiv hdeq hmod9 hdvd9
    have hEx_le : E₂ 10 x ≤ 8579 * 10 ^ n14 - 1 + 693 := by
      have hbd := E₂_ten_le_of_length_le hx0 hlen
      have hsub : n15 + 4 - 1 = n15 + 3 := by omega
      rw [hlead_eq, hsub] at hbd
      rw [minElated_ten_14] at hex
      linarith
    have hEx_eq : E₂ 10 x = minElated 10 14 := by
      rw [minElated_ten_14]
      have hn14_ge := ten_le_n14
      have hC : 693 < 8 * 10 ^ (n14 - 1) := by
        have hpow : 10 ^ 3 ≤ 10 ^ (n14 - 1) := pow_le_pow_right₀ (by decide) (by omega)
        generalize 10 ^ (n14 - 1) = P at hpow ⊢
        omega
      exact eq_of_digitEquiv_four_prefix_nine_tail (d₀ := 8) (a := 5) (b := 7) (m := n14)
        (C := 693) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        hC hdeq hEx_le
    have hn15_ge := ten_le_n15
    have hu₀ : 48899999 ∈ minPreimage 10 549 := by rw [minPreimage_ten_549]; simp
    have hu₀_len : (Nat.digits 10 48899999).length = 8 := by
      rw [← digitsFuel_eq_digits (b := 10) (fuel := 8) (by decide) (by decide)]; rfl
    rcases exists_mem_minPreimage_of_isBasic_E₂_eq hbas hlead_eq (by decide)
      (by rw [hEx_eq, ← hex]; ring : E₂ 10 x = 7 * (7 ^ 2 + (144 + 81 * n15)))
      (by omega) (by omega : (144 + 81 * n15 - 1) / 81 - 6 = n15 - 5)
      (by omega : 144 + 81 * n15 - 81 * (n15 - 5) = 549) hu₀ hu₀_len (by omega) with
      ⟨w, hw_mem, _, hx_eq⟩
    rw [minPreimage_ten_549, Set.mem_singleton_iff] at hw_mem
    subst hw_mem
    rw [hx_eq]
    exact mul_pow_sub_five_eq (by omega) (by decide)
  · intro hx
    rw [hx]
    have ⟨hpos, hne1⟩ := pos_and_ne_one_mul_pow_sub_one (p := 7489) (n := n15) (by decide)
    have hE : E₂ 10 (7489 * 10 ^ n15 - 1) = minElated 10 14 := by
      rw [E₂_ten_mul_pow_sub_one_of_fuel (fuel := 4) (e := 1351) (d := 7) (by decide) (by decide)
        rfl rfl]
      have hex := n15_exact
      omega
    exact ⟨isBasic_ten_mul_pow_sub_one_of_fuel (fuel := 4) (by decide) rfl,
      isElatedHeight_succ_iff.mpr ⟨hpos, hne1, by rw [hE]; exact minElated_spec (by decide)⟩,
      mul_pow_sub_one_lt_mul_pow_add_four (by decide) (by decide)⟩

/-- The smallest base-10 elated number of height $15$ is
$\varepsilon_{15} = 7489 \cdot 10^{n_{15}} - 1$. -/
theorem minElated_ten_15 : minElated 10 15 = 7489 * 10 ^ n15 - 1 := by
  have hcand := isBasic_height_15_lt_iff.mpr rfl
  have hm_le : minElated 10 15 ≤ 7489 * 10 ^ n15 - 1 := minElated_le (by decide) hcand.2.1
  have hm_lt : minElated 10 15 < 7 * 10 ^ (n15 + 4) := lt_of_le_of_lt hm_le hcand.2.2
  exact isBasic_height_15_lt_iff.mp
    ⟨isBasic_minElated_ten (by decide), minElated_spec (by decide), hm_lt⟩

/-- Full characterization of base-10 elated height $15$ below $7 \cdot 10^{n_{15}+4}$. -/
theorem height15 :
    minElated 10 15 = 7489 * 10 ^ n15 - 1 ∧
      7 * (7 ^ 2 + 144 + 9 ^ 2 * n15) = minElated 10 14 ∧
      ∀ x : ℕ, (IsBasic 10 x ∧ IsElatedHeight 10 x 15 ∧ x < 7 * 10 ^ (n15 + 4)) ↔
        x = 7489 * 10 ^ n15 - 1 :=
  ⟨minElated_ten_15, n15_exact, fun _ => isBasic_height_15_lt_iff⟩

/-! ### Theorem 23: Base-10 height 16 -/

/-- Exponent $n_{16} = (\varepsilon_{15}/9 - 9^2 - 129)/9^2$ of
$\varepsilon_{16} = 9189 \cdot 10^{n_{16}} - 1$. -/
noncomputable def n16 : ℕ := (minElated 10 15 / 9 - 9 ^ 2 - 129) / 9 ^ 2

/-- Definitional unfolding of `n16`. -/
lemma n16_def : n16 = (minElated 10 15 / 9 - 9 ^ 2 - 129) / 9 ^ 2 := by
  unfold n16; rfl

private lemma pow10_81_mod_729 : 10 ^ 81 % 729 = 1 := by
  rw [← powModFuel_eq 7 10 81 729 (by decide)]; rfl

private lemma pow10_53_mod_729 : 10 ^ 53 % 729 = 559 := by
  rw [← powModFuel_eq 6 10 53 729 (by decide)]; rfl

private lemma minElated_15_mod_729 : minElated 10 15 % 729 = 432 := by
  rw [minElated_ten_15]
  have hpow : 10 ^ n15 % 729 = 559 := by
    rw [mod_pow_of_pow_mod_one pow10_81_mod_729 n15, n15_mod_81, pow10_53_mod_729]
  set q := 10 ^ n15 / 729
  have hdiv : 10 ^ n15 = 729 * q + 559 := by
    have := (Nat.div_add_mod (10 ^ n15) 729).symm
    rwa [hpow] at this
  rw [hdiv]; omega

private lemma n16_arith_bundle :
    9 ∣ minElated 10 15 ∧
    9 ^ 2 ∣ (minElated 10 15 / 9 - 9 ^ 2 - 129) ∧
    9 * (9 ^ 2 + 129 + 9 ^ 2 * n16) = minElated 10 15 := by
  set k := minElated 10 15 / 729
  have hdiv : minElated 10 15 = 729 * k + 432 := by
    have := (Nat.div_add_mod (minElated 10 15) 729).symm
    rwa [minElated_15_mod_729] at this
  have h15_ge : 7488 ≤ minElated 10 15 := by
    rw [minElated_ten_15]
    have h1 : 1 ≤ 10 ^ n15 := ten_pow_ge_one_15 n15
    generalize 10 ^ n15 = P at h1 ⊢
    omega
  have hk_ge : 2 ≤ k := by omega
  have hnum : minElated 10 15 = 9 * (81 * k + 48) := by rw [hdiv]; ring
  have hdvd9 : 9 ∣ minElated 10 15 := ⟨81 * k + 48, hnum⟩
  have hdiv9 : minElated 10 15 / 9 = 81 * k + 48 := by
    rw [hnum, Nat.mul_div_cancel_left _ (by decide)]
  have hsub : minElated 10 15 / 9 - 9 ^ 2 - 129 = 9 ^ 2 * (k - 2) := by rw [hdiv9]; omega
  have hdvd81 : 9 ^ 2 ∣ (minElated 10 15 / 9 - 9 ^ 2 - 129) := ⟨k - 2, hsub⟩
  have hn16 : n16 = k - 2 := by
    rw [n16_def, hsub, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨hdvd9, hdvd81, ?_⟩
  rw [hn16, hnum]; omega

/-- Exact divisibility of $\varepsilon_{15}$ by $9$. -/
theorem dvd_nine_minElated_ten_15 : 9 ∣ minElated 10 15 := n16_arith_bundle.1

/-- Exact divisibility of $\varepsilon_{15}/9 - 9^2 - 129$ by $9^2$. -/
theorem dvd_81_n16_num : 9 ^ 2 ∣ (minElated 10 15 / 9 - 9 ^ 2 - 129) := n16_arith_bundle.2.1

/-- Exact integrality identity $9(9^2 + 129 + 9^2 n_{16}) = \varepsilon_{15}$. -/
theorem n16_exact : 9 * (9 ^ 2 + 129 + 9 ^ 2 * n16) = minElated 10 15 := n16_arith_bundle.2.2

private lemma ten_le_n16 : 10 ≤ n16 := by
  have hex := n16_exact
  rw [minElated_ten_15] at hex
  have hpow : 10 ^ 5 ≤ 10 ^ n15 :=
    pow_le_pow_right₀ (by decide : 1 ≤ 10) (by have := ten_le_n15; omega)
  generalize 10 ^ n15 = P at hex hpow
  omega

/-- The smallest base-10 elated number of height $16$ is
$\varepsilon_{16} = 9189 \cdot 10^{n_{16}} - 1$. -/
theorem minElated_ten_16 : minElated 10 16 = 9189 * 10 ^ n16 - 1 := by
  have ⟨hpos_c, hne1_c⟩ := pos_and_ne_one_mul_pow_sub_one (p := 9189) (n := n16) (by decide)
  have hcand_E : E₂ 10 (9189 * 10 ^ n16 - 1) = minElated 10 15 := by
    rw [E₂_ten_mul_pow_sub_one_of_fuel (fuel := 4) (e := 1890) (d := 9) (by decide) (by decide)
      rfl rfl]
    have hex := n16_exact
    omega
  have hcand_ht : IsElatedHeight 10 (9189 * 10 ^ n16 - 1) 16 :=
    isElatedHeight_succ_iff.mpr ⟨hpos_c, hne1_c, by rw [hcand_E]; exact minElated_spec (by decide)⟩
  set x := minElated 10 16
  have hbas : IsBasic 10 x := isBasic_minElated_ten (by decide)
  have hht : IsElatedHeight 10 x 16 := minElated_spec (by decide)
  have hle : x ≤ 9189 * 10 ^ n16 - 1 := minElated_le (by decide) hcand_ht
  have hx0 : 0 < x := ((isElatedHeight_iff 10 x 16).mp hht).1
  have hEx_ht : IsElatedHeight 10 (E₂ 10 x) 15 := (isElatedHeight_succ_iff.mp hht).2.2
  have hex := n16_exact
  have hlen : (Nat.digits 10 x).length ≤ n16 + 4 := by
    refine (Nat.digits_length_le_iff (by decide) x).mpr ?_
    have hlt_pow : 9189 * 10 ^ n16 - 1 < 1 * 10 ^ (n16 + 4) :=
      mul_pow_sub_one_lt_mul_pow_add_four (by decide) (by decide)
    simpa using lt_of_le_of_lt hle hlt_pow
  have h15_ge : 7488 ≤ minElated 10 15 := by
    rw [minElated_ten_15]
    have h1 : 1 ≤ 10 ^ n15 := ten_pow_ge_one_15 n15
    generalize 10 ^ n15 = P at h1 ⊢
    omega
  have hlead_eq : leadingDigit 10 x = 9 := by
    have hlt10 : leadingDigit 10 x < 10 := leadingDigit_lt (by decide) hx0
    by_contra hne9
    have hle8 : leadingDigit 10 x ≤ 8 := by omega
    have hbd := E₂_ten_le_of_length_le hx0 hlen
    have hsub : n16 + 4 - 1 = n16 + 3 := by omega
    rw [hsub] at hbd
    have hsq : leadingDigit 10 x ^ 2 ≤ 64 := by nlinarith
    have hbd8 : E₂ 10 x ≤ 8 * (64 + (n16 + 3) * 81) := by nlinarith
    have hmin : minElated 10 15 ≤ E₂ 10 x := minElated_le (by decide) hEx_ht
    omega
  have hEx_le : E₂ 10 x ≤ 7489 * 10 ^ n15 - 1 + 1026 := by
    have hbd := E₂_ten_le_of_length_le hx0 hlen
    have hsub : n16 + 4 - 1 = n16 + 3 := by omega
    rw [hlead_eq, hsub] at hbd
    rw [minElated_ten_15] at hex
    linarith
  have hEx_lt : E₂ 10 x < 7 * 10 ^ (n15 + 4) := by
    have h1 : 1 ≤ 10 ^ n15 := ten_pow_ge_one_15 n15
    have hpow : 10 ^ (n15 + 4) = 10000 * 10 ^ n15 := by rw [pow_add]; ring
    rw [hpow]
    generalize 10 ^ n15 = P at hEx_le h1 ⊢
    omega
  have hdeq : DigitEquiv (E₂ 10 x) (7489 * 10 ^ n15 - 1) := by
    rcases exists_basic_digitEquiv_of_lt (k := 15) (d₀ := 7) (M := n15 + 4) (by decide)
      hEx_ht hEx_lt (fun y' hy'_bas hy'_ht hy'_lt => by
        have hy'_eq : y' = 7489 * 10 ^ n15 - 1 :=
          isBasic_height_15_lt_iff.mp ⟨hy'_bas, hy'_ht, hy'_lt⟩
        rw [hy'_eq]
        refine ⟨?_, ?_⟩
        · rw [leadingDigit_mul_pow_sub_one (b := 10) (by decide) (by decide), leadingDigit_def,
            ← digitsFuel_eq_digits (b := 10) (fuel := 4) (by decide) (by decide)]; rfl
        · rw [digits_length_mul_pow_sub_one (by decide),
            ← digitsFuel_eq_digits (b := 10) (fuel := 4) (by decide) (by decide)]
          have hln : (digitsFuel 10 4 (7489 - 1)).length = 4 := rfl
          rw [hln]) with
      ⟨y', hy'_bas, hy'_ht, hy'_lt, hy'_deq⟩
    rwa [isBasic_height_15_lt_iff.mp ⟨hy'_bas, hy'_ht, hy'_lt⟩] at hy'_deq
  have hEx_eq : E₂ 10 x = minElated 10 15 := by
    rw [minElated_ten_15]
    have hn15_ge := ten_le_n15
    have hC : 1026 < 8 * 10 ^ (n15 - 1) := by
      have hpow : 10 ^ 3 ≤ 10 ^ (n15 - 1) := pow_le_pow_right₀ (by decide) (by omega)
      generalize 10 ^ (n15 - 1) = P at hpow ⊢
      omega
    have h7489 : (7 * 1000 + 4 * 100 + 8 * 10 + 9 : ℕ) = 7489 := by decide
    rw [← h7489] at hdeq hEx_le ⊢
    exact eq_of_digitEquiv_four_prefix_nine_tail (d₀ := 7) (a := 4) (b := 8) (m := n15)
      (C := 1026) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      hC hdeq hEx_le
  have hn16_ge := ten_le_n16
  have hu₀ : 18899999 ∈ minPreimage 10 534 := by rw [minPreimage_ten_534]; simp
  have hu₀_len : (Nat.digits 10 18899999).length = 8 := by
    rw [← digitsFuel_eq_digits (b := 10) (fuel := 8) (by decide) (by decide)]; rfl
  rcases exists_mem_minPreimage_of_isBasic_E₂_eq hbas hlead_eq (by decide)
    (by rw [hEx_eq, ← hex]; ring : E₂ 10 x = 9 * (9 ^ 2 + (129 + 81 * n16)))
    (by omega) (by omega : (129 + 81 * n16 - 1) / 81 - 6 = n16 - 5)
    (by omega : 129 + 81 * n16 - 81 * (n16 - 5) = 534) hu₀ hu₀_len (by omega) with
    ⟨w, hw_mem, _, hx_eq⟩
  rw [minPreimage_ten_534] at hw_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_mem
  rcases hw_mem with rfl | rfl
  · rw [hx_eq]
    exact mul_pow_sub_five_eq (by omega) (by decide)
  · exfalso
    have hx_big : x = 9479 * 10 ^ n16 - 1 := by
      rw [hx_eq]
      exact mul_pow_sub_five_eq (by omega) (by decide)
    have h1 : 1 ≤ 10 ^ n16 := ten_pow_ge_one_15 n16
    rw [hx_big] at hle
    generalize 10 ^ n16 = P at hle h1
    omega

/-- Full characterization of the minimal base-10 elated number of height $16$. -/
theorem height16 :
    minElated 10 16 = 9189 * 10 ^ n16 - 1 ∧
      9 * (9 ^ 2 + 129 + 9 ^ 2 * n16) = minElated 10 15 :=
  ⟨minElated_ten_16, n16_exact⟩

end

end Papers.arxiv_2409_09863
