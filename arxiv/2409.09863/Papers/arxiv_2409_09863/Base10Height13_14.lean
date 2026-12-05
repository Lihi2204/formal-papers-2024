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

public import Papers.arxiv_2409_09863.Base10HeightTools

/-!
# Base-10 Minimal Elated Numbers of Heights 13 and 14

This module formalizes Theorems 20 and 21 of Section 5 of
Fox–Fox–Grundman–Lynn–Namoijam–Vanderschoot, *Elated Numbers* (`arXiv:2409.09863`), determining
the exact minimal base-10 elated numbers $\varepsilon_{13}$ and $\varepsilon_{14}$ together with
the complete lists of basic base-10 elated numbers of heights $13$ and $14$ below the
corresponding threshold powers of $10$.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Shared helpers for Section 5 height theorems -/

/-- Every minimal base-10 elated number of height $k \ge 11$ is $10$-basic. -/
lemma isBasic_minElated_ten {k : ℕ} (hk : 11 ≤ k) : IsBasic 10 (minElated 10 k) := by
  have hm_ht : IsElatedHeight 10 (minElated 10 k) k := minElated_spec (by omega)
  have hm_gt : 2187 < minElated 10 k := lt_of_isElatedHeight_gt_ten hk hm_ht
  have htail := minElated_tail_pos_and_pairwise (b := 10) (k := k) (by omega) (by omega)
  exact (isBasic_iff 10 _).mpr ⟨by omega, htail.1, htail.2⟩

private lemma append_nine_repunit_eq (w q : ℕ) :
    w * 10 ^ q + 9 * repunitShift 0 10 q = (w + 1) * 10 ^ q - 1 := by
  rw [show (9 : ℕ) = 10 - 1 by rfl, mul_repunitShift_zero_eq_pow_sub_one (b := 10) (by omega)]
  have h1 : 1 ≤ 10 ^ q := Nat.one_le_pow q 10 (by omega)
  have h2 : 1 ≤ (w + 1) * 10 ^ q := Nat.mul_pos (by omega) h1
  zify [h1, h2]; ring

private lemma digits_length_mul_pow_sub_one {p q : ℕ} (hp : 2 ≤ p) :
    (Nat.digits 10 (p * 10 ^ q - 1)).length = q + (Nat.digits 10 (p - 1)).length := by
  rw [digits_mul_pow_sub_one (b := 10) (by omega) hp, List.length_append, List.length_replicate]

/-- Fuel-based evaluation of $E_{2,10}(p \cdot 10^q - 1)$. -/
lemma E₂_ten_mul_pow_sub_one_of_fuel {fuel p q e d : ℕ}
    (hp2 : 2 ≤ p) (hp : p - 1 < 10 ^ fuel)
    (he : E₂Fuel 10 fuel (p - 1) = e)
    (hd : (digitsFuel 10 fuel (p - 1)).getLastD 0 = d) :
    E₂ 10 (p * 10 ^ q - 1) = e + d * (q * 81) := by
  rw [E₂_mul_pow_sub_one (b := 10) (by omega) hp2, ← E₂Fuel_eq (b := 10) (by omega) hp, he,
    leadingDigit_def, ← digitsFuel_eq_digits (b := 10) (by omega) hp, hd]
  rfl

/-- Fuel-based certification that $p \cdot 10^q - 1$ is $10$-basic. -/
lemma isBasic_ten_mul_pow_sub_one_of_fuel {fuel p q : ℕ}
    (hp : p - 1 < 10 ^ fuel) (hchk : isBasicFuel10 fuel (p - 1) = true) :
    IsBasic 10 (p * 10 ^ q - 1) :=
  isBasic_ten_mul_pow_sub_one (isBasicFuel10_sound hp hchk)

/-- Structural reduction of a $10$-basic preimage of $d(d^2 + a)$ via Corollary 18. -/
lemma exists_mem_minPreimage_of_isBasic_E₂_eq {x d a q a' u₀ K : ℕ}
    (hbas : IsBasic 10 x) (hlead : leadingDigit 10 x = d) (hd : 0 < d)
    (hEx : E₂ 10 x = d * (d ^ 2 + a)) (ha : 486 < a)
    (hq : (a - 1) / 81 - 6 = q) (ha' : a - 81 * q = a')
    (hu₀ : u₀ ∈ minPreimage 10 a') (hK : (Nat.digits 10 u₀).length = K)
    (hlen : (Nat.digits 10 x).length ≤ q + K + 1) :
    ∃ w ∈ minPreimage 10 a', (Nat.digits 10 w).length = K ∧
      x = (d * 10 ^ K + w + 1) * 10 ^ q - 1 := by
  rcases isBasic_ten_decomp hbas with
    ⟨x', L, _, hx'_fb, hx'_len, hx_len, hx_eq, hEx_x'⟩
  rw [hlead] at hx_eq hEx_x'
  have hSx' : S₂ 10 x' = a := by
    have hmul : d * (d ^ 2 + S₂ 10 x') = d * (d ^ 2 + a) := hEx_x'.symm.trans hEx
    have hadd := Nat.eq_of_mul_eq_mul_left hd hmul
    omega
  have hcor := minPreimage_ten_eq_append ha
  dsimp only at hcor
  rw [hq, ha'] at hcor
  set w₀ := u₀ * 10 ^ q + 9 * repunitShift 0 10 q
  have hw₀_mem : w₀ ∈ minPreimage 10 a := by rw [hcor]; exact ⟨u₀, hu₀, rfl⟩
  have hu₀_pos : 0 < u₀ := ((isFullyBasic_iff 10 u₀).mp ((mem_minPreimage_iff 10 a' u₀).mp hu₀).1).1
  have hw₀_len : (Nat.digits 10 w₀).length = q + K := by
    rw [show w₀ = (u₀ + 1) * 10 ^ q - 1 from append_nine_repunit_eq u₀ q,
      digits_length_mul_pow_sub_one (by omega), Nat.add_sub_cancel, hK]
  have hx'_mem : x' ∈ minPreimage 10 a :=
    mem_minPreimage_of_length_le hx'_fb hSx' hw₀_mem (by omega)
  rw [hcor] at hx'_mem
  rcases hx'_mem with ⟨w, hw_mem, hw_eq⟩
  have hw_len : (Nat.digits 10 w).length = K := by
    rcases (mem_minPreimage_iff 10 a' w).mp hw_mem with ⟨hw_fb, hw_S, hw_min⟩
    rcases (mem_minPreimage_iff 10 a' u₀).mp hu₀ with ⟨hu₀_fb, hu₀_S, hu₀_min⟩
    exact le_antisymm (by rw [← hK]; exact hw_min u₀ hu₀_fb hu₀_S)
      (by rw [← hK]; exact hu₀_min w hw_fb hw_S)
  have hw_pos : 0 < w := ((isFullyBasic_iff 10 w).mp ((mem_minPreimage_iff 10 a' w).mp hw_mem).1).1
  have hx'_sub : x' = (w + 1) * 10 ^ q - 1 := hw_eq.symm.trans (append_nine_repunit_eq w q)
  have hL_eq : L = q + K := by
    rw [← hx'_len, hx'_sub, digits_length_mul_pow_sub_one (by omega), Nat.add_sub_cancel, hw_len]
  refine ⟨w, hw_mem, hw_len, ?_⟩
  have h1 : 1 ≤ 10 ^ q := Nat.one_le_pow q 10 (by omega)
  have h2 : 1 ≤ (w + 1) * 10 ^ q := Nat.mul_pos (by omega) h1
  have h3 : 1 ≤ (d * 10 ^ K + w + 1) * 10 ^ q := Nat.mul_pos (by omega) h1
  rw [hx_eq, hL_eq, hx'_sub, pow_add]
  zify [h2, h3]; ring

private lemma ofDigits_reverse_append_local (u v : List ℕ) :
    Nat.ofDigits 10 (u ++ v).reverse =
      Nat.ofDigits 10 u.reverse * 10 ^ v.length + Nat.ofDigits 10 v.reverse := by
  rw [List.reverse_append]
  have aux : ∀ a b : List ℕ,
      Nat.ofDigits 10 (a ++ b) = Nat.ofDigits 10 a + 10 ^ a.length * Nat.ofDigits 10 b := by
    intro a; induction a with
    | nil => intro b; simp
    | cons c cs ih =>
      intro b; simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ']
      ring
  rw [aux, List.length_reverse]; ring

private lemma ofDigits_reverse_cons_local (d : ℕ) (tl : List ℕ) :
    Nat.ofDigits 10 (d :: tl).reverse = d * 10 ^ tl.length + Nat.ofDigits 10 tl.reverse := by
  simpa using ofDigits_reverse_append_local [d] tl

private lemma ten_pow_ge_one (q : ℕ) : 1 ≤ 10 ^ q :=
  Nat.one_le_pow q 10 (Nat.zero_lt_succ 9)

private lemma ten_pow_ge_ten {q : ℕ} (hq : 1 ≤ q) : 10 ≤ 10 ^ q := by
  have h := pow_le_pow_right₀ (by decide : 1 ≤ 10) hq
  simpa using h

private lemma ten_pow_split {a b c : ℕ} (h : c = a + b) : 10 ^ c = 10 ^ a * 10 ^ b := by
  rw [h, pow_add]

private lemma ten_pow_split_mul {k a b c : ℕ} (hk : 10 ^ a = k) (h : c = a + b) :
    10 ^ c = k * 10 ^ b := by
  rw [h, pow_add, hk]

private lemma mul_ten_pow_eq {m k a b c : ℕ} (hmk : m * 10 ^ a = k) (h : c = a + b) :
    m * 10 ^ c = k * 10 ^ b := by
  rw [h, pow_add, ← mul_assoc, hmk]

private lemma mul_pow_sub_one_congr {a b q : ℕ} (h : a = b) :
    a * 10 ^ q - 1 = b * 10 ^ q - 1 := by
  rw [h]

private lemma not_mul_pow_sub_one_le {a b q : ℕ} (hb : 1 ≤ b) (hab : b < a) :
    ¬ (a * 10 ^ q - 1 ≤ b * 10 ^ q - 1) := by
  have h1 : 1 ≤ 10 ^ q := ten_pow_ge_one q
  have hlt : b * 10 ^ q < a * 10 ^ q := Nat.mul_lt_mul_of_pos_right hab h1
  have hge : 1 ≤ b * 10 ^ q := Nat.mul_pos hb h1
  generalize a * 10 ^ q = A at hlt ⊢
  generalize b * 10 ^ q = B at hlt hge ⊢
  omega

private lemma reverse_eight_target (m : ℕ) :
    (8 :: 8 :: 8 :: (List.replicate m 9 ++ [6, 3, 8])).reverse =
      8 :: 3 :: 6 :: (List.replicate m 9 ++ [8, 8, 8]) := by
  simp [List.reverse_append, List.append_assoc]

private lemma reverse_cand_836889 (m : ℕ) :
    (List.replicate m 9 ++ [8, 8, 8, 6, 3, 8]).reverse =
      8 :: 3 :: 6 :: ([8, 8, 8] ++ List.replicate m 9) := by
  simp [List.reverse_append]

private lemma reverse_cand_8158 (m : ℕ) :
    (List.replicate m 9 ++ [7, 5, 1, 8]).reverse =
      8 :: ([1, 5, 7] ++ List.replicate m 9) := by
  simp [List.reverse_append]

/-! ### Theorem 20: Base-10 height 13 -/

private lemma digitEquiv_8999999888_8888999999 : DigitEquiv 8999999888 8888999999 := by
  have h1 : Nat.digits 10 8999999888 = [8, 8, 8, 9, 9, 9, 9, 9, 9, 8] := by
    rw [← digitsFuel_eq_digits (b := 10) (fuel := 10) (by decide) (by decide)]; rfl
  have h2 : Nat.digits 10 8888999999 = [9, 9, 9, 9, 9, 9, 8, 8, 8, 8] := by
    rw [← digitsFuel_eq_digits (b := 10) (fuel := 10) (by decide) (by decide)]; rfl
  refine (digitEquiv_iff 8999999888 8888999999).mpr ⟨by decide, by decide, ?_, ?_⟩
  · rw [leadingDigit_def, leadingDigit_def, h1, h2]; rfl
  · rw [h1, h2]
    exact (List.perm_append_comm (l₁ := [8, 8, 8]) (l₂ := [9, 9, 9, 9, 9, 9])).append_right [8]

private lemma isElatedHeight_ten_8999999888 : IsElatedHeight 10 8999999888 12 :=
  digitEquiv_8999999888_8888999999.isElatedHeight_iff.mpr isElatedHeight_ten_8888999999

private lemma height13_cand_ok {p : ℕ} (hp2 : 2 ≤ p) (hp_lt : p - 1 < 10 ^ 10)
    (hbas : isBasicFuel10 10 (p - 1) = true)
    (hE : E₂Fuel 10 10 (p - 1) = 5000)
    (hlead : (digitsFuel 10 10 (p - 1)).getLastD 0 = 8)
    (hpl : p < 80000000000) :
    IsBasic 10 (p * 10 ^ 13888881 - 1) ∧
      IsElatedHeight 10 (p * 10 ^ 13888881 - 1) 13 ∧
      p * 10 ^ 13888881 - 1 < 8 * 10 ^ 13888891 := by
  have hEx : E₂ 10 (p * 10 ^ 13888881 - 1) = 8999999888 := by
    rw [E₂_ten_mul_pow_sub_one_of_fuel hp2 hp_lt hE hlead]
  have hbas' : IsBasic 10 (p * 10 ^ 13888881 - 1) :=
    isBasic_ten_mul_pow_sub_one_of_fuel hp_lt hbas
  have hpow : 8 * 10 ^ 13888891 = 80000000000 * 10 ^ 13888881 :=
    mul_ten_pow_eq (a := 10) (b := 13888881) (by decide) (by decide)
  have h1 : 1 ≤ 10 ^ 13888881 := ten_pow_ge_one 13888881
  have h10 : 10 ≤ 10 ^ 13888881 := ten_pow_ge_ten (by decide)
  have hmul : 2 * 10 ≤ p * 10 ^ 13888881 := Nat.mul_le_mul hp2 h10
  have hlt : p * 10 ^ 13888881 < 80000000000 * 10 ^ 13888881 :=
    Nat.mul_lt_mul_of_pos_right hpl h1
  have hbound : p * 10 ^ 13888881 - 1 < 8 * 10 ^ 13888891 := by
    rw [hpow]
    exact lt_of_le_of_lt (Nat.sub_le _ 1) hlt
  have hpos : 0 < p * 10 ^ 13888881 - 1 :=
    Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) hmul)
  have hne1 : p * 10 ^ 13888881 - 1 ≠ 1 :=
    Nat.ne_of_gt (Nat.lt_sub_of_add_lt (lt_of_lt_of_le (by decide) hmul))
  exact ⟨hbas',
    isElatedHeight_succ_iff.mpr ⟨hpos, hne1, hEx ▸ isElatedHeight_ten_8999999888⟩, hbound⟩

private lemma eq_8158_form :
    8158 * 10 ^ 13888887 - 1 = 8158000000 * 10 ^ 13888881 - 1 := by
  rw [mul_ten_pow_eq (m := 8158) (k := 8158000000) (a := 6) (b := 13888881)
    (by decide) (by decide)]

/-- Classification of basic base-10 elated numbers of height $13$ below $8 \cdot 10^{13888891}$.
-/
theorem isBasic_height_13_lt_iff {x : ℕ} :
    (IsBasic 10 x ∧ IsElatedHeight 10 x 13 ∧ x < 8 * 10 ^ 13888891) ↔
      x = 8158 * 10 ^ 13888887 - 1 ∨
      x = 8368890000 * 10 ^ 13888881 - 1 ∨
      x = 8377800000 * 10 ^ 13888881 - 1 ∨
      x = 8556000000 * 10 ^ 13888881 - 1 ∨
      x = 8788888889 * 10 ^ 13888881 - 1 := by
  constructor
  · rintro ⟨hbas, hht, hlt⟩
    have hx0 : 0 < x := ((isElatedHeight_iff 10 x 13).mp hht).1
    have hEx_ht : IsElatedHeight 10 (E₂ 10 x) 12 := (isElatedHeight_succ_iff.mp hht).2.2
    have hlead8 : 8 ≤ leadingDigit 10 x := by
      by_contra hlt8
      have hbd := E₂_ten_le_of_leadingDigit_lt hx0 (by decide : 8 ≤ 9) hlt (Nat.lt_of_not_ge hlt8)
      have hmin : 8888999999 ≤ E₂ 10 x := by
        rw [← minElated_ten_12]; exact minElated_le (by decide) hEx_ht
      clear hlt
      omega
    have hlen : (Nat.digits 10 x).length ≤ 13888891 :=
      digits_length_le_of_leadingDigit_ge hx0 hlt hlead8
    clear hlt
    have hlead_lt10 : leadingDigit 10 x < 10 := leadingDigit_lt (by decide) hx0
    have hEx_lt : E₂ 10 x < 8 * 10 ^ 10 := by
      have hbd := E₂_ten_le_of_length_le hx0 hlen
      have hle9 : leadingDigit 10 x ≤ 9 := by omega
      have hsq : leadingDigit 10 x ^ 2 ≤ 81 := by nlinarith
      nlinarith
    have hdeq : DigitEquiv (E₂ 10 x) 8888999999 := by
      rcases exists_basic_digitEquiv_of_lt (k := 12) (d₀ := 8) (M := 10) (by decide) hEx_ht hEx_lt
        (fun y' hy'_bas hy'_ht hy'_lt => by
          have hy'_eq : y' = 8888999999 := isBasic_height_12_lt_iff.mp ⟨hy'_bas, hy'_ht, hy'_lt⟩
          subst hy'_eq
          have hdig : Nat.digits 10 8888999999 = [9, 9, 9, 9, 9, 9, 8, 8, 8, 8] := by
            rw [← digitsFuel_eq_digits (b := 10) (fuel := 10) (by decide) (by decide)]; rfl
          exact ⟨by rw [leadingDigit_def, hdig]; rfl, by rw [hdig]; rfl⟩) with
        ⟨y', hy'_bas, hy'_ht, hy'_lt, hy'_deq⟩
      rwa [isBasic_height_12_lt_iff.mp ⟨hy'_bas, hy'_ht, hy'_lt⟩] at hy'_deq
    have hlead_eq : leadingDigit 10 x = 8 := by
      by_contra hne8
      have hlead9 : leadingDigit 10 x = 9 := by omega
      have hdvd9 : 9 ∣ E₂ 10 x := ⟨S₂ 10 x, by rw [E₂_def, hlead9]⟩
      exact not_dvd_nine_of_digitEquiv hdeq (by decide) hdvd9
    have hEx_eq : E₂ 10 x = 8999999888 := by
      have hdig : Nat.digits 10 8888999999 = [9, 9, 9, 9, 9, 9, 8, 8, 8, 8] := by
        rw [← digitsFuel_eq_digits (b := 10) (fuel := 10) (by decide) (by decide)]; rfl
      have hBE_tail : (digitsBE 10 8888999999).tail = [8, 8, 8] ++ List.replicate 6 9 := by
        rw [digitsBE_def, hdig]; rfl
      have hEx_lead : leadingDigit 10 (E₂ 10 x) = 8 := by
        rw [((digitEquiv_iff _ _).mp hdeq).2.2.1, leadingDigit_def, hdig]; rfl
      have hEx_perm : (digitsBE 10 (E₂ 10 x)).tail.Perm ([8, 8, 8] ++ List.replicate 6 9) := by
        simpa [hBE_tail] using hdeq.digitsBE_tail_perm
      have hdvd8 : 8 ∣ E₂ 10 x := ⟨S₂ 10 x, by rw [E₂_def, hlead_eq]⟩
      have hval := digits_eq_of_perm_eight_nine_dvd_eight (E₂_pos hx0) hEx_lead hdvd8 hEx_perm
      simpa using hval
    have hu₀ : 157999999 ∈ minPreimage 10 561 := by rw [minPreimage_ten_561]; simp
    have hu₀_len : (Nat.digits 10 157999999).length = 9 := by
      rw [← digitsFuel_eq_digits (b := 10) (fuel := 9) (by decide) (by decide)]; rfl
    rcases exists_mem_minPreimage_of_isBasic_E₂_eq hbas hlead_eq (by decide)
      (by rw [hEx_eq]; decide : E₂ 10 x = 8 * (8 ^ 2 + 1124999922))
      (by decide) (by decide : (1124999922 - 1) / 81 - 6 = 13888881)
      (by decide : 1124999922 - 81 * 13888881 = 561) hu₀ hu₀_len (by omega) with
      ⟨w, hw_mem, _, hx_eq⟩
    rw [minPreimage_ten_561] at hw_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_mem
    rcases hw_mem with rfl | rfl | rfl | rfl | rfl
    · left; rw [hx_eq, eq_8158_form]; exact mul_pow_sub_one_congr (by decide)
    · right; left; rw [hx_eq]; exact mul_pow_sub_one_congr (by decide)
    · right; right; left; rw [hx_eq]; exact mul_pow_sub_one_congr (by decide)
    · right; right; right; left; rw [hx_eq]; exact mul_pow_sub_one_congr (by decide)
    · right; right; right; right; rw [hx_eq]; exact mul_pow_sub_one_congr (by decide)
  · intro hx
    rcases hx with h | h | h | h | h
    · rw [h, eq_8158_form]
      exact height13_cand_ok (by decide) (by decide) rfl rfl rfl (by decide)
    · rw [h]
      exact height13_cand_ok (by decide) (by decide) rfl rfl rfl (by decide)
    · rw [h]
      exact height13_cand_ok (by decide) (by decide) rfl rfl rfl (by decide)
    · rw [h]
      exact height13_cand_ok (by decide) (by decide) rfl rfl rfl (by decide)
    · rw [h]
      exact height13_cand_ok (by decide) (by decide) rfl rfl rfl (by decide)

/-- The smallest base-10 elated number of height $13$ is
$\varepsilon_{13} = 8158 \cdot 10^{13888887} - 1$. -/
theorem minElated_ten_13 : minElated 10 13 = 8158 * 10 ^ 13888887 - 1 := by
  have hcand := isBasic_height_13_lt_iff.mpr (Or.inl rfl)
  have hm_le : minElated 10 13 ≤ 8158 * 10 ^ 13888887 - 1 := minElated_le (by decide) hcand.2.1
  have hm_lt : minElated 10 13 < 8 * 10 ^ 13888891 := lt_of_le_of_lt hm_le hcand.2.2
  have hm_mem := isBasic_height_13_lt_iff.mp
    ⟨isBasic_minElated_ten (by decide), minElated_spec (by decide), hm_lt⟩
  rw [eq_8158_form] at hm_le
  rcases hm_mem with h | h | h | h | h
  · exact h
  all_goals
    rw [h] at hm_le
    exact absurd hm_le (not_mul_pow_sub_one_le (by decide) (by decide))

/-- Full characterization of base-10 elated height $13$ below $8 \cdot 10^{13888891}$. -/
theorem height13 :
    minElated 10 13 = 8158 * 10 ^ 13888887 - 1 ∧
      ∀ x : ℕ, (IsBasic 10 x ∧ IsElatedHeight 10 x 13 ∧ x < 8 * 10 ^ 13888891) ↔
        x = 8158 * 10 ^ 13888887 - 1 ∨
        x = 8368890000 * 10 ^ 13888881 - 1 ∨
        x = 8377800000 * 10 ^ 13888881 - 1 ∨
        x = 8556000000 * 10 ^ 13888881 - 1 ∨
        x = 8788888889 * 10 ^ 13888881 - 1 :=
  ⟨minElated_ten_13, fun _ => isBasic_height_13_lt_iff⟩

/-! ### Theorem 21: Base-10 height 14 -/

/-- Exponent $n_{14} = ((837 \cdot 10^{13888888} - 112)/8 - 8^2 - 138)/9^2$ of
$\varepsilon_{14} = 8579 \cdot 10^{n_{14}} - 1$. -/
noncomputable def n14 : ℕ := ((837 * 10 ^ 13888888 - 112) / 8 - 8 ^ 2 - 138) / 9 ^ 2

/-- Definitional unfolding of `n14`. -/
lemma n14_def : n14 = ((837 * 10 ^ 13888888 - 112) / 8 - 8 ^ 2 - 138) / 9 ^ 2 := by
  unfold n14; rfl

private lemma pow10_13888888_mod_944784 : 10 ^ 13888888 % 944784 = 711568 := by
  rw [← powModFuel_eq 24 10 13888888 944784 (by decide)]; rfl

private lemma n14_arith_bundle_of_mod {P : ℕ} (hmod : P % 944784 = 711568) :
    8 ∣ (837 * P - 112) ∧
    9 ^ 2 ∣ ((837 * P - 112) / 8 - 8 ^ 2 - 138) ∧
    8 * (8 ^ 2 + 138 + 9 ^ 2 * (((837 * P - 112) / 8 - 8 ^ 2 - 138) / 9 ^ 2)) = 837 * P - 112 ∧
    (((837 * P - 112) / 8 - 8 ^ 2 - 138) / 9 ^ 2) % 1458 = 566 := by
  set q := P / 944784
  have hdiv : P = 944784 * q + 711568 := by
    have := (Nat.div_add_mod P 944784).symm
    rwa [hmod] at this
  have hnum : 837 * P - 112 = 8 * (837 * 118098 * q + 74447788) := by
    rw [hdiv]; omega
  have hdvd8 : 8 ∣ (837 * P - 112) := ⟨837 * 118098 * q + 74447788, hnum⟩
  have hdiv8 : (837 * P - 112) / 8 = 837 * 118098 * q + 74447788 := by
    rw [hnum, Nat.mul_div_cancel_left _ (by decide)]
  have hsub : (837 * P - 112) / 8 - 8 ^ 2 - 138 = 9 ^ 2 * (837 * 1458 * q + 919106) := by
    rw [hdiv8]; omega
  have hdvd81 : 9 ^ 2 ∣ ((837 * P - 112) / 8 - 8 ^ 2 - 138) :=
    ⟨837 * 1458 * q + 919106, hsub⟩
  have hdiv81 : ((837 * P - 112) / 8 - 8 ^ 2 - 138) / 9 ^ 2 = 837 * 1458 * q + 919106 := by
    rw [hsub, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨hdvd8, hdvd81, ?_, ?_⟩
  · rw [hdiv81, hnum]; ring
  · rw [hdiv81]; omega

private lemma n14_arith_bundle :
    8 ∣ (837 * 10 ^ 13888888 - 112) ∧
    9 ^ 2 ∣ ((837 * 10 ^ 13888888 - 112) / 8 - 8 ^ 2 - 138) ∧
    8 * (8 ^ 2 + 138 + 9 ^ 2 * n14) = 837 * 10 ^ 13888888 - 112 ∧
    n14 % 1458 = 566 := by
  rw [n14_def]
  exact n14_arith_bundle_of_mod pow10_13888888_mod_944784

/-- Exact divisibility of the first numerator of $n_{14}$ by $8$. -/
theorem dvd_eight_n14_num : 8 ∣ (837 * 10 ^ 13888888 - 112) := n14_arith_bundle.1

/-- Exact divisibility of the second numerator of $n_{14}$ by $9^2$. -/
theorem dvd_81_n14_num : 9 ^ 2 ∣ ((837 * 10 ^ 13888888 - 112) / 8 - 8 ^ 2 - 138) :=
  n14_arith_bundle.2.1

/-- Exact integrality identity $8(8^2 + 138 + 9^2 n_{14}) = 837 \cdot 10^{13888888} - 112$. -/
theorem n14_exact : 8 * (8 ^ 2 + 138 + 9 ^ 2 * n14) = 837 * 10 ^ 13888888 - 112 :=
  n14_arith_bundle.2.2.1

/-- Modular residue $n_{14} \equiv 566 \pmod{1458}$, used for height $15$ and $16$. -/
lemma n14_mod_1458 : n14 % 1458 = 566 := n14_arith_bundle.2.2.2

private lemma ten_le_n14_of_eq {n P : ℕ}
    (hex : 8 * (8 ^ 2 + 138 + 9 ^ 2 * n) = 837 * P - 112) (hP : 10 ^ 6 ≤ P) : 10 ≤ n := by
  omega

/-- Lower bound $10 \le n_{14}$. -/
lemma ten_le_n14 : 10 ≤ n14 :=
  ten_le_n14_of_eq n14_exact (pow_le_pow_right₀ (by decide : 1 ≤ 10) (by decide : 6 ≤ 13888888))

private lemma eq_836889_form :
    8368890000 * 10 ^ 13888881 - 1 = 836889 * 10 ^ 13888885 - 1 := by
  rw [mul_ten_pow_eq (m := 836889) (k := 8368890000) (a := 4) (b := 13888881)
    (by decide) (by decide)]

private lemma digits_836889_gen (m : ℕ) :
    Nat.digits 10 (836889 * 10 ^ m - 1) = List.replicate m 9 ++ [8, 8, 8, 6, 3, 8] := by
  rw [digits_mul_pow_sub_one (b := 10) (by decide) (by decide)]
  have hd : Nat.digits 10 (836889 - 1) = [8, 8, 8, 6, 3, 8] := by
    rw [← digitsFuel_eq_digits (b := 10) (fuel := 6) (by decide) (by decide)]; rfl
  rw [hd]

private lemma digits_target14_gen (m : ℕ) :
    Nat.digits 10 (837 * 10 ^ (m + 3) - 112) =
      8 :: 8 :: 8 :: (List.replicate m 9 ++ [6, 3, 8]) := by
  have h1 : 1 ≤ 10 ^ m := ten_pow_ge_one m
  have hpow : 10 ^ (m + 3) = 1000 * 10 ^ m := by rw [pow_add]; ring
  have hdecomp : 837 * 10 ^ (m + 3) - 112 =
      8 + 10 * (8 + 10 * (8 + 10 * (837 * 10 ^ m - 1))) := by
    rw [hpow]; omega
  have hnz3 : 837 * 10 ^ m - 1 ≠ 0 := by omega
  have hnz2 : 8 + 10 * (837 * 10 ^ m - 1) ≠ 0 := by omega
  have hnz1 : 8 + 10 * (8 + 10 * (837 * 10 ^ m - 1)) ≠ 0 := by omega
  rw [hdecomp,
    Nat.digits_add 10 (by decide) 8 _ (by decide) (Or.inr hnz1),
    Nat.digits_add 10 (by decide) 8 _ (by decide) (Or.inr hnz2),
    Nat.digits_add 10 (by decide) 8 _ (by decide) (Or.inr hnz3),
    digits_mul_pow_sub_one (b := 10) (by decide) (by decide)]
  have hd : Nat.digits 10 (837 - 1) = [6, 3, 8] := by
    rw [← digitsFuel_eq_digits (b := 10) (fuel := 3) (by decide) (by decide)]; rfl
  rw [hd]

private lemma digitEquiv_target14_gen (m : ℕ) :
    DigitEquiv (837 * 10 ^ (m + 3) - 112) (836889 * 10 ^ m - 1) := by
  have h1 : 1 ≤ 10 ^ (m + 3) := ten_pow_ge_one (m + 3)
  have h2 : 1 ≤ 10 ^ m := ten_pow_ge_one m
  refine (digitEquiv_iff _ _).mpr ⟨by omega, by omega, ?_, ?_⟩
  · have hl1 : leadingDigit 10 (837 * 10 ^ (m + 3) - 112) = 8 := by
      rw [leadingDigit_eq_headD_digitsBE, digitsBE_def, digits_target14_gen, reverse_eight_target]
      rfl
    have hl2 : leadingDigit 10 (836889 * 10 ^ m - 1) = 8 := by
      rw [leadingDigit_eq_headD_digitsBE, digitsBE_def, digits_836889_gen, reverse_cand_836889]
      rfl
    rw [hl1, hl2]
  · rw [digits_target14_gen, digits_836889_gen]
    have hrew1 : 8 :: 8 :: 8 :: (List.replicate m 9 ++ [6, 3, 8]) =
        ([8, 8, 8] ++ List.replicate m 9) ++ [6, 3, 8] := by simp
    have hrew2 : List.replicate m 9 ++ [8, 8, 8, 6, 3, 8] =
        (List.replicate m 9 ++ [8, 8, 8]) ++ [6, 3, 8] := by simp
    rw [hrew1, hrew2]
    exact (List.perm_append_comm (l₁ := [8, 8, 8]) (l₂ := List.replicate m 9)).append_right
      [6, 3, 8]

private lemma digitEquiv_target14 :
    DigitEquiv (837 * 10 ^ 13888888 - 112) (8368890000 * 10 ^ 13888881 - 1) := by
  rw [eq_836889_form, show (13888888 : ℕ) = 13888885 + 3 by decide]
  exact digitEquiv_target14_gen 13888885

private lemma eq_target14_of_digitEquiv_dvd_eight_gen {m y : ℕ}
    (hdeq : DigitEquiv y (836889 * 10 ^ m - 1))
    (hdvd8 : 8 ∣ y) (hle : y ≤ 728 + 837 * 10 ^ (m + 3)) :
    y = 837 * 10 ^ (m + 3) - 112 := by
  have hy0 : 0 < y := ((digitEquiv_iff _ _).mp hdeq).1
  have hz_BE : digitsBE 10 (836889 * 10 ^ m - 1) =
      8 :: 3 :: 6 :: ([8, 8, 8] ++ List.replicate m 9) := by
    rw [digitsBE_def, digits_836889_gen, reverse_cand_836889]
  have hy_lead : leadingDigit 10 y = 8 := by
    rw [((digitEquiv_iff _ _).mp hdeq).2.2.1, leadingDigit_eq_headD_digitsBE, hz_BE]; rfl
  have hT_perm : (digitsBE 10 y).tail.Perm (3 :: 6 :: ([8, 8, 8] ++ List.replicate m 9)) := by
    have hp := hdeq.digitsBE_tail_perm
    rw [hz_BE] at hp
    exact hp
  have hy_BE : digitsBE 10 y = 8 :: (digitsBE 10 y).tail := by
    rw [← hy_lead, leadingDigit_eq_headD_digitsBE]
    cases h : digitsBE 10 y with
    | nil =>
      have hne : Nat.digits 10 y ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hy0)
      simp only [digitsBE_def, List.reverse_eq_nil_iff] at h
      exact absurd h hne
    | cons d ds => rfl
  have hy_of : Nat.ofDigits 10 ([8] ++ (digitsBE 10 y).tail).reverse = y := by
    rw [List.singleton_append, ← hy_BE, digitsBE_def, List.reverse_reverse, Nat.ofDigits_digits]
  have h1000 : 1000 ≤ 10 ^ (m + 3) :=
    pow_le_pow_right₀ (by decide : 1 ≤ 10) (by omega : 3 ≤ m + 3)
  have hlt1 : Nat.ofDigits 10 ([8] ++ (digitsBE 10 y).tail).reverse <
      (Nat.ofDigits 10 [8].reverse * 10 + (3 + 1)) *
        10 ^ (6 :: ([8, 8, 8] ++ List.replicate m 9)).length := by
    rw [hy_of]
    have hlen_eq : (6 :: ([8, 8, 8] ++ List.replicate m 9)).length = m + 4 := by
      simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
      omega
    have hof8 : Nat.ofDigits 10 [8].reverse = 8 := rfl
    have hpow : 10 ^ (m + 4) = 10 * 10 ^ (m + 3) := by
      rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]; ring
    rw [hlen_eq, hof8, hpow]
    omega
  rcases peel_head_of_perm_lt hT_perm (fun d hd => by
    simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | ((rfl | rfl | rfl) | ⟨_, rfl⟩) <;> omega) hlt1 with ⟨r1, hr1_eq, hr1_perm⟩
  cases r1 with
  | nil =>
    have hlen0 := hr1_perm.length_eq
    simp only [List.length_nil, List.length_cons, List.length_append,
      List.length_replicate] at hlen0
    omega
  | cons h rest =>
    have hlen_rest : rest.length = m + 3 := by
      have := hr1_perm.length_eq
      simp only [List.length_cons, List.length_append, List.length_replicate,
        List.length_nil] at this
      omega
    have hy_val : y = (83 * 10 + h) * 10 ^ (m + 3) + Nat.ofDigits 10 rest.reverse := by
      have hrew : [8, 3] ++ h :: rest = [8] ++ (digitsBE 10 y).tail := by rw [hr1_eq]; rfl
      rw [← hy_of, ← hrew, ofDigits_reverse_append_local [8, 3] (h :: rest),
        ofDigits_reverse_cons_local h rest]
      have hof83 : Nat.ofDigits 10 [8, 3].reverse = 83 := rfl
      rw [hof83, List.length_cons, hlen_rest, pow_succ']
      ring
    have hh6 : h = 6 := by
      have hmem := hr1_perm.subset (List.mem_cons_self ..)
      simp only [List.mem_cons, List.mem_append, List.mem_replicate,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | ((rfl | rfl | rfl) | ⟨_, rfl⟩)
      · rfl
      all_goals omega
    subst hh6
    have hrest_perm : rest.Perm ([8, 8, 8] ++ List.replicate m 9) :=
      (List.perm_cons 6).mp hr1_perm
    have hdvd_rest : 8 ∣ Nat.ofDigits 10 rest.reverse := by
      have hpow8 : 8 ∣ 10 ^ (m + 3) := by
        rw [pow_add]
        exact dvd_mul_of_dvd_right (by decide : 8 ∣ 10 ^ 3) _
      rcases hdvd8 with ⟨k, hk⟩
      rcases hpow8 with ⟨q, hq⟩
      refine ⟨k - 836 * q, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      rw [hq] at hy_val
      omega
    have hrest_eq := eq_replicate_nine_append_888_of_perm_dvd_eight hrest_perm hdvd_rest
    rw [hy_val, hrest_eq, ofDigits_reverse_append_local]
    have hrep : Nat.ofDigits 10 (List.replicate m 9).reverse = 10 ^ m - 1 := by
      rw [List.reverse_replicate, ← digits_pow_sub_one (b := 10) (by decide) m, Nat.ofDigits_digits]
    rw [hrep]
    have hpow : 10 ^ (m + 3) = 1000 * 10 ^ m := by rw [pow_add]; ring
    have h1 : 1 ≤ 10 ^ m := ten_pow_ge_one m
    have hlen888 : [8, 8, 8].length = 3 := rfl
    have hof888 : Nat.ofDigits 10 [8, 8, 8].reverse = 888 := rfl
    rw [hlen888, hof888, hpow]
    omega

private lemma eq_target14_of_digitEquiv_dvd_eight {y : ℕ}
    (hdeq : DigitEquiv y (8368890000 * 10 ^ 13888881 - 1))
    (hdvd8 : 8 ∣ y) (hle : y ≤ 728 + 837 * 10 ^ 13888888) :
    y = 837 * 10 ^ 13888888 - 112 := by
  rw [eq_836889_form] at hdeq
  rw [show (13888888 : ℕ) = 13888885 + 3 by decide] at hle ⊢
  exact eq_target14_of_digitEquiv_dvd_eight_gen hdeq hdvd8 hle

private lemma height14_lead8_contra {e n P : ℕ}
    (hex : 8 * (8 ^ 2 + 138 + 9 ^ 2 * n) = 837 * (10 * P) - 112)
    (hbd : e ≤ (8 - 1) * ((8 - 1) ^ 2 + (n + 4) * 81))
    (hmin : 8158 * P - 1 ≤ e) (hP : 10 ^ 2 ≤ P) : False := by
  omega

private lemma height14_Ex_lt_aux {e n P : ℕ}
    (hex : 8 * (8 ^ 2 + 138 + 9 ^ 2 * n) = 837 * P - 112)
    (hbd : e ≤ 9 * (81 + (n + 3) * 81)) (hP : 10 ^ 2 ≤ P) :
    e < 8 * (1000 * P) := by
  omega

private lemma height14_Ex_le_aux {e n P : ℕ}
    (hex : 8 * (8 ^ 2 + 138 + 9 ^ 2 * n) = 837 * P - 112)
    (hbd : e ≤ 8 * (8 ^ 2 + (n + 4 - 1) * 81)) :
    e ≤ 728 + 837 * P := by
  omega

private lemma height14_elim_cand_aux {e a P : ℕ} (ha : 8370000001 ≤ a) (hP : 1000 ≤ P)
    (hle1 : a * P - 1 ≤ e) (hle2 : e ≤ 728 + 837 * (10 ^ 7 * P)) : False := by
  have hmul : 8370000001 * P ≤ a * P := Nat.mul_le_mul_right P ha
  omega

private lemma pos_and_ne_one_of_mul_pow_sub_one {p n : ℕ} (hp : 3 ≤ p) :
    0 < p * 10 ^ n - 1 ∧ p * 10 ^ n - 1 ≠ 1 := by
  have h1 : 1 ≤ 10 ^ n := ten_pow_ge_one n
  have hmul : 3 * 1 ≤ p * 10 ^ n := Nat.mul_le_mul hp h1
  generalize p * 10 ^ n = X at hmul ⊢
  omega

private lemma height14_ge10_aux {e P : ℕ} (hP : 1 ≤ P) (hle : 8158 * P - 1 ≤ e) : 10 ≤ e := by
  omega

private lemma height14_E_eq_aux {n P : ℕ}
    (hex : 8 * (8 ^ 2 + 138 + 9 ^ 2 * n) = 837 * P - 112) :
    1616 + 8 * (n * 81) = 837 * P - 112 := by
  omega

private lemma height14_cand_lt_aux {n : ℕ} :
    8579 * 10 ^ n - 1 < 8 * 10 ^ (n + 4) := by
  have h1 : 1 ≤ 10 ^ n := ten_pow_ge_one n
  rw [pow_add]
  have hpow : 10 ^ 4 = 10000 := by decide
  rw [hpow]
  omega

private lemma height14_x_eq_aux {x n : ℕ} (hn : 10 ≤ n)
    (hx : x = (8 * 10 ^ 8 + 57899999 + 1) * 10 ^ (n - 5) - 1) :
    x = 8579 * 10 ^ n - 1 := by
  rw [hx]
  have hpow5 : 10 ^ n = 10 ^ 5 * 10 ^ (n - 5) := by
    rw [← pow_add, show 5 + (n - 5) = n by omega]
  rw [hpow5]
  ring_nf

/-- Classification of basic base-10 elated numbers of height $14$ below $8 \cdot 10^{n_{14}+4}$.
-/
theorem isBasic_height_14_lt_iff {x : ℕ} :
    (IsBasic 10 x ∧ IsElatedHeight 10 x 14 ∧ x < 8 * 10 ^ (n14 + 4)) ↔
      x = 8579 * 10 ^ n14 - 1 := by
  constructor
  · rintro ⟨hbas, hht, hlt⟩
    have hx0 : 0 < x := ((isElatedHeight_iff 10 x 14).mp hht).1
    have hEx_ht : IsElatedHeight 10 (E₂ 10 x) 13 := (isElatedHeight_succ_iff.mp hht).2.2
    have hn14_ge : 10 ≤ n14 := ten_le_n14
    have ha_gt : 486 < 138 + 81 * n14 := by omega
    have hq_eq : (138 + 81 * n14 - 1) / 81 - 6 = n14 - 5 := by omega
    have ha'_eq : 138 + 81 * n14 - 81 * (n14 - 5) = 543 := by omega
    have hlead8 : 8 ≤ leadingDigit 10 x := by
      by_contra hlt8
      have hbd := E₂_ten_le_of_leadingDigit_lt hx0 (by decide : 8 ≤ 9) hlt (Nat.lt_of_not_ge hlt8)
      have hmin : 8158 * 10 ^ 13888887 - 1 ≤ E₂ 10 x := by
        rw [← minElated_ten_13]; exact minElated_le (by decide) hEx_ht
      have hex := n14_exact
      rw [ten_pow_split_mul (k := 10) (a := 1) (b := 13888887) (by decide) (by decide)] at hex
      exact height14_lead8_contra hex hbd hmin
        (pow_le_pow_right₀ (by decide : 1 ≤ 10) (by decide : 2 ≤ 13888887))
    have hlen : (Nat.digits 10 x).length ≤ n14 + 4 :=
      digits_length_le_of_leadingDigit_ge hx0 hlt hlead8
    have hlen_sub : (Nat.digits 10 x).length ≤ n14 - 5 + 8 + 1 := by omega
    have hlead_lt10 : leadingDigit 10 x < 10 := leadingDigit_lt (by decide) hx0
    have hEx_lt : E₂ 10 x < 8 * 10 ^ 13888891 := by
      have hbd := E₂_ten_le_of_length_le hx0 hlen
      have hsub : n14 + 4 - 1 = n14 + 3 := by omega
      rw [hsub] at hbd
      have hle9 : leadingDigit 10 x ≤ 9 := by omega
      have hsq : leadingDigit 10 x ^ 2 ≤ 81 := by nlinarith
      have hbd9 : E₂ 10 x ≤ 9 * (81 + (n14 + 3) * 81) := by nlinarith
      rw [ten_pow_split_mul (k := 1000) (a := 3) (b := 13888888) (by decide) (by decide)]
      exact height14_Ex_lt_aux n14_exact hbd9
        (pow_le_pow_right₀ (by decide : 1 ≤ 10) (by decide : 2 ≤ 13888888))
    have hbasic13 : ∀ y', IsBasic 10 y' → IsElatedHeight 10 y' 13 → y' < 8 * 10 ^ 13888891 →
        leadingDigit 10 y' = 8 ∧ (Nat.digits 10 y').length = 13888891 := by
      intro y' hy'_bas hy'_ht hy'_lt
      have hmem := isBasic_height_13_lt_iff.mp ⟨hy'_bas, hy'_ht, hy'_lt⟩
      have haux : ∀ p : ℕ, 2 ≤ p → p - 1 < 10 ^ 10 →
          (digitsFuel 10 10 (p - 1)).getLastD 0 = 8 →
          (digitsFuel 10 10 (p - 1)).length = 10 →
          leadingDigit 10 (p * 10 ^ 13888881 - 1) = 8 ∧
            (Nat.digits 10 (p * 10 ^ 13888881 - 1)).length = 13888891 := by
        intro p hp2 hplt hld hln
        refine ⟨?_, ?_⟩
        · rw [leadingDigit_mul_pow_sub_one (b := 10) (by decide) hp2, leadingDigit_def,
            ← digitsFuel_eq_digits (b := 10) (by decide) hplt, hld]
        · rw [digits_length_mul_pow_sub_one hp2,
            ← digitsFuel_eq_digits (b := 10) (by decide) hplt, hln]
      rcases hmem with h | h | h | h | h
      · rw [h, eq_8158_form]; exact haux _ (by decide) (by decide) rfl rfl
      · rw [h]; exact haux _ (by decide) (by decide) rfl rfl
      · rw [h]; exact haux _ (by decide) (by decide) rfl rfl
      · rw [h]; exact haux _ (by decide) (by decide) rfl rfl
      · rw [h]; exact haux _ (by decide) (by decide) rfl rfl
    rcases exists_basic_digitEquiv_of_lt (k := 13) (d₀ := 8) (M := 13888891) (by decide)
      hEx_ht hEx_lt hbasic13 with ⟨y', hy'_bas, hy'_ht, hy'_lt, hdeq⟩
    have hy'_mem := isBasic_height_13_lt_iff.mp ⟨hy'_bas, hy'_ht, hy'_lt⟩
    have hlead_eq : leadingDigit 10 x = 8 := by
      by_contra hne8
      have hlead9 : leadingDigit 10 x = 9 := by
        clear hEx_lt hbasic13 hy'_lt hy'_mem
        omega
      have hdvd9 : 9 ∣ E₂ 10 x := ⟨S₂ 10 x, by rw [E₂_def, hlead9]⟩
      have hmod9 : y' % 9 ≠ 0 := by
        rcases hy'_mem with h | h | h | h | h <;>
          rw [h, mod_nine_mul_pow_sub_one (by decide)] <;> decide
      exact not_dvd_nine_of_digitEquiv hdeq hmod9 hdvd9
    have hEx_le : E₂ 10 x ≤ 728 + 837 * 10 ^ 13888888 := by
      have hbd := E₂_ten_le_of_length_le hx0 hlen
      rw [hlead_eq] at hbd
      exact height14_Ex_le_aux n14_exact hbd
    have hdvd8 : 8 ∣ E₂ 10 x := ⟨S₂ 10 x, by rw [E₂_def, hlead_eq]⟩
    have hpow7 : 10 ^ 13888888 = 10 ^ 7 * 10 ^ 13888881 :=
      ten_pow_split (a := 7) (b := 13888881) (by decide)
    have h1000_81 : 1000 ≤ 10 ^ 13888881 :=
      pow_le_pow_right₀ (by decide : 1 ≤ 10) (by decide : 3 ≤ 13888881)
    have hy'_eq : y' = 8368890000 * 10 ^ 13888881 - 1 := by
      rcases hy'_mem with h | h | h | h | h
      · exfalso
        rw [h] at hdeq
        have hdig : Nat.digits 10 (8158 * 10 ^ 13888887 - 1) =
            List.replicate 13888887 9 ++ [7, 5, 1, 8] := by
          rw [digits_mul_pow_sub_one (b := 10) (by decide) (by decide)]
          have hd : Nat.digits 10 (8158 - 1) = [7, 5, 1, 8] := by
            rw [← digitsFuel_eq_digits (b := 10) (fuel := 4) (by decide) (by decide)]; rfl
          rw [hd]
        have hBE_tail : (digitsBE 10 (8158 * 10 ^ 13888887 - 1)).tail =
            [1, 5, 7] ++ List.replicate 13888887 9 := by
          rw [digitsBE_def, hdig, reverse_cand_8158]; rfl
        have hodd : ∀ d ∈ (digitsBE 10 (E₂ 10 x)).tail, d % 2 = 1 := by
          intro d hd
          have hm := hdeq.digitsBE_tail_perm.subset hd
          rw [hBE_tail] at hm
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate] at hm
          rcases hm with (rfl | rfl | rfl) | ⟨_, rfl⟩ <;> decide
        have hge10 : 10 ≤ E₂ 10 x :=
          height14_ge10_aux (ten_pow_ge_one 13888887) (le_of_digitEquiv_isBasic hdeq (h ▸ hy'_bas))
        exact not_dvd_eight_of_tail_odd hge10 hodd hdvd8
      · exact h
      all_goals
        exfalso
        have hle_y' := le_of_digitEquiv_isBasic hdeq hy'_bas
        rw [h] at hle_y'
        rw [hpow7] at hEx_le
        exact height14_elim_cand_aux (by decide) h1000_81 hle_y' hEx_le
    rw [hy'_eq] at hdeq
    have hEx_eq : E₂ 10 x = 837 * 10 ^ 13888888 - 112 :=
      eq_target14_of_digitEquiv_dvd_eight hdeq hdvd8 hEx_le
    have hEx_form : E₂ 10 x = 8 * (8 ^ 2 + (138 + 81 * n14)) := by
      rw [hEx_eq, ← n14_exact]; ring
    have hu₀ : 57899999 ∈ minPreimage 10 543 := by rw [minPreimage_ten_543]; simp
    have hu₀_len : (Nat.digits 10 57899999).length = 8 := by
      rw [← digitsFuel_eq_digits (b := 10) (fuel := 8) (by decide) (by decide)]; rfl
    rcases exists_mem_minPreimage_of_isBasic_E₂_eq hbas hlead_eq (by decide)
      hEx_form ha_gt hq_eq ha'_eq hu₀ hu₀_len hlen_sub with ⟨w, hw_mem, _, hx_eq⟩
    rw [minPreimage_ten_543, Set.mem_singleton_iff] at hw_mem
    subst hw_mem
    exact height14_x_eq_aux hn14_ge hx_eq
  · intro hx
    rw [hx]
    have ⟨hpos, hne1⟩ := pos_and_ne_one_of_mul_pow_sub_one (p := 8579) (n := n14) (by decide)
    have hE : E₂ 10 (8579 * 10 ^ n14 - 1) = 837 * 10 ^ 13888888 - 112 := by
      rw [E₂_ten_mul_pow_sub_one_of_fuel (fuel := 4) (e := 1616) (d := 8) (by decide) (by decide)
        rfl rfl]
      exact height14_E_eq_aux n14_exact
    have hht13 : IsElatedHeight 10 (837 * 10 ^ 13888888 - 112) 13 :=
      digitEquiv_target14.isElatedHeight_iff.mpr
        (isBasic_height_13_lt_iff.mpr (Or.inr (Or.inl rfl))).2.1
    exact ⟨isBasic_ten_mul_pow_sub_one_of_fuel (fuel := 4) (by decide) rfl,
      isElatedHeight_succ_iff.mpr ⟨hpos, hne1, by rw [hE]; exact hht13⟩, height14_cand_lt_aux⟩

/-- The smallest base-10 elated number of height $14$ is
$\varepsilon_{14} = 8579 \cdot 10^{n_{14}} - 1$. -/
theorem minElated_ten_14 : minElated 10 14 = 8579 * 10 ^ n14 - 1 := by
  have hcand := isBasic_height_14_lt_iff.mpr rfl
  have hm_le : minElated 10 14 ≤ 8579 * 10 ^ n14 - 1 := minElated_le (by omega) hcand.2.1
  have hm_lt : minElated 10 14 < 8 * 10 ^ (n14 + 4) := lt_of_le_of_lt hm_le hcand.2.2
  exact isBasic_height_14_lt_iff.mp
    ⟨isBasic_minElated_ten (by omega), minElated_spec (by omega), hm_lt⟩

/-- Full characterization of base-10 elated height $14$ below $8 \cdot 10^{n_{14}+4}$. -/
theorem height14 :
    minElated 10 14 = 8579 * 10 ^ n14 - 1 ∧
      8 * (8 ^ 2 + 138 + 9 ^ 2 * n14) = 837 * 10 ^ 13888888 - 112 ∧
      ∀ x : ℕ, (IsBasic 10 x ∧ IsElatedHeight 10 x 14 ∧ x < 8 * 10 ^ (n14 + 4)) ↔
        x = 8579 * 10 ^ n14 - 1 :=
  ⟨minElated_ten_14, n14_exact, fun _ => isBasic_height_14_lt_iff⟩

end

end Papers.arxiv_2409_09863
