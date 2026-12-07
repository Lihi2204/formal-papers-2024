module

/- Source paper attribution (adapted work):
   Adapted from: Hongnan Chen, Fenglin Huang, Sihui Zhang, "On the length of an
   arithmetic progression of the form 3^x+2^y", arXiv:2401.14125v1 (2024-01-25),
   https://arxiv.org/abs/2401.14125v1. Copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2401_14125.Basic

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Divisibility and Step Bounds for Length-7 Progressions

Divisibility (`2 ∣ d`, `3 ∣ d`, `6 ∣ d`), parity (`Odd (a + i * d)`, `1 ≤ y`), and lower
bounds (`6 ≤ d`, `39 ≤ a + 6 * d`, `3 ≤ Nat.log 3 (a + 6 * d)`, and `500 ≤ d` when
`9 ≤ Nat.log 3 (a + 6 * d)`) for any strictly increasing arithmetic progression of length `7`
whose terms have the form `3 ^ x + 2 ^ y`.

## Main declarations

* `Papers.arxiv_2401_14125.two_dvd_of_ap7`: any length-7 arithmetic progression in `3 ^ x + 2 ^ y`
  has even common difference `2 ∣ d`.
* `Papers.arxiv_2401_14125.one_le_two_exp_of_ap7`, `Papers.arxiv_2401_14125.odd_of_ap7`: every term
  in a length-7 arithmetic progression of the form `3 ^ x + 2 ^ y` has positive `2`-exponent
  (`1 ≤ y`) and is odd.
* `Papers.arxiv_2401_14125.three_dvd_of_ap7`: any length-7 arithmetic progression in
  `3 ^ x + 2 ^ y` has common difference divisible by `3`.
* `Papers.arxiv_2401_14125.six_dvd_of_ap7`, `Papers.arxiv_2401_14125.six_le_of_ap7`,
  `Papers.arxiv_2401_14125.thirtyNine_le_a1_of_ap7`,
  `Papers.arxiv_2401_14125.three_le_log_three_of_ap7`: immediate corollaries `6 ∣ d`, `6 ≤ d`,
  `39 ≤ a + 6 * d`, and `3 ≤ Nat.log 3 (a + 6 * d)`.
* `Papers.arxiv_2401_14125.five_hundred_le_of_ap7`: when `9 ≤ Nat.log 3 (a + 6 * d)`, the common
  difference satisfies `500 ≤ d`.

## Source correspondence

* `On-the-length-of-an-arithmetic-progression.tex`
  (`arXiv:2401.14125v1`), Section 2.1:
  * Lemma 2.1: `Papers.arxiv_2401_14125.five_hundred_le_of_ap7`.
  * Lemma 2.2: `Papers.arxiv_2401_14125.two_dvd_of_ap7`.
  * Remark 2.3: `Papers.arxiv_2401_14125.one_le_two_exp_of_ap7`,
    `Papers.arxiv_2401_14125.odd_of_ap7`.
  * Lemma 2.4: `Papers.arxiv_2401_14125.three_dvd_of_ap7`, together with corollaries
    `Papers.arxiv_2401_14125.six_dvd_of_ap7`, `Papers.arxiv_2401_14125.six_le_of_ap7`,
    `Papers.arxiv_2401_14125.thirtyNine_le_a1_of_ap7`, and
    `Papers.arxiv_2401_14125.three_le_log_three_of_ap7`.
-/

public section

namespace Papers.arxiv_2401_14125

/-! ### Private helper lemmas -/

private lemma false_of_three_even_ap {b step : ℕ} (hstep : 0 < step)
    (h0 : IsThreePowAddTwoPow b)
    (h1 : IsThreePowAddTwoPow (b + step))
    (h2 : IsThreePowAddTwoPow (b + 2 * step))
    (he0 : Even b) (he1 : Even (b + step)) (he2 : Even (b + 2 * step)) : False := by
  rcases isThreePowAddTwoPow_iff.mp h0 with ⟨s₃, y₃, hb0⟩
  rcases isThreePowAddTwoPow_iff.mp h1 with ⟨s₂, y₂, hb1⟩
  rcases isThreePowAddTwoPow_iff.mp h2 with ⟨s₁, y₁, hb2⟩
  have eq_zero_of_even : ∀ {x y k : ℕ}, k = 3 ^ x + 2 ^ y → Even k → y = 0 := by
    intro x y k hk hev
    by_contra hy
    have hodd : Odd (3 ^ x + 2 ^ y) :=
      odd_three_pow_add_two_pow_iff.mpr (Nat.pos_of_ne_zero hy)
    rw [← hk] at hodd
    exact (Nat.not_odd_iff_even.mpr hev) hodd
  have hy₃ : y₃ = 0 := eq_zero_of_even hb0 he0
  have hy₂ : y₂ = 0 := eq_zero_of_even hb1 he1
  have hy₁ : y₁ = 0 := eq_zero_of_even hb2 he2
  subst hy₃ hy₂ hy₁
  have hlt2 : 3 ^ s₂ < 3 ^ s₁ := by omega
  have hs : s₂ < s₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt2
  have hpow : 3 * 3 ^ s₂ ≤ 3 ^ s₁ := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0 < 3) hs
  have h3pos : 1 ≤ 3 ^ s₃ := Nat.one_le_pow _ _ (by decide)
  omega

private lemma two_pow_mod_three (e : ℕ) :
    2 ^ e % 3 = if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one e with he | he <;> simp [he, Nat.add_mod]

private lemma padicValNat_le_of_dvd {p d M : ℕ} (hp : 1 < p) (hM : 0 < M)
    (hdM : d ∣ M) : padicValNat p d ≤ padicValNat p M := by
  have hd0 : d ≠ 0 := by
    intro h0
    subst h0
    rw [zero_dvd_iff] at hdM
    omega
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
    ← Nat.pow_dvd_iff_le_multiplicity hp.ne' hM.ne']
  exact (pow_multiplicity_dvd p d).trans hdM

private lemma padicValNat_prime_pow_sub {p a b : ℕ} (hp : p.Prime) (hab : b < a) :
    padicValNat p (p ^ a - p ^ b) = b := by
  have hsub : p ^ a - p ^ b = p ^ b * (p ^ (a - b) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_add, Nat.add_sub_cancel' hab.le]
  have hpos : 0 < a - b := Nat.sub_pos_of_lt hab
  have hpow_ge : p ≤ p ^ (a - b) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hpos
  have hne : p ^ (a - b) - 1 ≠ 0 := by
    have hp2 := hp.two_le
    omega
  have hndvd : ¬ p ∣ p ^ (a - b) - 1 := by
    intro hdvd
    have hdvd_pow : p ∣ p ^ (a - b) := dvd_pow_self p hpos.ne'
    have h1 : p ∣ 1 := by
      have hsub1 : p ^ (a - b) - (p ^ (a - b) - 1) = 1 := by omega
      rw [← hsub1]
      exact Nat.dvd_sub hdvd_pow hdvd
    exact hp.not_dvd_one h1
  rw [hsub, Nat.padicValNat_def, multiplicity_base_pow_mul hp.one_lt hne b,
    multiplicity_eq_zero_of_not_dvd hndvd, Nat.zero_add]

private lemma prime_pow_mul_dvd_of_dvd_of_le_padicValNat {p c d M : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hM : 0 < M) (hdM : d ∣ M)
    (hval : padicValNat p d + c ≤ padicValNat p M) :
    p ^ c * d ∣ M := by
  let q := d.divMaxPow p
  have hpq : p ^ multiplicity p d * q = d := Nat.pow_multiplicity_mul_divMaxPow p d
  have hnq : ¬ p ∣ q := Nat.not_dvd_divMaxPow hp.one_lt hd.ne'
  have hqM : q ∣ M := (Dvd.intro_left (p ^ multiplicity p d) hpq).trans hdM
  have hpM : p ^ (multiplicity p d + c) ∣ M := by
    rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one hM.ne']
    simpa only [Nat.padicValNat_def] using hval
  have hcop : Nat.Coprime (p ^ (multiplicity p d + c)) q :=
    (hp.coprime_iff_not_dvd.mpr hnq).pow_left _
  have hmul : p ^ (multiplicity p d + c) * q ∣ M :=
    hcop.mul_dvd_of_dvd_of_dvd hpM hqM
  have hrew : p ^ (multiplicity p d + c) * q = p ^ c * d := by
    rw [Nat.add_comm, pow_add, mul_assoc, hpq]
  rwa [← hrew]

private lemma exists_min_of_card_pos {S : Finset ℕ} (hS : 0 < S.card) :
    ∃ a ∈ S, ∀ x ∈ S, a ≤ x := by
  classical
  have hex : ∃ x, x ∈ S := Finset.card_pos.mp hS
  exact ⟨Nat.find hex, Nat.find_spec hex, fun x hx ↦ Nat.find_min' hex hx⟩

private lemma exists_four_strict_of_four_le_card {S : Finset ℕ} (hS : 4 ≤ S.card) :
    ∃ i₄ i₃ i₂ i₁ : ℕ, i₄ < i₃ ∧ i₃ < i₂ ∧ i₂ < i₁ ∧
      i₄ ∈ S ∧ i₃ ∈ S ∧ i₂ ∈ S ∧ i₁ ∈ S := by
  classical
  obtain ⟨i₄, hi₄, hmin₄⟩ := exists_min_of_card_pos (by omega : 0 < S.card)
  have hS3 : 3 ≤ (S.erase i₄).card := by rw [Finset.card_erase_of_mem hi₄]; omega
  obtain ⟨i₃, hi₃, hmin₃⟩ := exists_min_of_card_pos (by omega : 0 < (S.erase i₄).card)
  have hS2 : 2 ≤ ((S.erase i₄).erase i₃).card := by rw [Finset.card_erase_of_mem hi₃]; omega
  obtain ⟨i₂, hi₂, hmin₂⟩ := exists_min_of_card_pos (by omega : 0 < ((S.erase i₄).erase i₃).card)
  have hS1 : 1 ≤ (((S.erase i₄).erase i₃).erase i₂).card := by
    rw [Finset.card_erase_of_mem hi₂]; omega
  obtain ⟨i₁, hi₁, _⟩ :=
    exists_min_of_card_pos (by omega : 0 < (((S.erase i₄).erase i₃).erase i₂).card)
  have hi₃S : i₃ ∈ S := Finset.mem_of_mem_erase hi₃
  have hi₂_er : i₂ ∈ S.erase i₄ := Finset.mem_of_mem_erase hi₂
  have hi₂S : i₂ ∈ S := Finset.mem_of_mem_erase hi₂_er
  have hi₁_er2 : i₁ ∈ (S.erase i₄).erase i₃ := Finset.mem_of_mem_erase hi₁
  have hi₁_er1 : i₁ ∈ S.erase i₄ := Finset.mem_of_mem_erase hi₁_er2
  have hi₁S : i₁ ∈ S := Finset.mem_of_mem_erase hi₁_er1
  refine ⟨i₄, i₃, i₂, i₁, ?_, ?_, ?_, hi₄, hi₃S, hi₂S, hi₁S⟩
  · exact lt_of_le_of_ne (hmin₄ i₃ hi₃S) (Finset.ne_of_mem_erase hi₃).symm
  · exact lt_of_le_of_ne (hmin₃ i₂ hi₂_er) (Finset.ne_of_mem_erase hi₂).symm
  · exact lt_of_le_of_ne (hmin₂ i₁ hi₁_er2) (Finset.ne_of_mem_erase hi₁).symm

/-! ### Divisibility by `2`, parity, and divisibility by `3` -/

/-- Any strictly increasing arithmetic progression of length `7` whose terms have the form
`3 ^ x + 2 ^ y` has an even common difference `2 ∣ d`. -/
theorem two_dvd_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d)) : 2 ∣ d := by
  by_contra hd2
  have hdodd : Odd d := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hd2)
  have h2d : 0 < 2 * d := by omega
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · have h0 : IsThreePowAddTwoPow a := by simpa only [zero_mul, add_zero] using hap 0 (by decide)
    have h2 : IsThreePowAddTwoPow (a + 2 * d) := hap 2 (by decide)
    have h4 : IsThreePowAddTwoPow (a + 2 * (2 * d)) := by
      have heq : a + 2 * (2 * d) = a + 4 * d := by ring
      rw [heq]
      exact hap 4 (by decide)
    have he2 : Even (a + 2 * d) := ha_even.add (even_two_mul d)
    have he4 : Even (a + 2 * (2 * d)) := ha_even.add (even_two_mul (2 * d))
    exact false_of_three_even_ap h2d h0 h2 h4 ha_even he2 he4
  · have h1 : IsThreePowAddTwoPow (a + d) := by
      simpa only [one_mul] using hap 1 (by decide)
    have h3 : IsThreePowAddTwoPow ((a + d) + 2 * d) := by
      have heq : (a + d) + 2 * d = a + 3 * d := by ring
      rw [heq]
      exact hap 3 (by decide)
    have h5 : IsThreePowAddTwoPow ((a + d) + 2 * (2 * d)) := by
      have heq : (a + d) + 2 * (2 * d) = a + 5 * d := by ring
      rw [heq]
      exact hap 5 (by decide)
    have he1 : Even (a + d) := ha_odd.add_odd hdodd
    have he3 : Even ((a + d) + 2 * d) := he1.add (even_two_mul d)
    have he5 : Even ((a + d) + 2 * (2 * d)) := he1.add (even_two_mul (2 * d))
    exact false_of_three_even_ap h2d h1 h3 h5 he1 he3 he5

/-- In any strictly increasing arithmetic progression of length `7` whose terms have the form
`3 ^ x + 2 ^ y`, every representation `a + i * d = 3 ^ x + 2 ^ y` (`i < 7`) satisfies `1 ≤ y`. -/
theorem one_le_two_exp_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    {i : ℕ} (hi : i < 7) {x y : ℕ} (hxy : a + i * d = 3 ^ x + 2 ^ y) : 1 ≤ y := by
  by_contra hy0
  have hy : y = 0 := Nat.eq_zero_of_not_pos hy0
  subst hy
  have hodd3 : Odd (3 ^ x) := (by decide : Odd (3 : ℕ)).pow
  have hevi : Even (a + i * d) := by
    rw [hxy]
    simpa only [pow_zero] using hodd3.add_odd (by decide : Odd (1 : ℕ))
  have hdeven : Even d := even_iff_two_dvd.mpr (two_dvd_of_ap7 hd hap)
  by_cases hi4 : i ≤ 4
  · have h0 : IsThreePowAddTwoPow (a + i * d) := hap i hi
    have h1 : IsThreePowAddTwoPow ((a + i * d) + d) := by
      have heq : (a + i * d) + d = a + (i + 1) * d := by ring
      rw [heq]
      exact hap (i + 1) (by omega)
    have h2 : IsThreePowAddTwoPow ((a + i * d) + 2 * d) := by
      have heq : (a + i * d) + 2 * d = a + (i + 2) * d := by ring
      rw [heq]
      exact hap (i + 2) (by omega)
    exact false_of_three_even_ap hd h0 h1 h2 hevi (hevi.add hdeven) (hevi.add (even_two_mul d))
  · have heq2 : (a + (i - 2) * d) + 2 * d = a + i * d := by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hev_m2 : Even (a + (i - 2) * d) := by
      rw [← heq2] at hevi
      exact (Nat.even_add.mp hevi).mpr (even_two_mul d)
    have h0 : IsThreePowAddTwoPow (a + (i - 2) * d) := hap (i - 2) (by omega)
    have h1 : IsThreePowAddTwoPow ((a + (i - 2) * d) + d) := by
      have hmul : (i - 2) * d + d = (i - 1) * d := by
        rw [← Nat.succ_mul]
        exact congrArg (· * d) (by omega)
      rw [Nat.add_assoc, hmul]
      exact hap (i - 1) (by omega)
    have h2 : IsThreePowAddTwoPow ((a + (i - 2) * d) + 2 * d) := by
      rw [heq2]
      exact hap i hi
    exact false_of_three_even_ap hd h0 h1 h2 hev_m2 (hev_m2.add hdeven)
      (hev_m2.add (even_two_mul d))

/-- Every term of a strictly increasing arithmetic progression of length `7` in `3 ^ x + 2 ^ y`
is odd. -/
theorem odd_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    {i : ℕ} (hi : i < 7) : Odd (a + i * d) := by
  rcases isThreePowAddTwoPow_iff.mp (hap i hi) with ⟨x, y, hxy⟩
  rw [hxy]
  exact odd_three_pow_add_two_pow_iff.mpr (one_le_two_exp_of_ap7 hd hap hi hxy)

/-- Any strictly increasing arithmetic progression of length `7` whose terms have the form
`3 ^ x + 2 ^ y` has common difference divisible by `3`. -/
theorem three_dvd_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d)) : 3 ∣ d := by
  by_contra hd3
  have hdmod : d % 3 ≠ 0 := fun h ↦ hd3 (Nat.dvd_of_mod_eq_zero h)
  have hex : ∀ k : ℕ, ∃ x y : ℕ, (k < 7 → a + (6 - k) * d = 3 ^ x + 2 ^ y) := by
    intro k
    by_cases hk : k < 7
    · obtain ⟨x, y, h⟩ := isThreePowAddTwoPow_iff.mp (hap (6 - k) (by omega))
      exact ⟨x, y, fun _ ↦ h⟩
    · exact ⟨0, 0, fun h ↦ absurd h hk⟩
  choose x y hxy using hex
  have hpair : ∀ {u v : ℕ}, u < v → v < 7 → v - u ≤ 2 → y u % 2 = y v % 2 →
      x u = 0 ∨ x v = 0 := by
    intro u v huv hv7 hdiff hyuv
    by_contra hne
    push Not at hne
    have h3u : 3 ^ x u % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hne.1)
    have h3v : 3 ^ x v % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hne.2)
    have h2uv : 2 ^ y u % 3 = 2 ^ y v % 3 := by
      rw [two_pow_mod_three, two_pow_mod_three, hyuv]
    have htu : (a + (6 - u) * d) % 3 = 2 ^ y u % 3 := by
      rw [hxy u (by omega), Nat.add_mod, h3u, Nat.zero_add, Nat.mod_mod]
    have htv : (a + (6 - v) * d) % 3 = 2 ^ y v % 3 := by
      rw [hxy v hv7, Nat.add_mod, h3v, Nat.zero_add, Nat.mod_mod]
    have hadd : a + (6 - u) * d = (a + (6 - v) * d) + (v - u) * d := by
      have h6 : 6 - u = (6 - v) + (v - u) := by omega
      rw [h6, Nat.add_mul]
      omega
    have hm : ((a + (6 - v) * d) + (v - u) * d) % 3 = (a + (6 - v) * d) % 3 := by
      rw [← hadd, htu, htv, h2uv]
    have hvd0 : ((v - u) * d) % 3 = 0 := by omega
    have hvdu : v - u = 1 ∨ v - u = 2 := by omega
    rcases hvdu with h1 | h2
    · rw [h1, one_mul] at hvd0
      exact hdmod hvd0
    · rw [h2] at hvd0
      exact hdmod (by omega)
  have htriple : ∀ i : ℕ, i ≤ 3 → x i = 0 ∨ x (i + 1) = 0 ∨ x (i + 2) = 0 := by
    intro i hi
    rcases Nat.mod_two_eq_zero_or_one (y i) with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one (y (i + 1)) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (y (i + 2)) with h2 | h2
    · exact (hpair (by omega) (by omega) (by omega) (h0.trans h1.symm)).elim Or.inl
        (Or.inr ∘ Or.inl)
    · exact (hpair (by omega) (by omega) (by omega) (h0.trans h1.symm)).elim Or.inl
        (Or.inr ∘ Or.inl)
    · exact (hpair (by omega) (by omega) (by omega) (h0.trans h2.symm)).elim Or.inl
        (Or.inr ∘ Or.inr)
    · exact (hpair (by omega) (by omega) (by omega) (h1.trans h2.symm)).elim (Or.inr ∘ Or.inl)
        (Or.inr ∘ Or.inr)
    · exact (hpair (by omega) (by omega) (by omega) (h1.trans h2.symm)).elim (Or.inr ∘ Or.inl)
        (Or.inr ∘ Or.inr)
    · exact (hpair (by omega) (by omega) (by omega) (h0.trans h2.symm)).elim Or.inl
        (Or.inr ∘ Or.inr)
    · exact (hpair (by omega) (by omega) (by omega) (h0.trans h1.symm)).elim Or.inl
        (Or.inr ∘ Or.inl)
    · exact (hpair (by omega) (by omega) (by omega) (h0.trans h1.symm)).elim Or.inl
        (Or.inr ∘ Or.inl)
  have hi₀_ex : ∃ i₀ : ℕ, i₀ ≤ 2 ∧ x i₀ = 0 := by
    rcases htriple 0 (by decide) with h | h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  obtain ⟨i₀, hi₀_le, hxi₀⟩ := hi₀_ex
  have hj₀_ex : ∃ j₀ : ℕ, i₀ < j₀ ∧ j₀ ≤ i₀ + 3 ∧ x j₀ = 0 := by
    rcases htriple (i₀ + 1) (by omega) with h | h | h
    · exact ⟨i₀ + 1, by omega, by omega, h⟩
    · exact ⟨i₀ + 2, by omega, by omega, h⟩
    · exact ⟨i₀ + 3, by omega, by omega, h⟩
  obtain ⟨j₀, hij, hj₀_le, hxj₀⟩ := hj₀_ex
  have ha2 : 2 ≤ a := by
    have ha0 : IsThreePowAddTwoPow a := by simpa only [zero_mul, add_zero] using hap 0 (by decide)
    exact two_le_of_isThreePowAddTwoPow ha0
  have hti₀ : a + (6 - i₀) * d = 1 + 2 ^ y i₀ := by
    simpa only [hxi₀, pow_zero] using hxy i₀ (by omega)
  have htj₀ : a + (6 - j₀) * d = 1 + 2 ^ y j₀ := by
    simpa only [hxj₀, pow_zero] using hxy j₀ (by omega)
  have hd_le_2yj : d + 1 ≤ 2 ^ y j₀ := by
    have h6j : 1 ≤ 6 - j₀ := by omega
    have hmul : d ≤ (6 - j₀) * d := Nat.le_mul_of_pos_left d h6j
    omega
  have hdiff_pow : 2 ^ y i₀ = 2 ^ y j₀ + (j₀ - i₀) * d := by
    have h6 : 6 - i₀ = (6 - j₀) + (j₀ - i₀) := by omega
    rw [h6, Nat.add_mul] at hti₀
    omega
  have hyi_gt : y j₀ < y i₀ := by
    have hmul_pos : 0 < (j₀ - i₀) * d := Nat.mul_pos (Nat.sub_pos_of_lt hij) hd
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hyi_lt : y i₀ < y j₀ + 2 := by
    have h3le : (j₀ - i₀) * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega)
    have h4pow : 2 ^ y i₀ < 2 ^ (y j₀ + 2) := by
      have hpow4 : 2 ^ (y j₀ + 2) = 4 * 2 ^ y j₀ := by
        rw [pow_add]
        ring
      omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4pow
  have hyi_eq : y i₀ = y j₀ + 1 := by omega
  have hstep_eq : (j₀ - i₀) * d = 2 ^ y j₀ := by
    have h2 : 2 ^ y i₀ = 2 * 2 ^ y j₀ := by
      rw [hyi_eq, pow_succ']
    omega
  have hne3 : j₀ - i₀ ≠ 3 := by
    intro h3
    rw [h3] at hstep_eq
    have hmod0 : 2 ^ y j₀ % 3 = 0 := by
      rw [← hstep_eq]
      omega
    rw [two_pow_mod_three] at hmod0
    split_ifs at hmod0
  have hle2 : j₀ - i₀ ≤ 2 := by omega
  have h2yj_le : 2 ^ y j₀ ≤ 2 * d := by
    rw [← hstep_eq]
    exact Nat.mul_le_mul_right d hle2
  have hj4 : j₀ ≤ 4 := by omega
  have h6j2 : 2 ≤ 6 - j₀ := by omega
  have h2d_le : 2 * d ≤ (6 - j₀) * d := Nat.mul_le_mul_right d h6j2
  omega

/-- The common difference `d` of any length-7 arithmetic progression in `3 ^ x + 2 ^ y` is
divisible by `6`. -/
theorem six_dvd_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d)) : 6 ∣ d := by
  have h2 : 2 ∣ d := two_dvd_of_ap7 hd hap
  have h3 : 3 ∣ d := three_dvd_of_ap7 hd hap
  exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3

/-- The common difference `d` of any length-7 arithmetic progression in `3 ^ x + 2 ^ y` is at
least `6`. -/
theorem six_le_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d)) : 6 ≤ d :=
  Nat.le_of_dvd hd (six_dvd_of_ap7 hd hap)

/-- The largest term `a + 6 * d` of any length-7 arithmetic progression in `3 ^ x + 2 ^ y` is at
least `39`. -/
theorem thirtyNine_le_a1_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d)) : 39 ≤ a + 6 * d := by
  have ha_mem : IsThreePowAddTwoPow a := by
    simpa only [zero_mul, add_zero] using hap 0 (by decide)
  have ha_odd : Odd a := by
    simpa only [zero_mul, add_zero] using odd_of_ap7 hd hap (by decide : 0 < 7)
  have ha3 : 3 ≤ a := three_le_of_isThreePowAddTwoPow_of_odd ha_mem ha_odd
  have hd6 : 6 ≤ d := six_le_of_ap7 hd hap
  omega

/-- The base-3 logarithm `Nat.log 3 (a + 6 * d)` of the largest term of any length-7 arithmetic
progression in `3 ^ x + 2 ^ y` is at least `3`. -/
theorem three_le_log_three_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d)) :
    3 ≤ Nat.log 3 (a + 6 * d) :=
  Nat.le_log_of_pow_le (by decide : 1 < 3)
    (le_trans (by decide : 3 ^ 3 ≤ 39) (thirtyNine_le_a1_of_ap7 hd hap))

/-! ### Lower bound `500 ≤ d` when `9 ≤ Nat.log 3 (a + 6 * d)` -/

private lemma false_of_four_threeDominated {a d m : ℕ} (hd : 0 < d)
    (S₃ : Finset ℕ) (hS₃_sub : ∀ i ∈ S₃, i < 7 ∧ IsThreeDominated m (a + i * d))
    (hS₃ : 4 ≤ S₃.card) : False := by
  obtain ⟨i₄, i₃, i₂, i₁, hi43, hi32, hi21, hi₄, hi₃, hi₂, hi₁⟩ :=
    exists_four_strict_of_four_le_card hS₃
  have hm₄ := hS₃_sub i₄ hi₄
  have hm₃ := hS₃_sub i₃ hi₃
  have hm₂ := hS₃_sub i₂ hi₂
  have hm₁ := hS₃_sub i₁ hi₁
  obtain ⟨p₄, hp₄⟩ := isThreeDominated_iff.mp hm₄.2
  obtain ⟨p₃, hp₃⟩ := isThreeDominated_iff.mp hm₃.2
  obtain ⟨p₂, hp₂⟩ := isThreeDominated_iff.mp hm₂.2
  obtain ⟨p₁, hp₁⟩ := isThreeDominated_iff.mp hm₁.2
  have hp43 : p₄ < p₃ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by nlinarith)
  have hp32 : p₃ < p₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by nlinarith)
  have hp21 : p₂ < p₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by nlinarith)
  have hdiff34 : 2 ^ p₃ - 2 ^ p₄ = (i₃ - i₄) * d := by
    have hmul : (i₃ - i₄) * d + i₄ * d = i₃ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi43.le]
    omega
  have hdvd34 : d ∣ 2 ^ p₃ - 2 ^ p₄ := Dvd.intro_left (i₃ - i₄) hdiff34.symm
  have hpos34 : 0 < 2 ^ p₃ - 2 ^ p₄ := by
    rw [hdiff34]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hi43) hd
  have hval_p4 : padicValNat 2 d ≤ p₄ := by
    have hle := padicValNat_le_of_dvd (by decide : 1 < 2) hpos34 hdvd34
    rwa [padicValNat_prime_pow_sub Nat.prime_two hp43] at hle
  have hdiff12 : 2 ^ p₁ - 2 ^ p₂ = (i₁ - i₂) * d := by
    have hmul : (i₁ - i₂) * d + i₂ * d = i₁ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi21.le]
    omega
  have hdvd12 : d ∣ 2 ^ p₁ - 2 ^ p₂ := Dvd.intro_left (i₁ - i₂) hdiff12.symm
  have hpos12 : 0 < 2 ^ p₁ - 2 ^ p₂ := by
    rw [hdiff12]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hi21) hd
  have h4d : 4 * d ∣ 2 ^ p₁ - 2 ^ p₂ := by
    have hval12 : padicValNat 2 d + 2 ≤ padicValNat 2 (2 ^ p₁ - 2 ^ p₂) := by
      rw [padicValNat_prime_pow_sub Nat.prime_two hp21]
      omega
    simpa using prime_pow_mul_dvd_of_dvd_of_le_padicValNat Nat.prime_two hd hpos12 hdvd12 hval12
  have hdiff23 : 2 ^ p₂ - 2 ^ p₃ = (i₂ - i₃) * d := by
    have hmul : (i₂ - i₃) * d + i₃ * d = i₂ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi32.le]
    omega
  have hdvd23 : d ∣ 2 ^ p₂ - 2 ^ p₃ := Dvd.intro_left (i₂ - i₃) hdiff23.symm
  have hpos23 : 0 < 2 ^ p₂ - 2 ^ p₃ := by
    rw [hdiff23]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hi32) hd
  have h2d : 2 * d ∣ 2 ^ p₂ - 2 ^ p₃ := by
    have hval23 : padicValNat 2 d + 1 ≤ padicValNat 2 (2 ^ p₂ - 2 ^ p₃) := by
      rw [padicValNat_prime_pow_sub Nat.prime_two hp32]
      omega
    simpa only [pow_one] using
      prime_pow_mul_dvd_of_dvd_of_le_padicValNat Nat.prime_two hd hpos23 hdvd23 hval23
  have hle12 : 4 * d ≤ 2 ^ p₁ - 2 ^ p₂ := Nat.le_of_dvd hpos12 h4d
  have hle23 : 2 * d ≤ 2 ^ p₂ - 2 ^ p₃ := Nat.le_of_dvd hpos23 h2d
  have hle34 : d ≤ 2 ^ p₃ - 2 ^ p₄ := Nat.le_of_dvd hpos34 hdvd34
  have hspan : 2 ^ p₁ - 2 ^ p₄ ≤ 6 * d := by
    have hmul : (i₁ - i₄) * d ≤ 6 * d := Nat.mul_le_mul_right d (by omega)
    have hadd : (i₁ - i₄) * d + i₄ * d = i₁ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : i₄ ≤ i₁)]
    omega
  omega

private lemma false_of_four_twoDominated {a d n : ℕ} (hd : 0 < d)
    (S₂ : Finset ℕ) (hS₂_sub : ∀ i ∈ S₂, i < 7 ∧ IsTwoDominated n (a + i * d))
    (hS₂ : 4 ≤ S₂.card) : False := by
  obtain ⟨i₄, i₃, i₂, i₁, hi43, hi32, hi21, hi₄, hi₃, hi₂, hi₁⟩ :=
    exists_four_strict_of_four_le_card hS₂
  have hm₄ := hS₂_sub i₄ hi₄
  have hm₃ := hS₂_sub i₃ hi₃
  have hm₂ := hS₂_sub i₂ hi₂
  have hm₁ := hS₂_sub i₁ hi₁
  obtain ⟨q₄, hq₄⟩ := isTwoDominated_iff.mp hm₄.2
  obtain ⟨q₃, hq₃⟩ := isTwoDominated_iff.mp hm₃.2
  obtain ⟨q₂, hq₂⟩ := isTwoDominated_iff.mp hm₂.2
  obtain ⟨q₁, hq₁⟩ := isTwoDominated_iff.mp hm₁.2
  have hq43 : q₄ < q₃ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by nlinarith)
  have hq32 : q₃ < q₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by nlinarith)
  have hq21 : q₂ < q₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by nlinarith)
  have hdiff34 : 3 ^ q₃ - 3 ^ q₄ = (i₃ - i₄) * d := by
    have hmul : (i₃ - i₄) * d + i₄ * d = i₃ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi43.le]
    omega
  have hdvd34 : d ∣ 3 ^ q₃ - 3 ^ q₄ := Dvd.intro_left (i₃ - i₄) hdiff34.symm
  have hpos34 : 0 < 3 ^ q₃ - 3 ^ q₄ := by
    rw [hdiff34]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hi43) hd
  have hval_q4 : padicValNat 3 d ≤ q₄ := by
    have hle := padicValNat_le_of_dvd (by decide : 1 < 3) hpos34 hdvd34
    rwa [padicValNat_prime_pow_sub Nat.prime_three hq43] at hle
  have hdiff12 : 3 ^ q₁ - 3 ^ q₂ = (i₁ - i₂) * d := by
    have hmul : (i₁ - i₂) * d + i₂ * d = i₁ * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi21.le]
    omega
  have hdvd12 : d ∣ 3 ^ q₁ - 3 ^ q₂ := Dvd.intro_left (i₁ - i₂) hdiff12.symm
  have hpos12 : 0 < 3 ^ q₁ - 3 ^ q₂ := by
    rw [hdiff12]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hi21) hd
  have h9d : 9 * d ∣ 3 ^ q₁ - 3 ^ q₂ := by
    have hval12 : padicValNat 3 d + 2 ≤ padicValNat 3 (3 ^ q₁ - 3 ^ q₂) := by
      rw [padicValNat_prime_pow_sub Nat.prime_three hq21]
      omega
    simpa using prime_pow_mul_dvd_of_dvd_of_le_padicValNat Nat.prime_three hd hpos12 hdvd12 hval12
  have hle12 : 9 * d ≤ 3 ^ q₁ - 3 ^ q₂ := Nat.le_of_dvd hpos12 h9d
  have hspan : 3 ^ q₁ - 3 ^ q₂ ≤ 6 * d := by
    have hmul : (i₁ - i₂) * d ≤ 6 * d := Nat.mul_le_mul_right d (by omega)
    omega
  omega

/-- When the largest term `a + 6 * d` of a strictly increasing length-7 arithmetic progression in
`3 ^ x + 2 ^ y` satisfies `9 ≤ Nat.log 3 (a + 6 * d)`, the common difference satisfies `500 ≤ d`. -/
theorem five_hundred_le_of_ap7 {a d : ℕ} (hd : 0 < d)
    (hap : ∀ i : ℕ, i < 7 → IsThreePowAddTwoPow (a + i * d))
    (hm : 9 ≤ Nat.log 3 (a + 6 * d)) : 500 ≤ d := by
  classical
  by_contra hd500
  have hd_lt : d < 500 := Nat.lt_of_not_le hd500
  let m := Nat.log 3 (a + 6 * d)
  let n := Nat.log 2 (a + 6 * d)
  have ha1_ge : 19683 ≤ a + 6 * d := nineteen_thousand_le_of_nine_le_log_three hm
  have ha1_2 : 2 ≤ a + 6 * d := le_trans (by decide : 2 ≤ 19683) ha1_ge
  have hn_ge : 14 ≤ n := fourteen_le_log_two_of_nine_le_log_three hm
  have h3m_le : 3 ^ m ≤ a + 6 * d := three_pow_log_le_of_two_le ha1_2
  have h2n_le : 2 ^ n ≤ a + 6 * d := two_pow_log_le_of_two_le ha1_2
  have hdom : ∀ i : ℕ, i < 7 →
      IsThreeDominated m (a + i * d) ∨ IsTwoDominated n (a + i * d) := by
    intro i hi
    rcases isThreePowAddTwoPow_iff.mp (hap i hi) with ⟨x, y, hxy⟩
    have hle_a1 : 3 ^ x + 2 ^ y ≤ a + 6 * d := by
      rw [← hxy]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a
    have hxm : x ≤ m := le_log_three_of_three_pow_add_two_pow_le hle_a1 (by omega)
    have hyn : y ≤ n := le_log_two_of_three_pow_add_two_pow_le hle_a1 (by omega)
    by_cases hxeq : x = m
    · exact Or.inl (isThreeDominated_iff.mpr ⟨y, hxeq ▸ hxy⟩)
    · by_cases hyeq : y = n
      · exact Or.inr (isTwoDominated_iff.mpr ⟨x, hyeq ▸ hxy⟩)
      · have hx_sub : x ≤ m - 1 := by omega
        have hy_sub : y ≤ n - 1 := by omega
        have h3x : 3 ^ x ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide : 0 < 3) hx_sub
        have h2y : 2 ^ y ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hy_sub
        have h3mul : 3 * 3 ^ (m - 1) = 3 ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
        have h2mul : 2 * 2 ^ (n - 1) = 2 ^ n := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
        have hupper : 6 * (a + i * d) ≤ 5 * (a + 6 * d) := by omega
        have hlower : 5 * (a + 6 * d) < 6 * (a + i * d) := by omega
        omega
  let S₃ := (Finset.range 7).filter (fun i ↦ IsThreeDominated m (a + i * d))
  let S₂ := (Finset.range 7).filter (fun i ↦ ¬ IsThreeDominated m (a + i * d))
  have hsum_card : S₃.card + S₂.card = 7 := by
    simpa only [Finset.card_range] using
      (Finset.range 7).card_filter_add_card_filter_not (fun i ↦ IsThreeDominated m (a + i * d))
  by_cases hS₃ : 4 ≤ S₃.card
  · refine false_of_four_threeDominated (a := a) (m := m) hd S₃ (fun i hi ↦ ?_) hS₃
    simpa only [S₃, Finset.mem_filter, Finset.mem_range] using hi
  · refine false_of_four_twoDominated (a := a) (n := n) hd S₂ (fun i hi ↦ ?_) (by omega)
    have hm_i : i < 7 ∧ ¬ IsThreeDominated m (a + i * d) := by
      simpa only [S₂, Finset.mem_filter, Finset.mem_range] using hi
    exact ⟨hm_i.1, (hdom i hm_i.1).resolve_left hm_i.2⟩

/-! ### Non-vacuity and concrete sanity checks -/

-- Sharpness for `three_dvd_of_ap7`, `six_dvd_of_ap7`, and `six_le_of_ap7`: the length-6
-- progression `3, 5, 7, 9, 11, 13` (`d = 2`) has all terms odd and `2 ∣ d`, while `¬ 3 ∣ d`.
example : (0 : ℕ) < 2 ∧ (∀ i : ℕ, i < 6 → IsThreePowAddTwoPow (3 + i * 2)) ∧
    (∀ i : ℕ, i < 6 → Odd (3 + i * 2)) ∧ 2 ∣ (2 : ℕ) ∧ ¬ 3 ∣ (2 : ℕ) := by
  refine ⟨by decide, fun i hi ↦ ?_, fun i hi ↦ ?_, by decide, by decide⟩
  · interval_cases i
    · exact isThreePowAddTwoPow_iff.mpr ⟨0, 1, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨0, 2, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨1, 2, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨0, 3, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨2, 1, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨2, 2, by decide⟩
  · interval_cases i <;> decide

-- Sharpness for `two_dvd_of_ap7` and `one_le_two_exp_of_ap7`: the length-4 progression
-- `2, 3, 4, 5` (`d = 1`) has `¬ 2 ∣ 1` and includes representations with `y = 0`.
example : (0 : ℕ) < 1 ∧ (∀ i : ℕ, i < 4 → IsThreePowAddTwoPow (2 + i * 1)) ∧
    ¬ 2 ∣ (1 : ℕ) ∧ (2 + 0 * 1 : ℕ) = 3 ^ 0 + 2 ^ 0 ∧ (2 + 2 * 1 : ℕ) = 3 ^ 1 + 2 ^ 0 := by
  refine ⟨by decide, fun i hi ↦ ?_, by decide, by decide, by decide⟩
  · interval_cases i
    · exact isThreePowAddTwoPow_iff.mpr ⟨0, 0, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨0, 1, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨1, 0, by decide⟩
    · exact isThreePowAddTwoPow_iff.mpr ⟨0, 2, by decide⟩

-- Genuine length-5 progression `7, 13, 19, 25, 31` with `d = 6` (`6 ∣ d`, all terms odd,
-- `¬ 500 ≤ d`, showing length 7 and `9 ≤ Nat.log 3 (a + 6 * d)` are nontrivial).
example : (0 : ℕ) < 6 ∧ 6 ∣ (6 : ℕ) ∧
    (∀ i : ℕ, i < 5 → IsThreePowAddTwoPow (7 + i * 6) ∧ Odd (7 + i * 6)) ∧
    ¬ (500 : ℕ) ≤ 6 := by
  refine ⟨by decide, by decide, fun i hi ↦ ?_, by decide⟩
  · interval_cases i
    · exact ⟨isThreePowAddTwoPow_iff.mpr ⟨1, 2, by decide⟩, by decide⟩
    · exact ⟨isThreePowAddTwoPow_iff.mpr ⟨2, 2, by decide⟩, by decide⟩
    · exact ⟨isThreePowAddTwoPow_iff.mpr ⟨1, 4, by decide⟩, by decide⟩
    · exact ⟨isThreePowAddTwoPow_iff.mpr ⟨2, 4, by decide⟩, by decide⟩
    · exact ⟨isThreePowAddTwoPow_iff.mpr ⟨3, 2, by decide⟩, by decide⟩

-- Concrete `padicValNat` and divisibility checks used in `five_hundred_le_of_ap7`.
example : padicValNat 2 (2 ^ 5 - 2 ^ 3) = 3 :=
  padicValNat_prime_pow_sub Nat.prime_two (by decide)

example : padicValNat 3 (3 ^ 4 - 3 ^ 2) = 2 :=
  padicValNat_prime_pow_sub Nat.prime_three (by decide)

example : 4 * 6 ∣ 2 ^ 5 - 2 ^ 3 := by decide
example : 9 * 6 ∣ 3 ^ 5 - 3 ^ 3 := by decide

end Papers.arxiv_2401_14125
