module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, "Remark on Pascal's
   Triangle", arXiv:2405.13060 (v2), https://arxiv.org/abs/2405.13060. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import «Papers».arxiv_2405_13060.BaseDigitsLegendre
public import «Papers».arxiv_2405_13060.PascalTriangle
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Base-`b` Addition Carries, Theorem 4, and Kummer's Theorem (1852)

This module formalizes the addition-carry theory and Kummer's theorem from Chaim Goodman-Strauss,
*Remark on Pascal's Triangle* (`arXiv:2405.13060v2`, `remarkonpascalstriangle.tex`, lines 232–275):
column-by-column carries `carryAt b i j k` and total carry count `carryCount b i j`, the relation
`c = (I + J - N) / (b - 1)` between carries and base-`b` digit sums (Theorem 4), and Kummer's
1852 theorem equating `v_p(n! / (i! * j!))` with the number of base-`p` carries in `i + j = n`,
proved directly by combining Theorem 3 and Theorem 4.

## Main declarations

* `Papers.«arxiv-2405.13060».carryAt`: the incoming carry into position `k` when adding `i + j` in
  base `b`.
* `Papers.«arxiv-2405.13060».carryCount`: the total number of carries when adding `i + j` in base
  `b`.
* `Papers.«arxiv-2405.13060».sub_one_mul_carryCount_eq`: multiplicative form of Theorem 4,
  `(b - 1) * carryCount b i j = I + J - N`.
* `Papers.«arxiv-2405.13060».digitSum_le_add_digitSum`: non-negativity of `I + J - N` (`N ≤ I + J`),
  answering the paper's question at `remarkonpascalstriangle.tex:263`.
* `Papers.«arxiv-2405.13060».carryCount_eq_sub_digitSum_div`: Theorem 4,
  `carryCount b i j = (I + J - N) / (b - 1)`.
* `Papers.«arxiv-2405.13060».padicValNat_choose_eq_carryCount`: Kummer's theorem (1852),
  `padicValNat p (Nat.choose n i) = carryCount p i j` for `n = i + j` and prime `p`.
* `Papers.«arxiv-2405.13060».padicValNat_factorial_div_eq_carryCount`: Kummer's theorem stated
  directly on the factorial quotient `n! / (i! * j!)`.

## Source correspondence

* `remarkonpascalstriangle.tex:234-253`: column-wise base-`b` addition and example
  `253_7 + 415_7 = 1001_7` with `3` carries.
* `remarkonpascalstriangle.tex:258-259`: Theorem 4 (`c = (I + J - N) / (b - 1)`).
* `remarkonpascalstriangle.tex:263`: non-negativity `N ≤ I + J`.
* `remarkonpascalstriangle.tex:270`: Kummer's theorem (1852).
-/

public section

namespace Papers.arxiv_2405_13060

/-- The carry into place position `k` when adding `i` and `j` column by column in base `b`
(`remarkonpascalstriangle.tex:234-253`). Thus `carryAt b i j 0 = 0`, and `carryAt b i j (k + 1)` is
the carry produced at position `k` and passed into position `k + 1`. -/
@[expose] def carryAt (b i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (baseDigit b i k + baseDigit b j k + carryAt b i j k) / b

@[simp]
theorem carryAt_zero (b i j : ℕ) : carryAt b i j 0 = 0 :=
  rfl

theorem carryAt_succ (b i j k : ℕ) :
    carryAt b i j (k + 1) = (baseDigit b i k + baseDigit b j k + carryAt b i j k) / b :=
  rfl

@[simp]
theorem carryAt_zero_zero (b k : ℕ) : carryAt b 0 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [carryAt_succ, baseDigit_def, ih]

/-- Every carry in a base-`b` (`1 < b`) addition of two natural numbers is at most `1`. -/
theorem carryAt_le_one {b : ℕ} (hb : 1 < b) (i j k : ℕ) : carryAt b i j k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [carryAt_succ, Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hi : baseDigit b i k ≤ b - 1 := Nat.le_sub_one_of_lt (baseDigit_lt hb i k)
    have hj : baseDigit b j k ≤ b - 1 := Nat.le_sub_one_of_lt (baseDigit_lt hb j k)
    omega

private theorem mod_pow_succ_eq {b : ℕ} (hb : 1 < b) (n k : ℕ) :
    n % b ^ (k + 1) = n % b ^ k + b ^ k * baseDigit b n k := by
  rw [baseDigit_eq_div_mod hb, pow_succ, Nat.mod_mul]

/-- Fundamental column-addition invariant: after `k` columns of base-`b` addition,
`i % b^k + j % b^k = (i + j) % b^k + b^k * carryAt b i j k`. -/
theorem mod_pow_add_mod_pow_eq {b : ℕ} (hb : 1 < b) (i j k : ℕ) :
    i % b ^ k + j % b ^ k = (i + j) % b ^ k + b ^ k * carryAt b i j k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hb0 : 0 < b ^ k := pow_pos (by omega) k
    have hdiv : baseDigit b i k + baseDigit b j k + carryAt b i j k =
        (baseDigit b i k + baseDigit b j k + carryAt b i j k) % b + b * carryAt b i j (k + 1) := by
      rw [carryAt_succ]
      exact (Nat.mod_add_div _ b).symm
    have hlhs : i % b ^ (k + 1) + j % b ^ (k + 1) =
        ((i + j) % b ^ k + b ^ k * ((baseDigit b i k + baseDigit b j k + carryAt b i j k) % b)) +
          b ^ (k + 1) * carryAt b i j (k + 1) := by
      calc
        i % b ^ (k + 1) + j % b ^ (k + 1) =
            (i % b ^ k + j % b ^ k) + b ^ k * (baseDigit b i k + baseDigit b j k) := by
          rw [mod_pow_succ_eq hb i k, mod_pow_succ_eq hb j k]
          ring
        _ = (i + j) % b ^ k + b ^ k * (baseDigit b i k + baseDigit b j k + carryAt b i j k) := by
          rw [ih]
          ring
        _ = ((i + j) % b ^ k +
              b ^ k * ((baseDigit b i k + baseDigit b j k + carryAt b i j k) % b)) +
            b ^ (k + 1) * carryAt b i j (k + 1) := by
          conv_lhs => rw [hdiv]
          rw [pow_succ]
          ring
    have hrhs : (i + j) % b ^ (k + 1) =
        (i + j) % b ^ k + b ^ k * ((baseDigit b i k + baseDigit b j k + carryAt b i j k) % b) := by
      have hlt : (i + j) % b ^ k +
          b ^ k * ((baseDigit b i k + baseDigit b j k + carryAt b i j k) % b) < b ^ (k + 1) := by
        have h1 : (i + j) % b ^ k < b ^ k := Nat.mod_lt _ hb0
        have h2 : (baseDigit b i k + baseDigit b j k + carryAt b i j k) % b ≤ b - 1 :=
          Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
        have hmul : b ^ k * ((baseDigit b i k + baseDigit b j k + carryAt b i j k) % b) ≤
            b ^ k * (b - 1) := Nat.mul_le_mul_left _ h2
        have hpow : b ^ (k + 1) = b ^ k * (b - 1) + b ^ k := by
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          rw [pow_succ]
          simp [Nat.mul_succ]
        omega
      have hmod := congrArg (· % b ^ (k + 1)) hlhs
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, ← Nat.add_mod] at hmod
      exact hmod
    rw [hlhs, hrhs]

/-- Column-by-column digit recurrence (`remarkonpascalstriangle.tex:252`): at position `k`,
`n_k + b * c_{k + 1} = i_k + j_k + c_k`. -/
theorem baseDigit_add_add_mul_carryAt {b : ℕ} (hb : 1 < b) (i j k : ℕ) :
    baseDigit b (i + j) k + b * carryAt b i j (k + 1) =
      baseDigit b i k + baseDigit b j k + carryAt b i j k := by
  have hb0 : 0 < b ^ k := pow_pos (by omega) k
  have h1 := mod_pow_add_mod_pow_eq hb i j (k + 1)
  have h2 := mod_pow_add_mod_pow_eq hb i j k
  rw [mod_pow_succ_eq hb i k, mod_pow_succ_eq hb j k, mod_pow_succ_eq hb (i + j) k,
    pow_succ] at h1
  have hcancel : b ^ k * (baseDigit b (i + j) k + b * carryAt b i j (k + 1)) =
      b ^ k * (baseDigit b i k + baseDigit b j k + carryAt b i j k) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left hb0 hcancel

/-- A carry out of position `k` (`carryAt b i j (k + 1) = 1`) occurs if and only if the column sum
`i_k + j_k + c_k` is at least `b` (`remarkonpascalstriangle.tex:234`). -/
theorem carryAt_succ_eq_one_iff {b : ℕ} (hb : 1 < b) (i j k : ℕ) :
    carryAt b i j (k + 1) = 1 ↔ b ≤ baseDigit b i k + baseDigit b j k + carryAt b i j k := by
  have hle : carryAt b i j (k + 1) ≤ 1 := carryAt_le_one hb i j (k + 1)
  rw [carryAt_succ] at hle ⊢
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [Nat.div_eq_of_lt hlt] at h
    omega
  · intro hge
    have hpos : 0 < (baseDigit b i k + baseDigit b j k + carryAt b i j k) / b :=
      Nat.div_pos hge (by omega)
    omega

/-- Once `i + j < b ^ k`, no carry enters position `k` (`carryAt b i j k = 0`). -/
theorem carryAt_eq_zero_of_add_lt_pow {b : ℕ} (hb : 1 < b) {i j k : ℕ} (hk : i + j < b ^ k) :
    carryAt b i j k = 0 := by
  have hinv := mod_pow_add_mod_pow_eq hb i j k
  have hi : i < b ^ k := lt_of_le_of_lt (Nat.le_add_right i j) hk
  have hj : j < b ^ k := lt_of_le_of_lt (Nat.le_add_left j i) hk
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at hinv
  have hb0 : 0 < b ^ k := pow_pos (by omega) k
  nlinarith

/-- Total number of carries when adding `i + j` in base `b` (`remarkonpascalstriangle.tex:258`). -/
@[expose] def carryCount (b i j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (Nat.log b (i + j) + 1), carryAt b i j (k + 1)

theorem carryCount_def (b i j : ℕ) :
    carryCount b i j = ∑ k ∈ Finset.range (Nat.log b (i + j) + 1), carryAt b i j (k + 1) :=
  rfl

/-- `carryCount b i j` is independent of the cutoff `K` whenever `i + j < b ^ K`. -/
theorem carryCount_eq_sum {b : ℕ} (hb : 1 < b) {i j K : ℕ} (hK : i + j < b ^ K) :
    carryCount b i j = ∑ k ∈ Finset.range K, carryAt b i j (k + 1) := by
  by_cases h0 : i + j = 0
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp [carryCount_def]
  · rw [carryCount_def]
    have hlog : Nat.log b (i + j) + 1 ≤ K :=
      Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow hb h0).mpr hK)
    rw [← Finset.sum_range_add_sum_Ico _ hlog]
    have htail : ∑ k ∈ Finset.Ico (Nat.log b (i + j) + 1) K, carryAt b i j (k + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      apply carryAt_eq_zero_of_add_lt_pow hb
      have hlt : i + j < b ^ (Nat.log b (i + j) + 1) := Nat.lt_pow_succ_log_self hb (i + j)
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [htail, add_zero]

/-- `carryCount b i j` equals the infinite sum `∑' k : ℕ, carryAt b i j (k + 1)`. -/
theorem carryCount_eq_tsum {b : ℕ} (hb : 1 < b) (i j : ℕ) :
    carryCount b i j = ∑' k : ℕ, carryAt b i j (k + 1) := by
  rw [carryCount_def, tsum_eq_sum]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  apply carryAt_eq_zero_of_add_lt_pow hb
  have hlt : i + j < b ^ (Nat.log b (i + j) + 1) := Nat.lt_pow_succ_log_self hb (i + j)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))

/-- `carryCount b i j` equals the number of positions where a carry (`carryAt b i j (k + 1) = 1`)
occurs. -/
theorem carryCount_eq_card_pos {b : ℕ} (hb : 1 < b) (i j : ℕ) :
    carryCount b i j =
      ((Finset.range (Nat.log b (i + j) + 1)).filter fun k ↦ carryAt b i j (k + 1) = 1).card := by
  rw [carryCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hle := carryAt_le_one hb i j (k + 1)
  split_ifs with h1 <;> omega

/-- Balance equation between base-`b` digit sums and carries (`remarkonpascalstriangle.tex:252`):
`N + b * c = I + J + c`. -/
theorem digitSum_add_mul_carryCount_eq {b : ℕ} (hb : 1 < b) {n i j : ℕ} (hn : n = i + j) :
    (Nat.digits b n).sum + b * carryCount b i j =
      (Nat.digits b i).sum + (Nat.digits b j).sum + carryCount b i j := by
  subst hn
  set K := Nat.log b (i + j) + 1
  have hK : i + j < b ^ K := Nat.lt_pow_succ_log_self hb (i + j)
  have hiK : i < b ^ K := lt_of_le_of_lt (Nat.le_add_right i j) hK
  have hjK : j < b ^ K := lt_of_le_of_lt (Nat.le_add_left j i) hK
  rw [carryCount_def, digits_sum_eq_sum_baseDigit hb hiK, digits_sum_eq_sum_baseDigit hb hjK,
    digits_sum_eq_sum_baseDigit hb hK]
  have hcol : ∀ k ∈ Finset.range K,
      baseDigit b (i + j) k + b * carryAt b i j (k + 1) =
        baseDigit b i k + baseDigit b j k + carryAt b i j k :=
    fun k _ ↦ baseDigit_add_add_mul_carryAt hb i j k
  have hsum := Finset.sum_congr rfl hcol
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum
  have hc0 : carryAt b i j 0 = 0 := carryAt_zero b i j
  have hcK : carryAt b i j K = 0 := carryAt_eq_zero_of_add_lt_pow hb hK
  have hshift : ∑ k ∈ Finset.range K, carryAt b i j k =
      ∑ k ∈ Finset.range K, carryAt b i j (k + 1) := by
    have hs1 := Finset.sum_range_succ' (fun k ↦ carryAt b i j k) K
    have hs2 := Finset.sum_range_succ (fun k ↦ carryAt b i j k) K
    rw [hc0, add_zero] at hs1
    rw [hcK, add_zero] at hs2
    rw [← hs1, ← hs2]
  rw [hshift] at hsum
  exact hsum

/-- Non-negativity of `I + J - N` (`remarkonpascalstriangle.tex:263`): the sum of base-`b` digits
of `i + j` never exceeds the sum of the base-`b` digit sums of `i` and `j`. -/
theorem digitSum_le_add_digitSum {b : ℕ} (hb : 1 < b) {n i j : ℕ} (hn : n = i + j) :
    (Nat.digits b n).sum ≤ (Nat.digits b i).sum + (Nat.digits b j).sum := by
  have h := digitSum_add_mul_carryCount_eq hb hn
  have hmul : carryCount b i j ≤ b * carryCount b i j := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Multiplicative form of **Theorem 4** (`remarkonpascalstriangle.tex:258-259`): for base `b > 1`
and `n = i + j`, `(b - 1) * c = I + J - N`, where `I, J, N` are the base-`b` digit sums of
`i, j, n` and `c = carryCount b i j`. -/
theorem sub_one_mul_carryCount_eq {b : ℕ} (hb : 1 < b) {n i j : ℕ} (hn : n = i + j) :
    (b - 1) * carryCount b i j =
      (Nat.digits b i).sum + (Nat.digits b j).sum - (Nat.digits b n).sum := by
  have h := digitSum_add_mul_carryCount_eq hb hn
  have hle := digitSum_le_add_digitSum hb hn
  have hb1 : 1 ≤ b := le_of_lt hb
  zify [hb1, hle] at h ⊢
  linarith

/-- **Theorem 4** (`remarkonpascalstriangle.tex:258-259`): let `N, I, J` be the sums of the digits
of `n, i, j` in base `b > 1` with `n = i + j`, and let `c = carryCount b i j` be the number of
carries. Then `c = (I + J - N) / (b - 1)`. -/
theorem carryCount_eq_sub_digitSum_div {b : ℕ} (hb : 1 < b) {n i j : ℕ} (hn : n = i + j) :
    carryCount b i j =
      ((Nat.digits b i).sum + (Nat.digits b j).sum - (Nat.digits b n).sum) / (b - 1) := by
  rw [← sub_one_mul_carryCount_eq hb hn,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hb)]

/-- Concrete verification of Theorem 4 on the paper's base-7 addition example
(`remarkonpascalstriangle.tex:237-244`): `253_7 + 415_7 = 1001_7` (`136 + 208 = 344`) has
`3` carries. -/
theorem carryCount_example_base_7 : carryCount 7 136 208 = 3 := by
  rw [carryCount_eq_sum (by decide : 1 < 7) (by decide : 136 + 208 < 7 ^ 4)]
  decide

/-- **Theorem (Kummer, 1852)** (`remarkonpascalstriangle.tex:270`): let `p` be prime and `i, j` and
`n = i + j` be natural numbers. The number of factors of `p` in `Nat.choose n i = n! / (i! * j!)`
equals the number of carries in `i + j = n` written in base `p`. Proved directly by combining
Theorem 3 and Theorem 4. -/
theorem padicValNat_choose_eq_carryCount {p : ℕ} (hp : p.Prime) {n i j : ℕ} (hn : n = i + j) :
    padicValNat p (Nat.choose n i) = carryCount p i j := by
  have : Fact p.Prime := ⟨hp⟩
  have hfac : n.factorial = Nat.choose n i * (i.factorial * j.factorial) :=
    factorial_eq_choose_mul_factorial hn
  have hmul_val : padicValNat p n.factorial =
      padicValNat p (Nat.choose n i) + (padicValNat p i.factorial + padicValNat p j.factorial) := by
    have hc_ne : Nat.choose n i ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have hi_ne : i.factorial ≠ 0 := Nat.factorial_ne_zero i
    have hj_ne : j.factorial ≠ 0 := Nat.factorial_ne_zero j
    simp only [Nat.padicValNat_def]
    rw [hfac, Nat.multiplicity_mul hc_ne (mul_ne_zero hi_ne hj_ne),
      Nat.multiplicity_mul hi_ne hj_ne]
  have ht3_n := sub_one_mul_padicValNat_factorial_eq hp n
  have ht3_i := sub_one_mul_padicValNat_factorial_eq hp i
  have ht3_j := sub_one_mul_padicValNat_factorial_eq hp j
  have ht4 := sub_one_mul_carryCount_eq hp.one_lt hn
  have hle_n : (Nat.digits p n).sum ≤ n := Nat.digit_sum_le p n
  have hle_i : (Nat.digits p i).sum ≤ i := Nat.digit_sum_le p i
  have hle_j : (Nat.digits p j).sum ≤ j := Nat.digit_sum_le p j
  have hle_ij : (Nat.digits p n).sum ≤ (Nat.digits p i).sum + (Nat.digits p j).sum :=
    digitSum_le_add_digitSum hp.one_lt hn
  have hp1 : 1 ≤ p := hp.one_le
  have hcomb : (p - 1) * padicValNat p (Nat.choose n i) = (p - 1) * carryCount p i j := by
    zify [hp1, hle_n, hle_i, hle_j, hle_ij] at ht3_n ht3_i ht3_j ht4 ⊢
    rw [hmul_val] at ht3_n
    push_cast at ht3_n
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hcomb

/-- **Theorem (Kummer, 1852)** (`remarkonpascalstriangle.tex:270`, factorial quotient form):
for prime `p` and `n = i + j`, the `p`-adic valuation of `n! / (i! * j!)` equals
`carryCount p i j`. -/
theorem padicValNat_factorial_div_eq_carryCount {p : ℕ} (hp : p.Prime) {n i j : ℕ}
    (hn : n = i + j) :
    padicValNat p (n.factorial / (i.factorial * j.factorial)) = carryCount p i j := by
  have hi : i ≤ n := by omega
  have hsub : n - i = j := by omega
  have hdiv : n.factorial / (i.factorial * j.factorial) = Nat.choose n i := by
    rw [← hsub, ← Nat.choose_eq_factorial_div_factorial hi]
  rw [hdiv]
  exact padicValNat_choose_eq_carryCount hp hn

end Papers.arxiv_2405_13060
