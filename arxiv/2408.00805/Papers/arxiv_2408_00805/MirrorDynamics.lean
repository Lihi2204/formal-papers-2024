module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Raptis, "On the intimate association
   between even binary palindromic words and the Collatz-Hailstone iterations", arXiv:2408.00805
   (v1), https://arxiv.org/abs/2408.00805, DOI: https://doi.org/10.13140/RG.2.2.11363.36643.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00805.Palindromes

import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mirror Collatz-Hailstone Dynamics, Run-Length Dimension, and Block Decimation

This module formalizes Section 4 and Subsection 4.1 (Eqs. (13)–(20)) of T. Raptis,
*On the intimate association between even binary palindromic words and the Collatz-Hailstone
iterations* (`arXiv:2408.00805v1`), together with concrete verification witnesses for the
source discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2408_00805.chStepPalindromeRat`,
  `Papers.arxiv_2408_00805.chStepPalindromeRat_eq_chStepRat`:
  Eq. (13), rewriting the Collatz-Hailstone iteration via the discrete difference
  $\mathfrak{\Delta}\mathcal{P}_{2L}(x) / 2^{L - 1}$.
- `Papers.arxiv_2408_00805.mirrorComplementLen`,
  `Papers.arxiv_2408_00805.mirrorComplementLen_eq_sub_tzs`,
  `Papers.arxiv_2408_00805.reflect_eq_interpolant`,
  `Papers.arxiv_2408_00805.chStepInterpolant_eq_chStepRat`:
  the piecewise-linear interpolant for $\mathcal{R}_L(x)$ (lines 697–722, Eqs. (15)–(16))
  expressed via $\tilde{\mathfrak{l}}_L(x) = l_2(2^L - 1 - \mathcal{R}_L(x - 1)) = L - t(x)$.
- `Papers.arxiv_2408_00805.chStepMirrorRat`,
  `Papers.arxiv_2408_00805.chStepMirrorRat_eq_chStepRat`:
  Eq. (17), expressing the Collatz-Hailstone iteration via $l_2(\mathcal{R}_L(x)) - L$.
- `Papers.arxiv_2408_00805.bitRuns`,
  `Papers.arxiv_2408_00805.signedRunLengths`,
  `Papers.arxiv_2408_00805.sum_natAbs_signedRunLengths`,
  `Papers.arxiv_2408_00805.rld`,
  `Papers.arxiv_2408_00805.rld_reflect`,
  `Papers.arxiv_2408_00805.rld_two_pow_le_three`:
  signed run-length encoding (`rl`, lines 433–445), Run-Length Dimension (`rld`, line 769),
  reflection invariance $rld(\mathcal{R}_L(n)) = rld(n)$ (line 784), and block count of powers
  of two (line 758).
- `Papers.arxiv_2408_00805.rldDecreaseCount`,
  `Papers.arxiv_2408_00805.rldIncreaseCount`,
  `Papers.arxiv_2408_00805.rldMassRatio`,
  `Papers.arxiv_2408_00805.mirrorLenDiff`,
  `Papers.arxiv_2408_00805.mirrorLenDecreaseCount`,
  `Papers.arxiv_2408_00805.mirrorLenIncreaseCount`,
  `Papers.arxiv_2408_00805.mirrorLenMassRatio`:
  empirical block-decimation counts and probability mass ratios $p_</p_>$ and $q_</q_>$
  (Eqs. (18)–(20), lines 811–836).

## Source correspondence

- `Raptis-HailstoneV3-2024.tex` (`Section 4`, lines 647–857):
  - Eq. (13) (line 653): palindromic-difference form `chStepPalindromeRat`.
  - Lines 697–722 & Eqs. (15)–(16): piecewise-linear interpolant for $\mathcal{R}_L(x)$.
  - Eq. (17) (line 732): mirror bit-length form `chStepMirrorRat`.
  - Subsection 4.1 (lines 750–857) & Eqs. (18)–(20): run-length dimension `rld`, reflection
    invariance, power-of-two block decomposition, and mass ratios $p_</p_>$, $q_</q_>$.

## Formalization notes

- In `Raptis-HailstoneV3-2024.tex` line 653 (Eq. (13), `arXiv:2408.00805v1`), the subscript
  on $\mathcal{P}$ is written $l_{\max}$ instead of $2 l_{\max}$ (since $\mathcal{P}_{2k}$ has
  index $2k$ in Eq. (8) and Proposition 2).
- In line 703, the auxiliary bit-length $\mathfrak{l}(x)$ is printed as $l_2(2^{l_{\max}} - x - 1)$
  instead of $l_2(2^{l_{\max}} - 1 - \mathcal{R}_{l_{\max}}(x - 1))$; at $(L, x) = (3, 2)$,
  $l_2(8 - 2 - 1) = 3 \ne 2 = L - t(2)$ (`erratum_line703_counterexample`).
- In Eq. (17) (line 732), the exponent of $2$ is printed as $l_{\max} - l_2(\mathcal{R}(x_n)) =
  +t(x_n)$ instead of $l_2(\mathcal{R}(x_n)) - l_{\max} = -t(x_n)$
  (`erratum_eq17_counterexample`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_00805

open Finset

/-! ### 1. Palindromic-Difference and Mirror-Length Reformulations of CH -/

/-- Palindromic-difference form of the single-branch Collatz-Hailstone map (Eq. (13), line 653
of `arXiv:2408.00805v1`):
$$x \mapsto \left(\frac{\mathfrak{\Delta}\mathcal{P}_{2L}(x)}{2^{L - 1}}\right) x + 1.$$ -/
def chStepPalindromeRat (L x : ℕ) : ℚ :=
  ((diffEvenPalindrome L x : ℕ) : ℚ) / (2 : ℚ) ^ (L - 1) * (x : ℚ) + 1

/-- Definitional unfolding of `chStepPalindromeRat`. -/
lemma chStepPalindromeRat_def (L x : ℕ) :
    chStepPalindromeRat L x =
      ((diffEvenPalindrome L x : ℕ) : ℚ) / (2 : ℚ) ^ (L - 1) * (x : ℚ) + 1 :=
  rfl

/-- Eq. (13) agrees with `chStepRat x` for all $1 \le x < 2^L$. -/
theorem chStepPalindromeRat_eq_chStepRat {L x : ℕ} (hx1 : 1 ≤ x) (hxL : x < 2 ^ L) :
    chStepPalindromeRat L x = chStepRat x := by
  have ht_lt : tzs x < L :=
    lt_of_lt_of_le (tzs_lt_bitLen hx1) ((bitLen_le_iff_lt_two_pow x L).mpr hxL)
  rw [chStepPalindromeRat_def, chStepRat_def, diffEvenPalindrome_eq hx1 hxL]
  push_cast
  have hpow_ne1 : (2 : ℚ) ^ (L - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow_ne2 : (2 : ℚ) ^ tzs x ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsplit : (2 : ℚ) ^ (L - 1) = (2 : ℚ) ^ (L - tzs x - 1) * (2 : ℚ) ^ tzs x := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit]
  field_simp [hpow_ne1, hpow_ne2]

/-- Complement bit-length $\tilde{\mathfrak{l}}_L(x) = l_2(2^L - 1 - \mathcal{R}_L(x - 1))$
associated to the horizontal coordinate $\mathcal{R}_L(x - 1)$ of Figure 3 (lines 697–704). -/
def mirrorComplementLen (L x : ℕ) : ℕ :=
  bitLen (bitComplement L (reflect L (x - 1)))

/-- Definitional unfolding of `mirrorComplementLen`. -/
lemma mirrorComplementLen_def (L x : ℕ) :
    mirrorComplementLen L x = bitLen (bitComplement L (reflect L (x - 1))) :=
  rfl

/-- Exact evaluation $\tilde{\mathfrak{l}}_L(x) = L - t(x)$ for all $1 \le x < 2^L$. -/
theorem mirrorComplementLen_eq_sub_tzs {L x : ℕ} (hx1 : 1 ≤ x) (hxL : x < 2 ^ L) :
    mirrorComplementLen L x = L - tzs x := by
  have hx0 : x ≠ 0 := by omega
  have ht_lt : tzs x < L :=
    lt_of_lt_of_le (tzs_lt_bitLen hx1) ((bitLen_le_iff_lt_two_pow x L).mpr hxL)
  set t := tzs x
  set b := L - t - 1
  have hL_eq : (t + 1) + b = L := by omega
  obtain ⟨m, hm⟩ := odd_oddPart hx0
  have hx_fac : x = (2 * m + 1) * 2 ^ t := by
    calc
      x = oddPart x * 2 ^ t := (oddPart_mul_two_pow_tzs x).symm
      _ = (2 * m + 1) * 2 ^ t := by rw [hm]
  have hx_sub_decomp : x - 1 = (2 ^ t - 1) + m * 2 ^ (t + 1) := by
    have h1 : x = 2 ^ t + m * 2 ^ (t + 1) := by rw [hx_fac, pow_succ]; ring
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  have hlt_sub : 2 ^ t - 1 < 2 ^ (t + 1) := by
    have : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hr_sub : reflect L (x - 1) = reflect b m + (2 ^ (t + 1) - 2) * 2 ^ b := by
    rw [← hL_eq, hx_sub_decomp, reflect_add_two_pow_mul hlt_sub]
    have hsucc : reflect (t + 1) (2 ^ t - 1) = 2 ^ (t + 1) - 2 := by
      have hlt' : 2 ^ t - 1 < 2 ^ t := Nat.sub_lt (pow_pos (by omega) t) zero_lt_one
      rw [reflect_succ_of_lt hlt', ← mersenne_def, reflect_mersenne, mersenne_def, pow_succ']
      have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    rw [hsucc]
  have hm_lt : m < 2 ^ b := by
    have hmul : (2 * m + 1) * 2 ^ t < 2 ^ (t + 1) * 2 ^ b := by
      rw [← pow_add, hL_eq]
      exact hx_fac ▸ hxL
    rw [pow_succ', mul_right_comm 2 (2 ^ t) (2 ^ b)] at hmul
    have hlt2 : 2 * m + 1 < 2 * 2 ^ b := Nat.lt_of_mul_lt_mul_right hmul
    omega
  have hrm_lt : reflect b m < 2 ^ b := reflect_lt b m
  have hpow_L : 2 ^ L = 2 * 2 ^ b * 2 ^ t := by
    rw [← hL_eq, pow_add, pow_succ']
    ring
  have hpow_Lt : 2 ^ (L - t) = 2 * 2 ^ b := by
    rw [show L - t = b + 1 by omega, pow_succ']
  have hpow_b : 2 ^ (L - t - 1) = 2 ^ b := rfl
  have hr_bounds : 2 ^ L - 2 ^ (L - t) ≤ reflect L (x - 1) ∧
      reflect L (x - 1) < 2 ^ L - 2 ^ (L - t - 1) := by
    rw [hr_sub, hpow_Lt, hpow_b]
    have h2le : 2 ≤ 2 ^ (t + 1) := by
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hmul2 : (2 ^ (t + 1) - 2) * 2 ^ b = 2 ^ L - 2 * 2 ^ b := by
      have hprod : 2 ^ (t + 1) * 2 ^ b = 2 ^ L := by rw [← pow_add, hL_eq]
      have hleL : 2 * 2 ^ b ≤ 2 ^ L := by
        rw [← hpow_Lt]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      zify [h2le, hleL] at hprod ⊢
      linarith
    rw [hmul2]
    have h2b_le : 2 * 2 ^ b ≤ 2 ^ L := by
      rw [← hpow_Lt]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [mirrorComplementLen_def, bitComplement_def]
  apply le_antisymm
  · rw [bitLen_le_iff_lt_two_pow]
    omega
  · by_contra hlt
    push Not at hlt
    have hle : bitLen (2 ^ L - 1 - reflect L (x - 1)) ≤ L - t - 1 := by omega
    rw [bitLen_le_iff_lt_two_pow] at hle
    omega

/-- Piecewise-linear interpolant for $\mathcal{R}_L(x)$ (line 697 of `arXiv:2408.00805v1`):
for all $1 \le x < 2^L$,
$$\mathcal{R}_L(x) = \mathcal{R}_L(x - 1) - 2^L + 3 \cdot 2^{\tilde{\mathfrak{l}}_L(x) - 1}.$$ -/
theorem reflect_eq_interpolant {L x : ℕ} (hx1 : 1 ≤ x) (hxL : x < 2 ^ L) :
    (reflect L x : ℤ) =
      (reflect L (x - 1) : ℤ) - (2 : ℤ) ^ L +
        3 * (2 : ℤ) ^ (mirrorComplementLen L x - 1) := by
  have hdiff := diffReflect_eq hx1 hxL
  rw [diffReflect_def, ← mirrorComplementLen_eq_sub_tzs hx1 hxL] at hdiff
  linarith

/-- Eq. (16) (line 721 of `arXiv:2408.00805v1`): for all $1 \le x < 2^L$,
$$2 \left(\frac{\mathfrak{\Delta}\mathcal{R}_L(x)}{2^L} + 1\right) x + 1 =
2^{\tilde{\mathfrak{l}}_L(x) - L} (3x) + 1 = T_{\mathrm{CH}}(x).$$ -/
theorem chStepInterpolant_eq_chStepRat {L x : ℕ} (hx1 : 1 ≤ x) (hxL : x < 2 ^ L) :
    (2 : ℚ) ^ ((mirrorComplementLen L x : ℤ) - (L : ℤ)) * (3 * (x : ℚ)) + 1 =
      chStepRat x := by
  have ht_lt : tzs x < L :=
    lt_of_lt_of_le (tzs_lt_bitLen hx1) ((bitLen_le_iff_lt_two_pow x L).mpr hxL)
  rw [mirrorComplementLen_eq_sub_tzs hx1 hxL, chStepRat_def]
  have hexp : ((L - tzs x : ℕ) : ℤ) - (L : ℤ) = -(tzs x : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast]
  have hpow_ne : (2 : ℚ) ^ tzs x ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow_ne]

/-- Mirror bit-length form of the single-branch Collatz-Hailstone map (Eq. (17), line 732 of
`arXiv:2408.00805v1`):
$$x \mapsto 2^{l_2(\mathcal{R}_L(x)) - L} (3x) + 1.$$ -/
def chStepMirrorRat (L x : ℕ) : ℚ :=
  (2 : ℚ) ^ ((bitLen (reflect L x) : ℤ) - (L : ℤ)) * (3 * (x : ℚ)) + 1

/-- Definitional unfolding of `chStepMirrorRat`. -/
lemma chStepMirrorRat_def (L x : ℕ) :
    chStepMirrorRat L x =
      (2 : ℚ) ^ ((bitLen (reflect L x) : ℤ) - (L : ℤ)) * (3 * (x : ℚ)) + 1 :=
  rfl

/-- Eq. (17) coincides with `chStepRat x` for all $1 \le x < 2^L$. -/
theorem chStepMirrorRat_eq_chStepRat {L x : ℕ} (hx1 : 1 ≤ x) (hxL : x < 2 ^ L) :
    chStepMirrorRat L x = chStepRat x := by
  have hdual : bitLen (reflect L x) + tzs x = L := bitLen_reflect_add_tzs hx1 hxL
  rw [chStepMirrorRat_def, chStepRat_def]
  have hexp : (bitLen (reflect L x) : ℤ) - (L : ℤ) = -(tzs x : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast]
  have hpow_ne : (2 : ℚ) ^ tzs x ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow_ne]

/-! ### 2. Run-Length Encoding, Run-Length Dimension `rld`, and Mass Ratios -/

/-- Collapses a list of bits into maximal contiguous constant runs `(bit, count)`. -/
def bitRuns : List Bool → List (Bool × ℕ)
  | [] => []
  | b :: bs =>
    match bitRuns bs with
    | [] => [(b, 1)]
    | (c, k) :: rest => if b = c then (c, k + 1) :: rest else (b, 1) :: (c, k) :: rest

/-- Total length of all runs in `bitRuns bs` equals `bs.length`. -/
theorem sum_snd_bitRuns (bs : List Bool) :
    ((bitRuns bs).map Prod.snd).sum = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitRuns, List.length_cons]
    cases h : bitRuns bs with
    | nil =>
      rw [h] at ih
      simp only [List.map_nil, List.sum_nil] at ih
      simp [← ih]
    | cons p rest =>
      rcases p with ⟨c, k⟩
      rw [h] at ih
      simp only [List.map_cons, List.sum_cons] at ih
      dsimp only
      split_ifs <;> simp [← ih] <;> omega

private theorem bitRuns_append_singleton (bs : List Bool) (b : Bool) :
    bitRuns (bs ++ [b]) =
      match (bitRuns bs).reverse with
      | [] => [(b, 1)]
      | (c, k) :: revRest =>
        if c = b then revRest.reverse ++ [(c, k + 1)]
        else bitRuns bs ++ [(b, 1)] := by
  induction bs with
  | nil => simp [bitRuns]
  | cons a bs ih =>
    simp only [List.cons_append, bitRuns, ih]
    cases h : bitRuns bs with
    | nil =>
      have hbs : bs = [] := by
        have hlen := sum_snd_bitRuns bs
        rw [h] at hlen
        simpa using hlen.symm
      subst hbs
      simp only [List.reverse_nil]
      split_ifs with hab
      · subst hab; simp
      · simp [hab]
    | cons p rest =>
      rcases p with ⟨c, k⟩
      simp only [List.reverse_cons]
      cases hrev : rest.reverse with
      | nil =>
        have hrest : rest = [] := List.reverse_eq_nil_iff.mp hrev
        subst hrest
        simp only [List.nil_append, List.reverse_nil]
        split_ifs with hcb hac hab <;> simp_all
      | cons q revRest =>
        rcases q with ⟨d, m⟩
        by_cases h1 : a = c
        · subst h1
          by_cases h2 : d = b
          · subst h2; simp [hrev]
          · simp [hrev, h2]
        · by_cases h2 : d = b
          · subst h2; simp [hrev, h1]
          · simp [hrev, h1, h2]

/-- Reversing a boolean list reverses its `bitRuns` decomposition. -/
theorem bitRuns_reverse (bs : List Bool) :
    bitRuns bs.reverse = (bitRuns bs).reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, bitRuns_append_singleton, ih, List.reverse_reverse]
    simp only [bitRuns]
    cases h : bitRuns bs with
    | nil => simp
    | cons p rest =>
      rcases p with ⟨c, k⟩
      dsimp only
      by_cases hbc : b = c
      · subst hbc; simp
      · simp [hbc, Ne.symm hbc]

/-- Signed run-length encoding `rl(w)` of the length-$L$ binary expansion of `x`
(lines 433–445 of `arXiv:2408.00805v1`): negative entries count runs of `0`s and positive
entries count runs of `1`s. -/
def signedRunLengths (L x : ℕ) : List ℤ :=
  (bitRuns ((List.range L).map x.testBit)).map fun p ↦ if p.1 then (p.2 : ℤ) else -(p.2 : ℤ)

/-- Definitional unfolding of `signedRunLengths`. -/
lemma signedRunLengths_def (L x : ℕ) :
    signedRunLengths L x =
      (bitRuns ((List.range L).map x.testBit)).map fun p ↦ if p.1 then (p.2 : ℤ) else -(p.2 : ℤ) :=
  rfl

/-- Fixed-length run-length sum identity (line 444 of `arXiv:2408.00805v1`):
$$\sum_{i=0}^{m} |c_i| = L.$$ -/
theorem sum_natAbs_signedRunLengths (L x : ℕ) :
    ((signedRunLengths L x).map Int.natAbs).sum = L := by
  rw [signedRunLengths_def, List.map_map]
  have hcongr :
      ((bitRuns ((List.range L).map x.testBit)).map
        (Int.natAbs ∘ fun p : Bool × ℕ ↦ if p.1 then (p.2 : ℤ) else -(p.2 : ℤ))) =
      (bitRuns ((List.range L).map x.testBit)).map Prod.snd := by
    refine List.map_congr_left fun p _ ↦ ?_
    rcases p with ⟨_ | _, k⟩ <;> simp
  rw [hcongr, sum_snd_bitRuns, List.length_map, List.length_range]

/-- Run-Length Dimension `rld(L, x)` (line 769 of `arXiv:2408.00805v1`): the number of
maximal constant blocks in the length-$L$ binary expansion of `x`. -/
def rld (L x : ℕ) : ℕ :=
  (signedRunLengths L x).length

/-- Definitional unfolding of `rld`. -/
lemma rld_def (L x : ℕ) : rld L x = (signedRunLengths L x).length :=
  rfl

private theorem testBit_eq_decide_div_mod (x i : ℕ) :
    x.testBit i = decide ((x / 2 ^ i) % 2 = 1) := by
  induction i generalizing x with
  | zero => simp [Nat.testBit_zero]
  | succ i ih => rw [Nat.testBit_succ, ih (x / 2), Nat.div_div_eq_div_mul, pow_succ']

/-- Bit vector of `reflect L x` is the exact reversal of the bit vector of `x`. -/
theorem map_testBit_reflect (L x : ℕ) :
    (List.range L).map (reflect L x).testBit = ((List.range L).map x.testBit).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    rw [List.getElem_map, List.getElem_range, List.getElem_reverse, List.getElem_map,
      List.getElem_range]
    simp only [List.length_map, List.length_range, testBit_eq_decide_div_mod,
      div_two_pow_mod_reflect, hi1, ↓reduceIte]

/-- Reflection invariance of Run-Length Dimension (line 784 of `arXiv:2408.00805v1`):
$$rld(\mathcal{R}_L(n)) = rld(n) \quad \text{for all } n \in s(L).$$ -/
theorem rld_reflect (L x : ℕ) : rld L (reflect L x) = rld L x := by
  rw [rld_def, rld_def, signedRunLengths_def, signedRunLengths_def, List.length_map,
    List.length_map, map_testBit_reflect, bitRuns_reverse, List.length_reverse]

/-- Exact run-length dimension of powers of two $2^k$ in width $L$ ($k < L$, line 758):
`1` when $L = 1$, `2` at the boundary $k = 0$ or $k = L - 1$ ($L \ge 2$), and `3` in the
interior $0 < k < L - 1$ (corresponding to $\{\mathbf{0}^{c_0}, \mathbf{1}, \mathbf{0}^{c_2}\}$). -/
theorem rld_two_pow_le_three {L k : ℕ} (hk : k < L) : rld L (2 ^ k) ≤ 3 := by
  have hbits :
      (List.range L).map (2 ^ k).testBit =
        List.replicate k false ++ true :: List.replicate (L - 1 - k) false := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_append, List.length_replicate,
        List.length_cons]
      omega
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      rw [List.getElem_map, List.getElem_range, Nat.testBit_two_pow]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
        simp [Nat.ne_of_gt hik]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        rcases eq_or_lt_of_le (Nat.not_lt.mp hik) with rfl | hgt
        · simp
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i by omega)
          have hsub : k + 1 + d - k = d + 1 := by omega
          simp [hsub, Nat.ne_of_lt (show k < k + 1 + d by omega)]
  have hbitRuns_rep : ∀ (b : Bool) (n : ℕ),
      bitRuns (List.replicate n b) = if n = 0 then [] else [(b, n)] := by
    intro b n
    induction n with
    | zero => simp [bitRuns]
    | succ n ih =>
      rw [List.replicate_succ]
      simp only [bitRuns, ih]
      cases n <;> simp
  have hruns_rep : ∀ (b : Bool) (n : ℕ), (bitRuns (List.replicate n b)).length ≤ 1 := by
    intro b n
    rw [hbitRuns_rep]
    split_ifs <;> simp
  have hruns_cons : ∀ (b : Bool) (bs : List Bool),
      (bitRuns (b :: bs)).length ≤ (bitRuns bs).length + 1 := by
    intro b bs
    simp only [bitRuns]
    cases h : bitRuns bs with
    | nil => simp
    | cons p rest =>
      rcases p with ⟨c, k⟩
      dsimp only
      split_ifs <;> simp
  have hruns_cons_self : ∀ (b : Bool) (bs : List Bool),
      (bitRuns (b :: b :: bs)).length = (bitRuns (b :: bs)).length := by
    intro b bs
    simp only [bitRuns]
    cases h : bitRuns bs with
    | nil => simp
    | cons p rest =>
      rcases p with ⟨c, k⟩
      dsimp only
      by_cases hbc : b = c
      · subst hbc; simp
      · simp [hbc]
  have hruns_app : ∀ (n : ℕ) (b : Bool) (bs : List Bool),
      (bitRuns (List.replicate n b ++ bs)).length ≤ (bitRuns bs).length + 1 := by
    intro n b bs
    induction n with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simpa using hruns_cons b bs
      | succ n =>
        rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append,
          hruns_cons_self]
        simpa [List.replicate_succ] using ih
  rw [rld_def, signedRunLengths_def, List.length_map, hbits]
  calc
    (bitRuns (List.replicate k false ++ true :: List.replicate (L - 1 - k) false)).length ≤
        (bitRuns (true :: List.replicate (L - 1 - k) false)).length + 1 := hruns_app _ _ _
    _ ≤ ((bitRuns (List.replicate (L - 1 - k) false)).length + 1) + 1 :=
      Nat.add_le_add_right (hruns_cons _ _) 1
    _ ≤ (1 + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (hruns_rep _ _) 1) 1
    _ = 3 := rfl

/-- Odd integers in the Mersenne interval $s(L) = \{0, \dots, 2^L - 1\}$. -/
def oddMersenneRange (L : ℕ) : Finset ℕ :=
  (mersenneRange L).filter Odd

/-- Count of odd $x \in s(L)$ whose $3x + 1$ iterate has strictly smaller RLD at ambient width
$L + 2$ ($rld(3x + 1) < rld(x)$, numerator of $p_<$, Eq. (18)). -/
def rldDecreaseCount (L : ℕ) : ℕ :=
  ((oddMersenneRange L).filter fun x ↦ rld (L + 2) (3 * x + 1) < rld (L + 2) x).card

/-- Count of odd $x \in s(L)$ whose $3x + 1$ iterate has strictly larger RLD at ambient width
$L + 2$ ($rld(3x + 1) > rld(x)$, numerator of $p_>$, Eq. (18)). -/
def rldIncreaseCount (L : ℕ) : ℕ :=
  ((oddMersenneRange L).filter fun x ↦ rld (L + 2) x < rld (L + 2) (3 * x + 1)).card

/-- Block-decimation probability mass ratio $p_< / p_>$ on $s(L)$ (line 820). -/
def rldMassRatio (L : ℕ) : ℚ :=
  (rldDecreaseCount L : ℚ) / (rldIncreaseCount L : ℚ)

/-- Mirror bit-length difference $\delta_R(L, x) = l_2(3x + 1) - l_2(\mathcal{R}_{L + 2}(3x + 1))$
(Eq. (19), line 827 of `arXiv:2408.00805v1`). -/
def mirrorLenDiff (L x : ℕ) : ℤ :=
  (bitLen (3 * x + 1) : ℤ) - (bitLen (reflect (L + 2) (3 * x + 1)) : ℤ)

/-- Count of odd $x \in s(L)$ with $\delta_R(L, x) < 0$ (numerator of $q_<$, Eq. (20)). -/
def mirrorLenDecreaseCount (L : ℕ) : ℕ :=
  ((oddMersenneRange L).filter fun x ↦ mirrorLenDiff L x < 0).card

/-- Count of odd $x \in s(L)$ with $\delta_R(L, x) > 0$ (numerator of $q_>$, Eq. (20)). -/
def mirrorLenIncreaseCount (L : ℕ) : ℕ :=
  ((oddMersenneRange L).filter fun x ↦ 0 < mirrorLenDiff L x).card

/-- Mirror-length probability mass ratio $q_< / q_>$ on $s(L)$ (line 836). -/
def mirrorLenMassRatio (L : ℕ) : ℚ :=
  (mirrorLenDecreaseCount L : ℚ) / (mirrorLenIncreaseCount L : ℚ)

/-! ### 3. Compiling Verification Witnesses for Formalization Notes
(`README.md#formalization-notes`) -/

/-- Counterexample to the literal $i = 0$ lower summation bound in `Raptis-HailstoneV3-2024.tex`
line 121 (`arXiv:2408.00805v1`): at $x = 1$, $\sum_{i=0}^{l_2(1)} \mathbf{1}_{2^i \mid 1} = 1 \ne
0 = t(1)$. -/
theorem erratum_line121_counterexample :
    (∑ i ∈ Icc 0 (bitLen 1), if 1 % 2 ^ i = 0 then 1 else 0) ≠ tzs 1 := by
  rw [bitLen_one, tzs_one]
  have hset : Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
  rw [hset]
  simp

/-- Counterexample to the literal outer reflection index $L$ (instead of $2L$) in
`Raptis-HailstoneV3-2024.tex` line 407 (`arXiv:2408.00805v1`): at $L = 1, x = 0, y = 1$,
$\mathcal{R}_1(0 + 1 \cdot 2^1) = 0 \ne 1 = \mathcal{R}_1(1) + \mathcal{R}_1(0) \cdot 2^1$. -/
theorem erratum_line407_counterexample :
    reflect 1 (0 + 1 * 2 ^ 1) ≠ reflect 1 1 + reflect 1 0 * 2 ^ 1 := by
  rw [reflect_eq_sum, reflect_eq_sum, reflect_zero]
  simp

/-- Counterexample to Corollary 1A (`Raptis-HailstoneV3-2024.tex` line 623, `arXiv:2408.00805v1`)
with upper summation bound $2^k$ instead of $n$: at $k = 2, n = 3$,
$\mathcal{P}_4(3) = 15 \ne 33 / 2 = 3 \cdot 2^1 \sum_{j=1}^{2^2} 2^{-t(j)}$. -/
theorem erratum_corollary1A_counterexample :
    (evenPalindrome 2 3 : ℚ) ≠
      3 * (2 : ℚ) ^ (2 - 1) * ∑ j ∈ Icc 1 (2 ^ 2), ((2 : ℚ) ^ tzs j)⁻¹ := by
  have hm2 : mersenne 2 = 3 := by
    rw [mersenne_def]
    norm_num
  have h1 : evenPalindrome 2 3 = 15 := by
    rw [evenPalindrome_def, ← hm2, reflect_mersenne, hm2]
    norm_num
  have h2 : tzs 1 = 0 := tzs_one
  have h3 : tzs 2 = 1 := by
    have := tzs_two_mul (x := 1) one_ne_zero
    simpa [tzs_one] using this
  have h4 : tzs 3 = 0 := tzs_of_odd ⟨1, rfl⟩
  have h5 : tzs 4 = 2 := by
    have := tzs_two_mul (x := 2) (by omega)
    simpa [h3] using this
  rw [h1]
  have hsum : (∑ j ∈ Icc 1 (2 ^ 2), ((2 : ℚ) ^ tzs j)⁻¹) = 11 / 4 := by
    have hset : Icc 1 (2 ^ 2) = ({1, 2, 3, 4} : Finset ℕ) := by decide
    rw [hset]
    simp [h2, h3, h4, h5]
    norm_num
  rw [show (2 : ℚ) ^ (2 - 1) = 2 by norm_num, hsum]
  norm_num

/-- Counterexample to the literal auxiliary bit-length $\mathfrak{l}(x) = l_2(2^L - x - 1)$ in
`Raptis-HailstoneV3-2024.tex` line 703 (`arXiv:2408.00805v1`): at $(L, x) = (3, 2)$,
$\mathcal{R}_3(2) = 2$ while $\mathcal{R}_3(1) - 2^3 + 3 \cdot 2^{l_2(2^3 - 2 - 1) - 1} = 8$. -/
theorem erratum_line703_counterexample :
    (reflect 3 2 : ℤ) ≠
      (reflect 3 1 : ℤ) - (2 : ℤ) ^ 3 + 3 * (2 : ℤ) ^ (bitLen (2 ^ 3 - 2 - 1) - 1) := by
  have hr2 : reflect 3 2 = 2 := by
    simpa using reflect_two_pow (L := 3) (k := 1) (by omega)
  have hr1 : reflect 3 1 = 4 := by
    simpa using reflect_one (L := 3) (by omega)
  have hb5 : bitLen (2 ^ 3 - 2 - 1) = 3 := by
    apply le_antisymm
    · rw [bitLen_le_iff_lt_two_pow]; norm_num
    · by_contra hlt
      have hle : bitLen (2 ^ 3 - 2 - 1) ≤ 2 := by omega
      rw [bitLen_le_iff_lt_two_pow] at hle
      norm_num at hle
  rw [hr2, hr1, hb5]
  norm_num

/-- Counterexample to the sign of the exponent in Eq. (17) (`Raptis-HailstoneV3-2024.tex`
line 732, `arXiv:2408.00805v1`): at $(L, x) = (3, 2)$,
$2^{3 - l_2(\mathcal{R}_3(2))} (3 \cdot 2) + 1 = 13 \ne 4 = T_{\mathrm{CH}}(2)$. -/
theorem erratum_eq17_counterexample :
    (2 : ℚ) ^ ((3 : ℤ) - (bitLen (reflect 3 2) : ℤ)) * (3 * (2 : ℚ)) + 1 ≠
      chStepRat 2 := by
  have hr2 : reflect 3 2 = 2 := by
    simpa using reflect_two_pow (L := 3) (k := 1) (by omega)
  have hb2 : bitLen 2 = 2 := by
    have := bitLen_two_mul (x := 1) le_rfl
    simpa [bitLen_one] using this
  have ht2 : tzs 2 = 1 := by
    have := tzs_two_mul (x := 1) one_ne_zero
    simpa [tzs_one] using this
  rw [hr2, hb2, chStepRat_def, ht2]
  norm_num

end Papers.arxiv_2408_00805
