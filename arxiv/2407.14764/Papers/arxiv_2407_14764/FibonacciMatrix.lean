module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Gouveia, Amy Wiebe, "A Yannakakis-type
   theorem for lifts of affine semigroups", arXiv:2407.14764, https://arxiv.org/abs/2407.14764,
   DOI: https://doi.org/10.1137/24m1683470. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2407_14764.NonnegIntRank

import PaperLib.Data.Nat.Zeckendorf

/-!
# Fibonacci Slack Matrices, Toeplitz Submatrices, and Nonnegative Integer Rank Growth

Fibonacci determinant and square identities, primal/dual generator families, the `(n + 3) × (n + 2)`
Fibonacci slack matrix `S_n^{\mathbb{Z}}`, its `(n + 1) × (n + 1)` Toeplitz submatrix `M_n`, and
recursive unboundedness of nonnegative integer rank at fixed nonnegative real rank `2` under
standard Lean axioms:
- Cassini, even/odd Catalan, signed d'Ocagne, and consecutive odd-square Fibonacci identities;
- explicit primal and dual generator vectors `fibPrimalVec` and `fibDualVec` whose inner products
  form `fibSlackMatrix`, together with its Toeplitz submatrix `fibToeplitzMatrix` and the identities
  `\mathrm{rank}(M_n) = \mathrm{rank}^+(M_n) = \mathrm{rank}(S_n^{\mathbb{Z}}) =
  \mathrm{rank}^+(S_n^{\mathbb{Z}}) = 2` for `1 ≤ n`;
- the entry-sum formula `\|M_k\|_1 = F_{2k + 1} + F_{2k + 3} - 2`, the `2 × 2` recursive block
  decomposition of `M_{2n + 1}`, the rank-growth step
  `\mathrm{rank}_{\mathbb{Z}}^+(M_n) + 1 ≤ \mathrm{rank}_{\mathbb{Z}}^+(M_{2n + 1})`, and
  arbitrarily small ratios `\mathrm{rank}^+(M) / \mathrm{rank}_{\mathbb{Z}}^+(M)` among matrices
  with `\mathrm{rank}^+(M) = 2`.

## Main declarations

- `Papers.«arxiv-2407.14764».fib_sub_one_mul_fib_add_one_sub_sq`,
  `Papers.«arxiv-2407.14764».fib_two_mul_add_two_mul_fib_two_mul_sub_two`,
  `Papers.«arxiv-2407.14764».fib_two_mul_add_three_mul_fib_two_mul_sub_one`,
  `Papers.«arxiv-2407.14764».fib_two_mul_sub_one_mul_fib_two_mul_add_three_sub_sq`,
  `Papers.«arxiv-2407.14764».fib_two_mul_add_one_mul_fib_two_mul_add_five_sub_sq`,
  `Papers.«arxiv-2407.14764».fib_odd_mul_fib_even_sub_fib_odd_mul_fib_even`,
  `Papers.«arxiv-2407.14764».fib_two_mul_add_one_add_fib_two_mul_add_three_sq`
- `Papers.«arxiv-2407.14764».fibPrimalVec`,
  `Papers.«arxiv-2407.14764».fibDualVec`,
  `Papers.«arxiv-2407.14764».fibSlackMatrix`,
  `Papers.«arxiv-2407.14764».fibSlackMatrix_coe_int_eq_dotProduct`,
  `Papers.«arxiv-2407.14764».fibPrimalVec_dotProduct_fibDualVec_nonneg`,
  `Papers.«arxiv-2407.14764».map_natCast_real_fibSlackMatrix_eq_mul_transpose`
- `Papers.«arxiv-2407.14764».fibToeplitzMatrix`,
  `Papers.«arxiv-2407.14764».fibToeplitzMatrix_eq_submatrix`,
  `Papers.«arxiv-2407.14764».nonnegIntRank_fibToeplitzMatrix_le_fibSlackMatrix`,
  `Papers.«arxiv-2407.14764».rank_map_natCast_fibToeplitzMatrix`,
  `Papers.«arxiv-2407.14764».nonnegRank_map_natCast_fibToeplitzMatrix`,
  `Papers.«arxiv-2407.14764».rank_map_natCast_fibSlackMatrix`,
  `Papers.«arxiv-2407.14764».nonnegRank_map_natCast_fibSlackMatrix`
- `Papers.«arxiv-2407.14764».entrySum_fibToeplitzMatrix_add_two`,
  `Papers.«arxiv-2407.14764».entrySum_fibToeplitzMatrix`,
  `Papers.«arxiv-2407.14764».fibToeplitzMatrix_two_mul_add_one_submatrix`,
  `Papers.«arxiv-2407.14764».two_le_nonnegIntRank_of_nonnegRank_eq_two`,
  `Papers.«arxiv-2407.14764».nonnegIntRank_fibToeplitzMatrix_two_mul_add_one`,
  `Papers.«arxiv-2407.14764».add_two_le_nonnegIntRank_fibToeplitzMatrix_two_pow_sub_one`,
  `Papers.«arxiv-2407.14764».exists_le_nonnegIntRank_fibToeplitzMatrix`,
  `Papers.«arxiv-2407.14764».exists_le_nonnegIntRank_fibSlackMatrix`,
  `Papers.«arxiv-2407.14764».exists_nonnegRank_eq_two_and_ratio_lt`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- Section 5.1 (`\label{sec:fib}`), Catalan and d'Ocagne identities (lines 634, 673–675, 745–747):
  `fib_sub_one_mul_fib_add_one_sub_sq`, `fib_two_mul_add_two_mul_fib_two_mul_sub_two`,
  `fib_two_mul_add_three_mul_fib_two_mul_sub_one`,
  `fib_two_mul_sub_one_mul_fib_two_mul_add_three_sub_sq`,
  `fib_two_mul_add_one_mul_fib_two_mul_add_five_sub_sq`,
  `fib_odd_mul_fib_even_sub_fib_odd_mul_fib_even`,
  `fib_two_mul_add_one_add_fib_two_mul_add_three_sq`.
- Section 5.1, Lemma 5.4 slack matrix entries, Toeplitz submatrix `\eqref{eq:fibmatrix}`, and
  rank-`2` properties (lines 645–692): `fibPrimalVec`, `fibDualVec`, `fibSlackMatrix`,
  `fibSlackMatrix_coe_int_eq_dotProduct`, `fibPrimalVec_dotProduct_fibDualVec_nonneg`,
  `map_natCast_real_fibSlackMatrix_eq_mul_transpose`, `fibToeplitzMatrix`,
  `fibToeplitzMatrix_eq_submatrix`, `nonnegIntRank_fibToeplitzMatrix_le_fibSlackMatrix`,
  `rank_map_natCast_fibToeplitzMatrix`, `nonnegRank_map_natCast_fibToeplitzMatrix`,
  `rank_map_natCast_fibSlackMatrix`, `nonnegRank_map_natCast_fibSlackMatrix`.
- Proposition 5.6 (lines 734–748): `entrySum_fibToeplitzMatrix_add_two`,
  `entrySum_fibToeplitzMatrix`, `fibToeplitzMatrix_two_mul_add_one_submatrix`,
  `two_le_nonnegIntRank_of_nonnegRank_eq_two`, `nonnegIntRank_fibToeplitzMatrix_two_mul_add_one`,
  `add_two_le_nonnegIntRank_fibToeplitzMatrix_two_pow_sub_one`,
  `exists_le_nonnegIntRank_fibToeplitzMatrix`, `exists_le_nonnegIntRank_fibSlackMatrix`.
- Corollary 5.7 (lines 752–754): `exists_nonnegRank_eq_two_and_ratio_lt`.
-/

public section

namespace Papers.arxiv_2407_14764

open Matrix
open scoped NNReal

/-! ### 1. Fibonacci Determinant and Square Identities -/

section FibonacciIdentities

/-- Cassini's identity over `ℤ` in centered form: for `1 ≤ m`,
`F_{m - 1} F_{m + 1} - F_m^2 = (-1)^m`. -/
theorem fib_sub_one_mul_fib_add_one_sub_sq {m : ℕ} (hm : 1 ≤ m) :
    (Nat.fib (m - 1) : ℤ) * Nat.fib (m + 1) - (Nat.fib m : ℤ) ^ 2 = (-1) ^ m := by
  rw [mul_comm]
  exact Nat.fib_add_one_mul_fib_sub_one_sub_sq hm

/-- Even-index Catalan identity over `ℤ`: for `1 ≤ n`,
`F_{2n + 2} F_{2n - 2} = F_{2n}^2 - 1`. -/
theorem fib_two_mul_add_two_mul_fib_two_mul_sub_two {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (2 * n + 2) : ℤ) * Nat.fib (2 * n - 2) = (Nat.fib (2 * n) : ℤ) ^ 2 - 1 := by
  have hcat := Nat.fib_sq_sub_fib_add_mul_fib_sub (n := 2 * n) (r := 2) (by omega)
  have heven : (-1 : ℤ) ^ (2 * n - 2) = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show 2 * (k + 1) - 2 = 2 * k by omega, pow_mul]
    norm_num
  rw [heven, Nat.fib_two] at hcat
  norm_num at hcat
  linarith

/-- Odd-index Catalan product identity over `ℤ`: for `1 ≤ k`,
`F_{2k + 3} F_{2k - 1} = F_{2k + 1}^2 + 1`. -/
theorem fib_two_mul_add_three_mul_fib_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (2 * k + 3) : ℤ) * Nat.fib (2 * k - 1) = (Nat.fib (2 * k + 1) : ℤ) ^ 2 + 1 := by
  have hcat := Nat.fib_sq_sub_fib_add_mul_fib_sub (n := 2 * k + 1) (r := 2) (by omega)
  have hodd : (-1 : ℤ) ^ (2 * k + 1 - 2) = -1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega, pow_add, pow_mul]
    norm_num
  rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 - 2 = 2 * k - 1 by omega,
    Nat.fib_two] at hcat
  rw [show 2 * k + 1 - 2 = 2 * k - 1 by omega] at hodd
  rw [hodd] at hcat
  norm_num at hcat
  linarith

/-- Odd-index Catalan determinant identity over `ℤ` for `1 ≤ k`:
`F_{2k - 1} F_{2k + 3} - F_{2k + 1}^2 = 1`. -/
theorem fib_two_mul_sub_one_mul_fib_two_mul_add_three_sub_sq {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (2 * k - 1) : ℤ) * Nat.fib (2 * k + 3) - (Nat.fib (2 * k + 1) : ℤ) ^ 2 = 1 := by
  linarith [fib_two_mul_add_three_mul_fib_two_mul_sub_one hk]

/-- Shifted odd-index Catalan determinant identity over `ℤ` for every `k : ℕ`:
`F_{2k + 1} F_{2k + 5} - F_{2k + 3}^2 = 1`. -/
theorem fib_two_mul_add_one_mul_fib_two_mul_add_five_sub_sq (k : ℕ) :
    (Nat.fib (2 * k + 1) : ℤ) * Nat.fib (2 * k + 5) - (Nat.fib (2 * k + 3) : ℤ) ^ 2 = 1 := by
  have h := fib_two_mul_sub_one_mul_fib_two_mul_add_three_sub_sq (k := k + 1) (by omega)
  rwa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) + 3 = 2 * k + 5 by ring,
    show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at h

/-- Signed d'Ocagne identity for odd/even Fibonacci inner products:
`F_{2k + 1} F_{2l + 2} - F_{2k + 3} F_{2l} = F_{|2(k + 1 - l) - 1|}`. -/
theorem fib_odd_mul_fib_even_sub_fib_odd_mul_fib_even (k l : ℕ) :
    (Nat.fib (2 * k + 1) : ℤ) * Nat.fib (2 * l + 2) -
        (Nat.fib (2 * k + 3) : ℤ) * Nat.fib (2 * l) =
      Nat.fib ((2 * ((k : ℤ) + 1 - (l : ℤ)) - 1).natAbs) := by
  have hl2 : (Nat.fib (2 * l + 2) : ℤ) = Nat.fib (2 * l) + Nat.fib (2 * l + 1) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * l)
  have hk3 : (Nat.fib (2 * k + 3) : ℤ) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * k + 1)
  have hstep :
      (Nat.fib (2 * k + 1) : ℤ) * Nat.fib (2 * l + 2) -
          (Nat.fib (2 * k + 3) : ℤ) * Nat.fib (2 * l) =
        (Nat.fib (2 * k + 1) : ℤ) * Nat.fib (2 * l + 1) -
          (Nat.fib (2 * k + 2) : ℤ) * Nat.fib (2 * l) := by
    rw [hl2, hk3]
    ring
  rw [hstep]
  rcases le_or_gt l k with hlk | hkl
  · have hdoc := Nat.fib_mul_fib_succ_sub (m := 2 * k + 1) (n := 2 * l) (by omega)
    have hpow : (-1 : ℤ) ^ (2 * l) = 1 := by
      rw [pow_mul]
      norm_num
    have habs : (2 * ((k : ℤ) + 1 - (l : ℤ)) - 1).natAbs = 2 * k + 1 - 2 * l := by omega
    rw [habs]
    simpa [hpow] using hdoc
  · have hdoc := Nat.fib_mul_fib_succ_sub (m := 2 * l) (n := 2 * k + 1) (by omega)
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have habs : (2 * ((k : ℤ) + 1 - (l : ℤ)) - 1).natAbs = 2 * l - (2 * k + 1) := by omega
    rw [habs]
    rw [hpow] at hdoc
    linarith

private lemma sum_range_fib_two_mul_add_one (m : ℕ) :
    ∑ r ∈ Finset.range m, Nat.fib (2 * r + 1) = Nat.fib (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 2 by ring, Nat.fib_add_two]

private lemma sum_fin_fib_two_mul_add_one (m : ℕ) :
    ∑ r : Fin m, Nat.fib (2 * (r : ℕ) + 1) = Nat.fib (2 * m) := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ Nat.fib (2 * r + 1)) m, sum_range_fib_two_mul_add_one]

/-- Square identity for consecutive odd-indexed Fibonacci numbers:
`(F_{2n + 1} + F_{2n + 3})^2 = F_{4n + 3} + F_{4n + 5} + 2`. -/
theorem fib_two_mul_add_one_add_fib_two_mul_add_three_sq (n : ℕ) :
    (Nat.fib (2 * n + 1) + Nat.fib (2 * n + 3)) ^ 2 =
      Nat.fib (4 * n + 3) + Nat.fib (4 * n + 5) + 2 := by
  have h4n3 : Nat.fib (4 * n + 3) = Nat.fib (2 * n + 2) ^ 2 + Nat.fib (2 * n + 1) ^ 2 := by
    simpa [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring] using
      Nat.fib_two_mul_add_one (2 * n + 1)
  have h4n5 : Nat.fib (4 * n + 5) = Nat.fib (2 * n + 3) ^ 2 + Nat.fib (2 * n + 2) ^ 2 := by
    simpa [show 2 * (2 * n + 2) + 1 = 4 * n + 5 by ring] using
      Nat.fib_two_mul_add_one (2 * n + 2)
  have hcass : Nat.fib (2 * n + 1) * Nat.fib (2 * n + 3) = Nat.fib (2 * n + 2) ^ 2 + 1 := by
    have hz := fib_sub_one_mul_fib_add_one_sub_sq (m := 2 * n + 2) (by omega)
    have hpow : (-1 : ℤ) ^ (2 * n + 2) = 1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * n + 2 + 1 = 2 * n + 3 by omega,
      hpow] at hz
    have hz' :
        (Nat.fib (2 * n + 1) : ℤ) * Nat.fib (2 * n + 3) =
          (Nat.fib (2 * n + 2) : ℤ) ^ 2 + 1 := by
      linarith
    exact_mod_cast hz'
  calc
    (Nat.fib (2 * n + 1) + Nat.fib (2 * n + 3)) ^ 2
        = Nat.fib (2 * n + 1) ^ 2 + 2 * (Nat.fib (2 * n + 1) * Nat.fib (2 * n + 3)) +
            Nat.fib (2 * n + 3) ^ 2 := by ring
    _ = Nat.fib (4 * n + 3) + Nat.fib (4 * n + 5) + 2 := by
        rw [hcass, h4n3, h4n5]
        ring

end FibonacciIdentities

/-! ### 2. Primal/Dual Generators, Fibonacci Slack Matrix, and Toeplitz Submatrix -/

section FibonacciMatrices

/-- Ordered primal generator vectors `(a_0, ..., a_{n + 2})` in `ℤ²` of the `n`-th Fibonacci
affine semigroup: `a_0 = (F_{2n}, F_{2n + 2})`, `a_1 = (1, 0)`, `a_2 = (1, 1)`, and
`a_{k + 3} = (F_{2k + 1}, F_{2k + 3})` for `k < n`. -/
def fibPrimalVec (n : ℕ) (i : Fin (n + 3)) : Fin 2 → ℤ :=
  match i with
  | ⟨0, _⟩ => ![(Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 2) : ℤ)]
  | ⟨1, _⟩ => ![1, 0]
  | ⟨2, _⟩ => ![1, 1]
  | ⟨k + 3, _⟩ => ![(Nat.fib (2 * k + 1) : ℤ), (Nat.fib (2 * k + 3) : ℤ)]

theorem fibPrimalVec_def (n : ℕ) (i : Fin (n + 3)) :
    fibPrimalVec n i =
      match i with
      | ⟨0, _⟩ => ![(Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 2) : ℤ)]
      | ⟨1, _⟩ => ![1, 0]
      | ⟨2, _⟩ => ![1, 1]
      | ⟨k + 3, _⟩ => ![(Nat.fib (2 * k + 1) : ℤ), (Nat.fib (2 * k + 3) : ℤ)] := by
  rfl

@[simp, grind =]
theorem fibPrimalVec_zero (n : ℕ) :
    fibPrimalVec n 0 = ![(Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 2) : ℤ)] := by
  rfl

@[simp, grind =]
theorem fibPrimalVec_one (n : ℕ) :
    fibPrimalVec n 1 = ![1, 0] := by
  rw [show (1 : Fin (n + 3)) = ⟨1, by omega⟩ from Fin.ext (Fin.val_one (n + 1))]
  rfl

@[simp, grind =]
theorem fibPrimalVec_mk_two (n : ℕ) (h : 2 < n + 3) :
    fibPrimalVec n ⟨2, h⟩ = ![1, 1] := by
  rfl

@[simp, grind =]
theorem fibPrimalVec_mk_add_three (n k : ℕ) (hk : k + 3 < n + 3) :
    fibPrimalVec n ⟨k + 3, hk⟩ = ![(Nat.fib (2 * k + 1) : ℤ), (Nat.fib (2 * k + 3) : ℤ)] := by
  rfl

/-- Ordered dual generator vectors `(b_0, ..., b_{n + 1})` in `ℤ²` of the `n`-th Fibonacci affine
semigroup: `b_0 = (0, 1)` and `b_{l + 1} = (F_{2l + 2}, -F_{2l})` for `l ≤ n`. -/
def fibDualVec (n : ℕ) (j : Fin (n + 2)) : Fin 2 → ℤ :=
  match j with
  | ⟨0, _⟩ => ![0, 1]
  | ⟨l + 1, _⟩ => ![(Nat.fib (2 * l + 2) : ℤ), -(Nat.fib (2 * l) : ℤ)]

theorem fibDualVec_def (n : ℕ) (j : Fin (n + 2)) :
    fibDualVec n j =
      match j with
      | ⟨0, _⟩ => ![0, 1]
      | ⟨l + 1, _⟩ => ![(Nat.fib (2 * l + 2) : ℤ), -(Nat.fib (2 * l) : ℤ)] := by
  rfl

@[simp, grind =]
theorem fibDualVec_zero (n : ℕ) :
    fibDualVec n 0 = ![0, 1] := by
  rfl

@[simp, grind =]
theorem fibDualVec_succ (n : ℕ) (l : Fin (n + 1)) :
    fibDualVec n l.succ =
      ![(Nat.fib (2 * (l : ℕ) + 2) : ℤ), -(Nat.fib (2 * (l : ℕ)) : ℤ)] := by
  rfl

@[simp, grind =]
theorem fibDualVec_mk_add_one (n l : ℕ) (hl : l + 1 < n + 2) :
    fibDualVec n ⟨l + 1, hl⟩ = ![(Nat.fib (2 * l + 2) : ℤ), -(Nat.fib (2 * l) : ℤ)] := by
  rfl

/-- The `(n + 3) × (n + 2)` nonnegative integer slack matrix `S_n^ℤ` of the `n`-th Fibonacci
affine semigroup. -/
def fibSlackMatrix (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 2)) ℕ :=
  of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Nat.fib (2 * n + 2)
    | ⟨0, _⟩, ⟨l + 1, _⟩ => Nat.fib (2 * (n - l))
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨l + 1, _⟩ => Nat.fib (2 * l + 2)
    | ⟨2, _⟩, ⟨0, _⟩ => Nat.fib 1
    | ⟨2, _⟩, ⟨l + 1, _⟩ => Nat.fib (2 * l + 1)
    | ⟨k + 3, _⟩, ⟨0, _⟩ => Nat.fib (2 * k + 3)
    | ⟨k + 3, _⟩, ⟨l + 1, _⟩ => Nat.fib ((2 * ((k : ℤ) + 1 - (l : ℤ)) - 1).natAbs)

theorem fibSlackMatrix_def (n : ℕ) :
    fibSlackMatrix n =
      of fun (i : Fin (n + 3)) (j : Fin (n + 2)) ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => Nat.fib (2 * n + 2)
        | ⟨0, _⟩, ⟨l + 1, _⟩ => Nat.fib (2 * (n - l))
        | ⟨1, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨l + 1, _⟩ => Nat.fib (2 * l + 2)
        | ⟨2, _⟩, ⟨0, _⟩ => Nat.fib 1
        | ⟨2, _⟩, ⟨l + 1, _⟩ => Nat.fib (2 * l + 1)
        | ⟨k + 3, _⟩, ⟨0, _⟩ => Nat.fib (2 * k + 3)
        | ⟨k + 3, _⟩, ⟨l + 1, _⟩ => Nat.fib ((2 * ((k : ℤ) + 1 - (l : ℤ)) - 1).natAbs) := by
  rfl

@[simp, grind =]
theorem fibSlackMatrix_zero_zero (n : ℕ) :
    fibSlackMatrix n 0 0 = Nat.fib (2 * n + 2) := by
  rfl

@[simp, grind =]
theorem fibSlackMatrix_zero_succ (n : ℕ) (l : Fin (n + 1)) :
    fibSlackMatrix n 0 l.succ = Nat.fib (2 * (n - (l : ℕ))) := by
  rfl

@[simp, grind =]
theorem fibSlackMatrix_zero_mk_add_one (n l : ℕ) (hl : l + 1 < n + 2) :
    fibSlackMatrix n 0 ⟨l + 1, hl⟩ = Nat.fib (2 * (n - l)) := by
  rfl

@[simp, grind =]
theorem fibSlackMatrix_one_zero (n : ℕ) :
    fibSlackMatrix n 1 0 = 0 := by
  rw [show (1 : Fin (n + 3)) = ⟨1, by omega⟩ from Fin.ext (Fin.val_one (n + 1))]
  rfl

@[simp, grind =]
theorem fibSlackMatrix_one_succ (n : ℕ) (l : Fin (n + 1)) :
    fibSlackMatrix n 1 l.succ = Nat.fib (2 * (l : ℕ) + 2) := by
  rw [show (1 : Fin (n + 3)) = ⟨1, by omega⟩ from Fin.ext (Fin.val_one (n + 1))]
  rfl

@[simp, grind =]
theorem fibSlackMatrix_one_mk_add_one (n l : ℕ) (hl : l + 1 < n + 2) :
    fibSlackMatrix n 1 ⟨l + 1, hl⟩ = Nat.fib (2 * l + 2) := by
  rw [show (1 : Fin (n + 3)) = ⟨1, by omega⟩ from Fin.ext (Fin.val_one (n + 1))]
  rfl

@[simp, grind =]
theorem fibSlackMatrix_mk_two_zero (n : ℕ) (hi : 2 < n + 3) :
    fibSlackMatrix n ⟨2, hi⟩ 0 = 1 := by
  rfl

@[simp, grind =]
theorem fibSlackMatrix_mk_two_succ (n : ℕ) (hi : 2 < n + 3) (l : Fin (n + 1)) :
    fibSlackMatrix n ⟨2, hi⟩ l.succ = Nat.fib (2 * (l : ℕ) + 1) := by
  rfl

@[simp, grind =]
theorem fibSlackMatrix_mk_two_mk_add_one (n l : ℕ) (hi : 2 < n + 3) (hl : l + 1 < n + 2) :
    fibSlackMatrix n ⟨2, hi⟩ ⟨l + 1, hl⟩ = Nat.fib (2 * l + 1) := by
  rfl

@[simp, grind =]
theorem fibSlackMatrix_mk_add_three_zero (n k : ℕ) (hk : k + 3 < n + 3) :
    fibSlackMatrix n ⟨k + 3, hk⟩ 0 = Nat.fib (2 * k + 3) := by
  rfl

@[simp, grind =]
theorem fibSlackMatrix_mk_add_three_succ (n k : ℕ) (hk : k + 3 < n + 3) (l : Fin (n + 1)) :
    fibSlackMatrix n ⟨k + 3, hk⟩ l.succ =
      Nat.fib ((2 * ((k : ℤ) + 1 - (l : ℤ)) - 1).natAbs) := by
  rfl

@[simp, grind =]
theorem fibSlackMatrix_mk_add_three_mk_add_one (n k l : ℕ) (hk : k + 3 < n + 3)
    (hl : l + 1 < n + 2) :
    fibSlackMatrix n ⟨k + 3, hk⟩ ⟨l + 1, hl⟩ =
      Nat.fib ((2 * ((k : ℤ) + 1 - (l : ℤ)) - 1).natAbs) := by
  rfl

/-- Every entry of `fibSlackMatrix n` cast to `ℤ` equals the inner product of the corresponding
primal generator `fibPrimalVec n i` and dual generator `fibDualVec n j`. -/
@[simp, grind =]
theorem fibSlackMatrix_coe_int_eq_dotProduct (n : ℕ) (i : Fin (n + 3)) (j : Fin (n + 2)) :
    ((fibSlackMatrix n i j : ℕ) : ℤ) = fibPrimalVec n i ⬝ᵥ fibDualVec n j := by
  rcases i with ⟨_ | _ | _ | k, hi⟩ <;> rcases j with ⟨_ | l, hj⟩ <;>
    dsimp only [fibSlackMatrix, fibPrimalVec, fibDualVec, of_apply]
  · simp [dotProduct, Fin.sum_univ_two]
  · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one,
      cons_val_fin_one, mul_neg]
    have hl2 : (Nat.fib (2 * l + 2) : ℤ) = Nat.fib (2 * l) + Nat.fib (2 * l + 1) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * l)
    have hn2 : (Nat.fib (2 * n + 2) : ℤ) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * n)
    have hdoc := Nat.fib_mul_fib_succ_sub (m := 2 * n) (n := 2 * l) (by omega)
    have hpow : (-1 : ℤ) ^ (2 * l) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, show 2 * n - 2 * l = 2 * (n - l) by omega] at hdoc
    rw [hl2, hn2]
    linarith
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
  · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one,
      cons_val_fin_one, one_mul]
    have hl2 : (Nat.fib (2 * l + 2) : ℤ) = Nat.fib (2 * l) + Nat.fib (2 * l + 1) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * l)
    linarith
  · simp [dotProduct, Fin.sum_univ_two]
  · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one,
      cons_val_fin_one, mul_neg]
    linarith [fib_odd_mul_fib_even_sub_fib_odd_mul_fib_even k l]

/-- Nonnegativity of all primal-dual inner products `fibPrimalVec n i ⬝ᵥ fibDualVec n j`. -/
theorem fibPrimalVec_dotProduct_fibDualVec_nonneg (n : ℕ) (i : Fin (n + 3)) (j : Fin (n + 2)) :
    0 ≤ fibPrimalVec n i ⬝ᵥ fibDualVec n j := by
  rw [← fibSlackMatrix_coe_int_eq_dotProduct]
  exact Int.natCast_nonneg _

/-- Factorization `(fibSlackMatrix n).map Nat.cast = P * Dᵀ` over `ℝ` of inner size `2` induced
by `fibPrimalVec n` and `fibDualVec n`. -/
theorem map_natCast_real_fibSlackMatrix_eq_mul_transpose (n : ℕ) :
    ((fibSlackMatrix n).map Nat.cast : Matrix (Fin (n + 3)) (Fin (n + 2)) ℝ) =
      (of fun i k ↦ (fibPrimalVec n i k : ℝ)) *
        (of fun j k ↦ (fibDualVec n j k : ℝ))ᵀ := by
  ext i j
  have hentry := congr_arg (Int.cast : ℤ → ℝ) (fibSlackMatrix_coe_int_eq_dotProduct n i j)
  push_cast at hentry
  simpa only [map_apply, Matrix.mul_apply, transpose_apply, of_apply, dotProduct,
    Fin.sum_univ_two, Int.cast_add, Int.cast_mul] using hentry

private lemma rank_map_natCast_fibSlackMatrix_le_two (n : ℕ) :
    ((fibSlackMatrix n).map Nat.cast : Matrix (Fin (n + 3)) (Fin (n + 2)) ℝ).rank ≤ 2 := by
  rw [← factorizationRank_eq_rank, factorizationRank_le_iff]
  exact ⟨of fun i k ↦ (fibPrimalVec n i k : ℝ),
    (of fun j k ↦ (fibDualVec n j k : ℝ))ᵀ,
    (map_natCast_real_fibSlackMatrix_eq_mul_transpose n).symm⟩

/-- The `(n + 1) × (n + 1)` Fibonacci Toeplitz matrix `M_n` with `(i, j)`-entry
`F_{|2(i - j) - 1|}`. -/
def fibToeplitzMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ :=
  of fun i j ↦ Nat.fib ((2 * ((i : ℤ) - (j : ℤ)) - 1).natAbs)

theorem fibToeplitzMatrix_def (n : ℕ) :
    fibToeplitzMatrix n =
      of fun (i j : Fin (n + 1)) ↦ Nat.fib ((2 * ((i : ℤ) - (j : ℤ)) - 1).natAbs) := by
  rfl

@[simp, grind =]
theorem fibToeplitzMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    fibToeplitzMatrix n i j = Nat.fib ((2 * ((i : ℤ) - (j : ℤ)) - 1).natAbs) := by
  rfl

/-- `fibToeplitzMatrix n` is obtained from `fibSlackMatrix n` by deleting the first two rows and
the first column. -/
theorem fibToeplitzMatrix_eq_submatrix (n : ℕ) :
    fibToeplitzMatrix n =
      (fibSlackMatrix n).submatrix (fun i : Fin (n + 1) ↦ ⟨(i : ℕ) + 2, by omega⟩) Fin.succ := by
  ext i j
  rcases i with ⟨_ | k, hi⟩
  · dsimp only [fibToeplitzMatrix, fibSlackMatrix, submatrix_apply, of_apply, Fin.succ]
    congr 1
    omega
  · dsimp only [fibToeplitzMatrix, fibSlackMatrix, submatrix_apply, of_apply, Fin.succ]
    push_cast
    rfl

/-- Monotonicity bound `(fibToeplitzMatrix n).nonnegIntRank ≤ (fibSlackMatrix n).nonnegIntRank`. -/
theorem nonnegIntRank_fibToeplitzMatrix_le_fibSlackMatrix (n : ℕ) :
    (fibToeplitzMatrix n).nonnegIntRank ≤ (fibSlackMatrix n).nonnegIntRank := by
  rw [fibToeplitzMatrix_eq_submatrix]
  exact nonnegIntRank_submatrix_le (fibSlackMatrix n) _ _

/-- For `1 ≤ n`, the Fibonacci Toeplitz matrix `fibToeplitzMatrix n` has real rank `2`. -/
theorem rank_map_natCast_fibToeplitzMatrix {n : ℕ} (hn : 1 ≤ n) :
    ((fibToeplitzMatrix n).map Nat.cast : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).rank = 2 := by
  apply le_antisymm
  · have hsub :
        ((fibToeplitzMatrix n).map Nat.cast : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
          ((fibSlackMatrix n).map Nat.cast : Matrix (Fin (n + 3)) (Fin (n + 2)) ℝ).submatrix
            (fun i : Fin (n + 1) ↦ ⟨(i : ℕ) + 2, by omega⟩) Fin.succ := by
      rw [fibToeplitzMatrix_eq_submatrix]
      ext i j
      simp
    rw [hsub]
    exact (Matrix.rank_submatrix_le _ _ _).trans (rank_map_natCast_fibSlackMatrix_le_two n)
  · let emb : Fin 2 → Fin (n + 1) := fun i ↦ ⟨i, by omega⟩
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      ((fibToeplitzMatrix n).map Nat.cast : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix emb emb
    have hdet : M₂.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [M₂, submatrix_apply, map_apply, fibToeplitzMatrix_apply, emb, Fin.isValue,
        Fin.val_zero, CharP.cast_eq_zero, sub_self, mul_zero, zero_sub, Fin.val_one, Nat.cast_one,
        sub_zero]
      norm_num
      rw [show Nat.fib 3 = 2 from rfl]
      norm_num
    have hrk₂ : M₂.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
    calc
      2 = M₂.rank := hrk₂.symm
      _ ≤ _ := Matrix.rank_submatrix_le _ emb emb

/-- For `1 ≤ n`, `fibToeplitzMatrix n` has nonnegative real rank `2`. -/
theorem nonnegRank_map_natCast_fibToeplitzMatrix {n : ℕ} (hn : 1 ≤ n) :
    ((fibToeplitzMatrix n).map Nat.cast :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ≥0).nonnegRank = 2 := by
  rw [nonnegRank_map_natCast_eq_rank_of_rank_le_two _ (rank_map_natCast_fibToeplitzMatrix hn).le,
    rank_map_natCast_fibToeplitzMatrix hn]

/-- For `1 ≤ n`, the Fibonacci slack matrix `fibSlackMatrix n` has real rank `2`. -/
theorem rank_map_natCast_fibSlackMatrix {n : ℕ} (hn : 1 ≤ n) :
    ((fibSlackMatrix n).map Nat.cast : Matrix (Fin (n + 3)) (Fin (n + 2)) ℝ).rank = 2 := by
  apply le_antisymm (rank_map_natCast_fibSlackMatrix_le_two n)
  have hsub :
      ((fibToeplitzMatrix n).map Nat.cast : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        ((fibSlackMatrix n).map Nat.cast : Matrix (Fin (n + 3)) (Fin (n + 2)) ℝ).submatrix
          (fun i : Fin (n + 1) ↦ ⟨(i : ℕ) + 2, by omega⟩) Fin.succ := by
    rw [fibToeplitzMatrix_eq_submatrix]
    ext i j
    simp
  calc
    2 = ((fibToeplitzMatrix n).map Nat.cast : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).rank :=
      (rank_map_natCast_fibToeplitzMatrix hn).symm
    _ ≤ ((fibSlackMatrix n).map Nat.cast : Matrix (Fin (n + 3)) (Fin (n + 2)) ℝ).rank := by
      rw [hsub]
      exact Matrix.rank_submatrix_le _ _ _

/-- For `1 ≤ n`, the Fibonacci slack matrix `fibSlackMatrix n` has nonnegative real rank `2`. -/
theorem nonnegRank_map_natCast_fibSlackMatrix {n : ℕ} (hn : 1 ≤ n) :
    ((fibSlackMatrix n).map Nat.cast : Matrix (Fin (n + 3)) (Fin (n + 2)) ℝ≥0).nonnegRank = 2 := by
  rw [nonnegRank_map_natCast_eq_rank_of_rank_le_two _ (rank_map_natCast_fibSlackMatrix hn).le,
    rank_map_natCast_fibSlackMatrix hn]

end FibonacciMatrices

/-! ### 3. Entry Sum, Recursive Block Growth, and Arbitrary Rank Ratio Gap -/

section RecursiveGrowthAndGap

/-- Truncation-free entry-sum formula `(fibToeplitzMatrix k).entrySum + 2 = F_{2k + 1} + F_{2k + 3}`
for every `k : ℕ`. -/
theorem entrySum_fibToeplitzMatrix_add_two (k : ℕ) :
    (fibToeplitzMatrix k).entrySum + 2 = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 3) := by
  induction k with
  | zero =>
    rw [entrySum_def, show Nat.fib 3 = 2 from rfl]
    simp
  | succ k ih =>
    have hsplit :
        (fibToeplitzMatrix (k + 1)).entrySum =
          (fibToeplitzMatrix k).entrySum +
            (∑ j : Fin (k + 1), fibToeplitzMatrix (k + 1) (Fin.last (k + 1)) j.castSucc) +
            ((∑ i : Fin (k + 1), fibToeplitzMatrix (k + 1) i.castSucc (Fin.last (k + 1))) +
              fibToeplitzMatrix (k + 1) (Fin.last (k + 1)) (Fin.last (k + 1))) := by
      rw [entrySum_def, entrySum_def, Fin.sum_univ_castSucc]
      rw [Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_castSucc _]
      rw [Finset.sum_add_distrib,
        Fin.sum_univ_castSucc (f := fun j ↦ fibToeplitzMatrix (k + 1) (Fin.last (k + 1)) j)]
      have htop :
          ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), fibToeplitzMatrix (k + 1) i.castSucc j.castSucc =
            ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), fibToeplitzMatrix k i j := rfl
      rw [htop]
      omega
    have hcol :
        (∑ i : Fin (k + 1), fibToeplitzMatrix (k + 1) i.castSucc (Fin.last (k + 1))) +
            fibToeplitzMatrix (k + 1) (Fin.last (k + 1)) (Fin.last (k + 1)) =
          Nat.fib (2 * k + 4) := by
      have hlast : fibToeplitzMatrix (k + 1) (Fin.last (k + 1)) (Fin.last (k + 1)) = 1 := by
        simp [fibToeplitzMatrix_apply]
      have hrev :
          ∑ i : Fin (k + 1), fibToeplitzMatrix (k + 1) i.castSucc (Fin.last (k + 1)) =
            ∑ r : Fin (k + 1), Nat.fib (2 * ((r : ℕ) + 1) + 1) := by
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Fin.revPerm_apply, fibToeplitzMatrix_apply, Fin.val_castSucc, Fin.val_rev,
          Fin.val_last]
        congr 1
        omega
      have hsum_k2 := sum_fin_fib_two_mul_add_one (k + 2)
      rw [Fin.sum_univ_succ] at hsum_k2
      simp only [Fin.val_zero, mul_zero, zero_add, Nat.fib_one, Fin.val_succ,
        show 2 * (k + 2) = 2 * k + 4 by ring] at hsum_k2
      rw [hrev, hlast]
      omega
    have hrow :
        ∑ j : Fin (k + 1), fibToeplitzMatrix (k + 1) (Fin.last (k + 1)) j.castSucc =
          Nat.fib (2 * k + 2) := by
      have hrev :
          ∑ j : Fin (k + 1), fibToeplitzMatrix (k + 1) (Fin.last (k + 1)) j.castSucc =
            ∑ r : Fin (k + 1), Nat.fib (2 * (r : ℕ) + 1) := by
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Fin.revPerm_apply, fibToeplitzMatrix_apply, Fin.val_last, Fin.val_castSucc,
          Fin.val_rev]
        congr 1
        omega
      rw [hrev, sum_fin_fib_two_mul_add_one, show 2 * (k + 1) = 2 * k + 2 by ring]
    rw [hsplit, hrow, hcol]
    have hf3 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      simpa [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring] using Nat.fib_add_two (n := 2 * k + 1)
    have hf5 : Nat.fib (2 * (k + 1) + 3) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := by
      simpa [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by ring] using Nat.fib_add_two (n := 2 * k + 3)
    omega

/-- Entry-sum formula `(fibToeplitzMatrix k).entrySum = F_{2k + 1} + F_{2k + 3} - 2` for every
`k : ℕ`. -/
theorem entrySum_fibToeplitzMatrix (k : ℕ) :
    (fibToeplitzMatrix k).entrySum = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 3) - 2 := by
  have h := entrySum_fibToeplitzMatrix_add_two k
  omega

/-- Recursive `2 × 2` block structure of `fibToeplitzMatrix (2 * n + 1)` along the index splitting
`Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin ((2 * n + 1) + 1)`, with both diagonal blocks equal to
`fibToeplitzMatrix n`. -/
theorem fibToeplitzMatrix_two_mul_add_one_submatrix (n : ℕ) :
    let e : Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin ((2 * n + 1) + 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    (fibToeplitzMatrix (2 * n + 1)).submatrix e e =
      fromBlocks (fibToeplitzMatrix n)
        ((fibToeplitzMatrix (2 * n + 1)).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))
        ((fibToeplitzMatrix (2 * n + 1)).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl))
        (fibToeplitzMatrix n) := by
  intro e
  ext (i | i) (j | j)
  · simp [e]
  · simp
  · simp
  · simp only [e, submatrix_apply, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
      Fin.val_cast, Fin.val_natAdd, fibToeplitzMatrix_apply, fromBlocks_apply₂₂]
    congr 1
    omega

/-- Every nonnegative integer matrix with nonnegative real rank `2` has nonnegative integer rank at
least `2`. -/
theorem two_le_nonnegIntRank_of_nonnegRank_eq_two {m n : Type*} [Finite n] {M : Matrix m n ℕ}
    (hM : (M.map Nat.cast : Matrix m n ℝ≥0).nonnegRank = 2) :
    2 ≤ M.nonnegIntRank :=
  hM ▸ nonnegRank_map_natCast_le_nonnegIntRank M

/-- Recursive rank-growth inequality
`(fibToeplitzMatrix n).nonnegIntRank + 1 ≤ (fibToeplitzMatrix (2 * n + 1)).nonnegIntRank`
for every `1 ≤ n`. -/
theorem nonnegIntRank_fibToeplitzMatrix_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    (fibToeplitzMatrix n).nonnegIntRank + 1 ≤
      (fibToeplitzMatrix (2 * n + 1)).nonnegIntRank := by
  let e : Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin ((2 * n + 1) + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let B₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ :=
    (fibToeplitzMatrix (2 * n + 1)).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let B₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ :=
    (fibToeplitzMatrix (2 * n + 1)).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  have hblk :
      (fibToeplitzMatrix (2 * n + 1)).submatrix e e =
        fromBlocks (fibToeplitzMatrix n) B₁ B₂ (fibToeplitzMatrix n) :=
    fibToeplitzMatrix_two_mul_add_one_submatrix n
  have hr_pos : 0 < (fibToeplitzMatrix n).nonnegIntRank := by
    have h2 :=
      two_le_nonnegIntRank_of_nonnegRank_eq_two (nonnegRank_map_natCast_fibToeplitzMatrix hn)
    omega
  have hentry_eq :
      (fromBlocks (fibToeplitzMatrix n) B₁ B₂ (fibToeplitzMatrix n)).entrySum =
        (fibToeplitzMatrix (2 * n + 1)).entrySum := by
    rw [← hblk, entrySum_submatrix_equiv]
  have hsum :
      ((fibToeplitzMatrix n).entrySum + 2) * ((fibToeplitzMatrix n).entrySum + 2) ≤
        (fromBlocks (fibToeplitzMatrix n) B₁ B₂ (fibToeplitzMatrix n)).entrySum + 4 := by
    rw [hentry_eq, entrySum_fibToeplitzMatrix_add_two n, ← sq,
      fib_two_mul_add_one_add_fib_two_mul_add_three_sq n]
    have h2n1 := entrySum_fibToeplitzMatrix_add_two (2 * n + 1)
    rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring,
      show 2 * (2 * n + 1) + 3 = 4 * n + 5 by ring] at h2n1
    omega
  have hge := nonnegIntRank_fromBlocks_ge_succ_of_entrySum hr_pos rfl rfl hsum
  rwa [← hblk, nonnegIntRank_submatrix] at hge

/-- Explicit dyadic growth bound `k + 2 ≤ (fibToeplitzMatrix (2 ^ (k + 1) - 1)).nonnegIntRank`
for every `k : ℕ`. -/
theorem add_two_le_nonnegIntRank_fibToeplitzMatrix_two_pow_sub_one (k : ℕ) :
    k + 2 ≤ (fibToeplitzMatrix (2 ^ (k + 1) - 1)).nonnegIntRank := by
  induction k with
  | zero =>
    simpa using
      two_le_nonnegIntRank_of_nonnegRank_eq_two
        (nonnegRank_map_natCast_fibToeplitzMatrix (le_refl 1))
  | succ k ih =>
    have hpow : 2 ≤ 2 ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le k))
    have hn : 1 ≤ 2 ^ (k + 1) - 1 := by omega
    have hstep := nonnegIntRank_fibToeplitzMatrix_two_mul_add_one hn
    have hpow2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have hidx : 2 * (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 1 + 1) - 1 := by omega
    rw [hidx] at hstep
    omega

/-- Unboundedness of the nonnegative integer rank of `fibToeplitzMatrix n` for `1 ≤ n`. -/
theorem exists_le_nonnegIntRank_fibToeplitzMatrix (N : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ N ≤ (fibToeplitzMatrix n).nonnegIntRank := by
  refine ⟨2 ^ (N + 1) - 1, ?_, ?_⟩
  · have hpow : 2 ≤ 2 ^ (N + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le N))
    omega
  · exact (Nat.le_add_right N 2).trans
      (add_two_le_nonnegIntRank_fibToeplitzMatrix_two_pow_sub_one N)

/-- Unboundedness of the nonnegative integer rank of `fibSlackMatrix n` for `1 ≤ n`. -/
theorem exists_le_nonnegIntRank_fibSlackMatrix (N : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ N ≤ (fibSlackMatrix n).nonnegIntRank := by
  rcases exists_le_nonnegIntRank_fibToeplitzMatrix N with ⟨n, hn, hN⟩
  exact ⟨n, hn, hN.trans (nonnegIntRank_fibToeplitzMatrix_le_fibSlackMatrix n)⟩

/-- For every `ε > 0`, there exists a nonnegative integer matrix `M` with nonnegative real rank
`2` such that the ratio `\mathrm{rank}^+(M) / \mathrm{rank}_{\mathbb{Z}}^+(M)` is strictly less
than `ε`. -/
theorem exists_nonnegRank_eq_two_and_ratio_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ (k l : ℕ) (M : Matrix (Fin k) (Fin l) ℕ),
      (M.map Nat.cast : Matrix (Fin k) (Fin l) ℝ≥0).nonnegRank = 2 ∧
        (((M.map Nat.cast : Matrix (Fin k) (Fin l) ℝ≥0).nonnegRank : ℝ) /
          (M.nonnegIntRank : ℝ) < ε) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  obtain ⟨n, hn, hrkN⟩ := exists_le_nonnegIntRank_fibSlackMatrix N
  refine ⟨n + 3, n + 2, fibSlackMatrix n, nonnegRank_map_natCast_fibSlackMatrix hn, ?_⟩
  have hnn :
      ((fibSlackMatrix n).map Nat.cast : Matrix (Fin (n + 3)) (Fin (n + 2)) ℝ≥0).nonnegRank = 2 :=
    nonnegRank_map_natCast_fibSlackMatrix hn
  have h2le : 2 ≤ (fibSlackMatrix n).nonnegIntRank :=
    two_le_nonnegIntRank_of_nonnegRank_eq_two hnn
  have hrk_pos : (0 : ℝ) < ((fibSlackMatrix n).nonnegIntRank : ℝ) := by exact_mod_cast (by omega)
  have hNR : (N : ℝ) ≤ ((fibSlackMatrix n).nonnegIntRank : ℝ) := by exact_mod_cast hrkN
  have hgt : 2 / ε < ((fibSlackMatrix n).nonnegIntRank : ℝ) := hN.trans_le hNR
  have hmul : 2 < ε * ((fibSlackMatrix n).nonnegIntRank : ℝ) := by
    have h' := (div_lt_iff₀ hε).mp hgt
    linarith
  rw [hnn, Nat.cast_ofNat, div_lt_iff₀ hrk_pos]
  exact hmul

end RecursiveGrowthAndGap

end Papers.arxiv_2407_14764
