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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
# Symmetric Sums of Roots of Unity for $\mathrm{PSL}_2(q)$

This module evaluates the symmetric sums of powers of complex roots of unity of orders $q - 1$ and
$q + 1$ that govern character inner products in $\mathrm{PSL}_2(q)$ across all three prime-power
regimes ($q$ even, $q \equiv 3 \pmod{4}$, and $q \equiv 1 \pmod{4}$).

We first establish a general complex root-of-unity sum engine over `Finset.Icc 1 M` for roots of
odd order $2M + 1$ and even order $2M + 2$, expressed both in multiplicative inverse form
`ζ ^ a + (ζ ^ a)⁻¹` and in integer-power form `ζ ^ (a : ℤ) + ζ ^ (-(a : ℤ))`. We then specialize
these formulas to $(q - 1)$-th and $(q + 1)$-th primitive roots of unity $\varepsilon, \eta_0 \in
\mathbb{C}$ and formalize concrete counterexamples on prime-power parameters ($q = 8$, $q = 11$,
and $q = 9$) documenting the typographical discrepancies in the source statements. All declarations
in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2402.10467».zpow_natCast_add_zpow_neg_natCast` and
  `Papers.«arxiv-2402.10467».pow_zpow_natCast_add_neg`: bridges between integer-power and
  multiplicative-inverse symmetric summands on `ℂ`.
- `Papers.«arxiv-2402.10467».sum_Icc_pow_add_inv_of_pow_odd`,
  `Papers.«arxiv-2402.10467».sum_Icc_pow_add_inv_of_pow_even`, and
  `Papers.«arxiv-2402.10467».sum_Icc_pow_add_inv_add_mid_of_pow_even`: general odd-order and
  even-order symmetric root-of-unity sums over `Finset.Icc 1 M`.
- `Papers.«arxiv-2402.10467».pow_eq_one_iff_gcd_eq` and
  `Papers.«arxiv-2402.10467».pow_ne_one_iff_gcd_ne`: equivalence between `ε ^ m = 1` and
  `Nat.gcd m n = n` for a primitive $n$-th root of unity.
- `Papers.«arxiv-2402.10467».sum_roots_even_fst` and
  `Papers.«arxiv-2402.10467».sum_roots_even_snd`: symmetric sums of powers of $\varepsilon^{tk}$
  and $\eta_0^{tj}$ when $q$ is even, with `zpow`, `q = 2 ^ r`, and parameter-range corollaries.
- `Papers.«arxiv-2402.10467».sum_roots_even_snd_literal_counterexample`: counterexample at
  $q = 8$, $j = 1$, $t = 9$ to the literal mixed-root formula with $\varepsilon^{-tbj}$.
- `Papers.«arxiv-2402.10467».sum_roots_odd_three_fst`,
  `Papers.«arxiv-2402.10467».sum_roots_odd_three_snd`,
  `Papers.«arxiv-2402.10467».sum_roots_odd_three_snd_add_quarter`, and
  `Papers.«arxiv-2402.10467».eta_pow_quarter_odd_three`: symmetric sums for $q \equiv 3 \pmod{4}$
  and even $k, j$, both without and with the boundary term $\eta_0^{\frac{q+1}{4} t j}$.
- `Papers.«arxiv-2402.10467».sum_roots_odd_three_snd_literal_counterexample`: counterexample at
  $q = 11$, $j = 2$, $t = 6$ showing neither the literal mixed-root sum nor the $\eta_0$-sum
  equals $(q + 1) / 2$.
- `Papers.«arxiv-2402.10467».sum_roots_odd_one_eta`,
  `Papers.«arxiv-2402.10467».eps_pow_quarter_odd_one`,
  `Papers.«arxiv-2402.10467».sum_roots_odd_one_eps_pure`,
  `Papers.«arxiv-2402.10467».sum_roots_odd_one_eps_add_one`, and
  `Papers.«arxiv-2402.10467».sum_roots_odd_one_eps_add_two`: symmetric sums for
  $q \equiv 1 \pmod{4}$ and even $k, j$.
- `Papers.«arxiv-2402.10467».sum_roots_odd_one_fst_literal_counterexample` and
  `Papers.«arxiv-2402.10467».sum_roots_odd_one_snd_literal_counterexample`: counterexamples at
  $q = 9$, $k = 2$, $j = 2$ to the literal formulas in the $q \equiv 1 \pmod{4}$ case.

## Source correspondence

- `even.tex`, Lemma 3.1 (`\label{lem:sum-roots-evn}`, Equations (3.1)–(3.2)):
  `sum_roots_even_fst`, `sum_roots_even_fst_zpow`, `sum_roots_even_fst_pow_two`,
  `sum_roots_even_fst_eq_neg_one`, `sum_roots_even_snd`, `sum_roots_even_snd_zpow`,
  `sum_roots_even_snd_pow_two`, `sum_roots_even_snd_eq_neg_one`.
- `odd.tex`, Lemma 3.2 (`\label{lem:sum-roots-odd-3}`, Equations (3.4)–(3.5)):
  `sum_roots_odd_three_fst`, `sum_roots_odd_three_fst_zpow`,
  `sum_roots_odd_three_fst_eq_neg_one`, `eta_pow_quarter_odd_three`,
  `sum_roots_odd_three_snd`, `sum_roots_odd_three_snd_zpow`,
  `sum_roots_odd_three_snd_add_quarter`, `sum_roots_odd_three_snd_add_quarter_zpow`,
  `sum_roots_odd_three_snd_add_quarter_eq_neg_one`.
- `odd.tex`, Lemma 3.3 (`\label{lem:sum-roots-odd-1}`, Equations (3.6)–(3.7)):
  `sum_roots_odd_one_eta`, `sum_roots_odd_one_eta_zpow`, `sum_roots_odd_one_eta_eq_neg_one`,
  `eps_pow_quarter_odd_one`, `sum_roots_odd_one_eps_pure`, `sum_roots_odd_one_eps_pure_zpow`,
  `sum_roots_odd_one_eps_add_one`, `sum_roots_odd_one_eps_add_one_zpow`,
  `sum_roots_odd_one_eps_add_one_eq_neg_one`, `sum_roots_odd_one_eps_add_two`,
  `sum_roots_odd_one_eps_add_two_zpow`.
-/

public section

namespace Papers.arxiv_2402_10467

/-! ### Section 1: General Symmetric Root-of-Unity Sum Engine -/

/-- Rewrite bridge between integer-exponent symmetric terms `ζ ^ (a : ℤ) + ζ ^ (-(a : ℤ))` and
natural-exponent inverse terms `ζ ^ a + (ζ ^ a)⁻¹` on `ℂ`. -/
theorem zpow_natCast_add_zpow_neg_natCast (ζ : ℂ) (a : ℕ) :
    ζ ^ (a : ℤ) + ζ ^ (-(a : ℤ)) = ζ ^ a + (ζ ^ a)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

/-- Rewrite bridge for powers `(ζ ^ m) ^ (a : ℤ) + (ζ ^ m) ^ (-(a : ℤ))`. -/
theorem pow_zpow_natCast_add_neg (ζ : ℂ) (m a : ℕ) :
    (ζ ^ m) ^ (a : ℤ) + (ζ ^ m) ^ (-(a : ℤ)) = (ζ ^ m) ^ a + ((ζ ^ m) ^ a)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma inv_pow_eq_pow_sub {ζ : ℂ} {N a : ℕ} (hζ : ζ ^ N = 1) (ha : a ≤ N) :
    (ζ ^ a)⁻¹ = ζ ^ (N - a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_of_le ha, hζ]

private lemma geom_sum_eq_if_of_pow_eq_one {ζ : ℂ} {N : ℕ} (hζ : ζ ^ N = 1) :
    ∑ r ∈ Finset.range N, ζ ^ r = if ζ = 1 then (N : ℂ) else 0 := by
  split_ifs with h1
  · subst h1; simp
  · rw [geom_sum_eq h1, hζ, sub_self, zero_div]

private lemma sum_Icc_inv_eq_sum_Icc_sub {ζ : ℂ} {N M : ℕ} (hζ : ζ ^ N = 1) (hM : M < N) :
    ∑ a ∈ Finset.Icc 1 M, (ζ ^ a)⁻¹ = ∑ r ∈ Finset.Icc (N - M) (N - 1), ζ ^ r := by
  calc
    ∑ a ∈ Finset.Icc 1 M, (ζ ^ a)⁻¹ = ∑ a ∈ Finset.Icc 1 M, ζ ^ (N - a) :=
      Finset.sum_congr rfl fun a ha ↦ inv_pow_eq_pow_sub hζ (by rw [Finset.mem_Icc] at ha; omega)
    _ = ∑ r ∈ Finset.Icc (N - M) (N - 1), ζ ^ r := by
      refine Finset.sum_bij (fun a _ ↦ N - a) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_Icc] at ha₁ ha₂; omega
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨N - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma sum_range_odd_decomp (ζ : ℂ) (M : ℕ) (hζ : ζ ^ (2 * M + 1) = 1) :
    1 + ∑ a ∈ Finset.Icc 1 M, (ζ ^ a + (ζ ^ a)⁻¹) = ∑ r ∈ Finset.range (2 * M + 1), ζ ^ r := by
  rw [Finset.sum_add_distrib, sum_Icc_inv_eq_sum_Icc_sub hζ (by omega)]
  have hsub1 : 2 * M + 1 - M = M + 1 := by omega
  have hsub2 : 2 * M + 1 - 1 = 2 * M := by omega
  rw [hsub1, hsub2]
  have hpart1 : Finset.range (2 * M + 1) = insert 0 (Finset.Icc 1 (2 * M)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hpart2 : Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2; rw [Finset.mem_Icc] at hr1 hr2; omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (2 * M) := by simp [Finset.mem_Icc]
  rw [hpart1, Finset.sum_insert h0not, pow_zero, hpart2, Finset.sum_union hdisj]

/-- Odd-order symmetric root-of-unity sum: if `ζ ^ (2 * M + 1) = 1` in `ℂ`, then the symmetric sum
`∑ a ∈ Finset.Icc 1 M, (ζ ^ a + (ζ ^ a)⁻¹)` evaluates to `2 * M` when `ζ = 1` and `-1` when
`ζ ≠ 1`. -/
theorem sum_Icc_pow_add_inv_of_pow_odd {ζ : ℂ} {M : ℕ} (hζ : ζ ^ (2 * M + 1) = 1) :
    ∑ a ∈ Finset.Icc 1 M, (ζ ^ a + (ζ ^ a)⁻¹) = if ζ = 1 then (2 * (M : ℂ)) else -1 := by
  split_ifs with h1
  · subst h1; simp [Nat.card_Icc]; ring
  · have hdecomp := sum_range_odd_decomp ζ M hζ
    rw [geom_sum_eq_if_of_pow_eq_one hζ, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim] at hdecomp
    linear_combination hdecomp

/-- Integer-exponent version of `sum_Icc_pow_add_inv_of_pow_odd`. -/
theorem sum_Icc_zpow_add_neg_of_pow_odd {ζ : ℂ} {M : ℕ} (hζ : ζ ^ (2 * M + 1) = 1) :
    ∑ a ∈ Finset.Icc 1 M, (ζ ^ (a : ℤ) + ζ ^ (-(a : ℤ))) =
      if ζ = 1 then (2 * (M : ℂ)) else -1 := by
  simp_rw [zpow_natCast_add_zpow_neg_natCast]
  exact sum_Icc_pow_add_inv_of_pow_odd hζ

private lemma sum_range_even_decomp (ζ : ℂ) (M : ℕ) (hζ : ζ ^ (2 * M + 2) = 1) :
    1 + (∑ a ∈ Finset.Icc 1 M, (ζ ^ a + (ζ ^ a)⁻¹)) + ζ ^ (M + 1) =
      ∑ r ∈ Finset.range (2 * M + 2), ζ ^ r := by
  rw [Finset.sum_add_distrib, sum_Icc_inv_eq_sum_Icc_sub hζ (by omega)]
  have hsub1 : 2 * M + 2 - M = M + 2 := by omega
  have hsub2 : 2 * M + 2 - 1 = 2 * M + 1 := by omega
  rw [hsub1, hsub2]
  have hpart1 : Finset.range (2 * M + 2) = insert 0 (Finset.Icc 1 (2 * M + 1)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hpart2 : Finset.Icc 1 (2 * M + 1) =
      Finset.Icc 1 M ∪ insert (M + 1) (Finset.Icc (M + 2) (2 * M + 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (insert (M + 1) (Finset.Icc (M + 2) (2 * M + 1))) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2; simp only [Finset.mem_Icc, Finset.mem_insert] at hr1 hr2; omega
  have hMnot : M + 1 ∉ Finset.Icc (M + 2) (2 * M + 1) := by simp [Finset.mem_Icc]
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (2 * M + 1) := by simp [Finset.mem_Icc]
  rw [hpart1, Finset.sum_insert h0not, pow_zero, hpart2, Finset.sum_union hdisj,
    Finset.sum_insert hMnot]
  ring

/-- Even-order symmetric root-of-unity sum: if `ζ ^ (2 * M + 2) = 1` in `ℂ`, then the symmetric sum
`∑ a ∈ Finset.Icc 1 M, (ζ ^ a + (ζ ^ a)⁻¹)` evaluates to `2 * M` when `ζ = 1` and
`-1 - ζ ^ (M + 1)` when `ζ ≠ 1`. -/
theorem sum_Icc_pow_add_inv_of_pow_even {ζ : ℂ} {M : ℕ} (hζ : ζ ^ (2 * M + 2) = 1) :
    ∑ a ∈ Finset.Icc 1 M, (ζ ^ a + (ζ ^ a)⁻¹) =
      if ζ = 1 then (2 * (M : ℂ)) else -1 - ζ ^ (M + 1) := by
  split_ifs with h1
  · subst h1; simp [Nat.card_Icc]; ring
  · have hdecomp := sum_range_even_decomp ζ M hζ
    rw [geom_sum_eq_if_of_pow_eq_one hζ, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim] at hdecomp
    linear_combination hdecomp

/-- Integer-exponent version of `sum_Icc_pow_add_inv_of_pow_even`. -/
theorem sum_Icc_zpow_add_neg_of_pow_even {ζ : ℂ} {M : ℕ} (hζ : ζ ^ (2 * M + 2) = 1) :
    ∑ a ∈ Finset.Icc 1 M, (ζ ^ (a : ℤ) + ζ ^ (-(a : ℤ))) =
      if ζ = 1 then (2 * (M : ℂ)) else -1 - ζ ^ (M + 1) := by
  simp_rw [zpow_natCast_add_zpow_neg_natCast]
  exact sum_Icc_pow_add_inv_of_pow_even hζ

/-- Combined even-order symmetric sum including the midpoint power `ζ ^ (M + 1)`: if
`ζ ^ (2 * M + 2) = 1`, then `(∑ a ∈ Finset.Icc 1 M, (ζ ^ a + (ζ ^ a)⁻¹)) + ζ ^ (M + 1)` equals
`2 * M + 1` when `ζ = 1` and `-1` when `ζ ≠ 1`. -/
theorem sum_Icc_pow_add_inv_add_mid_of_pow_even {ζ : ℂ} {M : ℕ} (hζ : ζ ^ (2 * M + 2) = 1) :
    (∑ a ∈ Finset.Icc 1 M, (ζ ^ a + (ζ ^ a)⁻¹)) + ζ ^ (M + 1) =
      if ζ = 1 then (2 * (M : ℂ) + 1) else -1 := by
  rw [sum_Icc_pow_add_inv_of_pow_even hζ]
  split_ifs with h1
  · rw [h1, one_pow]
  · ring

/-- For a primitive $n$-th root of unity `ε : ℂ`, `ε ^ m = 1` holds if and only if
`Nat.gcd m n = n`. -/
theorem pow_eq_one_iff_gcd_eq {ε : ℂ} {n : ℕ} (hε : IsPrimitiveRoot ε n) (m : ℕ) :
    ε ^ m = 1 ↔ Nat.gcd m n = n := by
  rw [hε.pow_eq_one_iff_dvd, Nat.gcd_eq_right_iff_dvd]

/-- Negated form of `pow_eq_one_iff_gcd_eq`: for a primitive $n$-th root of unity `ε : ℂ`,
`ε ^ m ≠ 1` holds if and only if `Nat.gcd m n ≠ n`. -/
theorem pow_ne_one_iff_gcd_ne {ε : ℂ} {n : ℕ} (hε : IsPrimitiveRoot ε n) (m : ℕ) :
    ε ^ m ≠ 1 ↔ Nat.gcd m n ≠ n :=
  (pow_eq_one_iff_gcd_eq hε m).not

private lemma sq_eq_one_neg_one_of_prim_even {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ (2 * N))
    (hN : 0 < N) : ζ ^ N = -1 := by
  have hsq : (ζ ^ N - 1) * (ζ ^ N + 1) = 0 := by
    calc
      (ζ ^ N - 1) * (ζ ^ N + 1) = (ζ ^ N) ^ 2 - 1 := by ring
      _ = ζ ^ (2 * N) - 1 := by rw [← pow_mul, mul_comm]
      _ = 0 := by rw [hζ.pow_eq_one, sub_self]
  rcases mul_eq_zero.mp hsq with h1 | hneg1
  · exact (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.mp h1)).elim
  · exact eq_neg_of_add_eq_zero_left hneg1

private lemma not_gcd_eq_of_lt {m n : ℕ} (hm : 0 < m) (hlt : m < n) : Nat.gcd m n ≠ n := by
  rw [ne_eq, Nat.gcd_eq_right_iff_dvd]
  exact Nat.not_dvd_of_pos_of_lt hm hlt

private lemma cast_div_two_eq {n : ℕ} (heven : 2 * (n / 2) = n) :
    ((n / 2 : ℕ) : ℂ) = (n : ℂ) / 2 := by
  have hmul : (2 : ℂ) * ((n / 2 : ℕ) : ℂ) = (n : ℂ) := by
    exact_mod_cast heven
  linear_combination hmul / 2

private lemma sum_Icc_prim_odd {ζ : ℂ} {N M : ℕ} (hζ : IsPrimitiveRoot ζ N) (m : ℕ)
    (hpow : (ζ ^ m) ^ (2 * M + 1) = 1) :
    ∑ a ∈ Finset.Icc 1 M, ((ζ ^ m) ^ a + ((ζ ^ m) ^ a)⁻¹) =
      if Nat.gcd m N ≠ N then -1 else ((2 * M : ℕ) : ℂ) := by
  rw [sum_Icc_pow_add_inv_of_pow_odd hpow]
  by_cases hgcd : Nat.gcd m N = N
  · simp only [(pow_eq_one_iff_gcd_eq hζ m).mpr hgcd, ↓reduceIte, hgcd, ne_eq,
      not_true_eq_false]; push_cast; rfl
  · simp only [(pow_ne_one_iff_gcd_ne hζ m).mpr hgcd, ↓reduceIte, hgcd, ne_eq,
      not_false_eq_true]

private lemma sum_Icc_prim_even {ζ : ℂ} {N M : ℕ} (hζ : IsPrimitiveRoot ζ N) (m : ℕ)
    (hpow : (ζ ^ m) ^ (2 * M + 2) = 1) :
    ∑ a ∈ Finset.Icc 1 M, ((ζ ^ m) ^ a + ((ζ ^ m) ^ a)⁻¹) =
      if Nat.gcd m N ≠ N then -1 - ζ ^ ((M + 1) * m) else ((2 * M : ℕ) : ℂ) := by
  rw [sum_Icc_pow_add_inv_of_pow_even hpow, ← pow_mul, mul_comm m]
  by_cases hgcd : Nat.gcd m N = N
  · simp only [(pow_eq_one_iff_gcd_eq hζ m).mpr hgcd, ↓reduceIte, hgcd, ne_eq,
      not_true_eq_false]; push_cast; rfl
  · simp only [(pow_ne_one_iff_gcd_ne hζ m).mpr hgcd, ↓reduceIte, hgcd, ne_eq,
      not_false_eq_true]

/-! ### Section 2: Symmetric Root-of-Unity Sums When $q$ Is Even -/

/-- For even `q ≥ 2` and a primitive `(q - 1)`-th root of unity `ε : ℂ`, the symmetric sum of
`(ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹` over `1 ≤ a ≤ q / 2 - 1` equals `-1` when
`Nat.gcd (t * k) (q - 1) ≠ q - 1` and `q - 2` otherwise. -/
theorem sum_roots_even_fst {q : ℕ} (hq_even : Even q) (hq : 2 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t k : ℕ) :
    ∑ a ∈ Finset.Icc 1 (q / 2 - 1), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹) =
      if Nat.gcd (t * k) (q - 1) ≠ q - 1 then -1 else ((q - 2 : ℕ) : ℂ) := by
  have hodd : 2 * (q / 2 - 1) + 1 = q - 1 := by rcases hq_even with ⟨m, rfl⟩; omega
  have htwo : 2 * (q / 2 - 1) = q - 2 := by rcases hq_even with ⟨m, rfl⟩; omega
  have hpow : (ε ^ (t * k)) ^ (2 * (q / 2 - 1) + 1) = 1 := by
    rw [hodd, ← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
  rw [sum_Icc_prim_odd hε (t * k) hpow, htwo]

/-- Integer-exponent version of `sum_roots_even_fst` with `(q : ℂ) - 2` in the divisible branch. -/
theorem sum_roots_even_fst_zpow {q : ℕ} (hq_even : Even q) (hq : 2 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t k : ℕ) :
    ∑ a ∈ Finset.Icc 1 (q / 2 - 1),
        ((ε ^ (t * k)) ^ (a : ℤ) + (ε ^ (t * k)) ^ (-(a : ℤ))) =
      if Nat.gcd (t * k) (q - 1) ≠ q - 1 then -1 else (q : ℂ) - 2 := by
  simp_rw [pow_zpow_natCast_add_neg]
  rw [sum_roots_even_fst hq_even hq hε t k, Nat.cast_sub hq]; rfl

/-- Specialization of `sum_roots_even_fst` when `q = 2 ^ r` with `1 ≤ r`. -/
theorem sum_roots_even_fst_pow_two {r : ℕ} (hr : 1 ≤ r) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (2 ^ r - 1)) (t k : ℕ) :
    ∑ a ∈ Finset.Icc 1 (2 ^ r / 2 - 1), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹) =
      if Nat.gcd (t * k) (2 ^ r - 1) ≠ 2 ^ r - 1 then -1 else ((2 ^ r - 2 : ℕ) : ℂ) :=
  sum_roots_even_fst (Even.pow_of_ne_zero even_two (by omega))
    ((pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) hr)) hε t k

/-- When `q` is even, `1 ≤ k ≤ q / 2 - 1`, and `1 ≤ t ≤ 2`, `Nat.gcd (t * k) (q - 1) ≠ q - 1`, so
the symmetric sum of `(ε ^ (t * k)) ^ a` equals `-1`. -/
theorem sum_roots_even_fst_eq_neg_one {q : ℕ} (hq_even : Even q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) {t k : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (hk1 : 1 ≤ k) (hk2 : k ≤ q / 2 - 1) :
    ∑ a ∈ Finset.Icc 1 (q / 2 - 1), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹) = -1 := by
  have hq : 4 ≤ q := by rcases hq_even with ⟨m, rfl⟩; omega
  rw [sum_roots_even_fst hq_even (by omega) hε t k]
  have hlt : t * k < q - 1 := by
    rcases hq_even with ⟨m, rfl⟩; have := Nat.mul_le_mul_right k ht2; omega
  simp only [not_gcd_eq_of_lt (Nat.mul_pos (by omega) (by omega)) hlt, ne_eq, not_false_eq_true,
    ↓reduceIte]

/-- For even `q` and a primitive `(q + 1)`-th root of unity `η₀ : ℂ`, the symmetric sum of
`(η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹` over `1 ≤ b ≤ q / 2` equals `-1` when
`Nat.gcd (t * j) (q + 1) ≠ q + 1` and `q` otherwise. -/
theorem sum_roots_even_snd {q : ℕ} (hq_even : Even q) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) (t j : ℕ) :
    ∑ b ∈ Finset.Icc 1 (q / 2), ((η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹) =
      if Nat.gcd (t * j) (q + 1) ≠ q + 1 then -1 else (q : ℂ) := by
  have hodd : 2 * (q / 2) + 1 = q + 1 := by rcases hq_even with ⟨m, rfl⟩; omega
  have htwo : 2 * (q / 2) = q := by rcases hq_even with ⟨m, rfl⟩; omega
  have hpow : (η₀ ^ (t * j)) ^ (2 * (q / 2) + 1) = 1 := by
    rw [hodd, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow]
  rw [sum_Icc_prim_odd hη (t * j) hpow, htwo]

/-- Integer-exponent version of `sum_roots_even_snd`. -/
theorem sum_roots_even_snd_zpow {q : ℕ} (hq_even : Even q) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) (t j : ℕ) :
    ∑ b ∈ Finset.Icc 1 (q / 2),
        ((η₀ ^ (t * j)) ^ (b : ℤ) + (η₀ ^ (t * j)) ^ (-(b : ℤ))) =
      if Nat.gcd (t * j) (q + 1) ≠ q + 1 then -1 else (q : ℂ) := by
  simp_rw [pow_zpow_natCast_add_neg]
  exact sum_roots_even_snd hq_even hη t j

/-- Specialization of `sum_roots_even_snd` when `q = 2 ^ r` with `1 ≤ r`. -/
theorem sum_roots_even_snd_pow_two {r : ℕ} (hr : 1 ≤ r) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (2 ^ r + 1)) (t j : ℕ) :
    ∑ b ∈ Finset.Icc 1 (2 ^ r / 2), ((η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹) =
      if Nat.gcd (t * j) (2 ^ r + 1) ≠ 2 ^ r + 1 then -1 else ((2 ^ r : ℕ) : ℂ) :=
  sum_roots_even_snd (Even.pow_of_ne_zero even_two (by omega)) hη t j

/-- When `q` is even, `1 ≤ j ≤ q / 2`, and `1 ≤ t ≤ 2`, `Nat.gcd (t * j) (q + 1) ≠ q + 1`, so the
symmetric sum of `(η₀ ^ (t * j)) ^ b` equals `-1`. -/
theorem sum_roots_even_snd_eq_neg_one {q : ℕ} (hq_even : Even q) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) {t j : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (hj1 : 1 ≤ j) (hj2 : j ≤ q / 2) :
    ∑ b ∈ Finset.Icc 1 (q / 2), ((η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹) = -1 := by
  rw [sum_roots_even_snd hq_even hη t j]
  have hlt : t * j < q + 1 := by
    rcases hq_even with ⟨m, rfl⟩; have := Nat.mul_le_mul_right j ht2; omega
  simp only [not_gcd_eq_of_lt (Nat.mul_pos (by omega) (by omega)) hlt, ne_eq, not_false_eq_true,
    ↓reduceIte]

/-- Counterexample at `q = 8 = 2 ^ 3`, `j = 1`, `t = 9`: for every primitive `7`-th root of unity
`ε : ℂ` and every primitive `9`-th root of unity `η₀ : ℂ`, the literal mixed-root sum with
`(ε ^ (9 * 1)) ^ (-b)` in the second summand fails to equal the stated right-hand side. -/
theorem sum_roots_even_snd_literal_counterexample {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (8 - 1)) (hη : IsPrimitiveRoot η₀ (8 + 1)) :
    ∑ b ∈ Finset.Icc 1 (8 / 2),
        ((η₀ ^ (9 * 1)) ^ (b : ℤ) + (ε ^ (9 * 1)) ^ (-(b : ℤ))) ≠
      if Nat.gcd (9 * 1) (8 + 1) ≠ 8 + 1 then (-1 : ℂ) else (8 : ℂ) := by
  intro heq
  have hη9 : η₀ ^ (9 * 1) = 1 := by simpa using hη.pow_eq_one
  have hgcd : ¬ (Nat.gcd (9 * 1) (8 + 1) ≠ 8 + 1) := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ (hgcd h).elim] at heq
  let z : ℂ := (ε ^ (9 * 1))⁻¹
  have hz7 : z ^ 7 = 1 := by
    dsimp [z]; rw [inv_pow, ← pow_mul]
    have hexp : 9 * 1 * 7 = 7 * 9 := by omega
    rw [hexp, pow_mul, hε.pow_eq_one, one_pow, inv_one]
  have hznorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz7 (by omega)
  have hsum : (4 : ℂ) + z + z ^ 2 + z ^ 3 + z ^ 4 = 8 := by
    have hIcc : Finset.Icc 1 (8 / 2) = ({1, 2, 3, 4} : Finset ℕ) := by decide
    have hexp : ∑ b ∈ ({1, 2, 3, 4} : Finset ℕ),
        ((η₀ ^ (9 * 1)) ^ (b : ℤ) + (ε ^ (9 * 1)) ^ (-(b : ℤ))) =
        (4 : ℂ) + z + z ^ 2 + z ^ 3 + z ^ 4 := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
        or_self, not_false_eq_true, Finset.sum_singleton, hη9, one_zpow]
      dsimp [z]; simp only [zpow_neg, zpow_ofNat, inv_pow]; ring
    rw [← hexp, ← hIcc]; exact heq
  have hre : z.re + (z ^ 2).re + (z ^ 3).re + (z ^ 4).re = 4 := by
    have h1 := congrArg Complex.re hsum
    simp only [Complex.add_re] at h1
    have hre4 : ((4 : ℂ)).re = 4 := by norm_num
    have hre8 : ((8 : ℂ)).re = 8 := by norm_num
    linarith
  have hle1 : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq hznorm
  have hle2 : (z ^ 2).re ≤ 1 :=
    (Complex.re_le_norm (z ^ 2)).trans_eq (by rw [norm_pow, hznorm, one_pow])
  have hle3 : (z ^ 3).re ≤ 1 :=
    (Complex.re_le_norm (z ^ 3)).trans_eq (by rw [norm_pow, hznorm, one_pow])
  have hle4 : (z ^ 4).re ≤ 1 :=
    (Complex.re_le_norm (z ^ 4)).trans_eq (by rw [norm_pow, hznorm, one_pow])
  have hzre1 : z.re = 1 := by linarith
  have hnsq : z.re * z.re + z.im * z.im = 1 := by
    have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hznorm, one_pow]
    simpa [Complex.normSq_apply] using hns
  have hz1 : z = 1 :=
    Complex.ext (by simpa using hzre1) (by simpa using mul_self_eq_zero.mp (by nlinarith))
  have hdvd : 8 - 1 ∣ 9 * 1 := (hε.pow_eq_one_iff_dvd (9 * 1)).mp (inv_eq_one.mp hz1)
  omega

/-- Explicit existence of primitive complex roots witnessing the hypotheses of
`sum_roots_even_snd_literal_counterexample` at `q = 8`. -/
theorem exists_sum_roots_even_snd_literal_counterexample :
    ∃ ε η₀ : ℂ, IsPrimitiveRoot ε (8 - 1) ∧ IsPrimitiveRoot η₀ (8 + 1) ∧
      ∑ b ∈ Finset.Icc 1 (8 / 2),
          ((η₀ ^ (9 * 1)) ^ (b : ℤ) + (ε ^ (9 * 1)) ^ (-(b : ℤ))) ≠
        if Nat.gcd (9 * 1) (8 + 1) ≠ 8 + 1 then (-1 : ℂ) else (8 : ℂ) :=
  ⟨_, _, Complex.isPrimitiveRoot_exp 7 (by omega), Complex.isPrimitiveRoot_exp 9 (by omega),
    sum_roots_even_snd_literal_counterexample (Complex.isPrimitiveRoot_exp 7 (by omega))
      (Complex.isPrimitiveRoot_exp 9 (by omega))⟩

/-! ### Section 3: Symmetric Root-of-Unity Sums When $q \equiv 3 \pmod{4}$ -/

/-- For `q % 4 = 3`, even `k`, and a primitive `(q - 1)`-th root of unity `ε : ℂ`, the symmetric
sum of `(ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹` over `1 ≤ a ≤ (q - 3) / 4` equals `-1` when
`Nat.gcd (t * k) (q - 1) ≠ q - 1` and `(q - 3) / 2` otherwise. -/
theorem sum_roots_odd_three_fst {q : ℕ} (hq : q % 4 = 3) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t : ℕ) {k : ℕ} (hk : Even k) :
    ∑ a ∈ Finset.Icc 1 ((q - 3) / 4), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹) =
      if Nat.gcd (t * k) (q - 1) ≠ q - 1 then -1 else (((q - 3) / 2 : ℕ) : ℂ) := by
  have hodd : 2 * ((q - 3) / 4) + 1 = (q - 1) / 2 := by omega
  have htwo : 2 * ((q - 3) / 4) = (q - 3) / 2 := by omega
  have hpow : (ε ^ (t * k)) ^ (2 * ((q - 3) / 4) + 1) = 1 := by
    rcases hk with ⟨k₀, rfl⟩
    have hexp : (t * (k₀ + k₀)) * (2 * ((q - 3) / 4) + 1) = (q - 1) * (t * k₀) := by
      have hq1 : 2 * ((q - 1) / 2) = q - 1 := by omega
      rw [hodd]; linear_combination (t * k₀) * hq1
    rw [← pow_mul, hexp, pow_mul, hε.pow_eq_one, one_pow]
  rw [sum_Icc_prim_odd hε (t * k) hpow, htwo]

/-- Integer-exponent version of `sum_roots_odd_three_fst` with `((q : ℂ) - 3) / 2` in the divisible
branch. -/
theorem sum_roots_odd_three_fst_zpow {q : ℕ} (hq : q % 4 = 3) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t : ℕ) {k : ℕ} (hk : Even k) :
    ∑ a ∈ Finset.Icc 1 ((q - 3) / 4),
        ((ε ^ (t * k)) ^ (a : ℤ) + (ε ^ (t * k)) ^ (-(a : ℤ))) =
      if Nat.gcd (t * k) (q - 1) ≠ q - 1 then -1 else ((q : ℂ) - 3) / 2 := by
  simp_rw [pow_zpow_natCast_add_neg]
  rw [sum_roots_odd_three_fst hq hε t hk, cast_div_two_eq (by omega), Nat.cast_sub (by omega)]
  norm_num

/-- When `q % 4 = 3`, `Even k`, `2 ≤ k ≤ (q - 3) / 2`, and `1 ≤ t ≤ 2`,
`Nat.gcd (t * k) (q - 1) ≠ q - 1`, so the symmetric sum of `(ε ^ (t * k)) ^ a` equals `-1`. -/
theorem sum_roots_odd_three_fst_eq_neg_one {q : ℕ} (hq : q % 4 = 3) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) {t k : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (hk : Even k) (hk1 : 2 ≤ k) (hk2 : k ≤ (q - 3) / 2) :
    ∑ a ∈ Finset.Icc 1 ((q - 3) / 4), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹) = -1 := by
  rw [sum_roots_odd_three_fst hq hε t hk]
  have hlt : t * k < q - 1 := by have := Nat.mul_le_mul_right k ht2; omega
  simp only [not_gcd_eq_of_lt (Nat.mul_pos (by omega) (by omega)) hlt, ne_eq, not_false_eq_true,
    ↓reduceIte]

/-- For `q % 4 = 3`, even `j`, and a primitive `(q + 1)`-th root of unity `η₀ : ℂ`, the quarter-turn
power `η₀ ^ ((q + 1) / 4 * (t * j))` equals `(-1) ^ (t * j / 2)`. -/
theorem eta_pow_quarter_odd_three {q : ℕ} (hq : q % 4 = 3) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) (t : ℕ) {j : ℕ} (hj : Even j) :
    η₀ ^ ((q + 1) / 4 * (t * j)) = (-1 : ℂ) ^ (t * j / 2) := by
  have h2N : 2 * ((q + 1) / 2) = q + 1 := by omega
  have hhalf : η₀ ^ ((q + 1) / 2) = -1 := sq_eq_one_neg_one_of_prim_even (h2N.symm ▸ hη) (by omega)
  rcases hj with ⟨j₀, rfl⟩
  have hexp : (q + 1) / 4 * (t * (j₀ + j₀)) = (q + 1) / 2 * (t * j₀) := by
    have hq4 : 2 * ((q + 1) / 4) = (q + 1) / 2 := by omega
    linear_combination (t * j₀) * hq4
  have hmul2 : t * (j₀ + j₀) = 2 * (t * j₀) := by ring
  rw [hexp, pow_mul, hhalf, hmul2, Nat.mul_div_right _ (by omega)]

/-- For `q % 4 = 3`, even `j`, and a primitive `(q + 1)`-th root of unity `η₀ : ℂ`, the symmetric
sum of `(η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹` over `1 ≤ b ≤ (q - 3) / 4` equals
`-1 - η₀ ^ ((q + 1) / 4 * (t * j))` when `Nat.gcd (t * j) (q + 1) ≠ q + 1` and `(q - 3) / 2`
otherwise. -/
theorem sum_roots_odd_three_snd {q : ℕ} (hq : q % 4 = 3) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) (t : ℕ) {j : ℕ} (hj : Even j) :
    ∑ b ∈ Finset.Icc 1 ((q - 3) / 4), ((η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹) =
      if Nat.gcd (t * j) (q + 1) ≠ q + 1 then
        -1 - η₀ ^ ((q + 1) / 4 * (t * j))
      else
        (((q - 3) / 2 : ℕ) : ℂ) := by
  have heven : 2 * ((q - 3) / 4) + 2 = (q + 1) / 2 := by omega
  have hmid : (q - 3) / 4 + 1 = (q + 1) / 4 := by omega
  have htwo : 2 * ((q - 3) / 4) = (q - 3) / 2 := by omega
  have hpow : (η₀ ^ (t * j)) ^ (2 * ((q - 3) / 4) + 2) = 1 := by
    rcases hj with ⟨j₀, rfl⟩
    have hexp : (t * (j₀ + j₀)) * (2 * ((q - 3) / 4) + 2) = (q + 1) * (t * j₀) := by
      have hq1 : 2 * ((q + 1) / 2) = q + 1 := by omega
      rw [heven]; linear_combination (t * j₀) * hq1
    rw [← pow_mul, hexp, pow_mul, hη.pow_eq_one, one_pow]
  rw [sum_Icc_prim_even hη (t * j) hpow, hmid, htwo]

/-- Integer-exponent version of `sum_roots_odd_three_snd`. -/
theorem sum_roots_odd_three_snd_zpow {q : ℕ} (hq : q % 4 = 3) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) (t : ℕ) {j : ℕ} (hj : Even j) :
    ∑ b ∈ Finset.Icc 1 ((q - 3) / 4),
        ((η₀ ^ (t * j)) ^ (b : ℤ) + (η₀ ^ (t * j)) ^ (-(b : ℤ))) =
      if Nat.gcd (t * j) (q + 1) ≠ q + 1 then
        -1 - η₀ ^ ((q + 1) / 4 * (t * j))
      else
        (((q - 3) / 2 : ℕ) : ℂ) := by
  simp_rw [pow_zpow_natCast_add_neg]
  exact sum_roots_odd_three_snd hq hη t hj

/-- Combined form for `q % 4 = 3` and even `j`: adding the boundary term
`η₀ ^ ((q + 1) / 4 * (t * j))` to the symmetric sum over `1 ≤ b ≤ (q - 3) / 4` yields `-1` when
`Nat.gcd (t * j) (q + 1) ≠ q + 1` and `(q - 1) / 2` otherwise. -/
theorem sum_roots_odd_three_snd_add_quarter {q : ℕ} (hq : q % 4 = 3) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) (t : ℕ) {j : ℕ} (hj : Even j) :
    (∑ b ∈ Finset.Icc 1 ((q - 3) / 4), ((η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹)) +
      η₀ ^ ((q + 1) / 4 * (t * j)) =
      if Nat.gcd (t * j) (q + 1) ≠ q + 1 then -1 else (((q - 1) / 2 : ℕ) : ℂ) := by
  rw [sum_roots_odd_three_snd hq hη t hj]
  by_cases hgcd : Nat.gcd (t * j) (q + 1) = q + 1
  · have hqpow : η₀ ^ ((q + 1) / 4 * (t * j)) = 1 := by
      rw [mul_comm, pow_mul, (pow_eq_one_iff_gcd_eq hη (t * j)).mpr hgcd, one_pow]
    have hnat : (q - 3) / 2 + 1 = (q - 1) / 2 := by omega
    simp only [hgcd, ne_eq, not_true_eq_false, ↓reduceIte, hqpow]
    exact_mod_cast hnat
  · simp only [hgcd, ne_eq, not_false_eq_true, ↓reduceIte]; ring

/-- Integer-exponent version of `sum_roots_odd_three_snd_add_quarter`. -/
theorem sum_roots_odd_three_snd_add_quarter_zpow {q : ℕ} (hq : q % 4 = 3) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) (t : ℕ) {j : ℕ} (hj : Even j) :
    (∑ b ∈ Finset.Icc 1 ((q - 3) / 4),
        ((η₀ ^ (t * j)) ^ (b : ℤ) + (η₀ ^ (t * j)) ^ (-(b : ℤ)))) +
      η₀ ^ ((q + 1) / 4 * (t * j)) =
      if Nat.gcd (t * j) (q + 1) ≠ q + 1 then -1 else (((q - 1) / 2 : ℕ) : ℂ) := by
  simp_rw [pow_zpow_natCast_add_neg]
  exact sum_roots_odd_three_snd_add_quarter hq hη t hj

/-- When `q % 4 = 3`, `Even j`, `2 ≤ j ≤ (q - 3) / 2`, and `1 ≤ t ≤ 2`,
`Nat.gcd (t * j) (q + 1) ≠ q + 1`, so the combined `η₀` sum equals `-1`. -/
theorem sum_roots_odd_three_snd_add_quarter_eq_neg_one {q : ℕ} (hq : q % 4 = 3) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) {t j : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (hj : Even j) (hj1 : 2 ≤ j) (hj2 : j ≤ (q - 3) / 2) :
    (∑ b ∈ Finset.Icc 1 ((q - 3) / 4), ((η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹)) +
      η₀ ^ ((q + 1) / 4 * (t * j)) = -1 := by
  rw [sum_roots_odd_three_snd_add_quarter hq hη t hj]
  have hlt : t * j < q + 1 := by have := Nat.mul_le_mul_right j ht2; omega
  simp only [not_gcd_eq_of_lt (Nat.mul_pos (by omega) (by omega)) hlt, ne_eq, not_false_eq_true,
    ↓reduceIte]

/-- Counterexample at `q = 11` (`11 % 4 = 3`), `j = 2` (even, `2 ≤ j ≤ (11 - 3) / 2`), and `t = 6`:
for every primitive `10`-th root of unity `ε : ℂ` and every primitive `12`-th root of unity
`η₀ : ℂ`, `Nat.gcd (6 * 2) (11 + 1) = 11 + 1`, yet neither the literal mixed-root sum nor the
`η₀`-corrected sum over `1 ≤ b ≤ (11 - 3) / 4` equals `((11 : ℂ) + 1) / 2`. -/
theorem sum_roots_odd_three_snd_literal_counterexample {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (11 - 1)) (hη : IsPrimitiveRoot η₀ (11 + 1)) :
    (∑ b ∈ Finset.Icc 1 ((11 - 3) / 4),
        ((η₀ ^ (6 * 2)) ^ (b : ℤ) + (ε ^ (6 * 2)) ^ (-(b : ℤ))) ≠
      if Nat.gcd (6 * 2) (11 + 1) ≠ 11 + 1 then -1 - η₀ ^ ((11 + 1) / 4 * (6 * 2))
      else ((11 : ℂ) + 1) / 2) ∧
    (∑ b ∈ Finset.Icc 1 ((11 - 3) / 4),
        ((η₀ ^ (6 * 2)) ^ (b : ℤ) + (η₀ ^ (6 * 2)) ^ (-(b : ℤ))) ≠ ((11 : ℂ) + 1) / 2) := by
  have hη12 : η₀ ^ (6 * 2) = 1 := hη.pow_eq_one
  have hεnorm : ‖ε‖ = 1 := hε.norm'_eq_one (by omega)
  have hgcd : ¬ (Nat.gcd (6 * 2) (11 + 1) ≠ 11 + 1) := by decide
  constructor
  · intro heq
    rw [ite_eq_right_iff.mpr fun h ↦ (hgcd h).elim] at heq
    have hIcc : Finset.Icc 1 ((11 - 3) / 4) = ({1, 2} : Finset ℕ) := by decide
    have hexp : ∑ b ∈ ({1, 2} : Finset ℕ),
        ((η₀ ^ (6 * 2)) ^ (b : ℤ) + (ε ^ (6 * 2)) ^ (-(b : ℤ))) =
        (1 + (ε ^ (6 * 2)) ^ (-(1 : ℤ))) + (1 + (ε ^ (6 * 2)) ^ (-(2 : ℤ))) := by
      simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
        Finset.sum_singleton, hη12, one_zpow]; rfl
    have heq' : (1 + (ε ^ (6 * 2)) ^ (-(1 : ℤ))) +
        (1 + (ε ^ (6 * 2)) ^ (-(2 : ℤ))) = 6 := by
      rw [← hexp, ← hIcc]; exact heq.trans (by norm_num)
    have hnorm6 : ‖(1 + (ε ^ (6 * 2)) ^ (-(1 : ℤ))) +
        (1 + (ε ^ (6 * 2)) ^ (-(2 : ℤ)))‖ = 6 := by rw [heq']; norm_num
    have hn1 : ‖(ε ^ (6 * 2)) ^ (-(1 : ℤ))‖ = 1 := by simp [norm_pow, hεnorm]
    have hn2 : ‖(ε ^ (6 * 2)) ^ (-(2 : ℤ))‖ = 1 := by simp [norm_pow, hεnorm]
    have hle : ‖(1 + (ε ^ (6 * 2)) ^ (-(1 : ℤ))) +
        (1 + (ε ^ (6 * 2)) ^ (-(2 : ℤ)))‖ ≤ 4 := by
      calc
        _ ≤ ‖(1 : ℂ) + (ε ^ (6 * 2)) ^ (-(1 : ℤ))‖ +
            ‖(1 : ℂ) + (ε ^ (6 * 2)) ^ (-(2 : ℤ))‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖(ε ^ (6 * 2)) ^ (-(1 : ℤ))‖) +
            (‖(1 : ℂ)‖ + ‖(ε ^ (6 * 2)) ^ (-(2 : ℤ))‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ = 4 := by rw [norm_one, hn1, hn2]; norm_num
    linarith
  · have hval := sum_roots_odd_three_snd_zpow (q := 11) (by decide) hη 6 (j := 2) (by decide)
    rw [ite_eq_right_iff.mpr fun h ↦ (hgcd h).elim] at hval
    intro heq
    have hcomb : (((11 - 3) / 2 : ℕ) : ℂ) = ((11 : ℂ) + 1) / 2 := hval.symm.trans heq
    norm_num at hcomb

/-- Explicit existence of primitive complex roots witnessing the hypotheses of
`sum_roots_odd_three_snd_literal_counterexample` at `q = 11`. -/
theorem exists_sum_roots_odd_three_snd_literal_counterexample :
    ∃ ε η₀ : ℂ, IsPrimitiveRoot ε (11 - 1) ∧ IsPrimitiveRoot η₀ (11 + 1) ∧
      ∑ b ∈ Finset.Icc 1 ((11 - 3) / 4),
          ((η₀ ^ (6 * 2)) ^ (b : ℤ) + (ε ^ (6 * 2)) ^ (-(b : ℤ))) ≠ ((11 : ℂ) + 1) / 2 := by
  refine ⟨_, _, Complex.isPrimitiveRoot_exp 10 (by omega),
    Complex.isPrimitiveRoot_exp 12 (by omega), ?_⟩
  have h := (sum_roots_odd_three_snd_literal_counterexample
    (Complex.isPrimitiveRoot_exp 10 (by omega)) (Complex.isPrimitiveRoot_exp 12 (by omega))).1
  have hgcd : ¬ (Nat.gcd (6 * 2) (11 + 1) ≠ 11 + 1) := by decide
  rwa [ite_eq_right_iff.mpr fun hc ↦ (hgcd hc).elim] at h

/-! ### Section 4: Symmetric Root-of-Unity Sums When $q \equiv 1 \pmod{4}$ -/

/-- For `q % 4 = 1`, even `j`, and a primitive `(q + 1)`-th root of unity `η₀ : ℂ`, the symmetric
sum of `(η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹` over `1 ≤ b ≤ (q - 1) / 4` equals `-1` when
`Nat.gcd (t * j) (q + 1) ≠ q + 1` and `(q - 1) / 2` otherwise. -/
theorem sum_roots_odd_one_eta {q : ℕ} (hq : q % 4 = 1) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) (t : ℕ) {j : ℕ} (hj : Even j) :
    ∑ b ∈ Finset.Icc 1 ((q - 1) / 4), ((η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹) =
      if Nat.gcd (t * j) (q + 1) ≠ q + 1 then -1 else (((q - 1) / 2 : ℕ) : ℂ) := by
  have hodd : 2 * ((q - 1) / 4) + 1 = (q + 1) / 2 := by omega
  have htwo : 2 * ((q - 1) / 4) = (q - 1) / 2 := by omega
  have hpow : (η₀ ^ (t * j)) ^ (2 * ((q - 1) / 4) + 1) = 1 := by
    rcases hj with ⟨j₀, rfl⟩
    have hexp : (t * (j₀ + j₀)) * (2 * ((q - 1) / 4) + 1) = (q + 1) * (t * j₀) := by
      have hq1 : 2 * ((q + 1) / 2) = q + 1 := by omega
      rw [hodd]; linear_combination (t * j₀) * hq1
    rw [← pow_mul, hexp, pow_mul, hη.pow_eq_one, one_pow]
  rw [sum_Icc_prim_odd hη (t * j) hpow, htwo]

/-- Integer-exponent version of `sum_roots_odd_one_eta` with `((q : ℂ) - 1) / 2` in the divisible
branch. -/
theorem sum_roots_odd_one_eta_zpow {q : ℕ} (hq : q % 4 = 1) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) (t : ℕ) {j : ℕ} (hj : Even j) :
    ∑ b ∈ Finset.Icc 1 ((q - 1) / 4),
        ((η₀ ^ (t * j)) ^ (b : ℤ) + (η₀ ^ (t * j)) ^ (-(b : ℤ))) =
      if Nat.gcd (t * j) (q + 1) ≠ q + 1 then -1 else ((q : ℂ) - 1) / 2 := by
  simp_rw [pow_zpow_natCast_add_neg]
  rw [sum_roots_odd_one_eta hq hη t hj, cast_div_two_eq (by omega), Nat.cast_sub (by omega)]
  norm_num

/-- When `q % 4 = 1`, `Even j`, `2 ≤ j ≤ (q - 1) / 2`, and `1 ≤ t ≤ 2`,
`Nat.gcd (t * j) (q + 1) ≠ q + 1`, so the symmetric sum of `(η₀ ^ (t * j)) ^ b` equals `-1`. -/
theorem sum_roots_odd_one_eta_eq_neg_one {q : ℕ} (hq : q % 4 = 1) {η₀ : ℂ}
    (hη : IsPrimitiveRoot η₀ (q + 1)) {t j : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (hj : Even j) (hj1 : 2 ≤ j) (hj2 : j ≤ (q - 1) / 2) :
    ∑ b ∈ Finset.Icc 1 ((q - 1) / 4), ((η₀ ^ (t * j)) ^ b + ((η₀ ^ (t * j)) ^ b)⁻¹) = -1 := by
  rw [sum_roots_odd_one_eta hq hη t hj]
  have hlt : t * j < q + 1 := by have := Nat.mul_le_mul_right j ht2; omega
  simp only [not_gcd_eq_of_lt (Nat.mul_pos (by omega) (by omega)) hlt, ne_eq, not_false_eq_true,
    ↓reduceIte]

/-- For `q % 4 = 1` with `5 ≤ q`, even `k`, and a primitive `(q - 1)`-th root of unity `ε : ℂ`,
the quarter-turn power `ε ^ ((q - 1) / 4 * (t * k))` equals `(-1) ^ (t * k / 2)`. -/
theorem eps_pow_quarter_odd_one {q : ℕ} (hq : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t : ℕ) {k : ℕ} (hk : Even k) :
    ε ^ ((q - 1) / 4 * (t * k)) = (-1 : ℂ) ^ (t * k / 2) := by
  have h2N : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hhalf : ε ^ ((q - 1) / 2) = -1 := sq_eq_one_neg_one_of_prim_even (h2N.symm ▸ hε) (by omega)
  rcases hk with ⟨k₀, rfl⟩
  have hexp : (q - 1) / 4 * (t * (k₀ + k₀)) = (q - 1) / 2 * (t * k₀) := by
    have hq4 : 2 * ((q - 1) / 4) = (q - 1) / 2 := by omega
    linear_combination (t * k₀) * hq4
  have hmul2 : t * (k₀ + k₀) = 2 * (t * k₀) := by ring
  rw [hexp, pow_mul, hhalf, hmul2, Nat.mul_div_right _ (by omega)]

/-- For `q % 4 = 1` with `5 ≤ q`, even `k`, and a primitive `(q - 1)`-th root of unity `ε : ℂ`,
the pure symmetric sum over `1 ≤ a ≤ (q - 5) / 4` equals `-1 - ε ^ ((q - 1) / 4 * (t * k))` when
`Nat.gcd (t * k) (q - 1) ≠ q - 1` and `(q - 5) / 2` otherwise. -/
theorem sum_roots_odd_one_eps_pure {q : ℕ} (hq : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t : ℕ) {k : ℕ} (hk : Even k) :
    ∑ a ∈ Finset.Icc 1 ((q - 5) / 4), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹) =
      if Nat.gcd (t * k) (q - 1) ≠ q - 1 then -1 - ε ^ ((q - 1) / 4 * (t * k))
      else (((q - 5) / 2 : ℕ) : ℂ) := by
  have heven : 2 * ((q - 5) / 4) + 2 = (q - 1) / 2 := by omega
  have hmid : (q - 5) / 4 + 1 = (q - 1) / 4 := by omega
  have htwo : 2 * ((q - 5) / 4) = (q - 5) / 2 := by omega
  have hpow : (ε ^ (t * k)) ^ (2 * ((q - 5) / 4) + 2) = 1 := by
    rcases hk with ⟨k₀, rfl⟩
    have hexp : (t * (k₀ + k₀)) * (2 * ((q - 5) / 4) + 2) = (q - 1) * (t * k₀) := by
      have hq1 : 2 * ((q - 1) / 2) = q - 1 := by omega
      rw [heven]; linear_combination (t * k₀) * hq1
    rw [← pow_mul, hexp, pow_mul, hε.pow_eq_one, one_pow]
  rw [sum_Icc_prim_even hε (t * k) hpow, hmid, htwo]

/-- Integer-exponent version of `sum_roots_odd_one_eps_pure`. -/
theorem sum_roots_odd_one_eps_pure_zpow {q : ℕ} (hq : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t : ℕ) {k : ℕ} (hk : Even k) :
    ∑ a ∈ Finset.Icc 1 ((q - 5) / 4),
        ((ε ^ (t * k)) ^ (a : ℤ) + (ε ^ (t * k)) ^ (-(a : ℤ))) =
      if Nat.gcd (t * k) (q - 1) ≠ q - 1 then -1 - ε ^ ((q - 1) / 4 * (t * k))
      else (((q - 5) / 2 : ℕ) : ℂ) := by
  simp_rw [pow_zpow_natCast_add_neg]
  exact sum_roots_odd_one_eps_pure hq hq5 hε t hk

/-- Combined form with single boundary term for `q % 4 = 1` (`5 ≤ q`) and even `k`: adding
`ε ^ ((q - 1) / 4 * (t * k))` to the symmetric sum over `1 ≤ a ≤ (q - 5) / 4` yields `-1` when
`Nat.gcd (t * k) (q - 1) ≠ q - 1` and `(q - 3) / 2` otherwise. -/
theorem sum_roots_odd_one_eps_add_one {q : ℕ} (hq : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t : ℕ) {k : ℕ} (hk : Even k) :
    (∑ a ∈ Finset.Icc 1 ((q - 5) / 4), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹)) +
      ε ^ ((q - 1) / 4 * (t * k)) =
      if Nat.gcd (t * k) (q - 1) ≠ q - 1 then -1 else (((q - 3) / 2 : ℕ) : ℂ) := by
  rw [sum_roots_odd_one_eps_pure hq hq5 hε t hk]
  by_cases hgcd : Nat.gcd (t * k) (q - 1) = q - 1
  · have hqpow : ε ^ ((q - 1) / 4 * (t * k)) = 1 := by
      rw [mul_comm, pow_mul, (pow_eq_one_iff_gcd_eq hε (t * k)).mpr hgcd, one_pow]
    have hnat : (q - 5) / 2 + 1 = (q - 3) / 2 := by omega
    simp only [hgcd, ne_eq, not_true_eq_false, ↓reduceIte, hqpow]
    exact_mod_cast hnat
  · simp only [hgcd, ne_eq, not_false_eq_true, ↓reduceIte]; ring

/-- Integer-exponent version of `sum_roots_odd_one_eps_add_one`. -/
theorem sum_roots_odd_one_eps_add_one_zpow {q : ℕ} (hq : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t : ℕ) {k : ℕ} (hk : Even k) :
    (∑ a ∈ Finset.Icc 1 ((q - 5) / 4),
        ((ε ^ (t * k)) ^ (a : ℤ) + (ε ^ (t * k)) ^ (-(a : ℤ)))) +
      ε ^ ((q - 1) / 4 * (t * k)) =
      if Nat.gcd (t * k) (q - 1) ≠ q - 1 then -1 else (((q - 3) / 2 : ℕ) : ℂ) := by
  simp_rw [pow_zpow_natCast_add_neg]
  exact sum_roots_odd_one_eps_add_one hq hq5 hε t hk

/-- When `q % 4 = 1`, `Even k`, `2 ≤ k ≤ (q - 5) / 2`, and `1 ≤ t ≤ 2`,
`Nat.gcd (t * k) (q - 1) ≠ q - 1`, so the single-boundary `ε` sum equals `-1`. -/
theorem sum_roots_odd_one_eps_add_one_eq_neg_one {q : ℕ} (hq : q % 4 = 1) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) {t k : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (hk : Even k) (hk1 : 2 ≤ k) (hk2 : k ≤ (q - 5) / 2) :
    (∑ a ∈ Finset.Icc 1 ((q - 5) / 4), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹)) +
      ε ^ ((q - 1) / 4 * (t * k)) = -1 := by
  rw [sum_roots_odd_one_eps_add_one hq (by omega) hε t hk]
  have hlt : t * k < q - 1 := by have := Nat.mul_le_mul_right k ht2; omega
  simp only [not_gcd_eq_of_lt (Nat.mul_pos (by omega) (by omega)) hlt, ne_eq, not_false_eq_true,
    ↓reduceIte]

/-- Combined form with doubled boundary term for `q % 4 = 1` (`5 ≤ q`) and even `k`: adding
`2 * ε ^ ((q - 1) / 4 * (t * k))` to the symmetric sum over `1 ≤ a ≤ (q - 5) / 4` yields
`-1 + (-1) ^ (t * k / 2)` when `Nat.gcd (t * k / 2) ((q - 1) / 2) ≠ (q - 1) / 2` and `(q - 1) / 2`
otherwise. -/
theorem sum_roots_odd_one_eps_add_two {q : ℕ} (hq : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t : ℕ) {k : ℕ} (hk : Even k) :
    (∑ a ∈ Finset.Icc 1 ((q - 5) / 4), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹)) +
      2 * ε ^ ((q - 1) / 4 * (t * k)) =
      if Nat.gcd (t * k / 2) ((q - 1) / 2) ≠ (q - 1) / 2 then -1 + (-1 : ℂ) ^ (t * k / 2)
      else (((q - 1) / 2 : ℕ) : ℂ) := by
  have hsplit : (∑ a ∈ Finset.Icc 1 ((q - 5) / 4), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹)) +
      2 * ε ^ ((q - 1) / 4 * (t * k)) =
      ((∑ a ∈ Finset.Icc 1 ((q - 5) / 4), ((ε ^ (t * k)) ^ a + ((ε ^ (t * k)) ^ a)⁻¹)) +
      ε ^ ((q - 1) / 4 * (t * k))) + ε ^ ((q - 1) / 4 * (t * k)) := by ring
  rw [hsplit, sum_roots_odd_one_eps_add_one hq hq5 hε t hk,
    eps_pow_quarter_odd_one hq hq5 hε t hk]
  have hg : Nat.gcd (t * k) (q - 1) = q - 1 ↔
      Nat.gcd (t * k / 2) ((q - 1) / 2) = (q - 1) / 2 := by
    rw [Nat.gcd_eq_right_iff_dvd, Nat.gcd_eq_right_iff_dvd]
    rcases hk with ⟨k₀, rfl⟩
    have htk2 : t * (k₀ + k₀) = 2 * (t * k₀) := by ring
    have hq2 : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [htk2, Nat.mul_div_right _ (by omega)]
    exact ⟨fun hdvd ↦ (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp (hq2 ▸ hdvd),
      fun hdvd ↦ hq2.symm ▸ Nat.mul_dvd_mul_left 2 hdvd⟩
  by_cases hgcd : Nat.gcd (t * k / 2) ((q - 1) / 2) = (q - 1) / 2
  · have hgcd_full : Nat.gcd (t * k) (q - 1) = q - 1 := hg.mpr hgcd
    have heven_tk2 : Even (t * k / 2) := by
      rcases Nat.gcd_eq_right_iff_dvd.mp hgcd with ⟨c, hc⟩
      have hq4 : (q - 1) / 2 = 2 * ((q - 1) / 4) := by omega
      exact ⟨(q - 1) / 4 * c, by rw [hc, hq4]; ring⟩
    have hnat : (q - 3) / 2 + 1 = (q - 1) / 2 := by omega
    simp only [hgcd_full, hgcd, ne_eq, not_true_eq_false, ↓reduceIte, heven_tk2.neg_one_pow]
    exact_mod_cast hnat
  · simp only [mt hg.mp hgcd, hgcd, ne_eq, not_false_eq_true, ↓reduceIte]

/-- Integer-exponent version of `sum_roots_odd_one_eps_add_two`. -/
theorem sum_roots_odd_one_eps_add_two_zpow {q : ℕ} (hq : q % 4 = 1) (hq5 : 5 ≤ q) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (q - 1)) (t : ℕ) {k : ℕ} (hk : Even k) :
    (∑ a ∈ Finset.Icc 1 ((q - 5) / 4),
        ((ε ^ (t * k)) ^ (a : ℤ) + (ε ^ (t * k)) ^ (-(a : ℤ)))) +
      2 * ε ^ ((q - 1) / 4 * (t * k)) =
      if Nat.gcd (t * k / 2) ((q - 1) / 2) ≠ (q - 1) / 2 then -1 + (-1 : ℂ) ^ (t * k / 2)
      else (((q - 1) / 2 : ℕ) : ℂ) := by
  simp_rw [pow_zpow_natCast_add_neg]
  exact sum_roots_odd_one_eps_add_two hq hq5 hε t hk

/-- First counterexample at `q = 9 = 3 ^ 2` (`9 % 4 = 1`), `k = 2`, `t = 5`:
(1) for every `t, k : ℕ`, `Nat.gcd (t * k) (9 - 1) ≠ 9 + 1`, so the second branch of the literal
condition `Nat.gcd (t * k) (q - 1) = q + 1` is unreachable; and
(2) for every primitive `10`-th root of unity `η₀ : ℂ`, the symmetric sum over
`1 ≤ a ≤ (9 - 1) / 4` at `t = 5, k = 2` equals `4`, hence is not equal to `-1`. -/
theorem sum_roots_odd_one_fst_literal_counterexample {η₀ : ℂ} (hη : IsPrimitiveRoot η₀ (9 + 1)) :
    (∀ t k : ℕ, Nat.gcd (t * k) (9 - 1) ≠ 9 + 1) ∧
    (∑ a ∈ Finset.Icc 1 ((9 - 1) / 4), ((η₀ ^ (5 * 2)) ^ a + ((η₀ ^ (5 * 2)) ^ a)⁻¹) = 4) ∧
    (∑ a ∈ Finset.Icc 1 ((9 - 1) / 4), ((η₀ ^ (5 * 2)) ^ a + ((η₀ ^ (5 * 2)) ^ a)⁻¹) ≠ -1) := by
  have heval : ∑ a ∈ Finset.Icc 1 ((9 - 1) / 4),
      ((η₀ ^ (5 * 2)) ^ a + ((η₀ ^ (5 * 2)) ^ a)⁻¹) = 4 := by
    have hval := sum_roots_odd_one_eta (q := 9) (by decide) hη 5 (j := 2) (by decide)
    have hgcd : ¬ (Nat.gcd (5 * 2) (9 + 1) ≠ 9 + 1) := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ (hgcd h).elim] at hval; exact hval.trans (by norm_num)
  refine ⟨fun t k hgcd ↦ ?_, heval, by rw [heval]; norm_num⟩
  have := Nat.gcd_le_right (t * k) (by omega : 0 < 9 - 1); omega

/-- Second counterexample at `q = 9 = 3 ^ 2` (`9 % 4 = 1`), `k = 2` (`2 ≤ k ≤ (9 - 5) / 2`), and
`t = 4`: for every primitive `8`-th root of unity `ε : ℂ`,
(1) for every `m : ℕ`, `Nat.gcd m ((9 + 1) / 2) ≠ (9 - 1) / 2`; and
(2) the doubled-boundary symmetric sum at `t = 4, k = 2` evaluates to `4`, which equals neither
`((9 : ℂ) + 1) / 2` nor `-1 + (-1) ^ (4 * 2 / 2)`. -/
theorem sum_roots_odd_one_snd_literal_counterexample {ε : ℂ} (hε : IsPrimitiveRoot ε (9 - 1)) :
    (∀ m : ℕ, Nat.gcd m ((9 + 1) / 2) ≠ (9 - 1) / 2) ∧
    ((∑ a ∈ Finset.Icc 1 ((9 - 5) / 4), ((ε ^ (4 * 2)) ^ a + ((ε ^ (4 * 2)) ^ a)⁻¹)) +
      2 * ε ^ ((9 - 1) / 4 * (4 * 2)) = 4) ∧
    ((∑ a ∈ Finset.Icc 1 ((9 - 5) / 4), ((ε ^ (4 * 2)) ^ a + ((ε ^ (4 * 2)) ^ a)⁻¹)) +
      2 * ε ^ ((9 - 1) / 4 * (4 * 2)) ≠ ((9 : ℂ) + 1) / 2) ∧
    ((∑ a ∈ Finset.Icc 1 ((9 - 5) / 4), ((ε ^ (4 * 2)) ^ a + ((ε ^ (4 * 2)) ^ a)⁻¹)) +
      2 * ε ^ ((9 - 1) / 4 * (4 * 2)) ≠
      if Nat.gcd (4 * 2 / 2) ((9 + 1) / 2) ≠ (9 - 1) / 2 then -1 + (-1 : ℂ) ^ (4 * 2 / 2)
      else ((9 : ℂ) + 1) / 2) := by
  have heval : (∑ a ∈ Finset.Icc 1 ((9 - 5) / 4), ((ε ^ (4 * 2)) ^ a + ((ε ^ (4 * 2)) ^ a)⁻¹)) +
      2 * ε ^ ((9 - 1) / 4 * (4 * 2)) = 4 := by
    have hval := sum_roots_odd_one_eps_add_two (q := 9) (by decide) (by decide) hε 4
      (k := 2) (by decide)
    have hgcd : ¬ (Nat.gcd (4 * 2 / 2) ((9 - 1) / 2) ≠ (9 - 1) / 2) := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ (hgcd h).elim] at hval; exact hval.trans (by norm_num)
  refine ⟨fun m hgcd ↦ ?_, heval, by rw [heval]; norm_num, ?_⟩
  · have hdvd : (9 - 1) / 2 ∣ (9 + 1) / 2 := hgcd ▸ Nat.gcd_dvd_right m ((9 + 1) / 2); omega
  · rw [heval]
    have hgcd : Nat.gcd (4 * 2 / 2) ((9 + 1) / 2) ≠ (9 - 1) / 2 := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ (h hgcd).elim]; norm_num

/-- Explicit existence of primitive complex roots witnessing the hypotheses of
`sum_roots_odd_one_fst_literal_counterexample` and `sum_roots_odd_one_snd_literal_counterexample`
at `q = 9`. -/
theorem exists_sum_roots_odd_one_literal_counterexamples :
    ∃ ε η₀ : ℂ, IsPrimitiveRoot ε (9 - 1) ∧ IsPrimitiveRoot η₀ (9 + 1) ∧
      (∑ a ∈ Finset.Icc 1 ((9 - 1) / 4), ((η₀ ^ (5 * 2)) ^ a + ((η₀ ^ (5 * 2)) ^ a)⁻¹) ≠ -1) ∧
      ((∑ a ∈ Finset.Icc 1 ((9 - 5) / 4), ((ε ^ (4 * 2)) ^ a + ((ε ^ (4 * 2)) ^ a)⁻¹)) +
        2 * ε ^ ((9 - 1) / 4 * (4 * 2)) ≠ ((9 : ℂ) + 1) / 2) :=
  ⟨_, _, Complex.isPrimitiveRoot_exp 8 (by omega), Complex.isPrimitiveRoot_exp 10 (by omega),
    (sum_roots_odd_one_fst_literal_counterexample
      (Complex.isPrimitiveRoot_exp 10 (by omega))).2.2,
    (sum_roots_odd_one_snd_literal_counterexample
      (Complex.isPrimitiveRoot_exp 8 (by omega))).2.2.1⟩

end Papers.arxiv_2402_10467
