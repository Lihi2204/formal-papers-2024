module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Engaging Students Through
   Math Competitions", arXiv:2406.15460 (v1), https://arxiv.org/abs/2406.15460v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2406_15460.TrominoGame
public import Papers.arxiv_2406_15460.TrominoDivisibility

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Method Impossibility and Full $3 \mid n$ Characterization for 2021 USAMO Problem 3

This module formalizes the polynomial-method impossibility proof and the complete $3 \mid n$
characterization for 2021 USAMO Problem 3 (created by Shaunak Kishore and Alex Zhai), as
presented in Béla Bajnok's expository article *Engaging Students Through Math Competitions*
(`arXiv:2406.15460v1`).

## Mathematical Overview

Suppose a nonempty sequence of legal moves on an $n \times n$ board ($n \ge 2$) starts and ends at
the empty board. By `trominoPoly_eq_clearPolys_of_empty`, the move polynomials satisfy
$$P(x, y) (1 + x + y) =
  \left(\sum_{i=0}^{n-1} c_i x^i\right)\left(\sum_{j=0}^{n-1} y^j\right) +
  \left(\sum_{j=0}^{n-1} r_j y^j\right)\left(\sum_{i=0}^{n-1} x^i\right),$$
where $P(x, y) = \sum_{i=0}^{n-2} \sum_{j=0}^{n-2} t_{i,j} x^i y^j$ has degree at most $n - 2$ in
each variable and at least one strictly positive coefficient $t_{i_0, j_0} > 0$.

- **The $4 \times 4$ board**: Evaluating on $D = \{-1, \mathrm{i}, -\mathrm{i}\}$ (`rootSetFour`,
  cardinality $3$) annihilates $\sum_{i=0}^3 x^i$ and $\sum_{j=0}^3 y^j$ while keeping
  $1 + x + y \neq 0$ for all $x, y \in D$, forcing $P(x, y) = 0$ on $D \times D$ and contradicting
  the degree bound $\deg_x P, \deg_y P \le 2 < 3$.
- **General $n \ge 2$ with $3 \nmid n$**: Evaluating on the $(n - 1)$-element set
  $D_n = \{\exp(2\pi\mathrm{i} k / n) \mid 1 \le k < n\}$ (`rootSet n`) of nontrivial $n$-th roots
  of unity annihilates $\sum_{i=0}^{n-1} x^i$ and $\sum_{j=0}^{n-1} y^j$. Moreover, if
  $1 + x + y = 0$ for $x, y \in D_n$, unit-modulus conjugation ($x \bar{x} = y \bar{y} = 1$)
  yields $x^2 + x + 1 = 0$, hence $x^3 = 1$, forcing $n \mid 3k$ for some $1 \le k < n$ and
  contradicting $\gcd(n, 3) = 1$. Thus $P(x, y) = 0$ on $D_n \times D_n$, contradicting
  $\deg_x P, \deg_y P \le n - 2 < n - 1$.
- **Full characterization**: Combining `not_achievableEmpty_of_not_three_dvd` with
  `achievableEmpty_of_three_dvd` establishes `AchievableEmpty n ↔ 3 ∣ n` for all $n \ge 2$.

## Main declarations

- `Papers.arxiv_2406_15460.rootSetFour`, `rootSetFour_card`, `geom_sum_four_eq_zero`,
  `one_add_add_ne_zero_of_mem_rootSetFour`: root set $\{-1, \mathrm{i}, -\mathrm{i}\}$ and its
  vanishing and non-vanishing properties for $n = 4$.
- `Papers.arxiv_2406_15460.not_achievableEmpty_four`: impossibility of returning to the empty
  board on a $4 \times 4$ board.
- `Papers.arxiv_2406_15460.rootSet`, `rootSet_card`, `geom_sum_eq_zero_of_mem_rootSet`,
  `one_add_add_ne_zero_of_mem_rootSet`: nontrivial $n$-th roots of unity and the non-vanishing of
  $1 + x + y$ when $3 \nmid n$.
- `Papers.arxiv_2406_15460.not_achievableEmpty_of_not_three_dvd`: impossibility of returning to
  the empty board for any $n \ge 2$ with $3 \nmid n$.
- `Papers.arxiv_2406_15460.usamo_tromino_achievableEmpty_iff`: full characterization
  `AchievableEmpty n ↔ 3 ∣ n` for $n \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2406.15460v1`):
  - Lines 87–104: problem statement for 2021 USAMO Problem 3 ($n \ge 2$).
  - Lines 229–295 and Figure 4: polynomial-method impossibility proof for $n = 4$ and general
    $n \ge 2$ with $3 \nmid n$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_15460

section PolynomialRootCounting

private lemma eq_zero_of_natDegree_lt_of_forall_eval_eq_zero
    {p : Polynomial ℂ} {D : Finset ℂ} (hdeg : p.natDegree < D.card)
    (heval : ∀ x ∈ D, p.eval x = 0) :
    p = 0 := by
  by_contra hp
  have hsub : D ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact heval x hx
  have hcard : D.card ≤ p.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))
  omega

private noncomputable def polyOfCoeffs (m : ℕ) (a : ℕ → ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range m, Polynomial.C (a k) * Polynomial.X ^ k

private lemma polyOfCoeffs_eval (m : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    (polyOfCoeffs m a).eval z = ∑ k ∈ Finset.range m, a k * z ^ k := by
  rw [polyOfCoeffs, ← Polynomial.coe_evalRingHom, map_sum]
  simp

private lemma polyOfCoeffs_coeff (m : ℕ) (a : ℕ → ℂ) {k : ℕ} (hk : k < m) :
    (polyOfCoeffs m a).coeff k = a k := by
  rw [polyOfCoeffs, Polynomial.finsetSum_coeff]
  simp [hk]

private lemma polyOfCoeffs_natDegree_lt {m : ℕ} (hm : 0 < m) (a : ℕ → ℂ) :
    (polyOfCoeffs m a).natDegree < m := by
  have hle : (polyOfCoeffs m a).natDegree ≤ m - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    exact (Polynomial.natDegree_C_mul_X_pow_le (a k) k).trans (by omega)
  omega

private lemma eq_zero_of_forall_double_sum_eq_zero
    {m : ℕ} {D : Finset ℂ} (hcard : D.card = m) (c : ℕ → ℕ → ℂ)
    (hvanish : ∀ x ∈ D, ∀ y ∈ D,
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i j * (x ^ i * y ^ j)) = 0)
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    c i j = 0 := by
  have hm : 0 < m := by omega
  have hrow : ∀ y ∈ D, (∑ j' ∈ Finset.range m, c i j' * y ^ j') = 0 := by
    intro y hy
    let py : Polynomial ℂ :=
      polyOfCoeffs m (fun i' ↦ ∑ j' ∈ Finset.range m, c i' j' * y ^ j')
    have hpy_deg : py.natDegree < D.card := hcard ▸ polyOfCoeffs_natDegree_lt hm _
    have hpy_eval : ∀ x ∈ D, py.eval x = 0 := by
      intro x hx
      rw [polyOfCoeffs_eval]
      have hsum :
          (∑ i' ∈ Finset.range m, (∑ j' ∈ Finset.range m, c i' j' * y ^ j') * x ^ i') =
          ∑ i' ∈ Finset.range m, ∑ j' ∈ Finset.range m, c i' j' * (x ^ i' * y ^ j') := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        ring
      rw [hsum]
      exact hvanish x hx y hy
    have hpy_zero : py = 0 := eq_zero_of_natDegree_lt_of_forall_eval_eq_zero hpy_deg hpy_eval
    have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff i) hpy_zero
    simpa [py, polyOfCoeffs_coeff m _ hi] using hcoeff
  let q : Polynomial ℂ := polyOfCoeffs m (fun j' ↦ c i j')
  have hq_deg : q.natDegree < D.card := hcard ▸ polyOfCoeffs_natDegree_lt hm _
  have hq_eval : ∀ y ∈ D, q.eval y = 0 := by
    intro y hy
    rw [polyOfCoeffs_eval]
    exact hrow y hy
  have hq_zero : q = 0 := eq_zero_of_natDegree_lt_of_forall_eval_eq_zero hq_deg hq_eval
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff j) hq_zero
  simpa [q, polyOfCoeffs_coeff m _ hj] using hcoeff

private lemma not_achievableEmpty_of_rootSet {n : ℕ} (hn : 2 ≤ n)
    (D : Finset ℂ) (hcard : D.card = n - 1)
    (hgeom : ∀ x ∈ D, (∑ i : Fin n, x ^ i.val) = 0)
    (h1xy : ∀ x ∈ D, ∀ y ∈ D, 1 + x + y ≠ 0) :
    ¬ AchievableEmpty n := by
  intro hach
  rcases (achievableEmpty_def n).mp hach with ⟨moves, hmoves, hreach⟩
  rcases exists_trominoCount_pos_of_nonempty hn hmoves hreach with
    ⟨i₀, j₀, hi₀, hj₀, htpos⟩
  have hpoly := trominoPoly_eq_clearPolys_of_empty ℂ hreach
  rw [trominoPoly_eq_mul, colClearPoly_eq_mul, rowClearPoly_eq_mul] at hpoly
  have hvanish : ∀ x ∈ D, ∀ y ∈ D,
      (∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1),
        (trominoCount moves i j : ℂ) * (x ^ i * y ^ j)) = 0 := by
    intro x hx y hy
    let val : Fin 2 → ℂ := Fin.cases x (fun _ ↦ y)
    have hval0 : val 0 = x := rfl
    have hval1 : val 1 = y := rfl
    have heval := congrArg (MvPolynomial.eval val) hpoly
    simp only [map_add, map_mul, map_one, map_sum, map_pow, map_natCast,
      MvPolynomial.eval_X, hval0, hval1] at heval
    rw [hgeom y hy, hgeom x hx, mul_zero, mul_zero, add_zero] at heval
    exact (mul_eq_zero.mp heval).resolve_right (h1xy x hx y hy)
  have hzero : (trominoCount moves i₀ j₀ : ℂ) = 0 :=
    eq_zero_of_forall_double_sum_eq_zero hcard
      (fun i j ↦ (trominoCount moves i j : ℂ)) hvanish (by omega) (by omega)
  exact absurd (Nat.cast_eq_zero.mp hzero) (by omega)

end PolynomialRootCounting

section FourByFourCase

/-- The three-element complex root set $\{-1, \mathrm{i}, -\mathrm{i}\}$ of
$1 + z + z^2 + z^3$ used in the $4 \times 4$ impossibility proof. -/
noncomputable def rootSetFour : Finset ℂ :=
  {-1, Complex.I, -Complex.I}

/-- The set `rootSetFour` contains `3` distinct elements. -/
@[simp]
theorem rootSetFour_card : rootSetFour.card = 3 := by
  have h₁ : (-1 : ℂ) ∉ ({Complex.I, -Complex.I} : Finset ℂ) := by
    simp [Complex.ext_iff]
  have h₂ : (Complex.I : ℂ) ∉ ({-Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_singleton, Complex.ext_iff, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, neg_zero]
    norm_num
  rw [rootSetFour, Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
    Finset.card_singleton]

/-- Every element `x ∈ rootSetFour` satisfies $\sum_{i=0}^3 x^i = 0$. -/
theorem geom_sum_four_eq_zero {x : ℂ} (hx : x ∈ rootSetFour) :
    (∑ i : Fin 4, x ^ i.val) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [rootSetFour, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · calc
      (1 : ℂ) ^ 0 + Complex.I ^ 1 + Complex.I ^ 2 + Complex.I ^ 3
          = (1 + Complex.I) * (1 + Complex.I ^ 2) := by ring
      _ = 0 := by simp
  · calc
      (1 : ℂ) ^ 0 + (-Complex.I) ^ 1 + (-Complex.I) ^ 2 + (-Complex.I) ^ 3
          = (1 - Complex.I) * (1 + Complex.I ^ 2) := by ring
      _ = 0 := by simp

/-- For any `x, y ∈ rootSetFour`, the tromino factor $1 + x + y$ is nonzero. -/
theorem one_add_add_ne_zero_of_mem_rootSetFour {x y : ℂ}
    (hx : x ∈ rootSetFour) (hy : y ∈ rootSetFour) :
    1 + x + y ≠ 0 := by
  simp only [rootSetFour, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp [Complex.ext_iff]

/-- On a `4 × 4` board, it is impossible to reach the empty board from the empty board after a
nonzero number of legal moves. -/
theorem not_achievableEmpty_four : ¬ AchievableEmpty 4 :=
  not_achievableEmpty_of_rootSet (by omega) rootSetFour rootSetFour_card
    (fun _ hx ↦ geom_sum_four_eq_zero hx)
    (fun _ hx _ hy ↦ one_add_add_ne_zero_of_mem_rootSetFour hx hy)

end FourByFourCase

section GeneralCase

/-- The set of nontrivial $n$-th roots of unity
$\{\exp(2 \pi \mathrm{i} k / n) \mid 1 \le k < n\}$. -/
noncomputable def rootSet (n : ℕ) : Finset ℂ :=
  (Finset.Ico 1 n).image (fun k ↦ Complex.exp (2 * Real.pi * Complex.I / n) ^ k)

/-- For `2 ≤ n`, the set `rootSet n` of nontrivial $n$-th roots of unity has cardinality
`n - 1`. -/
@[simp]
theorem rootSet_card {n : ℕ} (hn : 2 ≤ n) : (rootSet n).card = n - 1 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n (by omega)
  have hinj : Set.InjOn (fun k ↦ Complex.exp (2 * Real.pi * Complex.I / n) ^ k)
      (Finset.Ico 1 n) := by
    intro a ha b hb hab
    rw [Finset.coe_Ico, Set.mem_Ico] at ha hb
    exact hζ.pow_inj ha.2 hb.2 hab
  rw [rootSet, Finset.card_image_of_injOn hinj, Nat.card_Ico]

/-- Every nontrivial $n$-th root of unity `x ∈ rootSet n` satisfies
$\sum_{i=0}^{n-1} x^i = 0$. -/
theorem geom_sum_eq_zero_of_mem_rootSet {n : ℕ} {x : ℂ} (hx : x ∈ rootSet n) :
    (∑ i : Fin n, x ^ i.val) = 0 := by
  rw [rootSet, Finset.mem_image] at hx
  rcases hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_Ico] at hk
  rcases hk with ⟨hk1, hkn⟩
  have hn0 : n ≠ 0 := by omega
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn0
  have hpow : (Complex.exp (2 * Real.pi * Complex.I / n) ^ k) ^ n = 1 := by
    rw [← pow_mul, mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow]
  have hne : Complex.exp (2 * Real.pi * Complex.I / n) ^ k ≠ 1 := by
    intro h
    have hdvd := hζ.dvd_of_pow_eq_one k h
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  rw [Fin.sum_univ_eq_sum_range]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul, hpow, sub_self, zero_mul]

private lemma mul_star_eq_one_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1) :
    z * star z = 1 := by
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hn
  change z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj', hnorm]
  norm_num

/-- If `¬ 3 ∣ n`, then for any nontrivial $n$-th roots of unity `x, y ∈ rootSet n`, the tromino
factor $1 + x + y$ is nonzero. -/
theorem one_add_add_ne_zero_of_mem_rootSet {n : ℕ} (hndvd : ¬ 3 ∣ n)
    {x y : ℂ} (hx : x ∈ rootSet n) (hy : y ∈ rootSet n) :
    1 + x + y ≠ 0 := by
  rw [rootSet, Finset.mem_image] at hx hy
  rcases hx with ⟨k, hk, rfl⟩
  rcases hy with ⟨m, hm, rfl⟩
  rw [Finset.mem_Ico] at hk hm
  rcases hk with ⟨hk1, hkn⟩
  rcases hm with ⟨hm1, hmn⟩
  have hn0 : n ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  let x : ℂ := ζ ^ k
  let y : ℂ := ζ ^ m
  have hx_pow : x ^ n = 1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow]
  have hy_pow : y ^ n = 1 := by
    dsimp [y]
    rw [← pow_mul, mul_comm m n, pow_mul, hζ.pow_eq_one, one_pow]
  have hx_star : x * star x = 1 := mul_star_eq_one_of_pow_eq_one hn0 hx_pow
  have hy_star : y * star y = 1 := mul_star_eq_one_of_pow_eq_one hn0 hy_pow
  intro hsum
  have hy_eq : y = -(1 + x) := eq_neg_of_add_eq_zero_right hsum
  have hy_star_eq : star y = -(1 + star x) := by
    rw [hy_eq, star_neg, star_add, star_one]
  have hcalc : x ^ 2 + 2 * x + 1 = x := by
    calc
      x ^ 2 + 2 * x + 1 = (1 + x) * (x + 1) := by ring
      _ = (1 + x) * (x + x * star x) := by rw [hx_star]
      _ = x * (-(1 + x) * -(1 + star x)) := by ring
      _ = x * (y * star y) := by rw [← hy_eq, ← hy_star_eq]
      _ = x := by rw [hy_star, mul_one]
  have hx_quad : x ^ 2 + x + 1 = 0 := by
    linear_combination hcalc
  have hx_cube : x ^ 3 = 1 := by
    calc
      x ^ 3 = (x - 1) * (x ^ 2 + x + 1) + 1 := by ring
      _ = 1 := by rw [hx_quad, mul_zero, zero_add]
  have hζ_3k : ζ ^ (3 * k) = 1 := by
    rw [mul_comm 3 k, pow_mul]
    exact hx_cube
  have hdvd_3k : n ∣ 3 * k := hζ.dvd_of_pow_eq_one (3 * k) hζ_3k
  have hcop : Nat.Coprime n 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hndvd).symm
  have hdvd_k : n ∣ k := hcop.dvd_of_dvd_mul_left hdvd_3k
  exact absurd (Nat.le_of_dvd (by omega) hdvd_k) (by omega)

/-- For any `n ≥ 2` not divisible by `3`, it is impossible to reach the empty `n × n` board
from the empty board after a nonzero number of legal moves. -/
theorem not_achievableEmpty_of_not_three_dvd {n : ℕ} (hn : 2 ≤ n) (hndvd : ¬ 3 ∣ n) :
    ¬ AchievableEmpty n :=
  not_achievableEmpty_of_rootSet hn (rootSet n) (rootSet_card hn)
    (fun _ hx ↦ geom_sum_eq_zero_of_mem_rootSet hx)
    (fun _ hx _ hy ↦ one_add_add_ne_zero_of_mem_rootSet hndvd hx hy)

/-- **2021 USAMO Problem 3**: For `n ≥ 2`, the empty `n × n` board can return to the empty board
after a nonzero number of legal moves if and only if `3 ∣ n`. -/
theorem usamo_tromino_achievableEmpty_iff {n : ℕ} (hn : 2 ≤ n) :
    AchievableEmpty n ↔ 3 ∣ n :=
  ⟨fun hach ↦ by_contra fun hndvd ↦ not_achievableEmpty_of_not_three_dvd hn hndvd hach,
   achievableEmpty_of_three_dvd hn⟩

end GeneralCase

end Papers.arxiv_2406_15460
