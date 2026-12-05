module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shalosh B. Ekhad and Doron Zeilberger, "Efficient Evaluations of Weighted Sums over the Boolean
   Lattice inspired by conjectures of Berti, Corsi, Maspero, and Ventura", arXiv:2402.15063v2,
   https://arxiv.org/abs/2402.15063v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Berti–Corsi–Maspero–Ventura Weights and Decoupled Markovian Step Functions

This module formalizes the multiplicative and additive Boolean-lattice subset weights arising in
the water-wave identities of Berti, Corsi, Maspero, and Ventura, together with Ekhad and
Zeilberger's formal-variable decoupling (`arXiv:2402.15063v2`) and the recursive Markovian step
decompositions of both weights.

Working polymorphically over a field `K` (assuming `[CharZero K]` where rational scalar
denominators `5, 6, 9, 15, 18, 45` are combined), we define:
1. The denominator polynomials `cubicDenom` ($x^3 - x + k - k^3$) and `quadDenom`
   ($x^2 + k x + k^2 - 1$), their factorizations, pole-extraction lemmas, and non-vanishing at
   natural-number specializations $x = p$ ($1 \le k < p$) as well as at the rational-function
   indeterminate `RatFunc.X : RatFunc ℚ`.
2. Tuple-indexed and list-indexed decoupled weights `decoupledWeightNTuple`, `decoupledWeightN`,
   `decoupledWeightGTuple`, and `decoupledWeightG`, along with the integer-specialized weights
   `bcmvWeightN` and `bcmvWeightG`.
3. The univariate and bivariate Markovian step functions `bcmvF1`, `bcmvF2`, `bcmvG1`, and
   `bcmvG2`, and the singleton and concatenation identities expressing `decoupledWeightN`
   multiplicatively and `decoupledWeightG` additively.

## Main declarations

- **Denominator polynomials & pole avoidance**: `Papers.arxiv_2402_15063.cubicDenom`,
  `Papers.arxiv_2402_15063.quadDenom`, `Papers.arxiv_2402_15063.cubicDenom_eq_mul`,
  `Papers.arxiv_2402_15063.cubicDenom_zero`, `Papers.arxiv_2402_15063.cubicDenom_one`,
  `Papers.arxiv_2402_15063.sub_ne_zero_of_cubicDenom_ne_zero`,
  `Papers.arxiv_2402_15063.quadDenom_ne_zero_of_cubicDenom_ne_zero`,
  `Papers.arxiv_2402_15063.ne_zero_of_cubicDenom_one_ne_zero`,
  `Papers.arxiv_2402_15063.sub_one_ne_zero_of_cubicDenom_one_ne_zero`,
  `Papers.arxiv_2402_15063.add_one_ne_zero_of_cubicDenom_one_ne_zero`,
  `Papers.arxiv_2402_15063.cubic_sub_id_ne_zero_of_cubicDenom_one_ne_zero`,
  `Papers.arxiv_2402_15063.mul_factors_ne_zero_of_cubicDenom_one_ne_zero`,
  `Papers.arxiv_2402_15063.mul_factors_ne_zero_of_cubicDenom_one_ne_zero'`,
  `Papers.arxiv_2402_15063.quadDenom_natCast_ne_zero`,
  `Papers.arxiv_2402_15063.cubicDenom_natCast_ne_zero`,
  `Papers.arxiv_2402_15063.cubicDenom_ratFuncX_ne_zero`.
- **BCMV & decoupled weights**: `Papers.arxiv_2402_15063.decoupledWeightNTuple`,
  `Papers.arxiv_2402_15063.bcmvWeightN`, `Papers.arxiv_2402_15063.decoupledWeightNTuple_natCast`,
  `Papers.arxiv_2402_15063.decoupledWeightGTuple`, `Papers.arxiv_2402_15063.bcmvWeightG`,
  `decoupledWeightGTuple_natCast`, `decoupledWeightN`,
  `Papers.arxiv_2402_15063.decoupledWeightG`, `Papers.arxiv_2402_15063.decoupledWeightN_nil`,
  `Papers.arxiv_2402_15063.decoupledWeightG_nil`, `Papers.arxiv_2402_15063.decoupledWeightN_ofFn`,
  `Papers.arxiv_2402_15063.decoupledWeightG_ofFn`.
- **Markovian step functions & recurrences**: `Papers.arxiv_2402_15063.bcmvF1`,
  `Papers.arxiv_2402_15063.bcmvF2`, `Papers.arxiv_2402_15063.bcmvG1`,
  `Papers.arxiv_2402_15063.bcmvG2`, `Papers.arxiv_2402_15063.decoupledWeightN_singleton`,
  `Papers.arxiv_2402_15063.decoupledWeightN_concat`,
  `Papers.arxiv_2402_15063.decoupledWeightG_singleton`,
  `Papers.arxiv_2402_15063.decoupledWeightG_concat`.

## Source correspondence

In `main.tex` (`arXiv:2402.15063v2`):
- Display `(1)` ($n_q^{(p)}(j_1, \dots, j_q)$): `Papers.arxiv_2402_15063.bcmvWeightN`,
  `Papers.arxiv_2402_15063.decoupledWeightNTuple_natCast`.
- Display `(2)` ($g_q^{(p)}(j_1, \dots, j_q)$): `Papers.arxiv_2402_15063.bcmvWeightG`,
  `Papers.arxiv_2402_15063.decoupledWeightGTuple_natCast`.
- Display `(1')` ($N(x; j_1, \dots, j_q)$): `Papers.arxiv_2402_15063.decoupledWeightNTuple`,
  `Papers.arxiv_2402_15063.decoupledWeightN`.
- Display `(2')` ($G(x; j_1, \dots, j_q)$): `Papers.arxiv_2402_15063.decoupledWeightGTuple`,
  `Papers.arxiv_2402_15063.decoupledWeightG`.
- Unnumbered displays in "The general framework" ($f_1, f_2, g_1, g_2$ and the Markovian
  factorizations of $N$ and $G$): `Papers.arxiv_2402_15063.bcmvF1`,
  `Papers.arxiv_2402_15063.bcmvF2`, `Papers.arxiv_2402_15063.bcmvG1`,
  `Papers.arxiv_2402_15063.bcmvG2`, `Papers.arxiv_2402_15063.decoupledWeightN_singleton`,
  `Papers.arxiv_2402_15063.decoupledWeightN_concat`,
  `Papers.arxiv_2402_15063.decoupledWeightG_singleton`,
  `Papers.arxiv_2402_15063.decoupledWeightG_concat`.
-/

@[expose] public section

namespace Papers.arxiv_2402_15063

section Denominators

variable {K : Type*} [Field K]

/-- The cubic denominator polynomial $x^3 - x + k - k^3$ appearing in each factor of the
multiplicative Boolean-lattice weight. -/
def cubicDenom (x : K) (k : ℕ) : K :=
  x ^ 3 - x + (k : K) - (k : K) ^ 3

/-- Definitional unfolding of `cubicDenom`. -/
theorem cubicDenom_def (x : K) (k : ℕ) :
    cubicDenom x k = x ^ 3 - x + (k : K) - (k : K) ^ 3 := rfl

/-- The quadratic factor $x^2 + k x + k^2 - 1$ of `cubicDenom x k`, which also appears in the
rational summands of the additive Boolean-lattice weight. -/
def quadDenom (x : K) (k : ℕ) : K :=
  x ^ 2 + (k : K) * x + (k : K) ^ 2 - 1

/-- Definitional unfolding of `quadDenom`. -/
theorem quadDenom_def (x : K) (k : ℕ) :
    quadDenom x k = x ^ 2 + (k : K) * x + (k : K) ^ 2 - 1 := rfl

/-- Factorization $x^3 - x + k - k^3 = (x - k)(x^2 + k x + k^2 - 1)$. -/
theorem cubicDenom_eq_mul (x : K) (k : ℕ) :
    cubicDenom x k = (x - (k : K)) * quadDenom x k := by
  rw [cubicDenom_def, quadDenom_def]
  ring

/-- At $k = 0$, `cubicDenom x 0` factors as $x(x - 1)(x + 1)$. -/
theorem cubicDenom_zero (x : K) : cubicDenom x 0 = x * (x - 1) * (x + 1) := by
  rw [cubicDenom_def]
  push_cast
  ring

/-- At $k = 1$, `cubicDenom x 1` factors as $x(x - 1)(x + 1)$. -/
theorem cubicDenom_one (x : K) : cubicDenom x 1 = x * (x - 1) * (x + 1) := by
  rw [cubicDenom_def]
  push_cast
  ring

/-- Non-vanishing of `cubicDenom x k` implies $x - k \neq 0$. -/
theorem sub_ne_zero_of_cubicDenom_ne_zero {x : K} {k : ℕ} (h : cubicDenom x k ≠ 0) :
    x - (k : K) ≠ 0 :=
  fun hsub ↦ h (by rw [cubicDenom_eq_mul, hsub, zero_mul])

/-- Non-vanishing of `cubicDenom x k` implies `quadDenom x k ≠ 0`. -/
theorem quadDenom_ne_zero_of_cubicDenom_ne_zero {x : K} {k : ℕ} (h : cubicDenom x k ≠ 0) :
    quadDenom x k ≠ 0 :=
  fun hquad ↦ h (by rw [cubicDenom_eq_mul, hquad, mul_zero])

/-- Non-vanishing of `cubicDenom x 1` implies $x \neq 0$. -/
theorem ne_zero_of_cubicDenom_one_ne_zero {x : K} (h1 : cubicDenom x 1 ≠ 0) : x ≠ 0 :=
  fun hx ↦ h1 (by rw [cubicDenom_one, hx, zero_mul, zero_mul])

/-- Non-vanishing of `cubicDenom x 1` implies $x - 1 \neq 0$. -/
theorem sub_one_ne_zero_of_cubicDenom_one_ne_zero {x : K} (h1 : cubicDenom x 1 ≠ 0) :
    x - 1 ≠ 0 :=
  fun hx ↦ h1 (by rw [cubicDenom_one, hx, mul_zero, zero_mul])

/-- Non-vanishing of `cubicDenom x 1` implies $x + 1 \neq 0$. -/
theorem add_one_ne_zero_of_cubicDenom_one_ne_zero {x : K} (h1 : cubicDenom x 1 ≠ 0) :
    x + 1 ≠ 0 :=
  fun hx ↦ h1 (by rw [cubicDenom_one, hx, mul_zero])

/-- Non-vanishing of `cubicDenom x 1` implies $x^3 - x \neq 0$. -/
theorem cubic_sub_id_ne_zero_of_cubicDenom_one_ne_zero {x : K} (h1 : cubicDenom x 1 ≠ 0) :
    x ^ 3 - x ≠ 0 := by
  intro hx
  apply h1
  rw [cubicDenom_def]
  push_cast
  linear_combination hx

/-- Non-vanishing of `cubicDenom x 1` implies $x(x + 1)(x - 1) \neq 0$. -/
theorem mul_factors_ne_zero_of_cubicDenom_one_ne_zero {x : K} (h1 : cubicDenom x 1 ≠ 0) :
    x * (x + 1) * (x - 1) ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (ne_zero_of_cubicDenom_one_ne_zero h1)
      (add_one_ne_zero_of_cubicDenom_one_ne_zero h1))
    (sub_one_ne_zero_of_cubicDenom_one_ne_zero h1)

/-- Non-vanishing of `cubicDenom x 1` implies $x(x - 1)(x + 1) \neq 0$. -/
theorem mul_factors_ne_zero_of_cubicDenom_one_ne_zero' {x : K} (h1 : cubicDenom x 1 ≠ 0) :
    x * (x - 1) * (x + 1) ≠ 0 := by
  rwa [← cubicDenom_one]

end Denominators

section DenominatorNatCast

variable {K : Type*} [Field K] [CharZero K]

/-- In characteristic zero, `quadDenom (p : K) k` is non-zero for every $p \ge 2$ and
$k \in \mathbb{N}$. -/
theorem quadDenom_natCast_ne_zero {p k : ℕ} (hp : 2 ≤ p) : quadDenom (p : K) k ≠ 0 := by
  have hm_pos : 1 ≤ p ^ 2 + k * p + k ^ 2 := by
    have hp2 : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hm_ne : p ^ 2 + k * p + k ^ 2 - 1 ≠ 0 := by
    have hp2 : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hcast : (((p ^ 2 + k * p + k ^ 2 - 1 : ℕ) : K)) = quadDenom (p : K) k := by
    rw [quadDenom_def, Nat.cast_sub hm_pos]
    push_cast
    rfl
  rw [← hcast]
  exact Nat.cast_ne_zero.mpr hm_ne

/-- In characteristic zero, `cubicDenom (p : K) k` is non-zero whenever $1 \le k < p$. -/
theorem cubicDenom_natCast_ne_zero {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    cubicDenom (p : K) k ≠ 0 := by
  have hp2 : 2 ≤ p := by omega
  rw [cubicDenom_eq_mul]
  refine mul_ne_zero ?_ (quadDenom_natCast_ne_zero hp2)
  have hsub : (((p - k : ℕ) : K)) = (p : K) - (k : K) := Nat.cast_sub hkp.le
  rw [← hsub]
  exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hkp)

end DenominatorNatCast

/-- Over `RatFunc ℚ`, `cubicDenom RatFunc.X k` is non-zero for every $k \in \mathbb{N}$. -/
theorem cubicDenom_ratFuncX_ne_zero (k : ℕ) :
    cubicDenom (RatFunc.X : RatFunc ℚ) k ≠ 0 := by
  let P : Polynomial ℚ :=
    Polynomial.X ^ 3 - Polynomial.X + (k : Polynomial ℚ) - (k : Polynomial ℚ) ^ 3
  have hP_ne : P ≠ 0 := by
    intro hP
    have heval : P.eval ((k : ℚ) + 2) = 0 := by simp [hP]
    have hpos : (0 : ℚ) < P.eval ((k : ℚ) + 2) := by
      have hexp : P.eval ((k : ℚ) + 2) = 6 * (k : ℚ) ^ 2 + 12 * (k : ℚ) + 6 := by
        simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_natCast]
        ring
      rw [hexp]
      positivity
    exact hpos.ne' heval
  have hmap : algebraMap (Polynomial ℚ) (RatFunc ℚ) P = cubicDenom (RatFunc.X : RatFunc ℚ) k := by
    simp only [P, cubicDenom_def, map_sub, map_add, map_pow, map_natCast, RatFunc.algebraMap_X]
  rw [← hmap]
  exact RatFunc.algebraMap_ne_zero hP_ne

section Weights

variable {K : Type*} [Field K]

/-- Decoupled multiplicative weight $N(x; j_1, \dots, j_q)$ on a `Fin q`-indexed tuple of natural
numbers, returning `0` when $q = 0$. -/
def decoupledWeightNTuple (x : K) {q : ℕ} (j : Fin q → ℕ) : K :=
  if hq : 0 < q then
    (-12 : K) ^ q * (∏ i : Fin q, (j i : K)) *
      (((j ⟨0, hq⟩ : K) *
        (∏ i : Fin (q - 1), ((j ⟨i.1 + 1, by omega⟩ : K) - (j ⟨i.1, by omega⟩ : K))) *
        (x - (j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ : K))) /
        (∏ i : Fin q, (x ^ 3 - x + (j i : K) - (j i : K) ^ 3)))
  else 0

/-- Definitional unfolding of `decoupledWeightNTuple`. -/
theorem decoupledWeightNTuple_def (x : K) {q : ℕ} (j : Fin q → ℕ) :
    decoupledWeightNTuple x j =
      if hq : 0 < q then
        (-12 : K) ^ q * (∏ i : Fin q, (j i : K)) *
          (((j ⟨0, hq⟩ : K) *
            (∏ i : Fin (q - 1), ((j ⟨i.1 + 1, by omega⟩ : K) - (j ⟨i.1, by omega⟩ : K))) *
            (x - (j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ : K))) /
            (∏ i : Fin q, (x ^ 3 - x + (j i : K) - (j i : K) ^ 3)))
      else 0 := rfl

/-- Multiplicative Berti–Corsi–Maspero–Ventura weight $n_q^{(p)}(j_1, \dots, j_q)$ at integer
parameter $p$, returning `0` when $q = 0$. -/
def bcmvWeightN (p : ℕ) {q : ℕ} (j : Fin q → ℕ) : K :=
  if hq : 0 < q then
    (-12 : K) ^ q * (∏ i : Fin q, (j i : K)) *
      (((j ⟨0, hq⟩ : K) *
        (∏ i : Fin (q - 1), ((j ⟨i.1 + 1, by omega⟩ : K) - (j ⟨i.1, by omega⟩ : K))) *
        ((p : K) - (j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ : K))) /
        (∏ i : Fin q, ((p : K) ^ 3 - (p : K) + (j i : K) - (j i : K) ^ 3)))
  else 0

/-- Definitional unfolding of `bcmvWeightN`. -/
theorem bcmvWeightN_def (p : ℕ) {q : ℕ} (j : Fin q → ℕ) :
    bcmvWeightN (K := K) p j =
      if hq : 0 < q then
        (-12 : K) ^ q * (∏ i : Fin q, (j i : K)) *
          (((j ⟨0, hq⟩ : K) *
            (∏ i : Fin (q - 1), ((j ⟨i.1 + 1, by omega⟩ : K) - (j ⟨i.1, by omega⟩ : K))) *
            ((p : K) - (j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ : K))) /
            (∏ i : Fin q, ((p : K) ^ 3 - (p : K) + (j i : K) - (j i : K) ^ 3)))
      else 0 := rfl

/-- Specializing `decoupledWeightNTuple` at $x = (p : K)$ recovers `bcmvWeightN p j`. -/
@[simp, grind =]
theorem decoupledWeightNTuple_natCast (p : ℕ) {q : ℕ} (j : Fin q → ℕ) :
    decoupledWeightNTuple (p : K) j = bcmvWeightN p j := rfl

/-- Decoupled additive weight $G(x; j_1, \dots, j_q)$ on a `Fin q`-indexed tuple of natural
numbers, returning `0` when $q = 0$. -/
def decoupledWeightGTuple (x : K) {q : ℕ} (j : Fin q → ℕ) : K :=
  if hq : 0 < q then
    -(28 / 9 : K) * x ^ 2 + (49 / 45 : K) * (q : K) + (32 / 9 : K) * (j ⟨0, hq⟩ : K) ^ 2 -
      (4 / 9 : K) - (4 / 9 : K) * ((x ^ 3 - x) / (j ⟨0, hq⟩ : K)) +
      (5 / 18 : K) * (x ^ 3 - x) * (∑ i : Fin q, (1 : K) / (j i : K)) +
      (38 / 15 : K) * (∑ i : Fin q, (j i : K) ^ 2) +
      ((x ^ 3 - x) / 5) *
        (∑ i : Fin q, (x + (j i : K)) / (x ^ 2 + (j i : K) ^ 2 + x * (j i : K) - 1)) -
      (13 / 9 : K) *
        ((∑ i : Fin (q - 1), (j ⟨i.1, by omega⟩ : K) * (j ⟨i.1 + 1, by omega⟩ : K)) +
          (j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ : K) * x)
  else 0

/-- Definitional unfolding of `decoupledWeightGTuple`. -/
theorem decoupledWeightGTuple_def (x : K) {q : ℕ} (j : Fin q → ℕ) :
    decoupledWeightGTuple x j =
      if hq : 0 < q then
        -(28 / 9 : K) * x ^ 2 + (49 / 45 : K) * (q : K) + (32 / 9 : K) * (j ⟨0, hq⟩ : K) ^ 2 -
          (4 / 9 : K) - (4 / 9 : K) * ((x ^ 3 - x) / (j ⟨0, hq⟩ : K)) +
          (5 / 18 : K) * (x ^ 3 - x) * (∑ i : Fin q, (1 : K) / (j i : K)) +
          (38 / 15 : K) * (∑ i : Fin q, (j i : K) ^ 2) +
          ((x ^ 3 - x) / 5) *
            (∑ i : Fin q, (x + (j i : K)) / (x ^ 2 + (j i : K) ^ 2 + x * (j i : K) - 1)) -
          (13 / 9 : K) *
            ((∑ i : Fin (q - 1), (j ⟨i.1, by omega⟩ : K) * (j ⟨i.1 + 1, by omega⟩ : K)) +
              (j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ : K) * x)
      else 0 := rfl

/-- Additive Berti–Corsi–Maspero–Ventura weight $g_q^{(p)}(j_1, \dots, j_q)$ at integer parameter
$p$, returning `0` when $q = 0$. -/
def bcmvWeightG (p : ℕ) {q : ℕ} (j : Fin q → ℕ) : K :=
  if hq : 0 < q then
    -(28 / 9 : K) * (p : K) ^ 2 + (49 / 45 : K) * (q : K) +
      (32 / 9 : K) * (j ⟨0, hq⟩ : K) ^ 2 - (4 / 9 : K) -
      (4 / 9 : K) * (((p : K) ^ 3 - (p : K)) / (j ⟨0, hq⟩ : K)) +
      (5 / 18 : K) * ((p : K) ^ 3 - (p : K)) * (∑ i : Fin q, (1 : K) / (j i : K)) +
      (38 / 15 : K) * (∑ i : Fin q, (j i : K) ^ 2) +
      (((p : K) ^ 3 - (p : K)) / 5) *
        (∑ i : Fin q,
          ((p : K) + (j i : K)) / ((p : K) ^ 2 + (j i : K) ^ 2 + (p : K) * (j i : K) - 1)) -
      (13 / 9 : K) *
        ((∑ i : Fin (q - 1), (j ⟨i.1, by omega⟩ : K) * (j ⟨i.1 + 1, by omega⟩ : K)) +
          (j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ : K) * (p : K))
  else 0

/-- Definitional unfolding of `bcmvWeightG`. -/
theorem bcmvWeightG_def (p : ℕ) {q : ℕ} (j : Fin q → ℕ) :
    bcmvWeightG (K := K) p j =
      if hq : 0 < q then
        -(28 / 9 : K) * (p : K) ^ 2 + (49 / 45 : K) * (q : K) +
          (32 / 9 : K) * (j ⟨0, hq⟩ : K) ^ 2 - (4 / 9 : K) -
          (4 / 9 : K) * (((p : K) ^ 3 - (p : K)) / (j ⟨0, hq⟩ : K)) +
          (5 / 18 : K) * ((p : K) ^ 3 - (p : K)) * (∑ i : Fin q, (1 : K) / (j i : K)) +
          (38 / 15 : K) * (∑ i : Fin q, (j i : K) ^ 2) +
          (((p : K) ^ 3 - (p : K)) / 5) *
            (∑ i : Fin q,
              ((p : K) + (j i : K)) / ((p : K) ^ 2 + (j i : K) ^ 2 + (p : K) * (j i : K) - 1)) -
          (13 / 9 : K) *
            ((∑ i : Fin (q - 1), (j ⟨i.1, by omega⟩ : K) * (j ⟨i.1 + 1, by omega⟩ : K)) +
              (j ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ : K) * (p : K))
      else 0 := rfl

/-- Specializing `decoupledWeightGTuple` at $x = (p : K)$ recovers `bcmvWeightG p j`. -/
@[simp, grind =]
theorem decoupledWeightGTuple_natCast (p : ℕ) {q : ℕ} (j : Fin q → ℕ) :
    decoupledWeightGTuple (p : K) j = bcmvWeightG p j := rfl

private lemma decoupledWeightNTuple_congr (x : K) {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (j₁ : Fin q₁ → ℕ) (j₂ : Fin q₂ → ℕ)
    (hj : ∀ (i : ℕ) (hi₁ : i < q₁) (hi₂ : i < q₂), j₁ ⟨i, hi₁⟩ = j₂ ⟨i, hi₂⟩) :
    decoupledWeightNTuple x j₁ = decoupledWeightNTuple x j₂ := by
  subst hq
  congr 1
  funext ⟨i, hi⟩
  exact hj i hi hi

private lemma decoupledWeightGTuple_congr (x : K) {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (j₁ : Fin q₁ → ℕ) (j₂ : Fin q₂ → ℕ)
    (hj : ∀ (i : ℕ) (hi₁ : i < q₁) (hi₂ : i < q₂), j₁ ⟨i, hi₁⟩ = j₂ ⟨i, hi₂⟩) :
    decoupledWeightGTuple x j₁ = decoupledWeightGTuple x j₂ := by
  subst hq
  congr 1
  funext ⟨i, hi⟩
  exact hj i hi hi

/-- List-indexed decoupled multiplicative weight $N(x; l)$, defined via `decoupledWeightNTuple`. -/
def decoupledWeightN (x : K) (l : List ℕ) : K :=
  decoupledWeightNTuple x l.get

/-- Definitional unfolding of `decoupledWeightN`. -/
theorem decoupledWeightN_def (x : K) (l : List ℕ) :
    decoupledWeightN x l = decoupledWeightNTuple x l.get := rfl

/-- List-indexed decoupled additive weight $G(x; l)$, defined via `decoupledWeightGTuple`. -/
def decoupledWeightG (x : K) (l : List ℕ) : K :=
  decoupledWeightGTuple x l.get

/-- Definitional unfolding of `decoupledWeightG`. -/
theorem decoupledWeightG_def (x : K) (l : List ℕ) :
    decoupledWeightG x l = decoupledWeightGTuple x l.get := rfl

/-- On the empty list, `decoupledWeightN x []` vanishes. -/
@[simp, grind =]
theorem decoupledWeightN_nil (x : K) : decoupledWeightN x [] = 0 := by
  simp [decoupledWeightN_def, decoupledWeightNTuple_def]

/-- On the empty list, `decoupledWeightG x []` vanishes. -/
@[simp, grind =]
theorem decoupledWeightG_nil (x : K) : decoupledWeightG x [] = 0 := by
  simp [decoupledWeightG_def, decoupledWeightGTuple_def]

/-- Evaluating `decoupledWeightN` on `List.ofFn j` recovers `decoupledWeightNTuple x j`. -/
@[simp, grind =]
theorem decoupledWeightN_ofFn (x : K) {q : ℕ} (j : Fin q → ℕ) :
    decoupledWeightN x (List.ofFn j) = decoupledWeightNTuple x j :=
  decoupledWeightNTuple_congr x (List.length_ofFn (f := j)) (List.ofFn j).get j
    fun _ _ hi₂ ↦ by simp

/-- Evaluating `decoupledWeightG` on `List.ofFn j` recovers `decoupledWeightGTuple x j`. -/
@[simp, grind =]
theorem decoupledWeightG_ofFn (x : K) {q : ℕ} (j : Fin q → ℕ) :
    decoupledWeightG x (List.ofFn j) = decoupledWeightGTuple x j :=
  decoupledWeightGTuple_congr x (List.length_ofFn (f := j)) (List.ofFn j).get j
    fun _ _ hi₂ ↦ by simp

/-- Univariate Markovian base weight $f_1(X)$ for the multiplicative weight $N$. -/
def bcmvF1 (x : K) (X : ℕ) : K :=
  -(12 * (X : K) ^ 2 * (x - (X : K)) / (-(X : K) ^ 3 + x ^ 3 + (X : K) - x))

/-- Definitional unfolding of `bcmvF1`. -/
theorem bcmvF1_def (x : K) (X : ℕ) :
    bcmvF1 x X = -(12 * (X : K) ^ 2 * (x - (X : K)) / (-(X : K) ^ 3 + x ^ 3 + (X : K) - x)) := rfl

/-- Bivariate Markovian transition factor $f_2(X, Y)$ for the multiplicative weight $N$. -/
def bcmvF2 (x : K) (X Y : ℕ) : K :=
  -(12 * (Y : K) * ((Y : K) - (X : K)) * (x - (Y : K)) /
    ((x - (X : K)) * (-(Y : K) ^ 3 + x ^ 3 + (Y : K) - x)))

/-- Definitional unfolding of `bcmvF2`. -/
theorem bcmvF2_def (x : K) (X Y : ℕ) :
    bcmvF2 x X Y =
      -(12 * (Y : K) * ((Y : K) - (X : K)) * (x - (Y : K)) /
        ((x - (X : K)) * (-(Y : K) ^ 3 + x ^ 3 + (Y : K) - x))) := rfl

/-- Univariate Markovian base weight $g_1(X)$ for the additive weight $G$. -/
def bcmvG1 (x : K) (X : ℕ) : K :=
  -(28 * x ^ 2 / 9) + 29 / 45 + 274 * (X : K) ^ 2 / 45 - (x ^ 3 - x) / (6 * (X : K)) +
    (x ^ 3 - x) * (x + (X : K)) / (5 * (X : K) ^ 2 + 5 * x * (X : K) + 5 * x ^ 2 - 5) -
    13 * x * (X : K) / 9

/-- Definitional unfolding of `bcmvG1`. -/
theorem bcmvG1_def (x : K) (X : ℕ) :
    bcmvG1 x X =
      -(28 * x ^ 2 / 9) + 29 / 45 + 274 * (X : K) ^ 2 / 45 - (x ^ 3 - x) / (6 * (X : K)) +
        (x ^ 3 - x) * (x + (X : K)) / (5 * (X : K) ^ 2 + 5 * x * (X : K) + 5 * x ^ 2 - 5) -
        13 * x * (X : K) / 9 := rfl

/-- Bivariate Markovian transition increment $g_2(X, Y)$ for the additive weight $G$. -/
def bcmvG2 (x : K) (X Y : ℕ) : K :=
  ((5 / 18 : K) * x ^ 3 - (5 / 18 : K) * x) / (Y : K) + 38 * (Y : K) ^ 2 / 15 +
    (x ^ 3 - x) * (x + (Y : K)) / (5 * (Y : K) ^ 2 + 5 * x * (Y : K) + 5 * x ^ 2 - 5) -
    13 * (X : K) * (Y : K) / 9 - 13 * ((Y : K) - (X : K)) * x / 9 + 49 / 45

/-- Definitional unfolding of `bcmvG2`. -/
theorem bcmvG2_def (x : K) (X Y : ℕ) :
    bcmvG2 x X Y =
      ((5 / 18 : K) * x ^ 3 - (5 / 18 : K) * x) / (Y : K) + 38 * (Y : K) ^ 2 / 15 +
        (x ^ 3 - x) * (x + (Y : K)) / (5 * (Y : K) ^ 2 + 5 * x * (Y : K) + 5 * x ^ 2 - 5) -
        13 * (X : K) * (Y : K) / 9 - 13 * ((Y : K) - (X : K)) * x / 9 + 49 / 45 := rfl

private def snocTuple {m : ℕ} (j : Fin (m + 1) → ℕ) (b : ℕ) : Fin (m + 2) → ℕ :=
  fun i ↦ if h : i.1 < m + 1 then j ⟨i.1, h⟩ else b

private lemma snocTuple_castSucc {m : ℕ} (j : Fin (m + 1) → ℕ) (b : ℕ) (i : Fin (m + 1)) :
    snocTuple j b i.castSucc = j i :=
  dite_eq_left i.2

private lemma snocTuple_last {m : ℕ} (j : Fin (m + 1) → ℕ) (b : ℕ) :
    snocTuple j b (Fin.last (m + 1)) = b :=
  dite_eq_right (Nat.lt_irrefl (m + 1))

private lemma snocTuple_zero {m : ℕ} (j : Fin (m + 1) → ℕ) (b : ℕ) :
    snocTuple j b ⟨0, Nat.succ_pos (m + 1)⟩ = j ⟨0, Nat.succ_pos m⟩ :=
  dite_eq_left (Nat.succ_pos m)

/-- On a singleton list `[a]`, `decoupledWeightN x [a]` equals `bcmvF1 x a`. -/
theorem decoupledWeightN_singleton (x : K) (a : ℕ) :
    decoupledWeightN x [a] = bcmvF1 x a := by
  have h1 : decoupledWeightN x [a] = decoupledWeightNTuple x (fun _ : Fin 1 ↦ a) :=
    decoupledWeightNTuple_congr x rfl [a].get (fun _ : Fin 1 ↦ a) fun i _ hi₂ ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi₂
      rfl
  rw [h1, decoupledWeightNTuple_def, bcmvF1_def, dite_eq_left Nat.one_pos]
  change (-12 : K) ^ 1 * (∏ _ : Fin 1, (a : K)) *
      (((a : K) * (∏ _ : Fin 0, ((a : K) - (a : K))) * (x - (a : K))) /
        (∏ _ : Fin 1, (x ^ 3 - x + (a : K) - (a : K) ^ 3))) =
    -(12 * (a : K) ^ 2 * (x - (a : K)) / (-(a : K) ^ 3 + x ^ 3 + (a : K) - x))
  simp only [pow_one, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
  rw [← mul_div_assoc, ← neg_div]
  congr 1 <;> ring

private lemma decoupledWeightNTuple_snoc {x : K} {m : ℕ} (j : Fin (m + 1) → ℕ) (b : ℕ)
    (hx : x - (j (Fin.last m) : K) ≠ 0) :
    decoupledWeightNTuple x (snocTuple j b) =
      decoupledWeightNTuple x j * bcmvF2 x (j (Fin.last m)) b := by
  rw [decoupledWeightNTuple_def, decoupledWeightNTuple_def, bcmvF2_def,
    dite_eq_left (Nat.succ_pos (m + 1)), dite_eq_left (Nat.succ_pos m)]
  have hprod_j : (∏ i : Fin (m + 2), (snocTuple j b i : K)) =
      (∏ i : Fin (m + 1), (j i : K)) * (b : K) := by
    rw [Fin.prod_univ_castSucc]
    simp only [snocTuple_castSucc, snocTuple_last]
  have hprod_den :
      (∏ i : Fin (m + 2), (x ^ 3 - x + (snocTuple j b i : K) - (snocTuple j b i : K) ^ 3)) =
        (∏ i : Fin (m + 1), (x ^ 3 - x + (j i : K) - (j i : K) ^ 3)) *
          (x ^ 3 - x + (b : K) - (b : K) ^ 3) := by
    rw [Fin.prod_univ_castSucc]
    simp only [snocTuple_castSucc, snocTuple_last]
  have hprod_diff :
      (∏ i : Fin ((m + 2) - 1),
          ((snocTuple j b ⟨i.1 + 1, by omega⟩ : K) - (snocTuple j b ⟨i.1, by omega⟩ : K))) =
        (∏ i : Fin ((m + 1) - 1), ((j ⟨i.1 + 1, by omega⟩ : K) - (j ⟨i.1, by omega⟩ : K))) *
          ((b : K) - (j (Fin.last m) : K)) := by
    change (∏ i : Fin (m + 1),
        ((snocTuple j b ⟨i.1 + 1, by omega⟩ : K) - (snocTuple j b ⟨i.1, by omega⟩ : K))) =
      (∏ i : Fin m, ((j ⟨i.1 + 1, by omega⟩ : K) - (j ⟨i.1, by omega⟩ : K))) *
        ((b : K) - (j (Fin.last m) : K))
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi1 : i.1 + 1 < m + 1 := Nat.add_lt_add_right i.2 1
      have hi0 : i.1 < m + 1 := Nat.lt_succ_of_lt i.2
      simp only [Fin.val_castSucc, snocTuple, dite_eq_left hi1, dite_eq_left hi0]
    · have hm0 : m < m + 1 := Nat.lt_succ_self m
      have hm1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl (m + 1)
      simp only [snocTuple, dite_eq_right hm1, dite_eq_left hm0, Fin.last]
  have hlast2 : snocTuple j b ⟨(m + 2) - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) Nat.one_pos⟩ = b :=
    snocTuple_last j b
  have hlast1 : j ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ = j (Fin.last m) := rfl
  rw [snocTuple_zero, hprod_j, hprod_den, hprod_diff, hlast2, hlast1]
  rw [← mul_div_assoc, ← mul_div_assoc, ← neg_div, div_mul_div_comm]
  set Pj := ∏ i : Fin (m + 1), (j i : K)
  set Pd := ∏ i : Fin ((m + 1) - 1), ((j ⟨i.1 + 1, by omega⟩ : K) - (j ⟨i.1, by omega⟩ : K))
  set D := ∏ i : Fin (m + 1), (x ^ 3 - x + (j i : K) - (j i : K) ^ 3)
  have hnum :
      (-12 : K) ^ (m + 1) * Pj * ((j ⟨0, Nat.succ_pos m⟩ : K) * Pd * (x - (j (Fin.last m) : K))) *
          -(12 * (b : K) * ((b : K) - (j (Fin.last m) : K)) * (x - (b : K))) =
        (x - (j (Fin.last m) : K)) *
          ((-12 : K) ^ (m + 2) * (Pj * (b : K)) *
            ((j ⟨0, Nat.succ_pos m⟩ : K) * (Pd * ((b : K) - (j (Fin.last m) : K))) *
              (x - (b : K)))) := by
    ring
  have hden :
      D * ((x - (j (Fin.last m) : K)) * (-(b : K) ^ 3 + x ^ 3 + (b : K) - x)) =
        (x - (j (Fin.last m) : K)) * (D * (x ^ 3 - x + (b : K) - (b : K) ^ 3)) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hx]

/-- Appending `b` to a non-empty list `l` multiplies `decoupledWeightN x l` by
`bcmvF2 x (l.getLast hl) b`, provided $x - \mathrm{last}(l) \neq 0$. -/
theorem decoupledWeightN_concat {x : K} {l : List ℕ} (hl : l ≠ []) (b : ℕ)
    (hx : x - (l.getLast hl : K) ≠ 0) :
    decoupledWeightN x (l ++ [b]) = decoupledWeightN x l * bcmvF2 x (l.getLast hl) b := by
  have hq : 0 < l.length := List.length_pos_iff.mpr hl
  let m : ℕ := l.length - 1
  have hm : l.length = m + 1 := (Nat.sub_add_cancel hq).symm
  let j : Fin (m + 1) → ℕ := fun i ↦ l[i.1]'(by omega)
  have hj_last : j (Fin.last m) = l.getLast hl := by
    simp only [j, Fin.val_last, List.getLast_eq_getElem, m]
  have h_l : decoupledWeightN x l = decoupledWeightNTuple x j :=
    decoupledWeightNTuple_congr x hm l.get j fun _ _ _ ↦ rfl
  have hm2 : (l ++ [b]).length = m + 2 := by simp [hm]
  have h_lb : decoupledWeightN x (l ++ [b]) = decoupledWeightNTuple x (snocTuple j b) := by
    refine decoupledWeightNTuple_congr x hm2 (l ++ [b]).get (snocTuple j b) fun i hi₁ hi₂ ↦ ?_
    simp only [List.get_eq_getElem, snocTuple]
    split_ifs with hlt
    · exact List.getElem_append_left (by omega)
    · have hi_eq : i = l.length := by omega
      subst hi_eq
      simp
  have hx' : x - (j (Fin.last m) : K) ≠ 0 := by rwa [hj_last]
  rw [h_lb, h_l, ← hj_last]
  exact decoupledWeightNTuple_snoc j b hx'

end Weights

section AdditiveStepIdentities

variable {K : Type*} [Field K] [CharZero K]

/-- On a singleton list `[a]`, `decoupledWeightG x [a]` equals `bcmvG1 x a`. -/
theorem decoupledWeightG_singleton (x : K) (a : ℕ) :
    decoupledWeightG x [a] = bcmvG1 x a := by
  have h1 : decoupledWeightG x [a] = decoupledWeightGTuple x (fun _ : Fin 1 ↦ a) :=
    decoupledWeightGTuple_congr x rfl [a].get (fun _ : Fin 1 ↦ a) fun i _ hi₂ ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi₂
      rfl
  rw [h1, decoupledWeightGTuple_def, bcmvG1_def, dite_eq_left Nat.one_pos]
  change -(28 / 9 : K) * x ^ 2 + (49 / 45 : K) * (1 : ℕ) + (32 / 9 : K) * (a : K) ^ 2 -
      (4 / 9 : K) - (4 / 9 : K) * ((x ^ 3 - x) / (a : K)) +
      (5 / 18 : K) * (x ^ 3 - x) * (∑ _ : Fin 1, (1 : K) / (a : K)) +
      (38 / 15 : K) * (∑ _ : Fin 1, (a : K) ^ 2) +
      ((x ^ 3 - x) / 5) *
        (∑ _ : Fin 1, (x + (a : K)) / (x ^ 2 + (a : K) ^ 2 + x * (a : K) - 1)) -
      (13 / 9 : K) * ((∑ _ : Fin 0, (a : K) * (a : K)) + (a : K) * x) =
    -(28 * x ^ 2 / 9) + 29 / 45 + 274 * (a : K) ^ 2 / 45 - (x ^ 3 - x) / (6 * (a : K)) +
      (x ^ 3 - x) * (x + (a : K)) / (5 * (a : K) ^ 2 + 5 * x * (a : K) + 5 * x ^ 2 - 5) -
      13 * x * (a : K) / 9
  simp only [Nat.cast_one, mul_one, Fin.sum_univ_one, Fin.sum_univ_zero, zero_add]
  have hdiv6 : (x ^ 3 - x) / (6 * (a : K)) = (1 / 6 : K) * ((x ^ 3 - x) / (a : K)) := by
    rw [div_mul_div_comm, one_mul]
  have hmul1 : (5 / 18 : K) * (x ^ 3 - x) * ((1 : K) / (a : K)) =
      (5 / 18 : K) * ((x ^ 3 - x) / (a : K)) := by
    rw [mul_assoc, mul_one_div]
  have hdiv5 : ((x ^ 3 - x) / 5) * ((x + (a : K)) / (x ^ 2 + (a : K) ^ 2 + x * (a : K) - 1)) =
      (x ^ 3 - x) * (x + (a : K)) / (5 * (a : K) ^ 2 + 5 * x * (a : K) + 5 * x ^ 2 - 5) := by
    rw [div_mul_div_comm]
    congr 1
    ring
  rw [hdiv6, hmul1, hdiv5]
  apply mul_left_cancel₀ (by norm_num : (90 : K) ≠ 0)
  set Za := (x ^ 3 - x) / (a : K)
  have c1 : (90 : K) * (28 / 9 : K) = 280 := by norm_num
  have c2 : (90 : K) * (49 / 45 : K) = 98 := by norm_num
  have c3 : (90 : K) * (32 / 9 : K) = 320 := by norm_num
  have c4 : (90 : K) * (4 / 9 : K) = 40 := by norm_num
  have c5 : (90 : K) * (5 / 18 : K) = 25 := by norm_num
  have c6 : (90 : K) * (38 / 15 : K) = 228 := by norm_num
  have c7 : (90 : K) * (13 / 9 : K) = 130 := by norm_num
  have c8 : (90 : K) * (29 / 45 : K) = 58 := by norm_num
  have c9 : (90 : K) * (1 / 6 : K) = 15 := by norm_num
  have d1 : (90 : K) * (28 * x ^ 2 / 9) = 280 * x ^ 2 := by
    rw [← mul_div_assoc]; linear_combination (28 * x ^ 2) * (by norm_num : (90 : K) / 9 = 10)
  have d2 : (90 : K) * (274 * (a : K) ^ 2 / 45) = 548 * (a : K) ^ 2 := by
    rw [← mul_div_assoc]
    linear_combination (274 * (a : K) ^ 2) * (by norm_num : (90 : K) / 45 = 2)
  have d3 : (90 : K) * (13 * x * (a : K) / 9) = 130 * x * (a : K) := by
    rw [← mul_div_assoc]
    linear_combination (13 * x * (a : K)) * (by norm_num : (90 : K) / 9 = 10)
  linear_combination -x ^ 2 * c1 + c2 + (a : K) ^ 2 * c3 - c4 - Za * c4 + Za * c5 +
    (a : K) ^ 2 * c6 - (a : K) * x * c7 + d1 - c8 - d2 + Za * c9 + d3

private lemma decoupledWeightGTuple_snoc (x : K) {m : ℕ} (j : Fin (m + 1) → ℕ) (b : ℕ) :
    decoupledWeightGTuple x (snocTuple j b) =
      decoupledWeightGTuple x j + bcmvG2 x (j (Fin.last m)) b := by
  rw [decoupledWeightGTuple_def, decoupledWeightGTuple_def, bcmvG2_def,
    dite_eq_left (Nat.succ_pos (m + 1)), dite_eq_left (Nat.succ_pos m)]
  have hsum_inv : (∑ i : Fin (m + 2), (1 : K) / (snocTuple j b i : K)) =
      (∑ i : Fin (m + 1), (1 : K) / (j i : K)) + (1 : K) / (b : K) := by
    rw [Fin.sum_univ_castSucc]
    simp only [snocTuple_castSucc, snocTuple_last]
  have hsum_sq : (∑ i : Fin (m + 2), (snocTuple j b i : K) ^ 2) =
      (∑ i : Fin (m + 1), (j i : K) ^ 2) + (b : K) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [snocTuple_castSucc, snocTuple_last]
  have hsum_rat :
      (∑ i : Fin (m + 2),
        (x + (snocTuple j b i : K)) /
          (x ^ 2 + (snocTuple j b i : K) ^ 2 + x * (snocTuple j b i : K) - 1)) =
        (∑ i : Fin (m + 1), (x + (j i : K)) / (x ^ 2 + (j i : K) ^ 2 + x * (j i : K) - 1)) +
          (x + (b : K)) / (x ^ 2 + (b : K) ^ 2 + x * (b : K) - 1) := by
    rw [Fin.sum_univ_castSucc]
    simp only [snocTuple_castSucc, snocTuple_last]
  have hsum_adj :
      (∑ i : Fin ((m + 2) - 1),
          (snocTuple j b ⟨i.1, by omega⟩ : K) * (snocTuple j b ⟨i.1 + 1, by omega⟩ : K)) =
        (∑ i : Fin ((m + 1) - 1), (j ⟨i.1, by omega⟩ : K) * (j ⟨i.1 + 1, by omega⟩ : K)) +
          (j (Fin.last m) : K) * (b : K) := by
    change (∑ i : Fin (m + 1),
        (snocTuple j b ⟨i.1, by omega⟩ : K) * (snocTuple j b ⟨i.1 + 1, by omega⟩ : K)) =
      (∑ i : Fin m, (j ⟨i.1, by omega⟩ : K) * (j ⟨i.1 + 1, by omega⟩ : K)) +
        (j (Fin.last m) : K) * (b : K)
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi0 : i.1 < m + 1 := Nat.lt_succ_of_lt i.2
      have hi1 : i.1 + 1 < m + 1 := Nat.add_lt_add_right i.2 1
      simp only [Fin.val_castSucc, snocTuple, dite_eq_left hi0, dite_eq_left hi1]
    · have hm0 : m < m + 1 := Nat.lt_succ_self m
      have hm1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl (m + 1)
      simp only [snocTuple, dite_eq_left hm0, dite_eq_right hm1, Fin.last]
  have hlast2 : snocTuple j b ⟨(m + 2) - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) Nat.one_pos⟩ = b :=
    snocTuple_last j b
  have hlast1 : j ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ = j (Fin.last m) := rfl
  rw [snocTuple_zero, hsum_inv, hsum_sq, hsum_rat, hsum_adj, hlast2, hlast1]
  have hcast_len : ((m + 2 : ℕ) : K) = ((m + 1 : ℕ) : K) + 1 := by push_cast; ring
  rw [hcast_len]
  have hdiv_b : ((5 / 18 : K) * x ^ 3 - (5 / 18 : K) * x) / (b : K) =
      (5 / 18 : K) * (x ^ 3 - x) * ((1 : K) / (b : K)) := by
    rw [mul_one_div]
    congr 1
    ring
  have hdiv5 : ((x ^ 3 - x) / 5) * ((x + (b : K)) / (x ^ 2 + (b : K) ^ 2 + x * (b : K) - 1)) =
      (x ^ 3 - x) * (x + (b : K)) / (5 * (b : K) ^ 2 + 5 * x * (b : K) + 5 * x ^ 2 - 5) := by
    rw [div_mul_div_comm]
    congr 1
    ring
  have hd15 : 38 * (b : K) ^ 2 / 15 = (38 / 15 : K) * (b : K) ^ 2 := by
    rw [div_mul_eq_mul_div, mul_comm (38 : K)]
  have hd9a : 13 * (j (Fin.last m) : K) * (b : K) / 9 =
      (13 / 9 : K) * ((j (Fin.last m) : K) * (b : K)) := by
    rw [div_mul_eq_mul_div]
    ring
  have hd9b : 13 * ((b : K) - (j (Fin.last m) : K)) * x / 9 =
      (13 / 9 : K) * (((b : K) - (j (Fin.last m) : K)) * x) := by
    rw [div_mul_eq_mul_div]
    ring
  rw [hdiv_b, hd15, hd9a, hd9b]
  linear_combination hdiv5

/-- Appending `b` to a non-empty list `l` increments `decoupledWeightG x l` by
`bcmvG2 x (l.getLast hl) b`. -/
theorem decoupledWeightG_concat (x : K) {l : List ℕ} (hl : l ≠ []) (b : ℕ) :
    decoupledWeightG x (l ++ [b]) = decoupledWeightG x l + bcmvG2 x (l.getLast hl) b := by
  have hq : 0 < l.length := List.length_pos_iff.mpr hl
  let m : ℕ := l.length - 1
  have hm : l.length = m + 1 := (Nat.sub_add_cancel hq).symm
  let j : Fin (m + 1) → ℕ := fun i ↦ l[i.1]'(by omega)
  have hj_last : j (Fin.last m) = l.getLast hl := by
    simp only [j, Fin.val_last, List.getLast_eq_getElem, m]
  have h_l : decoupledWeightG x l = decoupledWeightGTuple x j :=
    decoupledWeightGTuple_congr x hm l.get j fun _ _ _ ↦ rfl
  have hm2 : (l ++ [b]).length = m + 2 := by simp [hm]
  have h_lb : decoupledWeightG x (l ++ [b]) = decoupledWeightGTuple x (snocTuple j b) := by
    refine decoupledWeightGTuple_congr x hm2 (l ++ [b]).get (snocTuple j b) fun i hi₁ hi₂ ↦ ?_
    simp only [List.get_eq_getElem, snocTuple]
    split_ifs with hlt
    · exact List.getElem_append_left (by omega)
    · have hi_eq : i = l.length := by omega
      subst hi_eq
      simp
  rw [h_lb, h_l, ← hj_last]
  exact decoupledWeightGTuple_snoc x j b

end AdditiveStepIdentities

end Papers.arxiv_2402_15063
