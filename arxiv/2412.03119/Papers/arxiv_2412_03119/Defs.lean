module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim and Taekyun Kim,
   "Degenerate Eulerian polynomials and numbers", arXiv:2412.03119 (v1),
   https://arxiv.org/abs/2412.03119v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.ParametrizedEulerian
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling

/-!
# Degenerate Eulerian Polynomials and Numbers: Foundations

This module formalizes the foundational definitions and properties of classical and degenerate
Eulerian polynomials and numbers from Dae San Kim and Taekyun Kim, *Degenerate Eulerian
polynomials and numbers* (`arXiv:2412.03119v1`), under standard Lean axioms.

The classical Eulerian polynomials $A_n(X)$ (including the degree-zero convention $A_0(X) = 1$)
coincide with `Polynomial.parametrizedEulerianPoly R n 1`, and the classical Eulerian numbers
$A(n, k)$ coincide with `Nat.eulerianNumber n k`. We establish their monomial expansion, explicit
alternating-sum formula, convergent real power-sum generating series on $|x| < 1$, and symmetric
group descent and excedance generating identities.

We then define the degenerate Eulerian polynomials $A_{n, \lambda}(X)$ (`degenerateEulerianPoly`)
directly from the formal power-series numerator
$(1 - X)^{n + 1} \sum_{j = 0}^\infty (j + 1)_{n, \lambda} X^j$, together with the degenerate
Eulerian numbers $A_\lambda(n, k)$ (`degenerateEulerian`) and their integer-indexed extension
(`degenerateEulerianInt`), prove the Carlitz--Stirling polynomial bridge, formal and convergent
real generating series identities, degree bounds, explicit alternating binomial extraction formula,
ring-homomorphism functoriality, boundary and low-degree evaluations, and $\lambda \to 0$ limits
recovering the classical Eulerian polynomials and numbers.

## Main declarations

* `Papers.arxiv_2412_03119.parametrizedEulerianPoly_one_eq_sum_eulerianNumber`,
  `Papers.arxiv_2412_03119.coeff_parametrizedEulerianPoly_one`,
  `Papers.arxiv_2412_03119.sum_choose_neg_one_pow_succ_pow`: classical Eulerian polynomial
  expansion $A_n(X) = \sum_{k = 0}^n A(n, k) X^k$ and alternating-sum formula for all
  $n, k \in \mathbb{N}$.
* `Papers.arxiv_2412_03119.hasSum_succ_pow_mul_pow`,
  `Papers.arxiv_2412_03119.tsum_succ_pow_mul_pow`,
  `Papers.arxiv_2412_03119.hasSum_pos_pow_mul_pow`,
  `Papers.arxiv_2412_03119.tsum_pos_pow_mul_pow`,
  `Papers.arxiv_2412_03119.tsum_pos_pow_mul_pow_eq_sum_eulerianNumber`: convergent real
  rational generating series for $\sum_{j = 0}^\infty (j + 1)^n x^j$ and
  $\sum_{j = 1}^\infty j^n x^j$ on $|x| < 1$.
* `Papers.arxiv_2412_03119.sum_X_pow_descentCount`,
  `Papers.arxiv_2412_03119.sum_X_pow_excedanceCount`,
  `Papers.arxiv_2412_03119.sum_pow_descentCount_eq_parametrizedEulerianPoly`,
  `Papers.arxiv_2412_03119.sum_pow_excedanceCount_eq_parametrizedEulerianPoly`: permutation
  descent and excedance generating identities for $A_n(X)$ across all $n \in \mathbb{N}$.
* `Papers.arxiv_2412_03119.degenerateEulerianPoly`,
  `Papers.arxiv_2412_03119.degenerateEulerian`,
  `Papers.arxiv_2412_03119.degenerateEulerianInt`: degenerate Eulerian polynomials
  $A_{n, \lambda}(X) \in R[X]$ and degenerate Eulerian numbers $A_\lambda(n, k) \in R$ (indexed
  by $\mathbb{N}$ and $\mathbb{Z}$).
* `Papers.arxiv_2412_03119.degenerateEulerianPoly_eq_sum_degenerateStirlingFirst`,
  `Papers.arxiv_2412_03119.one_sub_X_pow_mul_mk_degenerateDescFactorial`,
  `Papers.arxiv_2412_03119.degenerateEulerianPoly_mul_mk_choose`,
  `Papers.arxiv_2412_03119.mk_degenerateDescFactorial_eq_mul_inv`: Carlitz--Stirling basis
  expansion and exact formal power-series identities in $R\llbracket X \rrbracket$.
* `Papers.arxiv_2412_03119.natDegree_degenerateEulerianPoly_le`,
  `Papers.arxiv_2412_03119.natDegree_degenerateEulerianPoly_le_pred`,
  `Papers.arxiv_2412_03119.degenerateEulerian_eq_zero_of_gt`,
  `Papers.arxiv_2412_03119.degenerateEulerian_self_of_pos`,
  `Papers.arxiv_2412_03119.degenerateEulerian_eq_zero_of_le`,
  `Papers.arxiv_2412_03119.degenerateEulerianPoly_eq_sum`,
  `Papers.arxiv_2412_03119.eval_degenerateEulerianPoly_eq_sum`: degree bounds, upper vanishing,
  and polynomial expansions.
* `Papers.arxiv_2412_03119.sum_choose_neg_one_pow_degenerateDescFactorial`,
  `Papers.arxiv_2412_03119.degenerateEulerian_eq_sum_choose`: explicit alternating binomial
  formula for $A_\lambda(n, k)$ and vanishing above $n$.
* `Papers.arxiv_2412_03119.map_degenerateEulerianPoly`,
  `Papers.arxiv_2412_03119.map_degenerateEulerian`,
  `Papers.arxiv_2412_03119.map_degenerateEulerianInt`,
  `Papers.arxiv_2412_03119.degenerateEulerianPoly_zero_left`,
  `Papers.arxiv_2412_03119.degenerateEulerian_zero_left`,
  `Papers.arxiv_2412_03119.degenerateEulerianPoly_zero`,
  `Papers.arxiv_2412_03119.degenerateEulerianPoly_one`,
  `Papers.arxiv_2412_03119.degenerateEulerianPoly_two`,
  `Papers.arxiv_2412_03119.degenerateEulerian_zero_zero`,
  `Papers.arxiv_2412_03119.degenerateEulerian_zero_right`,
  `Papers.arxiv_2412_03119.eval_zero_degenerateEulerianPoly`,
  `Papers.arxiv_2412_03119.eval_one_degenerateEulerianPoly`,
  `Papers.arxiv_2412_03119.sum_degenerateEulerian`: functoriality, $\lambda = 0$
  specialization, low-degree polynomials, boundary values, and row sum $n!$.
* `Papers.arxiv_2412_03119.hasSum_degenerateDescFactorial_succ_mul_pow`,
  `Papers.arxiv_2412_03119.tsum_degenerateDescFactorial_succ_mul_pow`,
  `Papers.arxiv_2412_03119.continuous_degenerateEulerian`,
  `Papers.arxiv_2412_03119.tendsto_degenerateEulerian_zero`,
  `Papers.arxiv_2412_03119.continuous_eval_degenerateEulerianPoly`,
  `Papers.arxiv_2412_03119.tendsto_eval_degenerateEulerianPoly_zero`: convergent real series on
  $|x| < 1$ and continuity / $\lambda \to 0$ limits.
* `Papers.arxiv_2412_03119.exists_degenerateEulerian_witness`: concrete non-vacuity and
  domain-guard sharpness witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2412.03119v1`):

* Section 1, Eq. `\eqref{1}` (`lines 107–109`): `hasSum_succ_pow_mul_pow`,
  `tsum_succ_pow_mul_pow`.
* Section 1, Eq. `\eqref{3}` (`lines 115–117`):
  `parametrizedEulerianPoly_one_eq_sum_eulerianNumber`, `coeff_parametrizedEulerianPoly_one`,
  `eval_parametrizedEulerianPoly_one_eq_sum_eulerianNumber`.
* Section 1, Eq. `\eqref{5}` (`lines 125–130`): `sum_choose_neg_one_pow_succ_pow`.
* Section 1, Eq. `\eqref{10}` (`lines 149–151`): `hasSum_pos_pow_mul_pow`,
  `tsum_pos_pow_mul_pow`, `tsum_pos_pow_mul_pow_eq_sum_eulerianNumber`.
* Section 2, Eq. `\eqref{19}` (`lines 194–196`): `degenerateEulerianPoly`,
  `degenerateEulerianPoly_def`, `degenerateEulerianPoly_eq_sum_degenerateStirlingFirst`,
  `one_sub_X_pow_mul_mk_degenerateDescFactorial`, `degenerateEulerianPoly_mul_mk_choose`,
  `mk_degenerateDescFactorial_eq_mul_inv`, `hasSum_degenerateDescFactorial_succ_mul_pow`,
  `tsum_degenerateDescFactorial_succ_mul_pow`.
* Section 2, limit remark (`line 202`): `degenerateEulerianPoly_zero_left`,
  `continuous_eval_degenerateEulerianPoly`, `tendsto_eval_degenerateEulerianPoly_zero`.
* Section 2, Eq. `\eqref{22}` and limit remark (`lines 218–224`): `degenerateEulerian`,
  `degenerateEulerian_def`, `degenerateEulerianInt`, `degenerateEulerianInt_def`,
  `coeff_degenerateEulerianPoly`, `degenerateEulerianPoly_eq_sum`,
  `eval_degenerateEulerianPoly_eq_sum`, `degenerateEulerian_zero_left`,
  `continuous_degenerateEulerian`, `tendsto_degenerateEulerian_zero`.
* Section 2, Eq. `\eqref{23}` and Theorem 2.2 (`lines 226–240`):
  `sum_choose_neg_one_pow_degenerateDescFactorial`, `degenerateEulerian_eq_sum_choose`.
* Section 3, permutation descent and excedance identities (`lines 460–469`):
  `sum_X_pow_descentCount`, `sum_X_pow_excedanceCount`,
  `sum_pow_descentCount_eq_parametrizedEulerianPoly`,
  `sum_pow_excedanceCount_eq_parametrizedEulerianPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03119

open scoped Polynomial PowerSeries Topology

/-! ### Classical Eulerian polynomials, alternating sums, series, and permutation statistics -/

/-- Coefficient extraction for the classical Eulerian polynomial $A_n(X) = A_n^1(X)$: for all
$n, k \in \mathbb{N}$ (including $n = 0$), the $k$-th coefficient equals $E(n, k)$. -/
@[simp, grind =]
theorem coeff_parametrizedEulerianPoly_one (R : Type*) [CommRing R] (n k : ℕ) :
    (Polynomial.parametrizedEulerianPoly R n 1).coeff k = (n.eulerianNumber k : R) := by
  cases n with
  | zero =>
    rw [Polynomial.parametrizedEulerianPoly_zero, Polynomial.coeff_one]
    cases k with
    | zero => simp
    | succ k => simp
  | succ m =>
    rw [Polynomial.parametrizedEulerianPoly_one_right R (Nat.succ_pos m),
      Polynomial.coeff_hirzebruchEulerianPoly_of_pos R (Nat.succ_pos m)]

/-- Monomial expansion of the classical Eulerian polynomial
$A_n(X) = \sum_{k = 0}^n E(n, k) X^k$ over any commutative ring $R$, valid uniformly for all
$n \in \mathbb{N}$ (including $A_0(X) = 1$). -/
theorem parametrizedEulerianPoly_one_eq_sum_eulerianNumber (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.parametrizedEulerianPoly R n 1 =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (n.eulerianNumber k : R) * Polynomial.X ^ k := by
  have hlt : (Polynomial.parametrizedEulerianPoly R n 1).natDegree < n + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_parametrizedEulerianPoly_le n 1)
  conv_lhs =>
    rw [Polynomial.as_sum_range' (Polynomial.parametrizedEulerianPoly R n 1) (n + 1) hlt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_parametrizedEulerianPoly_one, Polynomial.C_mul_X_pow_eq_monomial]

/-- Evaluation expansion $A_n(x) = \sum_{k = 0}^n E(n, k) x^k$ for all $n \in \mathbb{N}$ and
$x \in R$. -/
theorem eval_parametrizedEulerianPoly_one_eq_sum_eulerianNumber {R : Type*} [CommRing R]
    (n : ℕ) (x : R) :
    (Polynomial.parametrizedEulerianPoly R n 1).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.eulerianNumber k : R) * x ^ k := by
  have h := congrArg (Polynomial.eval x) (parametrizedEulerianPoly_one_eq_sum_eulerianNumber R n)
  simpa [Polynomial.eval_finsetSum] using h

/-- Explicit alternating binomial formula for classical Eulerian numbers over any commutative ring
$R$: for all $n, k \in \mathbb{N}$,
$\sum_{i = 0}^k \binom{n + 1}{i} (-1)^i (k - i + 1)^n$ equals $E(n, k)$ when $k \le n$ and $0$ when
$k > n$. -/
theorem sum_choose_neg_one_pow_succ_pow {R : Type*} [CommRing R] (n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        ((n + 1).choose i : R) * (-1 : R) ^ i * ((k - i + 1 : ℕ) : R) ^ n =
      if k ≤ n then (n.eulerianNumber k : R) else 0 := by
  have halt := Polynomial.coeff_parametrizedEulerianPoly_eq_altSum n k (1 : R)
  rw [coeff_parametrizedEulerianPoly_one] at halt
  have hsum :
      ∑ i ∈ Finset.range (k + 1),
          ((n + 1).choose i : R) * (-1 : R) ^ i * ((k - i + 1 : ℕ) : R) ^ n =
        (n.eulerianNumber k : R) := by
    rw [halt]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_add, Nat.cast_sub hik, Nat.cast_one]
    ring
  rw [hsum]
  split_ifs with hkn
  · rfl
  · cases n with
    | zero =>
      cases k with
      | zero => omega
      | succ j => simp
    | succ m =>
      rw [Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos m) (by omega), Nat.cast_zero]

/-! ### Convergent real rational generating series helper and classical Eulerian series -/

private lemma hasSum_of_mul_mk_choose {P : ℝ[X]} {c : ℕ → ℝ} {n : ℕ}
    (hdeg : P.natDegree ≤ n)
    (hmul : (P : ℝ⟦X⟧) * PowerSeries.mk (fun j : ℕ ↦ ((n + j).choose n : ℝ)) = PowerSeries.mk c)
    {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ c j * x ^ j) (P.eval x / (1 - x) ^ (n + 1)) := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  let g : ℕ → ℕ → ℝ := fun k j ↦
    (if k ≤ j then ((n + (j - k)).choose n : ℝ) else 0) * x ^ j
  have hg : ∀ k : ℕ, HasSum (g k) (x ^ k / (1 - x) ^ (n + 1)) := fun k ↦ by
    rw [← hasSum_nat_add_iff' k]
    have hinit : ∑ i ∈ Finset.range k, g k i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hlt : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [g, hlt]
    rw [hinit, sub_zero]
    have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one n hnorm).mul_left (x ^ k)
    rw [mul_one_div] at hgeom
    refine hgeom.congr_fun fun r ↦ ?_
    simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, add_comm r n, pow_add]
    ring
  have hPcoe : (P : ℝ⟦X⟧) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.C (P.coeff k) * PowerSeries.X ^ k := by
    ext j
    rw [Polynomial.coeff_coe, map_sum]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · rfl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (hdeg.trans_lt (Nat.lt_of_not_ge fun hle ↦ hj (Finset.mem_range.mpr (by omega))))
  have hcj : ∀ j : ℕ, c j * x ^ j = ∑ k ∈ Finset.range (n + 1), P.coeff k * g k j := fun j ↦ by
    have hc := congrArg (PowerSeries.coeff j) hmul
    rw [PowerSeries.coeff_mk, hPcoe, Finset.sum_mul, map_sum] at hc
    rw [← hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hkj <;> simp [g, hkj, mul_assoc]
  have hsum : HasSum (fun j : ℕ ↦ ∑ k ∈ Finset.range (n + 1), P.coeff k * g k j)
      (∑ k ∈ Finset.range (n + 1), P.coeff k * (x ^ k / (1 - x) ^ (n + 1))) :=
    hasSum_sum fun k _ ↦ (hg k).mul_left (P.coeff k)
  have heval : ∑ k ∈ Finset.range (n + 1), P.coeff k * (x ^ k / (1 - x) ^ (n + 1)) =
      P.eval x / (1 - x) ^ (n + 1) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv, mul_assoc]
  rw [← heval]
  exact hsum.congr_fun hcj

/-- Convergent real rational generating series for classical Eulerian polynomials: for $|x| < 1$ and
every $n \in \mathbb{N}$,
$\sum_{j = 0}^\infty (j + 1)^n x^j = \frac{A_n(x)}{(1 - x)^{n + 1}}$. -/
theorem hasSum_succ_pow_mul_pow {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) + 1) ^ n * x ^ j)
      ((Polynomial.parametrizedEulerianPoly ℝ n 1).eval x / (1 - x) ^ (n + 1)) :=
  hasSum_of_mul_mk_choose
    (Polynomial.natDegree_parametrizedEulerianPoly_le n 1)
    (PowerSeries.parametrizedEulerianPoly_mul_mk_choose n 1)
    hx

/-- `tsum` form of the classical Eulerian rational generating series: for $|x| < 1$ and every
$n \in \mathbb{N}$,
$\sum_{j = 0}^\infty (j + 1)^n x^j = \frac{A_n(x)}{(1 - x)^{n + 1}}$. -/
theorem tsum_succ_pow_mul_pow {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    (∑' j : ℕ, ((j : ℝ) + 1) ^ n * x ^ j) =
      (Polynomial.parametrizedEulerianPoly ℝ n 1).eval x / (1 - x) ^ (n + 1) :=
  (hasSum_succ_pow_mul_pow hx n).tsum_eq

/-- Shifted convergent real series: for $|x| < 1$ and every $n \in \mathbb{N}$,
$\sum_{j = 0}^\infty (j + 1)^n x^{j + 1} = \frac{x A_n(x)}{(1 - x)^{n + 1}}$. -/
theorem hasSum_pos_pow_mul_pow {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ n * x ^ (j + 1))
      (x * (Polynomial.parametrizedEulerianPoly ℝ n 1).eval x / (1 - x) ^ (n + 1)) := by
  have h := (hasSum_succ_pow_mul_pow hx n).mul_left x
  rw [← mul_div_assoc] at h
  refine h.congr_fun fun j ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- `tsum` form of the shifted power-sum series: for $|x| < 1$ and every $n \in \mathbb{N}$,
$\sum_{j = 0}^\infty (j + 1)^n x^{j + 1} = \frac{x A_n(x)}{(1 - x)^{n + 1}}$. -/
theorem tsum_pos_pow_mul_pow {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ n * x ^ (j + 1)) =
      x * (Polynomial.parametrizedEulerianPoly ℝ n 1).eval x / (1 - x) ^ (n + 1) :=
  (hasSum_pos_pow_mul_pow hx n).tsum_eq

/-- Expanded Eulerian-number form of the shifted power-sum series: for $|x| < 1$ and every
$n \in \mathbb{N}$,
$\sum_{j = 0}^\infty (j + 1)^n x^{j + 1}
= \frac{\sum_{k = 0}^n E(n, k) x^{k + 1}}{(1 - x)^{n + 1}}$. -/
theorem tsum_pos_pow_mul_pow_eq_sum_eulerianNumber {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ n * x ^ (j + 1)) =
      (∑ k ∈ Finset.range (n + 1), (n.eulerianNumber k : ℝ) * x ^ (k + 1)) / (1 - x) ^ (n + 1) := by
  rw [tsum_pos_pow_mul_pow hx n, eval_parametrizedEulerianPoly_one_eq_sum_eulerianNumber,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring

/-- Over any commutative ring $R$ and for every $n \in \mathbb{N}$, summing
$X^{\mathrm{des}(\sigma)}$ over $\sigma \in \mathfrak{S}_n$ yields the classical Eulerian polynomial
$A_n(X)$. -/
theorem sum_X_pow_descentCount {R : Type*} [CommRing R] (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (Polynomial.X : R[X]) ^ σ.descentCount) =
      Polynomial.parametrizedEulerianPoly R n 1 := by
  cases n with
  | zero => simp [Finset.univ_unique]
  | succ m =>
    rw [Polynomial.parametrizedEulerianPoly_one_right R (Nat.succ_pos m),
      Polynomial.hirzebruchEulerianPoly_eq_eulerianPoly R (Nat.succ_pos m),
      Equiv.Perm.eulerianPoly_def]
    refine Finset.sum_congr rfl fun σ _ ↦ by simp

/-- Over any commutative ring $R$ and for every $n \in \mathbb{N}$, summing
$X^{\mathrm{exc}(\sigma)}$ over $\sigma \in \mathfrak{S}_n$ yields the classical Eulerian polynomial
$A_n(X)$. -/
theorem sum_X_pow_excedanceCount {R : Type*} [CommRing R] (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (Polynomial.X : R[X]) ^ σ.excedanceCount) =
      Polynomial.parametrizedEulerianPoly R n 1 := by
  rw [Equiv.Perm.sum_perm_excedanceCount_eq_sum_perm_descentCount n fun k ↦
      (Polynomial.X : R[X]) ^ k, sum_X_pow_descentCount]

/-- Evaluating the descent-count sum over $\sigma \in \mathfrak{S}_n$ at $x \in R$ equals $A_n(x)$
for every $n \in \mathbb{N}$. -/
theorem sum_pow_descentCount_eq_parametrizedEulerianPoly {R : Type*} [CommRing R]
    (n : ℕ) (x : R) :
    (∑ σ : Equiv.Perm (Fin n), x ^ σ.descentCount) =
      (Polynomial.parametrizedEulerianPoly R n 1).eval x := by
  have h := congrArg (Polynomial.eval x) (sum_X_pow_descentCount (R := R) n)
  simpa [Polynomial.eval_finsetSum] using h

/-- Evaluating the excedance-count sum over $\sigma \in \mathfrak{S}_n$ at $x \in R$ equals
$A_n(x)$ for every $n \in \mathbb{N}$. -/
theorem sum_pow_excedanceCount_eq_parametrizedEulerianPoly {R : Type*} [CommRing R]
    (n : ℕ) (x : R) :
    (∑ σ : Equiv.Perm (Fin n), x ^ σ.excedanceCount) =
      (Polynomial.parametrizedEulerianPoly R n 1).eval x := by
  rw [Equiv.Perm.sum_perm_excedanceCount_eq_sum_perm_descentCount n fun k ↦ x ^ k,
    sum_pow_descentCount_eq_parametrizedEulerianPoly]

/-! ### Degenerate Eulerian polynomials and numbers -/

/-- The $n$-th degenerate Eulerian polynomial $A_{n, \lambda}(X) \in R[X]$ over a commutative ring
$R$ with parameter $\lambda \in R$, defined from the formal power-series numerator
$(1 - X)^{n + 1} \sum_{j = 0}^\infty (j + 1)_{n, \lambda} X^j$. -/
noncomputable def degenerateEulerianPoly (R : Type*) [CommRing R]
    (lam : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (PowerSeries.coeff k
      ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n)) *
      Polynomial.X ^ k

/-- Unfolding identity for `degenerateEulerianPoly`. -/
theorem degenerateEulerianPoly_def {R : Type*} [CommRing R] (lam : R) (n : ℕ) :
    degenerateEulerianPoly R lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (PowerSeries.coeff k
          ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
            PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n)) *
          Polynomial.X ^ k := rfl

/-- The degenerate Eulerian number $A_\lambda(n, k) = [X^k] A_{n, \lambda}(X) \in R$ over a
commutative ring $R$. -/
noncomputable def degenerateEulerian {R : Type*} [CommRing R] (lam : R) (n k : ℕ) : R :=
  (degenerateEulerianPoly R lam n).coeff k

/-- Unfolding identity for `degenerateEulerian`. -/
theorem degenerateEulerian_def {R : Type*} [CommRing R] (lam : R) (n k : ℕ) :
    degenerateEulerian lam n k = (degenerateEulerianPoly R lam n).coeff k := rfl

/-- Integer-indexed extension of `degenerateEulerian`, agreeing with $A_\lambda(n, k)$ for
$k \ge 0$ and vanishing for $k < 0$ (in particular $A_\lambda(n, -1) = 0$). -/
noncomputable def degenerateEulerianInt {R : Type*} [CommRing R] (lam : R) (n : ℕ) (k : ℤ) : R :=
  if 0 ≤ k then degenerateEulerian lam n k.toNat else 0

/-- Unfolding identity for `degenerateEulerianInt`. -/
theorem degenerateEulerianInt_def {R : Type*} [CommRing R] (lam : R) (n : ℕ) (k : ℤ) :
    degenerateEulerianInt lam n k = if 0 ≤ k then degenerateEulerian lam n k.toNat else 0 := rfl

section BasicAPI

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem coeff_degenerateEulerianPoly (lam : R) (n k : ℕ) :
    (degenerateEulerianPoly R lam n).coeff k = degenerateEulerian lam n k := rfl

@[simp, grind =]
theorem degenerateEulerianInt_natCast (lam : R) (n k : ℕ) :
    degenerateEulerianInt lam n (k : ℤ) = degenerateEulerian lam n k := by
  simp [degenerateEulerianInt_def]

@[simp, grind =]
theorem degenerateEulerianInt_of_lt_zero (lam : R) (n : ℕ) {k : ℤ} (hk : k < 0) :
    degenerateEulerianInt lam n k = 0 := by
  rw [degenerateEulerianInt_def, ite_eq_right (not_le.mpr hk)]

/-- Boundary vanishing $A_\lambda(n, -1) = 0$ for integer-indexed degenerate Eulerian numbers. -/
@[grind =]
theorem degenerateEulerianInt_neg_one (lam : R) (n : ℕ) :
    degenerateEulerianInt lam n (-1) = 0 :=
  degenerateEulerianInt_of_lt_zero lam n (by omega)

end BasicAPI

/-! ### Exact power-series identity, Carlitz–Stirling bridge, degree bounds, and vanishing -/

section PowerSeriesAndDegree

variable {R : Type*} [CommRing R]

private lemma natDegree_one_sub_X_pow_le (d : ℕ) :
    ((1 - Polynomial.X : R[X]) ^ d).natDegree ≤ d := by
  refine (Polynomial.natDegree_pow_le).trans ?_
  have h1 : (1 - Polynomial.X : R[X]).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le 1 Polynomial.X).trans ?_
    simp [Polynomial.natDegree_X_le]
  exact (Nat.mul_le_mul_left d h1).trans (by omega)

private lemma natDegree_C_mul_one_sub_X_pow_mul_le (a : R) (d : ℕ) (P : R[X]) :
    (Polynomial.C a * (1 - Polynomial.X) ^ d * P).natDegree ≤ d + P.natDegree := by
  calc
    (Polynomial.C a * (1 - Polynomial.X) ^ d * P).natDegree
      ≤ (Polynomial.C a * (1 - Polynomial.X) ^ d).natDegree + P.natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (Polynomial.C a).natDegree + ((1 - Polynomial.X : R[X]) ^ d).natDegree + P.natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ 0 + d + P.natDegree :=
        Nat.add_le_add (Nat.add_le_add (Polynomial.natDegree_C a).le (natDegree_one_sub_X_pow_le d))
          le_rfl
    _ = d + P.natDegree := by omega

private lemma mk_degenerateDescFactorial_eq_sum (lam : R) (n : ℕ) :
    (PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n) =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.C (degenerateStirlingFirst lam n m) *
          PowerSeries.mk fun j : ℕ ↦ ((j : R) + 1) ^ m := by
  ext j
  simp only [PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]
  exact degenerateDescFactorial_eq_sum_degenerateStirlingFirst lam ((j : R) + 1) n

private lemma one_sub_X_pow_mul_mk_eq_coe_sum (lam : R) (n : ℕ) :
    (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n) =
      ((∑ m ∈ Finset.range (n + 1),
        Polynomial.C (degenerateStirlingFirst lam n m) * (1 - Polynomial.X) ^ (n - m) *
          Polynomial.parametrizedEulerianPoly R m 1 : R[X]) : R⟦X⟧) := by
  have hcoe : ((∑ m ∈ Finset.range (n + 1),
        Polynomial.C (degenerateStirlingFirst lam n m) * (1 - Polynomial.X) ^ (n - m) *
          Polynomial.parametrizedEulerianPoly R m 1 : R[X]) : R⟦X⟧) =
      ∑ m ∈ Finset.range (n + 1),
        ((Polynomial.C (degenerateStirlingFirst lam n m) * (1 - Polynomial.X) ^ (n - m) *
          Polynomial.parametrizedEulerianPoly R m 1 : R[X]) : R⟦X⟧) := by
    ext k
    rw [Polynomial.coeff_coe, map_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun m _ ↦ (Polynomial.coeff_coe _ k).symm
  rw [mk_degenerateDescFactorial_eq_sum, Finset.mul_sum, hcoe]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hexp : n + 1 = (n - m) + (m + 1) := by
    have := Finset.mem_range.mp hm; omega
  calc
    (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
        (PowerSeries.C (degenerateStirlingFirst lam n m) *
          PowerSeries.mk fun j : ℕ ↦ ((j : R) + 1) ^ m)
      = PowerSeries.C (degenerateStirlingFirst lam n m) * (1 - PowerSeries.X : R⟦X⟧) ^ (n - m) *
          ((1 - PowerSeries.X : R⟦X⟧) ^ (m + 1) *
            PowerSeries.mk fun j : ℕ ↦ ((j : R) + 1) ^ m) := by rw [hexp, pow_add]; ring
    _ = PowerSeries.C (degenerateStirlingFirst lam n m) * (1 - PowerSeries.X : R⟦X⟧) ^ (n - m) *
          (Polynomial.parametrizedEulerianPoly R m 1 : R⟦X⟧) := by
          rw [PowerSeries.one_sub_X_pow_mul_sum_add_pow m 1]
    _ = ((Polynomial.C (degenerateStirlingFirst lam n m) * (1 - Polynomial.X) ^ (n - m) *
          Polynomial.parametrizedEulerianPoly R m 1 : R[X]) : R⟦X⟧) := by simp

private lemma natDegree_sum_stirling_le (lam : R) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1),
      Polynomial.C (degenerateStirlingFirst lam n m) * (1 - Polynomial.X) ^ (n - m) *
        Polynomial.parametrizedEulerianPoly R m 1).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact (natDegree_C_mul_one_sub_X_pow_mul_le _ _ _).trans
    ((Nat.add_le_add_left (Polynomial.natDegree_parametrizedEulerianPoly_le m 1) _).trans
      (by omega))

/-- Carlitz--Stirling expansion of the degenerate Eulerian polynomial in terms of degenerate
Stirling numbers of the first kind and classical Eulerian polynomials:
$A_{n, \lambda}(X) = \sum_{m = 0}^n S_{1, \lambda}(n, m) (1 - X)^{n - m} A_m(X)$. -/
theorem degenerateEulerianPoly_eq_sum_degenerateStirlingFirst (lam : R) (n : ℕ) :
    degenerateEulerianPoly R lam n =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (degenerateStirlingFirst lam n m) * (1 - Polynomial.X) ^ (n - m) *
          Polynomial.parametrizedEulerianPoly R m 1 := by
  set Q : R[X] := ∑ m ∈ Finset.range (n + 1),
    Polynomial.C (degenerateStirlingFirst lam n m) * (1 - Polynomial.X) ^ (n - m) *
      Polynomial.parametrizedEulerianPoly R m 1
  rw [degenerateEulerianPoly_def, one_sub_X_pow_mul_mk_eq_coe_sum]
  change ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (PowerSeries.coeff k (Q : R⟦X⟧)) * Polynomial.X ^ k = Q
  have hlt : Q.natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_sum_stirling_le lam n)
  conv_rhs => rw [Polynomial.as_sum_range' Q (n + 1) hlt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_coe, Polynomial.C_mul_X_pow_eq_monomial]

/-- Exact formal power-series generating identity over any commutative ring $R$: for every
$n \in \mathbb{N}$ and $\lambda \in R$,
$(1 - X)^{n + 1} \sum_{j = 0}^\infty (j + 1)_{n, \lambda} X^j = A_{n, \lambda}(X)$ in
$R\llbracket X \rrbracket$. -/
theorem one_sub_X_pow_mul_mk_degenerateDescFactorial (lam : R) (n : ℕ) :
    (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n) =
      (degenerateEulerianPoly R lam n : R⟦X⟧) := by
  rw [degenerateEulerianPoly_eq_sum_degenerateStirlingFirst]
  exact one_sub_X_pow_mul_mk_eq_coe_sum lam n

/-- Positive-coefficient binomial series identity for `degenerateEulerianPoly`:
$A_{n, \lambda}(X) \sum_{j = 0}^\infty \binom{n + j}{n} X^j
= \sum_{j = 0}^\infty (j + 1)_{n, \lambda} X^j$ in $R\llbracket X \rrbracket$. -/
theorem degenerateEulerianPoly_mul_mk_choose (lam : R) (n : ℕ) :
    (degenerateEulerianPoly R lam n : R⟦X⟧) *
        PowerSeries.mk (fun j : ℕ ↦ ((n + j).choose n : R)) =
      PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n) := by
  rw [← one_sub_X_pow_mul_mk_degenerateDescFactorial lam n]
  calc
    ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
          PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n)) *
        PowerSeries.mk (fun j : ℕ ↦ ((n + j).choose n : R))
      = PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n) *
          (PowerSeries.mk (fun j : ℕ ↦ ((n + j).choose n : R)) *
            (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) := by ring
    _ = PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n) * 1 := by
          rw [PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one]
    _ = PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial lam ((j : R) + 1) n) := mul_one _

/-- Over any field $K$, $\sum_{j = 0}^\infty (j + 1)_{n, \lambda} X^j
= A_{n, \lambda}(X) \cdot ((1 - X)^{n + 1})^{-1}$ in $K\llbracket X \rrbracket$. -/
theorem mk_degenerateDescFactorial_eq_mul_inv {K : Type*} [Field K]
    (lam : K) (n : ℕ) :
    PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial lam ((j : K) + 1) n) =
      (degenerateEulerianPoly K lam n : K⟦X⟧) *
        ((1 - PowerSeries.X : K⟦X⟧) ^ (n + 1))⁻¹ := by
  have hconst : PowerSeries.constantCoeff ((1 - PowerSeries.X : K⟦X⟧) ^ (n + 1)) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact one_sub_X_pow_mul_mk_degenerateDescFactorial lam n

/-- For every $n \in \mathbb{N}$ and $\lambda \in R$, $\deg A_{n, \lambda}(X) \le n$. -/
theorem natDegree_degenerateEulerianPoly_le (lam : R) (n : ℕ) :
    (degenerateEulerianPoly R lam n).natDegree ≤ n := by
  rw [degenerateEulerianPoly_eq_sum_degenerateStirlingFirst]
  exact natDegree_sum_stirling_le lam n

/-- For every $n \ge 1$ and $\lambda \in R$, $\deg A_{n, \lambda}(X) \le n - 1$. -/
theorem natDegree_degenerateEulerianPoly_le_pred (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    (degenerateEulerianPoly R lam n).natDegree ≤ n - 1 := by
  rw [degenerateEulerianPoly_eq_sum_degenerateStirlingFirst]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  cases m with
  | zero =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp
  | succ m' =>
    exact (natDegree_C_mul_one_sub_X_pow_mul_le _ _ _).trans
      ((Nat.add_le_add_left
        (Polynomial.natDegree_parametrizedEulerianPoly_one_le R (Nat.succ_pos m')) _).trans
        (by omega))

/-- Degenerate Eulerian numbers vanish strictly above degree $n$: for $n < k$,
$A_\lambda(n, k) = 0$. -/
theorem degenerateEulerian_eq_zero_of_gt (lam : R) {n k : ℕ} (h : n < k) :
    degenerateEulerian lam n k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_degenerateEulerianPoly_le lam n).trans_lt h)

/-- For $1 \le n \le k$, the degenerate Eulerian number $A_\lambda(n, k)$ vanishes. -/
theorem degenerateEulerian_eq_zero_of_le (lam : R) {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    degenerateEulerian lam n k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_degenerateEulerianPoly_le_pred lam hn).trans_lt (by omega))

/-- Diagonal vanishing for positive row index: for $1 \le n$, $A_\lambda(n, n) = 0$. -/
theorem degenerateEulerian_self_of_pos (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degenerateEulerian lam n n = 0 :=
  degenerateEulerian_eq_zero_of_le lam hn le_rfl

/-- Monomial expansion $A_{n, \lambda}(X) = \sum_{k = 0}^n A_\lambda(n, k) X^k$ for all
$n \in \mathbb{N}$ and $\lambda \in R$. -/
theorem degenerateEulerianPoly_eq_sum (lam : R) (n : ℕ) :
    degenerateEulerianPoly R lam n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (degenerateEulerian lam n k) * Polynomial.X ^ k := by
  have hlt : (degenerateEulerianPoly R lam n).natDegree < n + 1 :=
    Nat.lt_succ_of_le (natDegree_degenerateEulerianPoly_le lam n)
  conv_lhs => rw [Polynomial.as_sum_range' (degenerateEulerianPoly R lam n) (n + 1) hlt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_degenerateEulerianPoly, Polynomial.C_mul_X_pow_eq_monomial]

/-- Evaluation expansion $A_{n, \lambda}(x) = \sum_{k = 0}^n A_\lambda(n, k) x^k$ for all
$n \in \mathbb{N}$ and $\lambda, x \in R$. -/
theorem eval_degenerateEulerianPoly_eq_sum (lam x : R) (n : ℕ) :
    (degenerateEulerianPoly R lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), degenerateEulerian lam n k * x ^ k := by
  have h := congrArg (Polynomial.eval x) (degenerateEulerianPoly_eq_sum lam n)
  simpa [Polynomial.eval_finsetSum] using h

end PowerSeriesAndDegree

/-! ### Alternating binomial extraction, functoriality, specializations, and boundary values -/

section AlternatingSumAndEvaluations

variable {R : Type*} [CommRing R]

private lemma coeff_one_sub_X_pow_eq (m i : ℕ) :
    PowerSeries.coeff i ((1 - PowerSeries.X : R⟦X⟧) ^ m) =
      (m.choose i : R) * (-1 : R) ^ i := by
  have hcoe : (1 - PowerSeries.X : R⟦X⟧) ^ m = ((1 - Polynomial.X : R[X]) ^ m).toPowerSeries := by
    simp
  rw [hcoe, Polynomial.coeff_coe]
  have hbin : (1 - Polynomial.X : R[X]) ^ m =
      ∑ j ∈ Finset.range (m + 1), Polynomial.C ((m.choose j : R) * (-1 : R) ^ j) *
        Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, Polynomial.C_mul]
    ring
  rw [hbin, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hlt
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun h ↦
      hlt (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), Nat.cast_zero, zero_mul]

/-- Explicit alternating binomial formula for degenerate Eulerian numbers over any commutative ring
$R$: for all $n, k \in \mathbb{N}$ and $\lambda \in R$,
$A_\lambda(n, k) = \sum_{i = 0}^k \binom{n + 1}{i} (-1)^i (k - i + 1)_{n, \lambda}$. -/
theorem degenerateEulerian_eq_sum_choose (lam : R) (n k : ℕ) :
    degenerateEulerian lam n k =
      ∑ i ∈ Finset.range (k + 1),
        ((n + 1).choose i : R) * (-1 : R) ^ i *
          degenerateDescFactorial lam ((k - i + 1 : ℕ) : R) n := by
  have h := congrArg (PowerSeries.coeff k)
    (one_sub_X_pow_mul_mk_degenerateDescFactorial lam n)
  rw [Polynomial.coeff_coe, coeff_degenerateEulerianPoly] at h
  rw [← h, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) *
        PowerSeries.coeff j
          (PowerSeries.mk fun r : ℕ ↦ degenerateDescFactorial lam ((r : R) + 1) n))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_one_sub_X_pow_eq, PowerSeries.coeff_mk, Nat.cast_succ]

/-- Piecewise alternating binomial identity for degenerate Eulerian numbers: for all
$n, k \in \mathbb{N}$ and $\lambda \in R$,
$\sum_{i = 0}^k \binom{n + 1}{i} (-1)^i (k - i + 1)_{n, \lambda}$ equals $A_\lambda(n, k)$ when
$k \le n$ and $0$ when $k > n$. -/
theorem sum_choose_neg_one_pow_degenerateDescFactorial (lam : R) (n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        ((n + 1).choose i : R) * (-1 : R) ^ i *
          degenerateDescFactorial lam ((k - i + 1 : ℕ) : R) n =
      if k ≤ n then degenerateEulerian lam n k else 0 := by
  rw [← degenerateEulerian_eq_sum_choose]
  split_ifs with hkn
  · rfl
  · exact degenerateEulerian_eq_zero_of_gt lam (not_le.mp hkn)

/-- Ring homomorphisms commute with `degenerateEulerianPoly`. -/
@[simp]
theorem map_degenerateEulerianPoly {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n : ℕ) :
    (degenerateEulerianPoly R lam n).map f =
      degenerateEulerianPoly S (f lam) n := by
  rw [degenerateEulerianPoly_eq_sum_degenerateStirlingFirst,
    degenerateEulerianPoly_eq_sum_degenerateStirlingFirst, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [f.map_degenerateStirlingFirst]

/-- Ring homomorphisms preserve `degenerateEulerian`. -/
theorem map_degenerateEulerian {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n k : ℕ) :
    f (degenerateEulerian lam n k) = degenerateEulerian (f lam) n k := by
  rw [← coeff_degenerateEulerianPoly, ← Polynomial.coeff_map,
    map_degenerateEulerianPoly, coeff_degenerateEulerianPoly]

/-- Ring homomorphisms preserve `degenerateEulerianInt`. -/
theorem map_degenerateEulerianInt {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n : ℕ) (k : ℤ) :
    f (degenerateEulerianInt lam n k) = degenerateEulerianInt (f lam) n k := by
  rw [degenerateEulerianInt_def, degenerateEulerianInt_def]
  split_ifs
  · exact map_degenerateEulerian f lam n k.toNat
  · exact f.map_zero

/-- At $\lambda = 0$, `degenerateEulerianPoly` specializes to the classical Eulerian
polynomial `Polynomial.parametrizedEulerianPoly R n 1` for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem degenerateEulerianPoly_zero_left (n : ℕ) :
    degenerateEulerianPoly R 0 n = Polynomial.parametrizedEulerianPoly R n 1 := by
  rw [degenerateEulerianPoly_eq_sum_degenerateStirlingFirst]
  simp_rw [degenerateStirlingFirst_zero_left]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      Polynomial.C (if n = m then (1 : R) else 0) * (1 - Polynomial.X) ^ (n - m) *
          Polynomial.parametrizedEulerianPoly R m 1 =
        if n = m then Polynomial.parametrizedEulerianPoly R n 1 else 0 := fun m _ ↦ by
    split_ifs with hnm
    · subst hnm; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self n))]

/-- At $\lambda = 0$, `degenerateEulerian` specializes to `(n.eulerianNumber k : R)` for all
$n, k \in \mathbb{N}$. -/
@[simp, grind =]
theorem degenerateEulerian_zero_left (n k : ℕ) :
    degenerateEulerian (0 : R) n k = (n.eulerianNumber k : R) := by
  rw [← coeff_degenerateEulerianPoly, degenerateEulerianPoly_zero_left,
    coeff_parametrizedEulerianPoly_one]

/-- Degree-0 evaluation $A_{0, \lambda}(X) = 1$. -/
@[simp, grind =]
theorem degenerateEulerianPoly_zero (lam : R) :
    degenerateEulerianPoly R lam 0 = 1 := by
  rw [degenerateEulerianPoly_eq_sum_degenerateStirlingFirst, Finset.sum_range_one]
  simp

/-- Degree-1 evaluation $A_{1, \lambda}(X) = 1$. -/
@[simp, grind =]
theorem degenerateEulerianPoly_one (lam : R) :
    degenerateEulerianPoly R lam 1 = 1 := by
  rw [degenerateEulerianPoly_eq_sum_degenerateStirlingFirst, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

/-- Degree-2 evaluation $A_{2, \lambda}(X) = (1 + \lambda) X + (1 - \lambda)$. -/
theorem degenerateEulerianPoly_two (lam : R) :
    degenerateEulerianPoly R lam 2 =
      Polynomial.C (1 + lam) * Polynomial.X + Polynomial.C (1 - lam) := by
  rw [degenerateEulerianPoly_eq_sum_degenerateStirlingFirst, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hs21 : degenerateStirlingFirst lam 2 1 = -lam := by
    simpa using degenerateStirlingFirst_succ_succ lam 1 0
  have hp2 : Polynomial.parametrizedEulerianPoly R 2 1 = Polynomial.X + 1 := by
    rw [Polynomial.parametrizedEulerianPoly_two]
    simp
  rw [degenerateStirlingFirst_succ_zero, hs21, degenerateStirlingFirst_self,
    Polynomial.parametrizedEulerianPoly_one, hp2]
  simp only [map_zero, zero_mul, zero_add, Nat.sub_self, pow_zero, mul_one, map_neg, map_add,
    map_sub, map_one]
  ring

/-- Left-column boundary evaluation $A_\lambda(n, 0) = (1)_{n, \lambda}$ for all
$n \in \mathbb{N}$. -/
@[simp, grind =]
theorem degenerateEulerian_zero_right (lam : R) (n : ℕ) :
    degenerateEulerian lam n 0 = degenerateDescFactorial lam 1 n := by
  rw [degenerateEulerian_eq_sum_choose, Finset.sum_range_one]
  simp

/-- Base value $A_\lambda(0, 0) = 1$ (specializing `degenerateEulerian_zero_right`). -/
@[grind =]
theorem degenerateEulerian_zero_zero (lam : R) : degenerateEulerian lam 0 0 = 1 := by
  simp

/-- Evaluating $A_{n, \lambda}(X)$ at $X = 0$ yields $(1)_{n, \lambda}$. -/
@[simp, grind =]
theorem eval_zero_degenerateEulerianPoly (lam : R) (n : ℕ) :
    (degenerateEulerianPoly R lam n).eval 0 = degenerateDescFactorial lam 1 n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_degenerateEulerianPoly,
    degenerateEulerian_zero_right]

/-- Evaluating $A_{n, \lambda}(X)$ at $X = 1$ yields $n!$ independently of $\lambda$. -/
@[simp, grind =]
theorem eval_one_degenerateEulerianPoly (lam : R) (n : ℕ) :
    (degenerateEulerianPoly R lam n).eval 1 = (n.factorial : R) := by
  rw [degenerateEulerianPoly_eq_sum_degenerateStirlingFirst, Polynomial.eval_finsetSum]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (Polynomial.C (degenerateStirlingFirst lam n m) * (1 - Polynomial.X) ^ (n - m) *
          Polynomial.parametrizedEulerianPoly R m 1).eval 1 =
        if m = n then (n.factorial : R) else 0 := fun m hm ↦ by
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    split_ifs with heq
    · subst heq; simp
    · have hpos : n - m ≠ 0 := by omega
      simp [zero_pow hpos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self n))]

/-- Row-sum identity $\sum_{k = 0}^n A_\lambda(n, k) = n!$ for all $n \in \mathbb{N}$ and
$\lambda \in R$. -/
theorem sum_degenerateEulerian (lam : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), degenerateEulerian lam n k = (n.factorial : R) := by
  have h := eval_degenerateEulerianPoly_eq_sum lam 1 n
  simpa using h.symm

end AlternatingSumAndEvaluations

/-! ### Convergent real degenerate Eulerian series and $\lambda \to 0$ limits -/

/-- Convergent real rational generating series for degenerate Eulerian polynomials: for $|x| < 1$,
$\lambda \in \mathbb{R}$, and $n \in \mathbb{N}$,
$\sum_{j = 0}^\infty (j + 1)_{n, \lambda} x^j = \frac{A_{n, \lambda}(x)}{(1 - x)^{n + 1}}$. -/
theorem hasSum_degenerateDescFactorial_succ_mul_pow (lam : ℝ) {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum (fun j : ℕ ↦ degenerateDescFactorial lam ((j : ℝ) + 1) n * x ^ j)
      ((degenerateEulerianPoly ℝ lam n).eval x / (1 - x) ^ (n + 1)) :=
  hasSum_of_mul_mk_choose
    (natDegree_degenerateEulerianPoly_le lam n)
    (degenerateEulerianPoly_mul_mk_choose lam n)
    hx

/-- `tsum` form of the degenerate Eulerian rational generating series: for $|x| < 1$,
$\lambda \in \mathbb{R}$, and $n \in \mathbb{N}$,
$\sum_{j = 0}^\infty (j + 1)_{n, \lambda} x^j = \frac{A_{n, \lambda}(x)}{(1 - x)^{n + 1}}$. -/
theorem tsum_degenerateDescFactorial_succ_mul_pow (lam : ℝ) {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    (∑' j : ℕ, degenerateDescFactorial lam ((j : ℝ) + 1) n * x ^ j) =
      (degenerateEulerianPoly ℝ lam n).eval x / (1 - x) ^ (n + 1) :=
  (hasSum_degenerateDescFactorial_succ_mul_pow lam hx n).tsum_eq

private lemma continuous_degenerateDescFactorial_left (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam x n) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    have hstep : (fun lam : ℝ ↦ degenerateDescFactorial lam x (n + 1)) =
        fun lam : ℝ ↦ degenerateDescFactorial lam x n * (x - (n : ℝ) * lam) :=
      funext fun lam ↦ degenerateDescFactorial_succ lam x n
    rw [hstep]
    exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))

private lemma continuous_finset_range_sum (f : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (m : ℕ) :
    Continuous (fun lam : ℝ ↦ ∑ i ∈ Finset.range m, f i lam) := by
  induction m with
  | zero => simpa using continuous_const
  | succ m ih =>
    have hstep : (fun lam : ℝ ↦ ∑ i ∈ Finset.range (m + 1), f i lam) =
        fun lam : ℝ ↦ (∑ i ∈ Finset.range m, f i lam) + f m lam :=
      funext fun lam ↦ Finset.sum_range_succ _ m
    rw [hstep]
    exact ih.add (hf m)

/-- For fixed $n, k \in \mathbb{N}$, $\lambda \mapsto A_\lambda(n, k)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_degenerateEulerian (n k : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateEulerian lam n k) := by
  have hexp : (fun lam : ℝ ↦ degenerateEulerian lam n k) =
      fun lam : ℝ ↦ ∑ i ∈ Finset.range (k + 1),
        ((n + 1).choose i : ℝ) * (-1 : ℝ) ^ i *
          degenerateDescFactorial lam ((k - i + 1 : ℕ) : ℝ) n :=
    funext fun lam ↦ degenerateEulerian_eq_sum_choose lam n k
  rw [hexp]
  exact continuous_finset_range_sum _ (fun i ↦ continuous_const.mul
    (continuous_degenerateDescFactorial_left ((k - i + 1 : ℕ) : ℝ) n)) (k + 1)

/-- Classical limit $\lim_{\lambda \to 0} A_\lambda(n, k) = E(n, k)$ in $\mathbb{R}$ for all
$n, k \in \mathbb{N}$. -/
theorem tendsto_degenerateEulerian_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateEulerian lam n k)
      (𝓝 0) (𝓝 (n.eulerianNumber k : ℝ)) := by
  simpa using (continuous_degenerateEulerian n k).tendsto 0

/-- For fixed $x \in \mathbb{R}$ and $n \in \mathbb{N}$, $\lambda \mapsto A_{n, \lambda}(x)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_eval_degenerateEulerianPoly (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ (degenerateEulerianPoly ℝ lam n).eval x) := by
  have hexp : (fun lam : ℝ ↦ (degenerateEulerianPoly ℝ lam n).eval x) =
      fun lam : ℝ ↦ ∑ k ∈ Finset.range (n + 1), degenerateEulerian lam n k * x ^ k :=
    funext fun lam ↦ eval_degenerateEulerianPoly_eq_sum lam x n
  rw [hexp]
  exact continuous_finset_range_sum _
    (fun k ↦ (continuous_degenerateEulerian n k).mul continuous_const) (n + 1)

/-- Classical limit $\lim_{\lambda \to 0} A_{n, \lambda}(x) = A_n(x)$ in $\mathbb{R}$ for all
$x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem tendsto_eval_degenerateEulerianPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degenerateEulerianPoly ℝ lam n).eval x)
      (𝓝 0) (𝓝 ((Polynomial.parametrizedEulerianPoly ℝ n 1).eval x)) := by
  simpa using (continuous_eval_degenerateEulerianPoly x n).tendsto 0

/-! ### Concrete non-vacuity and domain-guard sharpness witnesses -/

/-- Non-vacuity and sharpness witness on `ℚ`, `ℝ`, and `Equiv.Perm (Fin 3)`: verifies the symmetric
group count $|\{\sigma \in \mathfrak{S}_3 \mid \mathrm{des}(\sigma) = 1\}| = 4 = E(3, 1)$, exhibits
non-degenerate evaluations of `degenerateEulerian` at $\lambda = 2$ strictly separated from their
classical $\lambda = 0$ counterparts, and demonstrates boundary sharpness of the convergence guard
$|x| < 1$ in `tsum_degenerateDescFactorial_succ_mul_pow` at $x = -1$. -/
theorem exists_degenerateEulerian_witness :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ σ.descentCount = 1).card = 4 ∧
      degenerateEulerian (2 : ℚ) 2 0 = -1 ∧
      degenerateEulerian (2 : ℚ) 2 1 = 3 ∧
      degenerateEulerian (2 : ℚ) 2 1 ≠ degenerateEulerian (0 : ℚ) 2 1 ∧
      degenerateEulerianPoly ℚ 2 2 ≠ Polynomial.parametrizedEulerianPoly ℚ 2 1 ∧
      (∑' j : ℕ, degenerateDescFactorial (0 : ℝ) ((j : ℝ) + 1) 0 * (-1 : ℝ) ^ j) ≠
        (degenerateEulerianPoly ℝ 0 0).eval (-1) / (1 - (-1 : ℝ)) ^ (0 + 1) := by
  have hperm : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ σ.descentCount = 1).card = 4 := by
    rw [Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]
    decide
  have hd20 : degenerateEulerian (2 : ℚ) 2 0 = -1 := by
    rw [degenerateEulerian_zero_right, degenerateDescFactorial_two]
    norm_num
  have hd21 : degenerateEulerian (2 : ℚ) 2 1 = 3 := by
    have hsum := sum_degenerateEulerian (2 : ℚ) 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hd20,
      degenerateEulerian_self_of_pos (2 : ℚ) (by omega)] at hsum
    norm_num [Nat.factorial] at hsum
    linarith
  have hd01 : degenerateEulerian (0 : ℚ) 2 1 = 1 := by
    rw [degenerateEulerian_zero_left]
    decide
  refine ⟨hperm, hd20, hd21, by linarith, fun hp ↦ ?_, ?_⟩
  · have hc := congrArg (fun P : ℚ[X] ↦ P.coeff 1) hp
    rw [coeff_degenerateEulerianPoly, ← degenerateEulerianPoly_zero_left,
      coeff_degenerateEulerianPoly, hd21, hd01] at hc
    norm_num at hc
  · simp only [degenerateDescFactorial_zero, one_mul,
      degenerateEulerianPoly_zero, Polynomial.eval_one]
    have hns : ¬ Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j) := by
      intro hs
      have ht := hs.tendsto_atTop_zero.norm
      have hn : (fun j : ℕ ↦ ‖(-1 : ℝ) ^ j‖) = fun _ ↦ (1 : ℝ) := by ext j; simp
      rw [hn, tendsto_const_nhds_iff] at ht
      norm_num at ht
    rw [tsum_eq_zero_of_not_summable hns]
    norm_num

end Papers.arxiv_2412_03119
