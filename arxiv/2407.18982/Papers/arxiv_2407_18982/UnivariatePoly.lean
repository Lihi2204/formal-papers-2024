module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, Yasir Glani, Ping Luo, "Low-Latency
   Privacy-Preserving Deep Learning Design via Secure MPC", arXiv:2407.18982,
   https://arxiv.org/abs/2407.18982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Univariate Polynomial Evaluation via Base-Term Vectorized Exponentiation (`arXiv:2407.18982`)

This module formalizes Section 4.2 and Algorithm 3 (`\label{alg:univariate_poly}`,
`main.tex:342-374`) of Ke Lin, Yasir Glani, and Ping Luo, *"Low-Latency Privacy-Preserving Deep
Learning Design via Secure MPC"* (`arXiv:2407.18982`).

## Main definitions

* `Papers.arxiv_2407_18982.evalPoly`, `coeffAt`, `polyOfCoeffs`:
  exact univariate polynomial evaluation `∑_{i=0}^n b_i x^i` and zero-padded coefficient lookup.
* `Papers.arxiv_2407_18982.univariatePolyState`, `univariatePolyLoop`:
  iterative state `(t, g)` executing `k` blocks of Algorithm 3's loop with base tuple
  `g = (1, x, ..., x^{m-1})` of length `m = ‖g‖`.
* `Papers.arxiv_2407_18982.univariatePolyLiteral`:
  literal Algorithm 3 loop bound `i ∈ [0, ⌊n / m⌋ - 1]` (`n / m` iterations, `main.tex:365`).
* `Papers.arxiv_2407_18982.univariatePolyRepaired`:
  repaired Algorithm 3 loop bound `i ∈ [0, ⌊n / m⌋]` (`n / m + 1` iterations with zero-padding
  beyond degree `n`).
* `Papers.arxiv_2407_18982.univariatePolyShareRepaired`:
  per-party additive secret-sharing accumulation for the repaired Algorithm 3.
* `Papers.arxiv_2407_18982.univariatePolyOnlineRounds`:
  online communication round count `1 + ⌊n / m⌋`.

## Main results

* `Papers.arxiv_2407_18982.univariatePolyLiteral_eq_partial_sum`:
  the literal loop bound `i ∈ [0, ⌊n / m⌋ - 1]` computes `∑_{j=0}^{m ⌊n/m⌋ - 1} b_j x^j`,
  omitting the degree-`n` term `b_n x^n` (and the tail `m ⌊n/m⌋ ≤ j ≤ n`).
* `Papers.arxiv_2407_18982.univariatePolyLiteral_ne_eval_counterexample`:
  concrete compiling counterexample (`n = 2`, `m = 2`, `P(x) = 1 + x + x^2` at `x = 1` over
  `ZMod 5`) showing that the literal loop bound returns `2 ≠ 3`.
* `Papers.arxiv_2407_18982.univariatePolyRepaired_eq_eval`,
  `Papers.arxiv_2407_18982.univariatePolyRepaired_eq_polynomial_eval`:
  exact correctness of the repaired Algorithm 3 over any commutative ring `R` for all `m ≥ 1`.
* `Papers.arxiv_2407_18982.sum_univariatePolyShareRepaired_eq_eval`:
  exact additive-share reconstruction of `∑_{i=0}^n b_i x^i` from per-party local shares.
* `Papers.arxiv_2407_18982.univariatePolyOnlineRounds_lt_degree`:
  round reduction `1 + ⌊n / m⌋ < n` whenever `2 ≤ m` and `3 ≤ n`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2407_18982

/-! ### Polynomial evaluation and zero-padded block indexing -/

/-- Exact value `∑_{i=0}^n b_i x^i` of a univariate polynomial specified by its coefficient vector
`b : Fin (n + 1) → R` (Section 4.2, `main.tex:343, 355`). -/
@[expose] def evalPoly {R : Type*} [CommRing R] {n : ℕ}
    (b : Fin (n + 1) → R) (x : R) : R :=
  ∑ j : Fin (n + 1), b j * x ^ j.val

/-- Convert a coefficient vector `b : Fin (n + 1) → R` into a `Polynomial R`. -/
@[expose] noncomputable def polyOfCoeffs {R : Type*} [CommRing R] {n : ℕ}
    (b : Fin (n + 1) → R) : Polynomial R :=
  ∑ j : Fin (n + 1), Polynomial.C (b j) * Polynomial.X ^ j.val

/-- `evalPoly b x` agrees with Mathlib's `Polynomial.eval x (polyOfCoeffs b)`. -/
theorem evalPoly_eq_polynomial_eval {R : Type*} [CommRing R] {n : ℕ}
    (b : Fin (n + 1) → R) (x : R) :
    evalPoly b x = (polyOfCoeffs b).eval x := by
  unfold evalPoly polyOfCoeffs
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

/-- Zero-padded lookup of coefficient `b_k` (returning `0` when `k > n`). -/
@[expose] def coeffAt {R : Type*} [Zero R] {n : ℕ}
    (b : Fin (n + 1) → R) (k : ℕ) : R :=
  if h : k < n + 1 then b ⟨k, h⟩ else 0

/-- `evalPoly b x` equals the range sum `∑ j ∈ Finset.range (n + 1), coeffAt b j * x ^ j`. -/
theorem evalPoly_eq_sum_range {R : Type*} [CommRing R] {n : ℕ}
    (b : Fin (n + 1) → R) (x : R) :
    evalPoly b x = ∑ j ∈ Finset.range (n + 1), coeffAt b j * x ^ j := by
  have h1 : evalPoly b x = ∑ j : Fin (n + 1), coeffAt b j.val * x ^ j.val := by
    unfold evalPoly
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [coeffAt, j.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range (fun j => coeffAt b j * x ^ j) (n + 1)]

/-! ### Algorithm 3 iterative loop state and invariant -/

/-- State `(t, g)` after `k` iterations of Algorithm 3 (`\label{alg:univariate_poly}`,
`main.tex:361-371`) with base-term size `m = ‖g‖`:
initially `t = 0` and `g = (1, x, ..., x^{m-1})`, and iteration `i` sets
`t ← t + b_{i·m : (i+1)·m} · g` and `g ← x^m · g`. -/
@[expose] def univariatePolyState {R : Type*} [CommRing R] {n : ℕ}
    (m : ℕ) (b : Fin (n + 1) → R) (x : R) : ℕ → R × (Fin m → R)
  | 0 => (0, fun r => x ^ r.val)
  | k + 1 =>
    let st := univariatePolyState m b x k
    let acc := st.1 + ∑ r : Fin m, coeffAt b (k * m + r.val) * st.2 r
    let gNext := fun r : Fin m => x ^ m * st.2 r
    (acc, gNext)

/-- Output accumulator `t` after `k` iterations of Algorithm 3's loop. -/
@[expose] def univariatePolyLoop {R : Type*} [CommRing R] {n : ℕ}
    (k m : ℕ) (b : Fin (n + 1) → R) (x : R) : R :=
  (univariatePolyState m b x k).1

/-- Loop invariant for Algorithm 3: after `k` iterations, `g r = x^(k * m + r)` and the
accumulator holds `∑ j ∈ Finset.range (k * m), coeffAt b j * x ^ j`. -/
theorem univariatePolyState_eq {R : Type*} [CommRing R] {n : ℕ}
    (m : ℕ) (b : Fin (n + 1) → R) (x : R) (k : ℕ) :
    univariatePolyState m b x k =
      (∑ j ∈ Finset.range (k * m), coeffAt b j * x ^ j,
       fun r : Fin m => x ^ (k * m + r.val)) := by
  induction k with
  | zero =>
    ext1
    · simp [univariatePolyState]
    · funext r
      simp [univariatePolyState]
  | succ k ih =>
    simp only [univariatePolyState, ih]
    refine Prod.ext ?_ ?_
    · dsimp only
      have hmul : (k + 1) * m = k * m + m := by ring
      rw [hmul, Finset.sum_range_add]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun r => coeffAt b (k * m + r) * x ^ (k * m + r)) m]
    · funext r
      dsimp only
      rw [← pow_add]
      congr 1
      ring

/-- Closed form of `univariatePolyLoop k m b x` after `k` iterations. -/
theorem univariatePolyLoop_eq_sum_range {R : Type*} [CommRing R] {n : ℕ}
    (k m : ℕ) (b : Fin (n + 1) → R) (x : R) :
    univariatePolyLoop k m b x = ∑ j ∈ Finset.range (k * m), coeffAt b j * x ^ j := by
  simp [univariatePolyLoop, univariatePolyState_eq]

/-! ### Literal Algorithm 3 (`main.tex:365`) vs. sharp repair -/

/-- Literal Algorithm 3 (`main.tex:365`), running `i ∈ [0, ⌊n / m⌋ - 1]` (`n / m` iterations). -/
@[expose] def univariatePolyLiteral {R : Type*} [CommRing R] {n : ℕ}
    (m : ℕ) (b : Fin (n + 1) → R) (x : R) : R :=
  univariatePolyLoop (n / m) m b x

/-- Exact value computed by the literal loop bound `i ∈ [0, ⌊n / m⌋ - 1]` of Algorithm 3
(`main.tex:365`): it sums only `0 ≤ j < (n / m) * m`, omitting every index `j` with
`(n / m) * m ≤ j ≤ n` (in particular, always omitting the leading degree-`n` term `b_n x^n`). -/
theorem univariatePolyLiteral_eq_partial_sum {R : Type*} [CommRing R] {n : ℕ}
    (m : ℕ) (b : Fin (n + 1) → R) (x : R) :
    univariatePolyLiteral m b x = ∑ j ∈ Finset.range ((n / m) * m), coeffAt b j * x ^ j :=
  univariatePolyLoop_eq_sum_range (n / m) m b x

/-- Exact tail error between `evalPoly b x` and the literal loop bound `univariatePolyLiteral`:
`evalPoly b x - univariatePolyLiteral m b x = ∑_{j = (n/m)*m}^{n} b_j x^j`. -/
theorem evalPoly_sub_univariatePolyLiteral {R : Type*} [CommRing R] {n : ℕ}
    (m : ℕ) (b : Fin (n + 1) → R) (x : R) :
    evalPoly b x - univariatePolyLiteral m b x =
      ∑ j ∈ Finset.Ico ((n / m) * m) (n + 1), coeffAt b j * x ^ j := by
  rw [evalPoly_eq_sum_range, univariatePolyLiteral_eq_partial_sum]
  have hle : (n / m) * m ≤ n + 1 :=
    Nat.le_trans (Nat.div_mul_le_self n m) (Nat.le_succ n)
  rw [← Finset.sum_range_add_sum_Ico (fun j => coeffAt b j * x ^ j) hle]
  ring

/-- Concrete counterexample to the literal loop bound `i ∈ [0, ⌊n / ‖g‖⌋ - 1]` in Algorithm 3
(`main.tex:350-374`, `arXiv:2407.18982`): for `P(x) = 1 + x + x^2` (`n = 2`), base-term size
`‖g‖ = 2`, and `x = 1` over `ZMod 5`, the literal loop executes only `i = 0` and outputs `2`,
whereas `∑_{i=0}^2 b_i x^i = 3`. -/
theorem univariatePolyLiteral_ne_eval_counterexample :
    let b : Fin 3 → ZMod 5 := fun _ => 1
    univariatePolyLiteral 2 b 1 = 2 ∧ evalPoly b 1 = 3 ∧
      univariatePolyLiteral 2 b 1 ≠ evalPoly b 1 := by
  decide

/-- Repaired Algorithm 3 iterating `i ∈ [0, ⌊n / m⌋]` (`n / m + 1` blocks with zero-padding
beyond degree `n`). -/
@[expose] def univariatePolyRepaired {R : Type*} [CommRing R] {n : ℕ}
    (m : ℕ) (b : Fin (n + 1) → R) (x : R) : R :=
  univariatePolyLoop (n / m + 1) m b x

/-- Exact correctness of the repaired Algorithm 3 over any commutative ring `R` and any positive
base-term size `m ≥ 1`: `univariatePolyRepaired m b x = ∑_{i=0}^n b_i x^i`. -/
theorem univariatePolyRepaired_eq_eval {R : Type*} [CommRing R] {n : ℕ}
    {m : ℕ} (hm : 1 ≤ m) (b : Fin (n + 1) → R) (x : R) :
    univariatePolyRepaired m b x = evalPoly b x := by
  rw [univariatePolyRepaired, univariatePolyLoop_eq_sum_range, evalPoly_eq_sum_range]
  have hle : n + 1 ≤ (n / m + 1) * m := by
    have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
    have hmod : n % m < m := Nat.mod_lt n (by omega)
    have hmul : (n / m + 1) * m = m * (n / m) + m := by ring
    omega
  rw [← Finset.sum_range_add_sum_Ico (fun j => coeffAt b j * x ^ j) hle]
  have hzero : ∑ j ∈ Finset.Ico (n + 1) ((n / m + 1) * m), coeffAt b j * x ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hge : n + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hnot : ¬ j < n + 1 := by omega
    simp [coeffAt, hnot]
  rw [hzero, add_zero]

/-- Repaired Algorithm 3 evaluates `polyOfCoeffs b` at `x` for every `m ≥ 1`. -/
theorem univariatePolyRepaired_eq_polynomial_eval {R : Type*} [CommRing R] {n : ℕ}
    {m : ℕ} (hm : 1 ≤ m) (b : Fin (n + 1) → R) (x : R) :
    univariatePolyRepaired m b x = (polyOfCoeffs b).eval x := by
  rw [univariatePolyRepaired_eq_eval hm, evalPoly_eq_polynomial_eval]

/-! ### Additive secret-sharing accumulation and round complexity -/

/-- Party `p`'s local output share for repaired Algorithm 3 given the block power shares
`gShares : Fin (n / m + 1) → Fin m_p → Fin m → R` produced by the base-term construction and
vectorized Beaver multiplications (Section 4.2, `main.tex:358-372`). -/
@[expose] def univariatePolyShareRepaired {R : Type*} [CommRing R] {n m_p : ℕ}
    (m : ℕ) (b : Fin (n + 1) → R)
    (gShares : Fin (n / m + 1) → Fin m_p → Fin m → R) (p : Fin m_p) : R :=
  ∑ i : Fin (n / m + 1), ∑ r : Fin m, coeffAt b (i.val * m + r.val) * gShares i p r

/-- Exact secret-shared reconstruction for repaired Algorithm 3: whenever each block tuple
`gShares i` additively shares `(x^(i*m), ..., x^(i*m + m - 1))`, the parties' local shares sum
to `∑_{j=0}^n b_j x^j`. -/
theorem sum_univariatePolyShareRepaired_eq_eval {R : Type*} [CommRing R] {n m_p : ℕ}
    {m : ℕ} (hm : 1 ≤ m) (b : Fin (n + 1) → R) (x : R)
    (gShares : Fin (n / m + 1) → Fin m_p → Fin m → R)
    (hg : ∀ (i : Fin (n / m + 1)) (r : Fin m),
      (∑ p : Fin m_p, gShares i p r) = x ^ (i.val * m + r.val)) :
    (∑ p : Fin m_p, univariatePolyShareRepaired m b gShares p) = evalPoly b x := by
  rw [← univariatePolyRepaired_eq_eval hm b x, univariatePolyRepaired,
    univariatePolyLoop_eq_sum_range]
  unfold univariatePolyShareRepaired
  rw [Finset.sum_comm]
  have hblock : ∀ i : Fin (n / m + 1),
      (∑ p : Fin m_p, ∑ r : Fin m, coeffAt b (i.val * m + r.val) * gShares i p r) =
        ∑ r : Fin m, coeffAt b (i.val * m + r.val) * x ^ (i.val * m + r.val) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, hg i r]
  simp_rw [hblock]
  have hsum : ∀ k : ℕ,
      (∑ i : Fin k, ∑ r : Fin m, coeffAt b (i.val * m + r.val) * x ^ (i.val * m + r.val)) =
        ∑ j ∈ Finset.range (k * m), coeffAt b j * x ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hmul : (k + 1) * m = k * m + m := by ring
      rw [hmul, Finset.sum_range_add]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun r => coeffAt b (k * m + r) * x ^ (k * m + r)) m]
  exact hsum (n / m + 1)

/-- Online communication round count of repaired Algorithm 3: 1 parallel round for base terms
`[x^1], ..., [x^m]` plus `⌊n / m⌋` vectorized Beaver-multiplication rounds advancing `g` across
the `⌊n / m⌋ + 1` blocks (skipping the unused final update). -/
@[expose] def univariatePolyOnlineRounds (n m : ℕ) : ℕ :=
  1 + n / m

/-- For base-term size `m ≥ 2` and degree `n ≥ 3`, Algorithm 3 requires strictly fewer online
communication rounds than `n` sequential multiplications. -/
theorem univariatePolyOnlineRounds_lt_degree {n m : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    univariatePolyOnlineRounds n m < n := by
  unfold univariatePolyOnlineRounds
  have hdiv : n / m ≤ n / 2 := Nat.div_le_div_left hm (by omega)
  omega

end Papers.arxiv_2407_18982
