module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghania Guettai, Diffalah Laissaoui, and
   Mourad Rahmani, "The Hankel determinants for the generalized derangement polynomials of
   order r", arXiv:2402.16160 (v1), https://arxiv.org/abs/2402.16160. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import PaperLib.Combinatorics.Derangements.Rencontre

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Generalized Derangement Polynomials, Exponential Generating Functions, and Hankel Matrices

This module formalizes the foundational exponential generating functions, integer sequences,
polynomial families, explicit rising-factorial expansions, colored-permutation enumerations, and
sequence Hankel matrices from Ghania Guettai, Diffalah Laissaoui, and Mourad Rahmani,
*The Hankel determinants for the generalized derangement polynomials of order $r$*
(`arXiv:2402.16160v1`):

1. **Classical derangements and exponential generating function**: Reusing Mathlib's
   `numDerangements`, we record small evaluations $D_0 = 1, D_1 = 0, D_2 = 1, D_3 = 2, D_4 = 9$,
   the alternating-sum formula over $\mathbb{Q}$-algebras, the formal exponential generating
   function `PowerSeries.derangementEGF` representing $e^{-z} / (1 - z)$, and the convergent real
   series identity for $|z| < 1$.
2. **Order-$r$ derangement numbers, $r$-derangement polynomials, order-$r$ derangement polynomials,
   and cyclic derangements**: Using an exponential-generating-function-first construction, we define
   `PowerSeries.orderDerangementNumEGF` and extract `Nat.orderDerangementNum` ($d_n^{(r)}$), define
   `PowerSeries.rDerangementPolyEGF` and `Polynomial.rDerangementPoly` ($D_n^{(r)}(x)$), define
   `PowerSeries.orderDerangementPolyEGF` and `Polynomial.orderDerangementPoly` ($d_n^{(r)}(x)$)
   together with its Cauchy-product rising-factorial expansion, and define
   `PowerSeries.cyclicDerangementEGF` and `Nat.cyclicDerangementNum` ($d_{n, r}$) together with its
   combinatorial realization counting fixed-point-free $r$-colored permutations for $r \ge 1$.
3. **Generalized derangement polynomials of order $r$**: We define `PowerSeries.genDerangementEGF`
   representing $e^z / (1 - x z)^r$ and extract `Polynomial.genDerangementPoly`
   ($\mathbb{D}_n^{(r)}(x)$), proving its generating-function identity, rising-factorial expansion
   via Cauchy multiplication, base specializations, functoriality, coefficient formula, and exact
   degree.
4. **Sequence Hankel matrices**: We define `Matrix.seqHankelMatrix` for $(a_{i+j})_{0 \le i,j < m}$
   together with its symmetry, functoriality, and scalar-action lemmas.

## Main declarations

- `Nat.numDerangements_three`, `Nat.numDerangements_four`, `Nat.numDerangements_small_values`,
  `Nat.cast_numDerangements_eq_factorial_mul_sum`,
  `Nat.hasSum_numDerangements_mul_pow_div_factorial`, `PowerSeries.derangementEGF`,
  `PowerSeries.coeff_derangementEGF`: classical derangement evaluations, alternating sum, formal
  exponential generating function, and analytic series for $|z| < 1$.
- `PowerSeries.orderDerangementNumEGF`, `Nat.orderDerangementNum`,
  `PowerSeries.coeff_orderDerangementNumEGF`, `Nat.orderDerangementNum_eq_sum`,
  `Nat.orderDerangementNum_one`: order-$r$ derangement numbers $d_n^{(r)}$ and their exponential
  generating function.
- `PowerSeries.rDerangementPolyEGF`, `Polynomial.rDerangementPoly`,
  `PowerSeries.coeff_rDerangementPolyEGF`: $r$-derangement polynomials $D_n^{(r)}(x)$ and their
  exponential generating function.
- `PowerSeries.orderDerangementPolyEGF`, `Polynomial.orderDerangementPoly`,
  `PowerSeries.coeff_orderDerangementPolyEGF`, `Polynomial.orderDerangementPoly_eq_sum`,
  `Polynomial.eval_orderDerangementPoly_eq_sum`, `Polynomial.eval_orderDerangementPoly_neg_one`:
  order-$r$ derangement polynomials $d_n^{(r)}(x)$, explicit expansion, and specialization at
  $x = -1$.
- `PowerSeries.cyclicDerangementEGF`, `Nat.cyclicDerangementNum`,
  `PowerSeries.coeff_cyclicDerangementEGF`, `Nat.cyclicDerangementNum_eq_sum`,
  `Nat.cyclicDerangementNum_eq_card_filter_coloredDerangements`,
  `Nat.cyclicDerangementNum_eq_natCard_coloredDerangements`: cyclic derangement numbers $d_{n, r}$
  and their colored-permutation enumeration.
- `PowerSeries.genDerangementEGF`, `Polynomial.genDerangementPoly`,
  `PowerSeries.coeff_genDerangementEGF`, `Polynomial.genDerangementPoly_eq_sum`,
  `Polynomial.eval_genDerangementPoly_eq_sum`, `Polynomial.coeff_genDerangementPoly`,
  `Polynomial.natDegree_genDerangementPoly`: generalized derangement polynomials
  $\mathbb{D}_n^{(r)}(x)$ of order $r$ and their explicit expansion and degree.
- `Matrix.seqHankelMatrix`, `Matrix.seqHankelMatrix_apply`, `Matrix.transpose_seqHankelMatrix`,
  `Matrix.map_seqHankelMatrix`: sequence Hankel matrices and basic structural properties.

## Source correspondence

- `main.tex`:
  - Section 1, small derangement values (`D_0` through `D_4`, line 54): `numDerangements_zero`,
    `numDerangements_one`, `Nat.numDerangements_three`, `Nat.numDerangements_four`,
    `Nat.numDerangements_small_values`.
  - Section 1, Eq. (1.1) (`\label{1}`, lines 55–57):
    `Nat.numDerangements_eq_factorial_mul_altSum_of_charZero`,
    `Nat.cast_numDerangements_eq_factorial_mul_sum`.
  - Section 1, Eq. (1.2) (`\label{2}`, lines 58–61): `PowerSeries.derangementEGF`,
    `PowerSeries.one_sub_X_mul_derangementEGF`, `PowerSeries.coeff_derangementEGF`,
    `PowerSeries.factorial_mul_coeff_derangementEGF`,
    `Nat.hasSum_numDerangements_mul_pow_div_factorial`.
  - Section 1, Eq. (1.4) (`\label{2-1}`, lines 68–71): `PowerSeries.orderDerangementNumEGF`,
    `PowerSeries.one_sub_X_pow_mul_orderDerangementNumEGF`, `Nat.orderDerangementNum`,
    `PowerSeries.coeff_orderDerangementNumEGF`,
    `PowerSeries.factorial_mul_coeff_orderDerangementNumEGF`,
    `Nat.orderDerangementNum_eq_sum`, `Nat.orderDerangementNum_one`.
  - Section 1, Eq. (1.5) (`\label{4}`, lines 73–76): `PowerSeries.rDerangementPolyEGF`,
    `PowerSeries.one_sub_X_pow_mul_rDerangementPolyEGF`, `Polynomial.rDerangementPoly`,
    `PowerSeries.coeff_rDerangementPolyEGF`,
    `PowerSeries.factorial_mul_coeff_rDerangementPolyEGF`.
  - Section 1, Eq. (1.6) (`\label{5}`, lines 77–80) and Section 2, Theorem 2.5 (lines 177–200):
    `PowerSeries.orderDerangementPolyEGF`, `PowerSeries.one_sub_X_pow_mul_orderDerangementPolyEGF`,
    `Polynomial.orderDerangementPoly`, `PowerSeries.coeff_orderDerangementPolyEGF`,
    `PowerSeries.factorial_mul_coeff_orderDerangementPolyEGF`,
    `Polynomial.orderDerangementPoly_eq_sum`, `Polynomial.eval_orderDerangementPoly_eq_sum`,
    `Polynomial.eval_orderDerangementPoly_neg_one`.
  - Section 1, Eq. (1.7) (`\label{6}`, lines 81–84): `PowerSeries.cyclicDerangementEGF`,
    `PowerSeries.one_sub_C_mul_X_mul_cyclicDerangementEGF`, `Nat.cyclicDerangementNum`,
    `PowerSeries.coeff_cyclicDerangementEGF`,
    `PowerSeries.factorial_mul_coeff_cyclicDerangementEGF`,
    `Nat.cyclicDerangementNum_eq_sum`,
    `Nat.cyclicDerangementNum_eq_card_filter_coloredDerangements`,
    `Nat.cyclicDerangementNum_eq_natCard_coloredDerangements`.
  - Section 2, Definition 2.1 (`\label{def1}`, `\label{D1}`, lines 88–94):
    `PowerSeries.genDerangementEGF`, `PowerSeries.one_sub_C_mul_X_pow_mul_genDerangementEGF`,
    `Polynomial.genDerangementPoly`, `PowerSeries.coeff_genDerangementEGF`,
    `PowerSeries.factorial_mul_coeff_genDerangementEGF`.
  - Section 2, Theorem 2.2 (lines 95–118): `Polynomial.genDerangementPoly_eq_sum`,
    `Polynomial.eval_genDerangementPoly_eq_sum`, `Polynomial.coeff_genDerangementPoly`,
    `Polynomial.natDegree_genDerangementPoly`.
  - Section 4, Hankel matrix definition (lines 272–283): `Matrix.seqHankelMatrix`,
    `Matrix.seqHankelMatrix_apply`, `Matrix.transpose_seqHankelMatrix`,
    `Matrix.map_seqHankelMatrix`.
-/

@[expose] public section

open scoped PowerSeries Polynomial Matrix

namespace Papers.arxiv_2402_16160

/-! ### Private algebraic and power-series helpers -/

private lemma factorial_mul_algebraMap_inv_factorial {R : Type*} [Ring R] [Algebra ℚ R] (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (1 / n.factorial) = 1 := by
  have hq : (n.factorial : ℚ) * (1 / (n.factorial : ℚ)) = 1 :=
    mul_one_div_cancel (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  simpa using congrArg (algebraMap ℚ R) hq

private lemma factorial_mul_inv_factorial_mul_inv_factorial_eq_choose
    {R : Type*} [CommRing R] [Algebra ℚ R] {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : R) * algebraMap ℚ R (1 / k.factorial) *
        algebraMap ℚ R (1 / (n - k).factorial) = (n.choose k : R) := by
  have hnat : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hq : (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) * (1 / ((n - k).factorial : ℚ)) =
      (n.choose k : ℚ) := by
    have hcast : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast hnat
    field_simp [hk0, hnk0]; linarith
  simpa using congrArg (algebraMap ℚ R) hq

private lemma choose_add_mul_factorial_eq_ascFactorial (d k : ℕ) :
    (d + k).choose d * k.factorial = (d + 1).ascFactorial k := by
  apply Nat.mul_left_cancel d.factorial_pos
  calc
    d.factorial * ((d + k).choose d * k.factorial)
        = (d + k).choose d * d.factorial * (d + k - d).factorial := by
          rw [Nat.add_sub_cancel_left]; ring
    _ = (d + k).factorial := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d k)
    _ = d.factorial * (d + 1).ascFactorial k := (Nat.factorial_mul_ascFactorial d k).symm

private lemma coeff_invOneSubPow_val {R : Type*} [CommRing R] [Algebra ℚ R] (r k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOneSubPow R r).val =
      (r.ascFactorial k : R) * algebraMap ℚ R (1 / k.factorial) := by
  rcases r with _ | d
  · rw [PowerSeries.invOneSubPow_zero, Units.val_one]
    rcases k with _ | k <;> simp [Nat.zero_ascFactorial]
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    have hq : ((d + k).choose d : ℚ) =
        ((d + 1).ascFactorial k : ℚ) * (1 / (k.factorial : ℚ)) := by
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hcast : ((d + k).choose d : ℚ) * (k.factorial : ℚ) =
          ((d + 1).ascFactorial k : ℚ) := by
        exact_mod_cast choose_add_mul_factorial_eq_ascFactorial d k
      rw [mul_one_div, eq_div_iff hk0]
      exact hcast
    simpa using congrArg (algebraMap ℚ R) hq

private lemma map_invOneSubPow_val {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ) :
    PowerSeries.map f (PowerSeries.invOneSubPow R r).val = (PowerSeries.invOneSubPow S r).val := by
  rcases r with _ | d
  · simp [PowerSeries.invOneSubPow_zero]
  · ext k; simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

private lemma map_evalNegHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (φ : R⟦X⟧) :
    PowerSeries.map f (PowerSeries.evalNegHom φ) =
      PowerSeries.evalNegHom (PowerSeries.map f φ) := by
  ext n; simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]

private lemma one_sub_X_pow_mul_invOneSubPow_val {R : Type*} [CommRing R] (d : ℕ) :
    (1 - PowerSeries.X : R⟦X⟧) ^ d * (PowerSeries.invOneSubPow R d).val = 1 := by
  rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow R d]
  exact (PowerSeries.invOneSubPow R d).inv_val

private lemma one_sub_C_mul_X_pow_mul_rescale_invOneSubPow_val {R : Type*} [CommRing R]
    (a : R) (d : ℕ) :
    (1 - PowerSeries.C a * PowerSeries.X) ^ d *
      PowerSeries.rescale a (PowerSeries.invOneSubPow R d).val = 1 := by
  have h := congrArg (PowerSeries.rescale a) (one_sub_X_pow_mul_invOneSubPow_val (R := R) d)
  rwa [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X] at h

/-! ### Classical derangements and exponential generating function -/

namespace Nat
open _root_.Nat

/-- The third derangement number equals $2$. -/
@[simp, grind =] theorem numDerangements_three : numDerangements 3 = 2 := rfl

/-- The fourth derangement number equals $9$. -/
@[simp, grind =] theorem numDerangements_four : numDerangements 4 = 9 := rfl

/-- The initial derangement numbers satisfy $D_0 = 1$, $D_1 = 0$, $D_2 = 1$, $D_3 = 2$, and
$D_4 = 9$. -/
theorem numDerangements_small_values :
    numDerangements 0 = 1 ∧ numDerangements 1 = 0 ∧ numDerangements 2 = 1 ∧
      numDerangements 3 = 2 ∧ numDerangements 4 = 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Over any commutative $\mathbb{Q}$-algebra $R$, the derangement number $D_n$ satisfies the
alternating-sum identity $D_n = n! \sum_{k=0}^n (-1)^k \frac{1}{k!}$. -/
theorem cast_numDerangements_eq_factorial_mul_sum (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (numDerangements n : R) =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * algebraMap ℚ R (1 / k.factorial) := by
  have hq := congrArg (algebraMap ℚ R) (numDerangements_eq_factorial_mul_altSum_rat n)
  rw [map_natCast, map_mul, map_natCast, map_sum] at hq
  refine hq.trans (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_))
  rw [div_eq_mul_one_div, map_mul, map_pow, map_neg, map_one]

/-- For every real number $z$ with $|z| < 1$, the exponential generating series
$\sum_{n=0}^\infty D_n \frac{z^n}{n!}$ converges to $\frac{e^{-z}}{1 - z}$. -/
theorem hasSum_numDerangements_mul_pow_div_factorial {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (numDerangements n : ℝ) * z ^ n / (n.factorial : ℝ))
      (Real.exp (-z) / (1 - z)) := by
  let f : ℕ → ℝ := fun k ↦ (-z) ^ k / (k.factorial : ℝ)
  let g : ℕ → ℝ := fun m ↦ z ^ m
  have hf_sum : HasSum f (Real.exp (-z)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-z)
  have hf_norm : Summable fun k ↦ ‖f k‖ := by
    have hpos : HasSum (fun k : ℕ ↦ |z| ^ k / (k.factorial : ℝ)) (Real.exp |z|) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp |z|
    refine hpos.summable.congr fun k ↦ ?_
    simp only [f, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast]
  have hg_sum : HasSum g (1 - z)⁻¹ := hasSum_geometric_of_abs_lt_one hz
  have hg_norm : Summable fun m ↦ ‖g m‖ := by
    simpa [g, Real.norm_eq_abs] using summable_geometric_of_lt_one (abs_nonneg z) hz
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq, ← div_eq_mul_inv] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [numDerangements_eq_factorial_mul_altSum_real n, mul_right_comm, mul_assoc,
    mul_div_cancel_left₀ _ hn0, mul_comm (z ^ n), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hzpow : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
  have hneg : (-z) ^ k = (-1 : ℝ) ^ k * z ^ k := by rw [← mul_pow]; ring
  simp only [f, g, hneg]
  calc
    (-1 : ℝ) ^ k / (k.factorial : ℝ) * z ^ n
        = (-1 : ℝ) ^ k / (k.factorial : ℝ) * (z ^ k * z ^ (n - k)) := by rw [hzpow]
    _ = (-1 : ℝ) ^ k * z ^ k / (k.factorial : ℝ) * z ^ (n - k) := by ring

end Nat

namespace PowerSeries
open _root_.PowerSeries

/-- Formal exponential generating function $\frac{e^{-X}}{1 - X}$ of the classical derangement
numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def derangementEGF (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  evalNegHom (exp R) * (invOneSubPow R 1).val

/-- Definitional expansion of `PowerSeries.derangementEGF`. -/
theorem derangementEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    derangementEGF R = evalNegHom (exp R) * (invOneSubPow R 1).val := rfl

/-- Multiplying `derangementEGF R` by $1 - X$ recovers $e^{-X}$. -/
theorem one_sub_X_mul_derangementEGF {R : Type*} [CommRing R] [Algebra ℚ R] :
    (1 - X) * derangementEGF R = evalNegHom (exp R) := by
  calc
    (1 - X) * derangementEGF R
        = evalNegHom (exp R) * ((1 - X) ^ 1 * (invOneSubPow R 1).val) := by
          rw [derangementEGF_def]; ring
    _ = evalNegHom (exp R) := by rw [one_sub_X_pow_mul_invOneSubPow_val, mul_one]

@[simp] theorem map_derangementEGF {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) : map f (derangementEGF R) = derangementEGF S := by
  rw [derangementEGF_def, derangementEGF_def, map_mul, map_evalNegHom, map_exp,
    map_invOneSubPow_val]

@[simp] theorem constantCoeff_derangementEGF {R : Type*} [CommRing R] [Algebra ℚ R] :
    constantCoeff (derangementEGF R) = 1 := by
  rw [derangementEGF_def, map_mul, evalNegHom, ← coeff_zero_eq_constantCoeff_apply,
    coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff, constantCoeff_exp,
    invOneSubPow_val_succ_eq_mk_add_choose, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp

/-- Scaling the $n$-th coefficient of `derangementEGF R` by $n!$ recovers the derangement number
$D_n$ in $R$. -/
theorem factorial_mul_coeff_derangementEGF {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (n.factorial : R) * coeff n (derangementEGF R) = (numDerangements n : R) := by
  rw [derangementEGF_def, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.cast_numDerangements_eq_factorial_mul_sum R n, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalNegHom, coeff_rescale, coeff_exp, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
  simp [Nat.choose_zero_right]

/-- The $n$-th coefficient of `derangementEGF R` equals $D_n / n!$ in $R$. -/
@[simp, grind =] theorem coeff_derangementEGF {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff n (derangementEGF R) = (numDerangements n : R) * algebraMap ℚ R (1 / n.factorial) := by
  rw [← factorial_mul_coeff_derangementEGF n, mul_right_comm,
    factorial_mul_algebraMap_inv_factorial, one_mul]

/-! ### Order-$r$ derangement numbers and exponential generating function -/

/-- Formal exponential generating function $\frac{e^{-X}}{(1 - X)^r}$ of the derangement numbers of
order $r$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def orderDerangementNumEGF (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) : R⟦X⟧ :=
  evalNegHom (exp R) * (invOneSubPow R r).val

/-- Definitional expansion of `PowerSeries.orderDerangementNumEGF`. -/
theorem orderDerangementNumEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    orderDerangementNumEGF R r = evalNegHom (exp R) * (invOneSubPow R r).val := rfl

/-- Multiplying `orderDerangementNumEGF R r` by $(1 - X)^r$ recovers $e^{-X}$. -/
theorem one_sub_X_pow_mul_orderDerangementNumEGF {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    (1 - X) ^ r * orderDerangementNumEGF R r = evalNegHom (exp R) := by
  calc
    (1 - X) ^ r * orderDerangementNumEGF R r
        = evalNegHom (exp R) * ((1 - X) ^ r * (invOneSubPow R r).val) := by
          rw [orderDerangementNumEGF_def]; ring
    _ = evalNegHom (exp R) := by rw [one_sub_X_pow_mul_invOneSubPow_val, mul_one]

@[simp] theorem orderDerangementNumEGF_zero {R : Type*} [CommRing R] [Algebra ℚ R] :
    orderDerangementNumEGF R 0 = evalNegHom (exp R) := by
  simp [orderDerangementNumEGF_def, invOneSubPow_zero]

@[simp] theorem orderDerangementNumEGF_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    orderDerangementNumEGF R 1 = derangementEGF R := rfl

@[simp] theorem map_orderDerangementNumEGF {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r : ℕ) :
    map f (orderDerangementNumEGF R r) = orderDerangementNumEGF S r := by
  rw [orderDerangementNumEGF_def, orderDerangementNumEGF_def, map_mul, map_evalNegHom, map_exp,
    map_invOneSubPow_val]

end PowerSeries

namespace Nat
open _root_.Nat

/-- The derangement number $d_n^{(r)} \in \mathbb{Z}$ of order $r$, extracted as the coefficient of
$\frac{X^n}{n!}$ in `PowerSeries.orderDerangementNumEGF ℚ r`. -/
noncomputable def orderDerangementNum (r n : ℕ) : ℤ :=
  ((n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.orderDerangementNumEGF ℚ r)).num

/-- Definitional expansion of `Nat.orderDerangementNum`. -/
theorem orderDerangementNum_def (r n : ℕ) :
    orderDerangementNum r n =
      ((n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.orderDerangementNumEGF ℚ r)).num :=
  rfl

private lemma factorial_mul_coeff_orderDerangementNumEGF_rat (r n : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.orderDerangementNumEGF ℚ r) =
      ((∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ) * (r.ascFactorial k : ℤ) * (-1 : ℤ) ^ (n - k) : ℤ) : ℚ) := by
  rw [PowerSeries.orderDerangementNumEGF_def, mul_comm (PowerSeries.evalNegHom _),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [coeff_invOneSubPow_val, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  have hchoose := factorial_mul_inv_factorial_mul_inv_factorial_eq_choose (R := ℚ) hle
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hchoose ⊢
  push_cast
  calc
    (n.factorial : ℚ) * ((r.ascFactorial k : ℚ) * (1 / (k.factorial : ℚ)) *
        ((-1 : ℚ) ^ (n - k) * (1 / ((n - k).factorial : ℚ))))
        = ((n.factorial : ℚ) * (1 / (k.factorial : ℚ)) * (1 / ((n - k).factorial : ℚ))) *
            (r.ascFactorial k : ℚ) * (-1 : ℚ) ^ (n - k) := by ring
    _ = (n.choose k : ℚ) * (r.ascFactorial k : ℚ) * (-1 : ℚ) ^ (n - k) := by rw [hchoose]

/-- Explicit rising-factorial alternating-sum expansion of the derangement number $d_n^{(r)}$ of
order $r$: $d_n^{(r)} = \sum_{k=0}^n \binom{n}{k} r^{\overline{k}} (-1)^{n-k}$. -/
theorem orderDerangementNum_eq_sum (r n : ℕ) :
    orderDerangementNum r n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ) * (r.ascFactorial k : ℤ) * (-1 : ℤ) ^ (n - k) := by
  rw [orderDerangementNum_def, factorial_mul_coeff_orderDerangementNumEGF_rat, Rat.num_intCast]

@[simp, grind =] theorem orderDerangementNum_zero_right (r : ℕ) : orderDerangementNum r 0 = 1 := by
  simp [orderDerangementNum_eq_sum]

@[simp, grind =] theorem orderDerangementNum_zero_left (n : ℕ) :
    orderDerangementNum 0 n = (-1 : ℤ) ^ n := by
  rw [orderDerangementNum_eq_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rcases k with _ | k
    · exact absurd rfl hk0
    · simp [Nat.zero_ascFactorial]
  · simp

/-- At order $r = 1$, `Nat.orderDerangementNum` coincides with the classical derangement number
`numDerangements n`. -/
@[simp, grind =] theorem orderDerangementNum_one (n : ℕ) :
    orderDerangementNum 1 n = (numDerangements n : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  rw [orderDerangementNum_eq_sum, ← factorial_mul_coeff_orderDerangementNumEGF_rat,
    PowerSeries.orderDerangementNumEGF_one, PowerSeries.factorial_mul_coeff_derangementEGF,
    Int.cast_natCast]

end Nat

namespace PowerSeries
open _root_.PowerSeries

/-- Scaling the $n$-th coefficient of `orderDerangementNumEGF R r` by $n!$ yields
`Nat.orderDerangementNum r n` in $R$. -/
theorem factorial_mul_coeff_orderDerangementNumEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) :
    (n.factorial : R) * coeff n (orderDerangementNumEGF R r) =
      (Nat.orderDerangementNum r n : R) := by
  have hmap : orderDerangementNumEGF R r = map (algebraMap ℚ R) (orderDerangementNumEGF ℚ r) :=
    (map_orderDerangementNumEGF (algebraMap ℚ R) r).symm
  rw [hmap, coeff_map, show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp,
    ← map_mul, Nat.factorial_mul_coeff_orderDerangementNumEGF_rat, map_intCast,
    ← Nat.orderDerangementNum_eq_sum]

/-- The $n$-th coefficient of `orderDerangementNumEGF R r` equals $d_n^{(r)} / n!$ in $R$. -/
@[simp, grind =] theorem coeff_orderDerangementNumEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) :
    coeff n (orderDerangementNumEGF R r) =
      (Nat.orderDerangementNum r n : R) * algebraMap ℚ R (1 / n.factorial) := by
  rw [← factorial_mul_coeff_orderDerangementNumEGF r n, mul_right_comm,
    factorial_mul_algebraMap_inv_factorial, one_mul]

/-! ### $r$-derangement polynomials and exponential generating function -/

/-- Formal exponential generating function $\frac{X^r e^{x X}}{(1 - X)^{r+1}}$ of the
$r$-derangement polynomials evaluated at $x \in R$. -/
noncomputable def rDerangementPolyEGF {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    R⟦X⟧ :=
  X ^ r * rescale x (exp R) * (invOneSubPow R (r + 1)).val

/-- Definitional expansion of `PowerSeries.rDerangementPolyEGF`. -/
theorem rDerangementPolyEGF_def {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    rDerangementPolyEGF r x = X ^ r * rescale x (exp R) * (invOneSubPow R (r + 1)).val := rfl

/-- Multiplying `rDerangementPolyEGF r x` by $(1 - X)^{r+1}$ recovers $X^r e^{x X}$. -/
theorem one_sub_X_pow_mul_rDerangementPolyEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) :
    (1 - X) ^ (r + 1) * rDerangementPolyEGF r x = X ^ r * rescale x (exp R) := by
  calc
    (1 - X) ^ (r + 1) * rDerangementPolyEGF r x
        = X ^ r * rescale x (exp R) * ((1 - X) ^ (r + 1) * (invOneSubPow R (r + 1)).val) := by
          rw [rDerangementPolyEGF_def]; ring
    _ = X ^ r * rescale x (exp R) := by rw [one_sub_X_pow_mul_invOneSubPow_val, mul_one]

@[simp] theorem map_rDerangementPolyEGF {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r : ℕ) (x : R) :
    map f (rDerangementPolyEGF r x) = rDerangementPolyEGF r (f x) := by
  rw [rDerangementPolyEGF_def, rDerangementPolyEGF_def, map_mul, map_mul, map_pow, map_X,
    ← rescale_map, map_exp, map_invOneSubPow_val]

end PowerSeries

namespace Polynomial
open _root_.Polynomial

/-- The $r$-derangement polynomial $D_n^{(r)}(X) \in R[X]$, extracted as $n!$ times the $n$-th
coefficient of `PowerSeries.rDerangementPolyEGF r (Polynomial.X : R[X])`. -/
noncomputable def rDerangementPoly (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) : R[X] :=
  n.factorial • PowerSeries.coeff n (PowerSeries.rDerangementPolyEGF r (X : R[X]))

/-- Definitional expansion of `Polynomial.rDerangementPoly`. -/
theorem rDerangementPoly_def (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    rDerangementPoly R r n =
      n.factorial • PowerSeries.coeff n (PowerSeries.rDerangementPolyEGF r (X : R[X])) := rfl

@[simp] theorem map_rDerangementPoly {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r n : ℕ) :
    (rDerangementPoly R r n).map f = rDerangementPoly S r n := by
  rw [rDerangementPoly_def, rDerangementPoly_def, nsmul_eq_mul, nsmul_eq_mul, Polynomial.map_mul,
    Polynomial.map_natCast, ← coe_mapRingHom, ← PowerSeries.coeff_map,
    PowerSeries.map_rDerangementPolyEGF, coe_mapRingHom, map_X]

/-- For $n < r$, the $r$-derangement polynomial $D_n^{(r)}(X)$ vanishes identically. -/
theorem rDerangementPoly_eq_zero_of_lt {R : Type*} [CommRing R] [Algebra ℚ R] {r n : ℕ}
    (h : n < r) : rDerangementPoly R r n = 0 := by
  rw [rDerangementPoly_def, PowerSeries.rDerangementPolyEGF_def, mul_assoc,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt h), smul_zero]

@[simp, grind =] theorem rDerangementPoly_zero_zero {R : Type*} [CommRing R] [Algebra ℚ R] :
    rDerangementPoly R 0 0 = 1 := by
  rw [rDerangementPoly_def, PowerSeries.rDerangementPolyEGF_def, pow_zero, one_mul,
    Nat.factorial_zero, one_smul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_exp,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  simp

end Polynomial

namespace PowerSeries
open _root_.PowerSeries

/-- Scaling the $n$-th coefficient of `rDerangementPolyEGF r x` by $n!$ yields
`(Polynomial.rDerangementPoly R r n).eval x`. -/
theorem factorial_mul_coeff_rDerangementPolyEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    (n.factorial : R) * coeff n (rDerangementPolyEGF r x) =
      (Polynomial.rDerangementPoly R r n).eval x := by
  have heval : rDerangementPolyEGF r x =
      map (Polynomial.evalRingHom x) (rDerangementPolyEGF r (Polynomial.X : R[X])) := by
    rw [map_rDerangementPolyEGF, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  rw [Polynomial.rDerangementPoly_def, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, heval, coeff_map, Polynomial.coe_evalRingHom]

/-- The $n$-th coefficient of `rDerangementPolyEGF r x` equals $D_n^{(r)}(x) / n!$ in $R$. -/
@[simp, grind =] theorem coeff_rDerangementPolyEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    coeff n (rDerangementPolyEGF r x) =
      (Polynomial.rDerangementPoly R r n).eval x * algebraMap ℚ R (1 / n.factorial) := by
  rw [← factorial_mul_coeff_rDerangementPolyEGF r n x, mul_right_comm,
    factorial_mul_algebraMap_inv_factorial, one_mul]

/-! ### Order-$r$ derangement polynomials and explicit rising-factorial expansion -/

/-- Formal exponential generating function $\frac{e^{x X}}{(1 - X)^r}$ of the derangement
polynomials of order $r$ evaluated at $x \in R$. -/
noncomputable def orderDerangementPolyEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) : R⟦X⟧ :=
  rescale x (exp R) * (invOneSubPow R r).val

/-- Definitional expansion of `PowerSeries.orderDerangementPolyEGF`. -/
theorem orderDerangementPolyEGF_def {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    orderDerangementPolyEGF r x = rescale x (exp R) * (invOneSubPow R r).val := rfl

/-- Multiplying `orderDerangementPolyEGF r x` by $(1 - X)^r$ recovers $e^{x X}$. -/
theorem one_sub_X_pow_mul_orderDerangementPolyEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) :
    (1 - X) ^ r * orderDerangementPolyEGF r x = rescale x (exp R) := by
  calc
    (1 - X) ^ r * orderDerangementPolyEGF r x
        = rescale x (exp R) * ((1 - X) ^ r * (invOneSubPow R r).val) := by
          rw [orderDerangementPolyEGF_def]; ring
    _ = rescale x (exp R) := by rw [one_sub_X_pow_mul_invOneSubPow_val, mul_one]

@[simp] theorem orderDerangementPolyEGF_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    orderDerangementPolyEGF r (-1 : R) = orderDerangementNumEGF R r := rfl

/-- Relation between the exponential generating functions of $D_n^{(r)}(x)$ and
$d_n^{(r+1)}(x)$: $\frac{X^r e^{x X}}{(1 - X)^{r+1}} = X^r \cdot \frac{e^{x X}}{(1 - X)^{r+1}}$. -/
theorem rDerangementPolyEGF_eq_X_pow_mul_orderDerangementPolyEGF {R : Type*} [CommRing R]
    [Algebra ℚ R] (r : ℕ) (x : R) :
    rDerangementPolyEGF r x = X ^ r * orderDerangementPolyEGF (r + 1) x := by
  rw [rDerangementPolyEGF_def, orderDerangementPolyEGF_def, mul_assoc]

@[simp] theorem map_orderDerangementPolyEGF {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r : ℕ) (x : R) :
    map f (orderDerangementPolyEGF r x) = orderDerangementPolyEGF r (f x) := by
  rw [orderDerangementPolyEGF_def, orderDerangementPolyEGF_def, map_mul, ← rescale_map, map_exp,
    map_invOneSubPow_val]

end PowerSeries

namespace Polynomial
open _root_.Polynomial

/-- The derangement polynomial $d_n^{(r)}(X) \in R[X]$ of order $r$, extracted as $n!$ times the
$n$-th coefficient of `PowerSeries.orderDerangementPolyEGF r (Polynomial.X : R[X])`. -/
noncomputable def orderDerangementPoly (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) : R[X] :=
  n.factorial • PowerSeries.coeff n (PowerSeries.orderDerangementPolyEGF r (X : R[X]))

/-- Definitional expansion of `Polynomial.orderDerangementPoly`. -/
theorem orderDerangementPoly_def (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    orderDerangementPoly R r n =
      n.factorial • PowerSeries.coeff n (PowerSeries.orderDerangementPolyEGF r (X : R[X])) := rfl

@[simp] theorem map_orderDerangementPoly {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r n : ℕ) :
    (orderDerangementPoly R r n).map f = orderDerangementPoly S r n := by
  rw [orderDerangementPoly_def, orderDerangementPoly_def, nsmul_eq_mul, nsmul_eq_mul,
    Polynomial.map_mul, Polynomial.map_natCast, ← coe_mapRingHom, ← PowerSeries.coeff_map,
    PowerSeries.map_orderDerangementPolyEGF, coe_mapRingHom, map_X]

end Polynomial

namespace PowerSeries
open _root_.PowerSeries

/-- Scaling the $n$-th coefficient of `orderDerangementPolyEGF r x` by $n!$ yields
`(Polynomial.orderDerangementPoly R r n).eval x`. -/
theorem factorial_mul_coeff_orderDerangementPolyEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    (n.factorial : R) * coeff n (orderDerangementPolyEGF r x) =
      (Polynomial.orderDerangementPoly R r n).eval x := by
  have heval : orderDerangementPolyEGF r x =
      map (Polynomial.evalRingHom x) (orderDerangementPolyEGF r (Polynomial.X : R[X])) := by
    rw [map_orderDerangementPolyEGF, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  rw [Polynomial.orderDerangementPoly_def, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, heval, coeff_map, Polynomial.coe_evalRingHom]

/-- The $n$-th coefficient of `orderDerangementPolyEGF r x` equals $d_n^{(r)}(x) / n!$ in $R$. -/
@[simp, grind =] theorem coeff_orderDerangementPolyEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    coeff n (orderDerangementPolyEGF r x) =
      (Polynomial.orderDerangementPoly R r n).eval x * algebraMap ℚ R (1 / n.factorial) := by
  rw [← factorial_mul_coeff_orderDerangementPolyEGF r n x, mul_right_comm,
    factorial_mul_algebraMap_inv_factorial, one_mul]

end PowerSeries

namespace Polynomial
open _root_.Polynomial

/-- Explicit rising-factorial polynomial expansion of the derangement polynomial $d_n^{(r)}(X)$ of
order $r$ over a commutative $\mathbb{Q}$-algebra $R$, deduced by Cauchy multiplication of its
exponential generating function:
$d_n^{(r)}(X) = \sum_{k=0}^n \binom{n}{k} r^{\overline{k}} X^{n-k}$. -/
theorem orderDerangementPoly_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    orderDerangementPoly R r n =
      ∑ k ∈ Finset.range (n + 1), C ((n.choose k * r.ascFactorial k : ℕ) : R) * X ^ (n - k) := by
  rw [orderDerangementPoly_def, nsmul_eq_mul, PowerSeries.orderDerangementPolyEGF_def,
    mul_comm (PowerSeries.rescale _ _), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [coeff_invOneSubPow_val, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hchoose := factorial_mul_inv_factorial_mul_inv_factorial_eq_choose (R := R[X]) hle
  have hcast : C ((n.choose k * r.ascFactorial k : ℕ) : R) =
      (n.choose k : R[X]) * (r.ascFactorial k : R[X]) := by
    rw [Nat.cast_mul, C_mul, C_eq_natCast, C_eq_natCast]
  rw [hcast, ← hchoose]
  ring

/-- Evaluating the derangement polynomial $d_n^{(r)}(X)$ at $x \in R$ yields
$\sum_{k=0}^n \binom{n}{k} r^{\overline{k}} x^{n-k}$. -/
theorem eval_orderDerangementPoly_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    (orderDerangementPoly R r n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (r.ascFactorial k : R) * x ^ (n - k) := by
  rw [orderDerangementPoly_eq_sum, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.cast_mul, mul_assoc]

/-- Evaluating $d_n^{(r)}(X)$ at $x = -1$ recovers the order-$r$ derangement number $d_n^{(r)}$. -/
@[simp, grind =] theorem eval_orderDerangementPoly_neg_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) :
    (orderDerangementPoly R r n).eval (-1) = (Nat.orderDerangementNum r n : R) := by
  rw [← PowerSeries.factorial_mul_coeff_orderDerangementPolyEGF r n (-1 : R),
    PowerSeries.orderDerangementPolyEGF_neg_one,
    PowerSeries.factorial_mul_coeff_orderDerangementNumEGF]

@[simp, grind =] theorem orderDerangementPoly_zero {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    orderDerangementPoly R r 0 = 1 := by
  simp [orderDerangementPoly_eq_sum]

@[simp, grind =] theorem orderDerangementPoly_zero_left {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) : orderDerangementPoly R 0 n = X ^ n := by
  rw [orderDerangementPoly_eq_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rcases k with _ | k
    · exact absurd rfl hk0
    · simp [Nat.zero_ascFactorial]
  · simp

@[simp, grind =] theorem eval_orderDerangementPoly_zero_right {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) : (orderDerangementPoly R r n).eval 0 = (r.ascFactorial n : R) := by
  rw [eval_orderDerangementPoly_eq_sum, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hk) hkn
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  · simp

@[simp, grind =] theorem coeff_orderDerangementPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n k : ℕ) :
    (orderDerangementPoly R r n).coeff k =
      if k ≤ n then ((n.choose k * r.ascFactorial (n - k) : ℕ) : R) else 0 := by
  rw [orderDerangementPoly_eq_sum, ← lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply]
  split_ifs with hkn
  · rw [Finset.sum_eq_single (n - k)]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left (Nat.sub_sub_self hkn).symm, mul_one,
        Nat.choose_symm hkn]
    · intro j hj hjne
      have hjle : j ≤ n := Finset.mem_range_succ_iff.mp hj
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range_succ_iff.mpr (Nat.sub_le n k)) hmem
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ n := Finset.mem_range_succ_iff.mp hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- For all $r, n \in \mathbb{N}$, the order-$r$ derangement polynomial $d_n^{(r)}(X)$ is monic. -/
theorem monic_orderDerangementPoly {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    (orderDerangementPoly R r n).Monic := by
  have hdeg : (orderDerangementPoly R r n).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_orderDerangementPoly, ite_eq_right (not_le_of_gt hk)]
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    have hcoeff : (orderDerangementPoly R r n).coeff n = 1 := by simp [coeff_orderDerangementPoly]
    have hdeg_eq : (orderDerangementPoly R r n).natDegree = n :=
      le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
    rw [Monic, leadingCoeff, hdeg_eq, hcoeff]

/-- Over a nontrivial commutative $\mathbb{Q}$-algebra $R$, $d_n^{(r)}(X)$ has degree $n$. -/
theorem natDegree_orderDerangementPoly {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (r n : ℕ) : (orderDerangementPoly R r n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by simp [coeff_orderDerangementPoly])
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_orderDerangementPoly, ite_eq_right (not_le_of_gt hk)]

end Polynomial

/-! ### Cyclic derangement numbers and colored-permutation enumeration -/

namespace PowerSeries
open _root_.PowerSeries

/-- Formal exponential generating function $\frac{e^{-X}}{1 - r X}$ of the cyclic derangement
numbers $d_{n, r}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def cyclicDerangementEGF (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) : R⟦X⟧ :=
  evalNegHom (exp R) * rescale (r : R) (invOneSubPow R 1).val

/-- Definitional expansion of `PowerSeries.cyclicDerangementEGF`. -/
theorem cyclicDerangementEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    cyclicDerangementEGF R r = evalNegHom (exp R) * rescale (r : R) (invOneSubPow R 1).val := rfl

/-- Multiplying `cyclicDerangementEGF R r` by $1 - r X$ recovers $e^{-X}$. -/
theorem one_sub_C_mul_X_mul_cyclicDerangementEGF {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    (1 - C (r : R) * X) * cyclicDerangementEGF R r = evalNegHom (exp R) := by
  calc
    (1 - C (r : R) * X) * cyclicDerangementEGF R r
        = evalNegHom (exp R) *
            ((1 - C (r : R) * X) ^ 1 * rescale (r : R) (invOneSubPow R 1).val) := by
          rw [cyclicDerangementEGF_def]; ring
    _ = evalNegHom (exp R) := by rw [one_sub_C_mul_X_pow_mul_rescale_invOneSubPow_val, mul_one]

@[simp] theorem cyclicDerangementEGF_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    cyclicDerangementEGF R 1 = derangementEGF R := by
  simp [cyclicDerangementEGF_def, derangementEGF_def]

@[simp] theorem map_cyclicDerangementEGF {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r : ℕ) :
    map f (cyclicDerangementEGF R r) = cyclicDerangementEGF S r := by
  rw [cyclicDerangementEGF_def, cyclicDerangementEGF_def, map_mul, map_evalNegHom, map_exp,
    ← rescale_map, map_natCast, map_invOneSubPow_val]

end PowerSeries

namespace Nat
open _root_.Nat

/-- The cyclic derangement number $d_{n, r} \in \mathbb{Z}$, extracted as the coefficient of
$\frac{X^n}{n!}$ in `PowerSeries.cyclicDerangementEGF ℚ r`. -/
noncomputable def cyclicDerangementNum (r n : ℕ) : ℤ :=
  ((n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.cyclicDerangementEGF ℚ r)).num

/-- Definitional expansion of `Nat.cyclicDerangementNum`. -/
theorem cyclicDerangementNum_def (r n : ℕ) :
    cyclicDerangementNum r n =
      ((n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.cyclicDerangementEGF ℚ r)).num := rfl

private lemma factorial_mul_coeff_cyclicDerangementEGF_rat (r n : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.cyclicDerangementEGF ℚ r) =
      ((∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ) * (k.factorial : ℤ) * (r : ℤ) ^ k * (-1 : ℤ) ^ (n - k) : ℤ) : ℚ) := by
  rw [PowerSeries.cyclicDerangementEGF_def, mul_comm (PowerSeries.evalNegHom _),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [PowerSeries.coeff_rescale, coeff_invOneSubPow_val, Nat.one_ascFactorial,
    PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hchoose := factorial_mul_inv_factorial_mul_inv_factorial_eq_choose (R := ℚ) hle
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hchoose ⊢
  push_cast
  calc
    (n.factorial : ℚ) * ((r : ℚ) ^ k * ((k.factorial : ℚ) * (1 / (k.factorial : ℚ))) *
        ((-1 : ℚ) ^ (n - k) * (1 / ((n - k).factorial : ℚ))))
        = ((n.factorial : ℚ) * (1 / (k.factorial : ℚ)) * (1 / ((n - k).factorial : ℚ))) *
            (k.factorial : ℚ) * (r : ℚ) ^ k * (-1 : ℚ) ^ (n - k) := by ring
    _ = (n.choose k : ℚ) * (k.factorial : ℚ) * (r : ℚ) ^ k * (-1 : ℚ) ^ (n - k) := by
          rw [hchoose]

/-- Explicit alternating-sum formula for the cyclic derangement number:
$d_{n, r} = \sum_{k=0}^n \binom{n}{k} k! r^k (-1)^{n-k}$. -/
theorem cyclicDerangementNum_eq_sum (r n : ℕ) :
    cyclicDerangementNum r n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ) * (k.factorial : ℤ) * (r : ℤ) ^ k * (-1 : ℤ) ^ (n - k) := by
  rw [cyclicDerangementNum_def, factorial_mul_coeff_cyclicDerangementEGF_rat, Rat.num_intCast]

@[simp, grind =] theorem cyclicDerangementNum_zero_right (r : ℕ) :
    cyclicDerangementNum r 0 = 1 := by
  simp [cyclicDerangementNum_eq_sum]

@[simp, grind =] theorem cyclicDerangementNum_zero_left (n : ℕ) :
    cyclicDerangementNum 0 n = (-1 : ℤ) ^ n := by
  rw [cyclicDerangementNum_eq_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [zero_pow hk0]
  · simp

/-- At $r = 1$, `Nat.cyclicDerangementNum` coincides with the classical derangement number
`numDerangements n`. -/
@[simp, grind =] theorem cyclicDerangementNum_one (n : ℕ) :
    cyclicDerangementNum 1 n = (numDerangements n : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  rw [cyclicDerangementNum_eq_sum, ← factorial_mul_coeff_cyclicDerangementEGF_rat,
    PowerSeries.cyclicDerangementEGF_one, PowerSeries.factorial_mul_coeff_derangementEGF,
    Int.cast_natCast]

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (B : Finset α) :
    ∑ s ∈ B.powerset, (-1 : ℤ) ^ s.card = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction with
  | empty => simp
  | insert a B ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
      rcases Finset.mem_image.mp hs₂ with ⟨t, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hs₁ (Finset.mem_insert_self a t)))]
    rw [Finset.sum_image (fun s₁ hs₁ s₂ hs₂ h ↦ by
      have ha₁ : a ∉ s₁ := fun hmem ↦ ha (Finset.mem_powerset.mp hs₁ hmem)
      have ha₂ : a ∉ s₂ := fun hmem ↦ ha (Finset.mem_powerset.mp hs₂ hmem)
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (Finset.erase · a) h)]
    have hneg : ∑ s ∈ B.powerset, (-1 : ℤ) ^ (insert a s).card =
        -∑ s ∈ B.powerset, (-1 : ℤ) ^ s.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have has : a ∉ s := fun hmem ↦ ha (Finset.mem_powerset.mp hs hmem)
      rw [Finset.card_insert_of_notMem has, pow_succ]; ring
    rw [hneg, add_neg_cancel, ite_eq_right (Finset.insert_ne_empty a B)]

private def extendConstEquiv {n r : ℕ} (s : Finset (Fin n)) (x₀ : Fin r) :
    ({i : Fin n // i ∉ s} → Fin r) ≃ {c : Fin n → Fin r // ∀ i ∈ s, c i = x₀} where
  toFun f := ⟨fun i ↦ if hi : i ∈ s then x₀ else f ⟨i, hi⟩, fun _ hi ↦ dite_eq_left hi⟩
  invFun c i := c.1 i.1
  left_inv f := funext fun i ↦ dite_eq_right i.2
  right_inv c := Subtype.ext <| funext fun i ↦ by
    dsimp only; split_ifs with hi
    · exact (c.2 i hi).symm
    · rfl

private lemma card_coloredPerm_fixing_subset {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin r) ↦
      ∀ i ∈ s, p.1 i = i ∧ p.2 i = ⟨0, hr⟩).card =
        (n - s.card).factorial * r ^ (n - s.card) := by
  rw [← Fintype.card_subtype]
  have hsplit :
      {p : Equiv.Perm (Fin n) × (Fin n → Fin r) // ∀ i ∈ s, p.1 i = i ∧ p.2 i = ⟨0, hr⟩} ≃
        {σ : Equiv.Perm (Fin n) // ∀ i : Fin n, ¬(i ∉ s) → σ i = i} ×
          {c : Fin n → Fin r // ∀ i ∈ s, c i = ⟨0, hr⟩} :=
    { toFun := fun p ↦ ⟨⟨p.1.1, fun i hi ↦ (p.2 i (not_not.mp hi)).1⟩,
        ⟨p.1.2, fun i hi ↦ (p.2 i hi).2⟩⟩
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), fun i hi ↦ ⟨q.1.2 i (not_not.mpr hi), q.2.2 i hi⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcompl : Fintype.card {i : Fin n // i ∉ s} = n - s.card := by
    rw [Fintype.card_of_subtype sᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl, Fintype.card_fin]
  rw [Fintype.card_congr hsplit, Fintype.card_prod,
    Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (· ∉ s)).symm,
    Fintype.card_congr (extendConstEquiv s ⟨0, hr⟩).symm,
    Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, hcompl]

/-- Combinatorial enumeration of cyclic derangements: for $r \ge 1$, the cyclic derangement number
$d_{n, r}$ equals the number of $r$-colored permutations $(\sigma, c) \in \mathfrak{S}_n \times
(\mathrm{Fin}\ n \to \mathrm{Fin}\ r)$ having no fixed point of color $0$. -/
theorem cyclicDerangementNum_eq_card_filter_coloredDerangements {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    cyclicDerangementNum r n =
      ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin r) ↦
        ∀ i : Fin n, ¬(p.1 i = i ∧ p.2 i = ⟨0, hr⟩)).card : ℤ) := by
  let badSet (p : Equiv.Perm (Fin n) × (Fin n → Fin r)) : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ p.1 i = i ∧ p.2 i = ⟨0, hr⟩
  have hcard :
      ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin r) ↦
        ∀ i : Fin n, ¬(p.1 i = i ∧ p.2 i = ⟨0, hr⟩)).card : ℤ) =
      ∑ p : Equiv.Perm (Fin n) × (Fin n → Fin r), ∑ s ∈ (badSet p).powerset, (-1 : ℤ) ^ s.card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_powerset_neg_one_pow_card]
    have hemp : badSet p = ∅ ↔ ∀ i : Fin n, ¬(p.1 i = i ∧ p.2 i = ⟨0, hr⟩) := by
      simp [badSet, Finset.eq_empty_iff_forall_notMem]
    by_cases hp : ∀ i : Fin n, ¬(p.1 i = i ∧ p.2 i = ⟨0, hr⟩)
    · rw [ite_eq_left hp, ite_eq_left (hemp.mpr hp), Nat.cast_one]
    · rw [ite_eq_right hp, ite_eq_right (mt hemp.mp hp), Nat.cast_zero]
  have hswap :
      (∑ p : Equiv.Perm (Fin n) × (Fin n → Fin r),
        ∑ s ∈ (badSet p).powerset, (-1 : ℤ) ^ s.card) =
      ∑ s : Finset (Fin n), (-1 : ℤ) ^ s.card *
        ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin r) ↦
          ∀ i ∈ s, p.1 i = i ∧ p.2 i = ⟨0, hr⟩).card : ℤ) := by
    have hmem : ∀ (p : Equiv.Perm (Fin n) × (Fin n → Fin r)) (s : Finset (Fin n)),
        s ∈ (badSet p).powerset ↔ ∀ i ∈ s, p.1 i = i ∧ p.2 i = ⟨0, hr⟩ := by
      intro p s; simp [badSet, Finset.subset_iff]
    calc
      (∑ p : Equiv.Perm (Fin n) × (Fin n → Fin r),
          ∑ s ∈ (badSet p).powerset, (-1 : ℤ) ^ s.card)
          = ∑ p : Equiv.Perm (Fin n) × (Fin n → Fin r),
              ∑ s : Finset (Fin n),
                if s ∈ (badSet p).powerset then (-1 : ℤ) ^ s.card else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_filter]; congr 1; ext s; simp
      _ = ∑ s : Finset (Fin n),
            ∑ p : Equiv.Perm (Fin n) × (Fin n → Fin r),
              if s ∈ (badSet p).powerset then (-1 : ℤ) ^ s.card else 0 := Finset.sum_comm
      _ = ∑ s : Finset (Fin n), (-1 : ℤ) ^ s.card *
            ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin r) ↦
              ∀ i ∈ s, p.1 i = i ∧ p.2 i = ⟨0, hr⟩).card : ℤ) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp_rw [hmem]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard, hswap]
  have hgroup :
      (∑ s : Finset (Fin n), (-1 : ℤ) ^ s.card *
        ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin r) ↦
          ∀ i ∈ s, p.1 i = i ∧ p.2 i = ⟨0, hr⟩).card : ℤ)) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℤ) * ((n - j).factorial : ℤ) * (r : ℤ) ^ (n - j) * (-1 : ℤ) ^ j := by
    have huniv : (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.univ : Finset (Fin n)).powerset := by ext s; simp
    rw [huniv, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (-1 : ℤ) ^ s.card *
          ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Fin r) ↦
            ∀ i ∈ s, p.1 i = i ∧ p.2 i = ⟨0, hr⟩).card : ℤ) =
        ((n - j).factorial : ℤ) * (r : ℤ) ^ (n - j) * (-1 : ℤ) ^ j := by
      intro s hs
      rw [card_coloredPerm_fixing_subset hr s, (Finset.mem_powersetCard.mp hs).2]
      push_cast; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hgroup, ← Finset.sum_range_reflect, cyclicDerangementNum_eq_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hle, Nat.choose_symm hle]

/-- Set-cardinality form of the combinatorial enumeration of cyclic derangements for $r \ge 1$. -/
theorem cyclicDerangementNum_eq_natCard_coloredDerangements {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    cyclicDerangementNum r n =
      (Nat.card {p : Equiv.Perm (Fin n) × (Fin n → Fin r) |
        ∀ i : Fin n, ¬(p.1 i = i ∧ p.2 i = ⟨0, hr⟩)} : ℤ) := by
  rw [cyclicDerangementNum_eq_card_filter_coloredDerangements hr n]
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rfl

/-- For $r \ge 1$, every cyclic derangement number $d_{n, r}$ is nonnegative. -/
theorem cyclicDerangementNum_nonneg {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    0 ≤ cyclicDerangementNum r n := by
  rw [cyclicDerangementNum_eq_card_filter_coloredDerangements hr n]; positivity

end Nat

namespace PowerSeries
open _root_.PowerSeries

/-- Scaling the $n$-th coefficient of `cyclicDerangementEGF R r` by $n!$ yields
`Nat.cyclicDerangementNum r n` in $R$. -/
theorem factorial_mul_coeff_cyclicDerangementEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) :
    (n.factorial : R) * coeff n (cyclicDerangementEGF R r) =
      (Nat.cyclicDerangementNum r n : R) := by
  have hmap : cyclicDerangementEGF R r = map (algebraMap ℚ R) (cyclicDerangementEGF ℚ r) :=
    (map_cyclicDerangementEGF (algebraMap ℚ R) r).symm
  rw [hmap, coeff_map, show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp,
    ← map_mul, Nat.factorial_mul_coeff_cyclicDerangementEGF_rat, map_intCast,
    ← Nat.cyclicDerangementNum_eq_sum]

/-- The $n$-th coefficient of `cyclicDerangementEGF R r` equals $d_{n, r} / n!$ in $R$. -/
@[simp, grind =] theorem coeff_cyclicDerangementEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) :
    coeff n (cyclicDerangementEGF R r) =
      (Nat.cyclicDerangementNum r n : R) * algebraMap ℚ R (1 / n.factorial) := by
  rw [← factorial_mul_coeff_cyclicDerangementEGF r n, mul_right_comm,
    factorial_mul_algebraMap_inv_factorial, one_mul]

/-! ### Generalized derangement polynomials of order $r$ -/

/-- Formal exponential generating function $\frac{e^X}{(1 - x X)^r}$ of the generalized derangement
polynomials $\mathbb{D}_n^{(r)}(x)$ of order $r$ evaluated at $x \in R$. -/
noncomputable def genDerangementEGF {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    R⟦X⟧ :=
  exp R * rescale x (invOneSubPow R r).val

/-- Definitional expansion of `PowerSeries.genDerangementEGF`. -/
theorem genDerangementEGF_def {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    genDerangementEGF r x = exp R * rescale x (invOneSubPow R r).val := rfl

/-- Multiplying `genDerangementEGF r x` by $(1 - x X)^r$ recovers $e^X$. -/
theorem one_sub_C_mul_X_pow_mul_genDerangementEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (x : R) :
    (1 - C x * X) ^ r * genDerangementEGF r x = exp R := by
  calc
    (1 - C x * X) ^ r * genDerangementEGF r x
        = exp R * ((1 - C x * X) ^ r * rescale x (invOneSubPow R r).val) := by
          rw [genDerangementEGF_def]; ring
    _ = exp R := by rw [one_sub_C_mul_X_pow_mul_rescale_invOneSubPow_val, mul_one]

@[simp] theorem genDerangementEGF_zero_left {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    genDerangementEGF 0 x = exp R := by
  simp [genDerangementEGF_def, invOneSubPow_zero]

@[simp] theorem genDerangementEGF_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    genDerangementEGF r (0 : R) = exp R := by
  rw [genDerangementEGF_def, rescale_zero_apply]
  rcases r with _ | d
  · simp [invOneSubPow_zero]
  · simp [invOneSubPow_val_succ_eq_mk_add_choose, ← coeff_zero_eq_constantCoeff_apply]

@[simp] theorem map_genDerangementEGF {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r : ℕ) (x : R) :
    map f (genDerangementEGF r x) = genDerangementEGF r (f x) := by
  rw [genDerangementEGF_def, genDerangementEGF_def, map_mul, map_exp, ← rescale_map,
    map_invOneSubPow_val]

end PowerSeries

namespace Polynomial
open _root_.Polynomial

/-- The generalized derangement polynomial $\mathbb{D}_n^{(r)}(X) \in R[X]$ of order $r$, defined
as $n!$ times the $n$-th coefficient of
`PowerSeries.genDerangementEGF r (Polynomial.X : R[X])`. -/
noncomputable def genDerangementPoly (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) : R[X] :=
  n.factorial • PowerSeries.coeff n (PowerSeries.genDerangementEGF r (X : R[X]))

/-- Definitional expansion of `Polynomial.genDerangementPoly`. -/
theorem genDerangementPoly_def (R : Type*) [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    genDerangementPoly R r n =
      n.factorial • PowerSeries.coeff n (PowerSeries.genDerangementEGF r (X : R[X])) := rfl

@[simp] theorem map_genDerangementPoly {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (r n : ℕ) :
    (genDerangementPoly R r n).map f = genDerangementPoly S r n := by
  rw [genDerangementPoly_def, genDerangementPoly_def, nsmul_eq_mul, nsmul_eq_mul,
    Polynomial.map_mul, Polynomial.map_natCast, ← coe_mapRingHom, ← PowerSeries.coeff_map,
    PowerSeries.map_genDerangementEGF, coe_mapRingHom, map_X]

end Polynomial

namespace PowerSeries
open _root_.PowerSeries

/-- Scaling the $n$-th coefficient of `genDerangementEGF r x` by $n!$ yields
`(Polynomial.genDerangementPoly R r n).eval x`. -/
theorem factorial_mul_coeff_genDerangementEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    (n.factorial : R) * coeff n (genDerangementEGF r x) =
      (Polynomial.genDerangementPoly R r n).eval x := by
  have heval : genDerangementEGF r x =
      map (Polynomial.evalRingHom x) (genDerangementEGF r (Polynomial.X : R[X])) := by
    rw [map_genDerangementEGF, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  rw [Polynomial.genDerangementPoly_def, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, heval, coeff_map, Polynomial.coe_evalRingHom]

/-- The $n$-th coefficient of `genDerangementEGF r x` equals $\mathbb{D}_n^{(r)}(x) / n!$ in $R$. -/
@[simp, grind =] theorem coeff_genDerangementEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    coeff n (genDerangementEGF r x) =
      (Polynomial.genDerangementPoly R r n).eval x * algebraMap ℚ R (1 / n.factorial) := by
  rw [← factorial_mul_coeff_genDerangementEGF r n x, mul_right_comm,
    factorial_mul_algebraMap_inv_factorial, one_mul]

end PowerSeries

namespace Polynomial
open _root_.Polynomial

/-- Explicit rising-factorial polynomial expansion of the generalized derangement polynomial
$\mathbb{D}_n^{(r)}(X)$ of order $r$ over a commutative $\mathbb{Q}$-algebra $R$, deduced by Cauchy
multiplication of its exponential generating function:
$\mathbb{D}_n^{(r)}(X) = \sum_{k=0}^n \binom{n}{k} r^{\overline{k}} X^k$. -/
theorem genDerangementPoly_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R] (r n : ℕ) :
    genDerangementPoly R r n =
      ∑ k ∈ Finset.range (n + 1), C ((n.choose k * r.ascFactorial k : ℕ) : R) * X ^ k := by
  rw [genDerangementPoly_def, nsmul_eq_mul, PowerSeries.genDerangementEGF_def,
    mul_comm (PowerSeries.exp _), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [PowerSeries.coeff_rescale, coeff_invOneSubPow_val, PowerSeries.coeff_exp]
  have hchoose := factorial_mul_inv_factorial_mul_inv_factorial_eq_choose (R := R[X]) hle
  have hcast : C ((n.choose k * r.ascFactorial k : ℕ) : R) =
      (n.choose k : R[X]) * (r.ascFactorial k : R[X]) := by
    rw [Nat.cast_mul, C_mul, C_eq_natCast, C_eq_natCast]
  rw [hcast, ← hchoose]
  ring

/-- Evaluating the generalized derangement polynomial $\mathbb{D}_n^{(r)}(X)$ at $x \in R$ yields
$\sum_{k=0}^n \binom{n}{k} r^{\overline{k}} x^k$. -/
theorem eval_genDerangementPoly_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (x : R) :
    (genDerangementPoly R r n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (r.ascFactorial k : R) * x ^ k := by
  rw [genDerangementPoly_eq_sum, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.cast_mul, mul_assoc]

@[simp, grind =] theorem genDerangementPoly_zero {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    genDerangementPoly R r 0 = 1 := by
  simp [genDerangementPoly_eq_sum]

@[simp, grind =] theorem genDerangementPoly_zero_left {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) : genDerangementPoly R 0 n = 1 := by
  rw [genDerangementPoly_eq_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rcases k with _ | k
    · exact absurd rfl hk0
    · simp [Nat.zero_ascFactorial]
  · simp

@[simp, grind =] theorem eval_genDerangementPoly_zero_right {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) : (genDerangementPoly R r n).eval 0 = 1 := by
  rw [← PowerSeries.factorial_mul_coeff_genDerangementEGF r n (0 : R),
    PowerSeries.genDerangementEGF_zero_right, PowerSeries.coeff_exp,
    factorial_mul_algebraMap_inv_factorial]

@[simp, grind =] theorem coeff_genDerangementPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n k : ℕ) :
    (genDerangementPoly R r n).coeff k =
      if k ≤ n then ((n.choose k * r.ascFactorial k : ℕ) : R) else 0 := by
  rw [genDerangementPoly_eq_sum, ← lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro j _ hjk
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hjk.symm, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range_succ_iff.mpr hkn) hmem
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ n := Finset.mem_range_succ_iff.mp hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Over a nontrivial commutative $\mathbb{Q}$-algebra $R$, for $r \ge 1$, the generalized
derangement polynomial $\mathbb{D}_n^{(r)}(X)$ has degree $n$. -/
theorem natDegree_genDerangementPoly {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : (genDerangementPoly R r n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_genDerangementPoly, ite_eq_right (not_le_of_gt hk)]
  · rw [coeff_genDerangementPoly, ite_eq_left le_rfl, Nat.choose_self, one_mul]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hpos : 0 < (d + 1).ascFactorial n := Nat.ascFactorial_pos d n
    intro hzero
    have h1 : (1 : R) = 0 := by
      have hcast : (((d + 1).ascFactorial n : ℕ) : R) *
          algebraMap ℚ R (1 / ((d + 1).ascFactorial n : ℚ)) = 1 := by
        have hq : (((d + 1).ascFactorial n : ℕ) : ℚ) *
            (1 / (((d + 1).ascFactorial n : ℕ) : ℚ)) = 1 :=
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hpos.ne')
        simpa using congrArg (algebraMap ℚ R) hq
      rw [hzero, zero_mul] at hcast
      exact hcast.symm
    exact one_ne_zero h1

end Polynomial

/-! ### Sequence Hankel matrices -/

namespace Matrix
open _root_.Matrix

/-- The $m \times m$ Hankel matrix $(a_{i+j})_{0 \le i, j < m}$ associated with a sequence
$a : \mathbb{N} \to R$. For $m = n + 1$, this is the Hankel matrix of order $n + 1$ with indices
ranging from $0$ to $n$. -/
def seqHankelMatrix {R : Type*} (a : ℕ → R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ a ((i : ℕ) + (j : ℕ))

/-- Definitional expansion of `Matrix.seqHankelMatrix`. -/
theorem seqHankelMatrix_def {R : Type*} (a : ℕ → R) (m : ℕ) :
    seqHankelMatrix a m = Matrix.of fun i j : Fin m ↦ a ((i : ℕ) + (j : ℕ)) := rfl

@[simp, grind =] theorem seqHankelMatrix_apply {R : Type*} (a : ℕ → R) (m : ℕ) (i j : Fin m) :
    seqHankelMatrix a m i j = a ((i : ℕ) + (j : ℕ)) := rfl

@[simp] theorem transpose_seqHankelMatrix {R : Type*} (a : ℕ → R) (m : ℕ) :
    (seqHankelMatrix a m)ᵀ = seqHankelMatrix a m := by
  ext i j; simp [add_comm]

/-- Every sequence Hankel matrix `seqHankelMatrix a m` is symmetric. -/
theorem isSymm_seqHankelMatrix {R : Type*} (a : ℕ → R) (m : ℕ) :
    (seqHankelMatrix a m).IsSymm :=
  transpose_seqHankelMatrix a m

/-- Applying a function $f : R \to S$ entrywise to `seqHankelMatrix a m` yields
`seqHankelMatrix (f ∘ a) m`. -/
theorem map_seqHankelMatrix {R S : Type*} (f : R → S) (a : ℕ → R) (m : ℕ) :
    (seqHankelMatrix a m).map f = seqHankelMatrix (f ∘ a) m := by
  ext i j; simp

/-- Scaling every term of $a : \mathbb{N} \to R$ by $c$ scales `seqHankelMatrix a m` by $c$. -/
theorem smul_seqHankelMatrix {M R : Type*} [SMul M R] (c : M) (a : ℕ → R) (m : ℕ) :
    seqHankelMatrix (fun k ↦ c • a k) m = c • seqHankelMatrix a m := by
  ext i j; simp

end Matrix

end Papers.arxiv_2402_16160
