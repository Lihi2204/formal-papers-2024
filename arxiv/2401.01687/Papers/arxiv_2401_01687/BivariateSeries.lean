module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walaa Asakly and Noor Kezil,
   "Counting symmetric and non-symmetric peaks in a set partition", arXiv:2401.01687 (v1),
   https://arxiv.org/abs/2401.01687. Original paper copyright (c) 2024 Walaa Asakly and
   Noor Kezil, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.StirlingCongruence
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-!
# Bivariate Formal Power Series Calculus, Stirling Series, and Matrix Inverses

Foundational generating-function infrastructure for `arXiv:2401.01687v1` (Walaa Asakly and Noor
Kezil, *Counting symmetric and non-symmetric peaks in a set partition*):

- **Bivariate operators on `(Polynomial R)⟦X⟧`**: indeterminate `qVar R` ($q$), specialization
  `evalQOne` ($q = 1$), and $R$-linear partial derivative `partialDerivQAtOne`
  ($\frac{\partial}{\partial q}\big|_{q = 1}$) with Leibniz, power, finite-product, quotient, and
  combinatorial-statistic extraction identities.
- **Stirling column generating series**: `stirlingSecondSeries R k`, rational product
  $X^k \prod_{j = 1}^k (1 - j X)^{-1}$ over commutative rings (`invOfUnit`) and fields (`⁻¹`), and
  convolution extraction `[X^n] S_k(X) X^3 (1 - m X)⁻¹`.
- **Formal matrix geometric inverse**: `matrixGeomSeries` providing the two-sided inverse
  $(1 - A)^{-1} = \sum_{m \ge 0} A^m$ for matrices of formal power series with zero constant term.
-/

@[expose] public section

namespace Papers.arxiv_2401_01687

open Finset PowerSeries

private lemma eq_of_mul_eq_one_left {A : Type*} [CommRing A] {u x y : A}
    (hx : u * x = 1) (hy : u * y = 1) : x = y := by
  rw [← one_mul x, ← hy, mul_comm u y, mul_assoc, hx, mul_one]

/-- Formal multiplicative inverse of `1 : A⟦X⟧` is `1`. -/
@[simp] theorem invOfUnit_one_one {A : Type*} [CommRing A] :
    invOfUnit (1 : A⟦X⟧) 1 = 1 := by
  simpa using invOfUnit_mul (1 : A⟦X⟧) 1 (by simp)

private lemma smul_eq_C_mul_ps {A : Type*} [CommRing A] (r : A) (φ : A⟦X⟧) :
    r • φ = C r * φ := by
  ext n
  simp [coeff_C_mul]

/-- Ring homomorphisms commute with `PowerSeries.invOfUnit φ 1` whenever `constantCoeff φ = 1`. -/
theorem map_invOfUnit_one {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) {φ : S⟦X⟧}
    (hφ : constantCoeff φ = 1) : map f (invOfUnit φ 1) = invOfUnit (map f φ) 1 := by
  have hx : map f φ * map f (invOfUnit φ 1) = 1 := by
    rw [← map_mul, mul_invOfUnit φ 1 (by simpa using hφ), map_one]
  refine eq_of_mul_eq_one_left hx (mul_invOfUnit (map f φ) 1 ?_)
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, hφ, map_one,
    Units.val_one]

/-! ### 1. Bivariate formal power series operators in `(Polynomial R)⟦X⟧` -/

section BivariateOperators
variable (R : Type*) [CommRing R]

/-- Peak-marking indeterminate $q \in (R[q])\llbracket X \rrbracket$ (`C Polynomial.X`). -/
noncomputable def qVar : (Polynomial R)⟦X⟧ := C Polynomial.X

/-- Definitional unfolding of `qVar`. -/
theorem qVar_def : qVar R = C Polynomial.X := rfl

@[simp, grind =] theorem coeff_qVar (n : ℕ) :
    coeff n (qVar R) = if n = 0 then Polynomial.X else 0 := by
  rw [qVar_def, coeff_C]

@[simp, grind =] theorem constantCoeff_qVar : constantCoeff (qVar R) = Polynomial.X := by
  rw [qVar_def, constantCoeff_C]

variable {R}

/-- Specialization ring homomorphism $(R[q])\llbracket X \rrbracket \to R\llbracket X \rrbracket$
substituting $q = 1$. -/
noncomputable def evalQOne : (Polynomial R)⟦X⟧ →+* R⟦X⟧ := map (Polynomial.evalRingHom 1)

/-- Definitional unfolding of `evalQOne`. -/
theorem evalQOne_def :
    (evalQOne : (Polynomial R)⟦X⟧ →+* R⟦X⟧) = map (Polynomial.evalRingHom 1) := rfl

@[simp, grind =] theorem coeff_evalQOne (n : ℕ) (F : (Polynomial R)⟦X⟧) :
    coeff n (evalQOne F) = (coeff n F).eval 1 := by
  rw [evalQOne_def, coeff_map, Polynomial.coe_evalRingHom]

@[simp, grind =] theorem constantCoeff_evalQOne (F : (Polynomial R)⟦X⟧) :
    constantCoeff (evalQOne F) = (constantCoeff F).eval 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_evalQOne, coeff_zero_eq_constantCoeff]

@[simp, grind =] theorem evalQOne_X : evalQOne (X : (Polynomial R)⟦X⟧) = X := by
  rw [evalQOne_def, map_X]

@[simp, grind =] theorem evalQOne_C (p : Polynomial R) : evalQOne (C p) = C (p.eval 1) := by
  rw [evalQOne_def, map_C, Polynomial.coe_evalRingHom]

@[simp, grind =] theorem evalQOne_qVar : evalQOne (qVar R) = 1 := by
  rw [qVar_def, evalQOne_C, Polynomial.eval_X, map_one]

@[simp, grind =] theorem evalQOne_invOfUnit {φ : (Polynomial R)⟦X⟧} (hφ : constantCoeff φ = 1) :
    evalQOne (invOfUnit φ 1) = invOfUnit (evalQOne φ) 1 := by
  rw [evalQOne_def]
  exact map_invOfUnit_one (Polynomial.evalRingHom 1) hφ

/-- The $R$-linear partial derivative operator
$\frac{\partial}{\partial q} F(X, q)\big|_{q = 1} \in R\llbracket X \rrbracket$. -/
noncomputable def partialDerivQAtOne : (Polynomial R)⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun F := mk fun n ↦ (Polynomial.derivative (coeff n F)).eval 1
  map_add' F G := by
    ext n
    simp [Polynomial.eval_add]
  map_smul' r F := by
    ext n
    simp [Polynomial.eval_smul]

/-- Definitional unfolding of `partialDerivQAtOne`. -/
theorem partialDerivQAtOne_def (F : (Polynomial R)⟦X⟧) :
    partialDerivQAtOne F = mk fun n ↦ (Polynomial.derivative (coeff n F)).eval 1 := rfl

@[simp, grind =] theorem coeff_partialDerivQAtOne (n : ℕ) (F : (Polynomial R)⟦X⟧) :
    coeff n (partialDerivQAtOne F) = (Polynomial.derivative (coeff n F)).eval 1 := by
  rw [partialDerivQAtOne_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_partialDerivQAtOne (F : (Polynomial R)⟦X⟧) :
    constantCoeff (partialDerivQAtOne F) = (Polynomial.derivative (constantCoeff F)).eval 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_partialDerivQAtOne, coeff_zero_eq_constantCoeff]

/-- `partialDerivQAtOne` maps `0` to `0`. -/
theorem partialDerivQAtOne_zero : partialDerivQAtOne (0 : (Polynomial R)⟦X⟧) = 0 :=
  map_zero partialDerivQAtOne

/-- `partialDerivQAtOne` preserves addition. -/
theorem partialDerivQAtOne_add (F G : (Polynomial R)⟦X⟧) :
    partialDerivQAtOne (F + G) = partialDerivQAtOne F + partialDerivQAtOne G :=
  map_add partialDerivQAtOne F G

/-- `partialDerivQAtOne` preserves subtraction. -/
theorem partialDerivQAtOne_sub (F G : (Polynomial R)⟦X⟧) :
    partialDerivQAtOne (F - G) = partialDerivQAtOne F - partialDerivQAtOne G :=
  map_sub partialDerivQAtOne F G

@[simp, grind =] theorem partialDerivQAtOne_one :
    partialDerivQAtOne (1 : (Polynomial R)⟦X⟧) = 0 := by
  ext n
  rw [coeff_partialDerivQAtOne, coeff_one]
  split_ifs
  · simp
  · simp

@[simp, grind =] theorem partialDerivQAtOne_natCast (m : ℕ) :
    partialDerivQAtOne (m : (Polynomial R)⟦X⟧) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, map_add, ih, partialDerivQAtOne_one, add_zero]

@[simp] theorem partialDerivQAtOne_ofNat (m : ℕ) [m.AtLeastTwo] :
    partialDerivQAtOne (ofNat(m) : (Polynomial R)⟦X⟧) = 0 := partialDerivQAtOne_natCast m

@[simp, grind =] theorem partialDerivQAtOne_C (p : Polynomial R) :
    partialDerivQAtOne (C p) = C ((Polynomial.derivative p).eval 1) := by
  ext n
  rw [coeff_partialDerivQAtOne, coeff_C, coeff_C]
  split_ifs
  · simp
  · simp

/-- Constant scalar series in $R$ have zero $q$-derivative at $q = 1$. -/
theorem partialDerivQAtOne_C_C (r : R) : partialDerivQAtOne (C (Polynomial.C r)) = 0 := by simp

/-- Natural-number constant series `C ↑m` have zero $q$-derivative at $q = 1$. -/
theorem partialDerivQAtOne_C_natCast (m : ℕ) :
    partialDerivQAtOne (C (m : Polynomial R)) = 0 := by simp

@[simp, grind =] theorem partialDerivQAtOne_X :
    partialDerivQAtOne (X : (Polynomial R)⟦X⟧) = 0 := by
  ext n
  rw [coeff_partialDerivQAtOne, coeff_X]
  split_ifs
  · simp
  · simp

@[simp, grind =] theorem partialDerivQAtOne_qVar : partialDerivQAtOne (qVar R) = 1 := by
  rw [qVar_def, partialDerivQAtOne_C, Polynomial.derivative_X, Polynomial.eval_one, map_one]

private lemma eval_one_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial R) :
    (∑ i ∈ s, f i).eval 1 = ∑ i ∈ s, (f i).eval 1 := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

/-- Product (Leibniz) rule at $q = 1$ for `partialDerivQAtOne`. -/
theorem partialDerivQAtOne_mul (F G : (Polynomial R)⟦X⟧) :
    partialDerivQAtOne (F * G) =
      partialDerivQAtOne F * evalQOne G + evalQOne F * partialDerivQAtOne G := by
  ext n
  simp only [coeff_partialDerivQAtOne, coeff_mul, map_sum, Polynomial.derivative_mul,
    eval_one_sum, Polynomial.eval_add, Polynomial.eval_mul, map_add, coeff_evalQOne,
    sum_add_distrib]

/-- Power rule at $q = 1$ for `partialDerivQAtOne`. -/
theorem partialDerivQAtOne_pow (F : (Polynomial R)⟦X⟧) (m : ℕ) :
    partialDerivQAtOne (F ^ m) = (m : R) • (evalQOne F ^ (m - 1) * partialDerivQAtOne F) := by
  simp_rw [smul_eq_C_mul_ps]
  induction m with
  | zero => simp
  | succ m ih =>
    cases m
    · simp
    · rw [pow_succ, partialDerivQAtOne_mul, ih, evalQOne.map_pow]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
      ring

/-- Finite-product Leibniz rule at $q = 1$ in erased-factor form. -/
theorem partialDerivQAtOne_prod_erase {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → (Polynomial R)⟦X⟧) :
    partialDerivQAtOne (∏ i ∈ s, F i) =
      ∑ m ∈ s, partialDerivQAtOne (F m) * ∏ j ∈ s.erase m, evalQOne (F j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, partialDerivQAtOne_mul, map_prod, ih, mul_sum, sum_insert ha,
      erase_insert ha]
    congr 1
    refine sum_congr rfl fun m hm ↦ ?_
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hm ha).symm,
      prod_insert fun h ↦ ha (mem_of_mem_erase h)]
    ring

/-- Finite-product Leibniz rule at $q = 1$ when every factor has constant term $1$ at $q = 1$. -/
theorem partialDerivQAtOne_prod {ι : Type*} (s : Finset ι) (F : ι → (Polynomial R)⟦X⟧)
    (hF : ∀ i ∈ s, constantCoeff (evalQOne (F i)) = 1) :
    partialDerivQAtOne (∏ i ∈ s, F i) = (∏ j ∈ s, evalQOne (F j)) *
      ∑ m ∈ s, partialDerivQAtOne (F m) * invOfUnit (evalQOne (F m)) 1 := by
  classical
  rw [partialDerivQAtOne_prod_erase, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm1 : constantCoeff (evalQOne (F m)) = (1 : Rˣ) := by simpa using hF m hm
  rw [← mul_prod_erase s (fun j ↦ evalQOne (F j)) hm]
  calc partialDerivQAtOne (F m) * ∏ j ∈ s.erase m, evalQOne (F j)
      = (evalQOne (F m) * invOfUnit (evalQOne (F m)) 1) *
          partialDerivQAtOne (F m) * ∏ j ∈ s.erase m, evalQOne (F j) := by
        rw [mul_invOfUnit _ 1 hm1, one_mul]
    _ = evalQOne (F m) * (∏ j ∈ s.erase m, evalQOne (F j)) *
          (partialDerivQAtOne (F m) * invOfUnit (evalQOne (F m)) 1) := by ring

/-- Specialization of `partialDerivQAtOne_prod` when every factor evaluates to `1` at $q = 1$. -/
theorem partialDerivQAtOne_prod_of_evalQOne_eq_one {ι : Type*} (s : Finset ι)
    (F : ι → (Polynomial R)⟦X⟧) (hF : ∀ i ∈ s, evalQOne (F i) = 1) :
    partialDerivQAtOne (∏ i ∈ s, F i) = ∑ m ∈ s, partialDerivQAtOne (F m) := by
  classical
  rw [partialDerivQAtOne_prod_erase]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [prod_eq_one fun j hj ↦ hF j (mem_of_mem_erase hj), mul_one]

/-- Quotient rule at $q = 1$ for `N * invOfUnit D 1` when `constantCoeff D = 1`. -/
theorem partialDerivQAtOne_mul_invOfUnit (N D : (Polynomial R)⟦X⟧) (hD : constantCoeff D = 1) :
    partialDerivQAtOne (N * invOfUnit D 1) =
      (partialDerivQAtOne N * evalQOne D - evalQOne N * partialDerivQAtOne D) *
        invOfUnit (evalQOne D) 1 * invOfUnit (evalQOne D) 1 := by
  have hDunit : constantCoeff D = (1 : (Polynomial R)ˣ) := by simpa using hD
  have hinv : evalQOne D * invOfUnit (evalQOne D) 1 = 1 := mul_invOfUnit _ 1 (by simp [hD])
  have hdiff := congrArg partialDerivQAtOne
    (show (N * invOfUnit D 1) * D = N by rw [mul_assoc, invOfUnit_mul D 1 hDunit, mul_one])
  rw [partialDerivQAtOne_mul, evalQOne.map_mul, evalQOne_invOfUnit hD] at hdiff
  calc partialDerivQAtOne (N * invOfUnit D 1)
      = (partialDerivQAtOne (N * invOfUnit D 1) * evalQOne D) * invOfUnit (evalQOne D) 1 := by
        rw [mul_assoc, hinv, mul_one]
    _ = (partialDerivQAtOne N * (evalQOne D * invOfUnit (evalQOne D) 1) -
          evalQOne N * invOfUnit (evalQOne D) 1 * partialDerivQAtOne D) *
          invOfUnit (evalQOne D) 1 := by rw [eq_sub_of_add_eq hdiff, hinv, mul_one]
    _ = (partialDerivQAtOne N * evalQOne D - evalQOne N * partialDerivQAtOne D) *
          invOfUnit (evalQOne D) 1 * invOfUnit (evalQOne D) 1 := by ring

/-- Evaluating $F(X, q) = \sum_{n \ge 0} (\sum_{x \in S_n} q^{\mathrm{stat}(x)}) X^n$ at $q = 1$. -/
theorem coeff_evalQOne_mk_sum_X_pow {β : ℕ → Type*} (S : ∀ n, Finset (β n))
    (stat : ∀ n, β n → ℕ) (n : ℕ) :
    coeff n (evalQOne (mk fun m ↦ ∑ x ∈ S m, (Polynomial.X : Polynomial R) ^ stat m x)) =
      (#(S n) : R) := by
  rw [coeff_evalQOne, coeff_mk, eval_one_sum]
  simp

/-- Differentiating $F(X, q) = \sum_{n \ge 0} (\sum_{x \in S_n} q^{\mathrm{stat}(x)}) X^n$ at
$q = 1$ extracts $\sum_{x \in S_n} \mathrm{stat}(x)$. -/
theorem coeff_partialDerivQAtOne_mk_sum_X_pow {β : ℕ → Type*} (S : ∀ n, Finset (β n))
    (stat : ∀ n, β n → ℕ) (n : ℕ) :
    coeff n
      (partialDerivQAtOne (mk fun m ↦ ∑ x ∈ S m, (Polynomial.X : Polynomial R) ^ stat m x)) =
      ((∑ x ∈ S n, stat n x : ℕ) : R) := by
  rw [coeff_partialDerivQAtOne, coeff_mk, map_sum, eval_one_sum, Nat.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]

end BivariateOperators

/-! ### 2. Ordinary generating series of Stirling numbers of the second kind -/

section StirlingSeries
variable (R : Type*) [CommRing R]

/-- Formal geometric series `(1 - C a * X)⁻¹ = ∑_{n ≥ 0} a^n X^n` over `R`. -/
theorem invOfUnit_one_sub_C_mul_X (a : R) :
    invOfUnit (1 - C a * X) 1 = mk fun n ↦ a ^ n := by
  refine eq_of_mul_eq_one_left (mul_invOfUnit _ 1 (by simp)) ?_
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mk, coeff_mk, pow_succ', sub_self]
    simp

@[simp, grind =] theorem coeff_invOfUnit_one_sub_C_mul_X (a : R) (n : ℕ) :
    coeff n (invOfUnit (1 - C a * X) 1) = a ^ n := by
  rw [invOfUnit_one_sub_C_mul_X, coeff_mk]

/-- Coefficient formula `[X^n] (1 - a X)⁻² = (n + 1) a^n`. -/
theorem coeff_invOfUnit_one_sub_C_mul_X_sq (a : R) (n : ℕ) :
    coeff n (invOfUnit (1 - C a * X) 1 ^ 2) = ((n + 1 : ℕ) : R) * a ^ n := by
  rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ i ∈ range (n + 1),
      coeff i (invOfUnit (1 - C a * X) 1) * coeff (n - i) (invOfUnit (1 - C a * X) 1) = a ^ n :=
    fun i hi ↦ by
      rw [coeff_invOfUnit_one_sub_C_mul_X, coeff_invOfUnit_one_sub_C_mul_X, ← pow_add,
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]

/-- Ordinary generating series $\sum_{n = 0}^{\infty} S_{n, k} X^n \in R\llbracket X \rrbracket$ of
Stirling numbers of the second kind. -/
noncomputable def stirlingSecondSeries (k : ℕ) : R⟦X⟧ := mk fun n ↦ (n.stirlingSecond k : R)

/-- Definitional unfolding of `stirlingSecondSeries`. -/
theorem stirlingSecondSeries_def (k : ℕ) :
    stirlingSecondSeries R k = mk fun n ↦ (n.stirlingSecond k : R) := rfl

@[simp, grind =] theorem coeff_stirlingSecondSeries (k n : ℕ) :
    coeff n (stirlingSecondSeries R k) = (n.stirlingSecond k : R) := by
  rw [stirlingSecondSeries_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_stirlingSecondSeries (k : ℕ) :
    constantCoeff (stirlingSecondSeries R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingSecondSeries]
  cases k
  · simp
  · simp

@[simp, grind =] theorem stirlingSecondSeries_zero : stirlingSecondSeries R 0 = 1 := by
  ext n
  cases n
  · simp
  · simp

/-- Shift relation $\sum_{n \ge 0} S_{n, k} X^n = X^k \sum_{t \ge 0} S_{k + t, k} X^t$. -/
theorem stirlingSecondSeries_eq_X_pow_mul_colSeries (k : ℕ) :
    stirlingSecondSeries R k = X ^ k * Nat.stirlingSecondColSeries R k := by
  ext n
  rw [coeff_stirlingSecondSeries, coeff_X_pow_mul']
  split_ifs with hkn
  · rw [Nat.coeff_stirlingSecondColSeries, Nat.add_sub_of_le hkn]
  · rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge hkn), Nat.cast_zero]

/-- Rational product $\sum_{n \ge 0} S_{n, k} X^n = X^k \prod_{j = 1}^k (1 - j X)^{-1}$ over `R`. -/
theorem stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit (k : ℕ) :
    stirlingSecondSeries R k = X ^ k * ∏ j ∈ Icc 1 k, invOfUnit (1 - C (j : R) * X) 1 := by
  rw [stirlingSecondSeries_eq_X_pow_mul_colSeries]
  congr 1
  have hcol : (∏ j ∈ Icc 1 k, (1 - C (j : R) * X)) * Nat.stirlingSecondColSeries R k = 1 := by
    rw [show (∏ j ∈ Icc 1 k, (1 - C (j : R) * X)) = ∏ j ∈ Icc 1 k, (1 - (j : R) • (X : R⟦X⟧)) from
      prod_congr rfl fun j _ ↦ by rw [smul_eq_C_mul_ps]]
    exact Nat.prod_one_sub_mul_stirlingSecondColSeries R k
  refine eq_of_mul_eq_one_left hcol ?_
  rw [← prod_mul_distrib]
  exact prod_eq_one fun j _ ↦ mul_invOfUnit _ 1 (by simp)

/-- Combined-denominator identity $\sum_{n \ge 0} S_{n,k} X^n = X^k (\prod_{j=1}^k (1-jX))^{-1}$. -/
theorem stirlingSecondSeries_eq_X_pow_mul_invOfUnit_prod (k : ℕ) :
    stirlingSecondSeries R k = X ^ k * invOfUnit (∏ j ∈ Icc 1 k, (1 - C (j : R) * X)) 1 := by
  rw [stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit]
  congr 1
  refine eq_of_mul_eq_one_left ?_ (mul_invOfUnit _ 1 (by rw [map_prod]; simp))
  rw [← prod_mul_distrib]
  exact prod_eq_one fun j _ ↦ mul_invOfUnit _ 1 (by simp)

/-- Coefficient extraction for `X * stirlingSecondSeries R k`. -/
theorem coeff_X_mul_stirlingSecondSeries (k n : ℕ) :
    coeff n (X * stirlingSecondSeries R k) =
      if n = 0 then 0 else ((n - 1).stirlingSecond k : R) := by
  cases n
  · simp
  · simp

/-- Convolution extraction $[X^n] (\sum_{r \ge 0} S_{r, k} X^r) \frac{X^3}{1 - m X}
= \sum_{i = 3}^{n - k} m^{i - 3} S_{n - i, k}$ for all `k m n : ℕ`. -/
theorem coeff_stirlingSecondSeries_mul_X_cube_mul_invOfUnit (k m n : ℕ) :
    coeff n (stirlingSecondSeries R k * (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1)) =
      ∑ i ∈ Icc 3 (n - k), ((m ^ (i - 3) * (n - i).stirlingSecond k : ℕ) : R) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_range_reflect]
  have hsub : ∀ i ∈ range (n + 1),
      coeff (n + 1 - 1 - i) (stirlingSecondSeries R k) *
          coeff (n - (n + 1 - 1 - i)) (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1) =
        if 3 ≤ i then ((m ^ (i - 3) * (n - i).stirlingSecond k : ℕ) : R) else 0 := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega,
      coeff_stirlingSecondSeries, coeff_X_pow_mul']
    split_ifs with hi3
    · rw [coeff_invOfUnit_one_sub_C_mul_X]
      push_cast
      ring
    · simp
  rw [sum_congr rfl hsub, ← sum_subset (s₁ := Icc 3 (n - k)) (s₂ := range (n + 1))
    (fun i hi ↦ by rw [mem_Icc] at hi; rw [mem_range]; omega) (fun i hi hni ↦ by
      split_ifs with hi3
      · rw [mem_range] at hi
        rw [mem_Icc, not_and_or] at hni
        rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n - i < k), mul_zero, Nat.cast_zero]
      · rfl)]
  refine sum_congr rfl fun i hi ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd (mem_Icc.mp hi).1 h

end StirlingSeries

section StirlingSeriesField
variable (K : Type*) [Field K]

/-- Field specialization $\sum_{n \ge 0} S_{n, k} X^n = X^k \prod_{j = 1}^k (1 - j X)^{-1}$. -/
theorem stirlingSecondSeries_eq_X_pow_mul_prod_inv (k : ℕ) :
    stirlingSecondSeries K k = X ^ k * ∏ j ∈ Icc 1 k, (1 - C (j : K) * X)⁻¹ := by
  rw [stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit]
  congr 1
  exact prod_congr rfl fun j _ ↦ invOfUnit_eq' _ 1 (by simp)

/-- Combined-denominator field specialization
$\sum_{n \ge 0} S_{n, k} X^n = X^k (\prod_{j = 1}^k (1 - j X))^{-1}$. -/
theorem stirlingSecondSeries_eq_X_pow_mul_inv_prod (k : ℕ) :
    stirlingSecondSeries K k = X ^ k * (∏ j ∈ Icc 1 k, (1 - C (j : K) * X))⁻¹ := by
  rw [stirlingSecondSeries_eq_X_pow_mul_invOfUnit_prod]
  congr 1
  exact invOfUnit_eq' _ 1 (by rw [map_prod]; simp)

end StirlingSeriesField

/-! ### 3. Formal power series matrix geometric inverse -/

section MatrixGeomSeries
variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Formal geometric series $\sum_{m = 0}^{\infty} A^m \in \mathrm{Matrix}(\iota, \iota,
S\llbracket X \rrbracket)$, defined coefficientwise by $\sum_{m = 0}^n [X^n]((A^m)_{i, j})$. -/
noncomputable def matrixGeomSeries (A : Matrix ι ι S⟦X⟧) : Matrix ι ι S⟦X⟧ :=
  Matrix.of fun i j ↦ mk fun n ↦ ∑ m ∈ range (n + 1), coeff n ((A ^ m) i j)

/-- Definitional unfolding of `matrixGeomSeries`. -/
theorem matrixGeomSeries_def (A : Matrix ι ι S⟦X⟧) :
    matrixGeomSeries A =
      Matrix.of fun i j ↦ mk fun n ↦ ∑ m ∈ range (n + 1), coeff n ((A ^ m) i j) := rfl

@[simp, grind =] theorem coeff_matrixGeomSeries_apply (A : Matrix ι ι S⟦X⟧) (i j : ι) (n : ℕ) :
    coeff n (matrixGeomSeries A i j) = ∑ m ∈ range (n + 1), coeff n ((A ^ m) i j) := by
  rw [matrixGeomSeries_def, Matrix.of_apply, coeff_mk]

/-- Vanishing `[X^k]((A^m)_{i, j}) = 0` for `k < m` when `constantCoeff (A i j) = 0`. -/
theorem coeff_matrix_pow_eq_zero_of_lt {A : Matrix ι ι S⟦X⟧}
    (hA : ∀ i j, constantCoeff (A i j) = 0) {m k : ℕ} (hkm : k < m) (i j : ι) :
    coeff k ((A ^ m) i j) = 0 := by
  induction m generalizing k i j with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, map_sum]
    refine sum_eq_zero fun l _ ↦ ?_
    rw [coeff_mul]
    refine sum_eq_zero fun uv huv ↦ ?_
    have hsum : uv.1 + uv.2 = k := mem_antidiagonal.mp huv
    rcases Nat.eq_zero_or_pos uv.2 with huv2 | huv2
    · rw [huv2, coeff_zero_eq_constantCoeff, hA l j, mul_zero]
    · rw [ih (by omega : uv.1 < m) i l, zero_mul]

private lemma coeff_matrixGeomSeries_eq_sum_range_of_le {A : Matrix ι ι S⟦X⟧}
    (hA : ∀ i j, constantCoeff (A i j) = 0) {k N : ℕ} (hkN : k ≤ N) (i j : ι) :
    coeff k (matrixGeomSeries A i j) = coeff k ((∑ m ∈ range (N + 1), A ^ m) i j) := by
  rw [coeff_matrixGeomSeries_apply, Matrix.sum_apply, map_sum]
  refine sum_subset (range_mono (Nat.succ_le_succ hkN)) fun m hm hmk ↦ ?_
  rw [mem_range] at hm hmk
  exact coeff_matrix_pow_eq_zero_of_lt hA (by omega) i j

private lemma one_sub_mul_geom_sum_matrix (B : Matrix ι ι S⟦X⟧) (N : ℕ) :
    (1 - B) * (∑ m ∈ range N, B ^ m) = 1 - B ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
    abel

private lemma geom_sum_mul_one_sub_matrix (B : Matrix ι ι S⟦X⟧) (N : ℕ) :
    (∑ m ∈ range N, B ^ m) * (1 - B) = 1 - B ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ]
    abel

/-- Left inverse identity `(1 - A) * matrixGeomSeries A = 1` when `constantCoeff (A i j) = 0`. -/
theorem one_sub_mul_matrixGeomSeries {A : Matrix ι ι S⟦X⟧}
    (hA : ∀ i j, constantCoeff (A i j) = 0) : (1 - A) * matrixGeomSeries A = 1 := by
  ext i j n
  have htrunc : coeff n (((1 - A) * matrixGeomSeries A) i j) =
      coeff n (((1 - A) * ∑ m ∈ range (n + 1), A ^ m) i j) := by
    simp only [Matrix.mul_apply, map_sum, coeff_mul]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ huv ↦ by
      rw [coeff_matrixGeomSeries_eq_sum_range_of_le hA
        (Nat.le_of_add_left_le (mem_antidiagonal.mp huv).le)]
  rw [htrunc, one_sub_mul_geom_sum_matrix, Matrix.sub_apply, map_sub,
    coeff_matrix_pow_eq_zero_of_lt hA (Nat.lt_succ_self n) i j, sub_zero]

/-- Right inverse identity `matrixGeomSeries A * (1 - A) = 1` when `constantCoeff (A i j) = 0`. -/
theorem matrixGeomSeries_mul_one_sub {A : Matrix ι ι S⟦X⟧}
    (hA : ∀ i j, constantCoeff (A i j) = 0) : matrixGeomSeries A * (1 - A) = 1 := by
  ext i j n
  have htrunc : coeff n ((matrixGeomSeries A * (1 - A)) i j) =
      coeff n (((∑ m ∈ range (n + 1), A ^ m) * (1 - A)) i j) := by
    simp only [Matrix.mul_apply, map_sum, coeff_mul]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ huv ↦ by
      rw [coeff_matrixGeomSeries_eq_sum_range_of_le hA
        (Nat.le_of_add_right_le (mem_antidiagonal.mp huv).le)]
  rw [htrunc, geom_sum_mul_one_sub_matrix, Matrix.sub_apply, map_sub,
    coeff_matrix_pow_eq_zero_of_lt hA (Nat.lt_succ_self n) i j, sub_zero]

end MatrixGeomSeries

end Papers.arxiv_2401_01687
