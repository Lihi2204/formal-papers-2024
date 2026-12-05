module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11915.Hensel
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Lecerf's Linear System and Effective Factorization Criterion (`arXiv:2402.11915` §4)

This module formalizes Lecerf's linear systems $D_{\mathbf{z}, \sigma}$ and
$D_{\mathbf{a}, \sigma}$ (`defn:system`, `main.tex:416-460`), the degree bound on their
coefficients (`lem:degree-bound`, `main.tex:429-447`), and Lecerf's characterization of their
solution spaces (`thm:lecerf`, `main.tex:474-482`) unconditionally under standard Lean axioms.

## Main definitions

* `derivX`: formal $x$-derivative on $A[[x]][y]$.
* `xyCoeff`: extracts $\mathrm{coeff}(h, x^j y^k) \in A$ from $h \in A[[x]][y]$.
* `gFactor`, `gCofactor`: ray-specialized factors $g_i = y - \lambda_i(\mathbf{z}x)$ and cofactors
  $\hat{g}_i = \prod_{j \ne i} g_j$ in $\mathbb{K}[\mathbf{z}][[x]][y]$.
* `lecerfEntryPoly`, `IsLecerfSolZ`, `IsLecerfSolSpec`, `indicatorVec`: the linear systems
  $D_{\mathbf{z}, \sigma}$ and $D_{\mathbf{a}, \sigma}$ and indicator vectors $\delta_S$.

## Main results

* `lem_degree_bound` (`lem:degree-bound`, `main.tex:429-447`): degree bounds $j$ and $j + 1$ in
  $\mathbf{z}$ for the coefficients of $\hat{g}_i \partial_y g_i$ and $\hat{g}_i \partial_x g_i$.
* `thm_lecerf_spec` (`thm:lecerf` Item 2, `main.tex:479-481`): basis characterization of the
  solution space of $D_{\mathbf{a}, \sigma}$.
* `thm_lecerf_generic` (`thm:lecerf` Item 1, `main.tex:478`): basis characterization of the
  solution space of $D_{\mathbf{z}, \sigma}$.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 1. Formal `x`-Derivative and Coefficient Extraction on `A[[x]][y]` -/

/-- Formal $x$-derivative on $A[[x]][y]$, acting coefficientwise by `PowerSeries.derivative`. -/
@[expose] noncomputable def derivX {A : Type*} [CommRing A] (h : Polynomial (PowerSeries A)) :
    Polynomial (PowerSeries A) :=
  let _ := Classical.decEq (PowerSeries A)
  ∑ k ∈ h.support, Polynomial.monomial k (PowerSeries.derivative (h.coeff k))

/-- Coefficient of $x^j y^k$ in $h \in A[[x]][y]$ (`main.tex:413`). -/
@[expose] noncomputable def xyCoeff {A : Type*} [Semiring A] (h : Polynomial (PowerSeries A))
    (j k : ℕ) : A :=
  PowerSeries.coeff j (h.coeff k)

/-- Explicit coefficient formula for `xyCoeff h j k`. -/
theorem xyCoeff_eq_coeff {A : Type*} [Semiring A] (h : Polynomial (PowerSeries A)) (j k : ℕ) :
    xyCoeff h j k = PowerSeries.coeff j (h.coeff k) := rfl

/-- The $k$-th $y$-coefficient of `derivX h` is the $x$-derivative of `h.coeff k`. -/
theorem coeff_derivX {A : Type*} [CommRing A] (h : Polynomial (PowerSeries A)) (k : ℕ) :
    (derivX h).coeff k = PowerSeries.derivative (h.coeff k) := by
  classical
  dsimp [derivX]
  rw [show (∑ m ∈ h.support, Polynomial.monomial m (PowerSeries.derivative (h.coeff m))).coeff k =
      ∑ m ∈ h.support, (Polynomial.monomial m (PowerSeries.derivative (h.coeff m))).coeff k from
        map_sum (Polynomial.lcoeff (PowerSeries A) k) _ _]
  by_cases hk : k ∈ h.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; rw [Polynomial.coeff_monomial]; simp [hmk]
    · intro h'; exact absurd hk h'
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Polynomial.coeff_monomial]
    have hne : m ≠ k := fun h' ↦ hk (h' ▸ hm)
    simp [hne]

private lemma poly_ext {A : Type*} [Semiring A] {p q : Polynomial A}
    (h : ∀ k, p.coeff k = q.coeff k) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

/-- `derivX` preserves zero. -/
@[simp] theorem derivX_zero {A : Type*} [CommRing A] :
    derivX (0 : Polynomial (PowerSeries A)) = 0 := by
  refine poly_ext fun k ↦ ?_; simp [coeff_derivX]

/-- `derivX` preserves one. -/
@[simp] theorem derivX_one {A : Type*} [CommRing A] :
    derivX (1 : Polynomial (PowerSeries A)) = 0 := by
  refine poly_ext fun k ↦ ?_
  rw [coeff_derivX, Polynomial.coeff_one, Polynomial.coeff_zero]; split_ifs <;> simp

/-- `derivX` is additive. -/
@[simp] theorem derivX_add {A : Type*} [CommRing A] (p q : Polynomial (PowerSeries A)) :
    derivX (p + q) = derivX p + derivX q := by
  refine poly_ext fun k ↦ ?_; simp [coeff_derivX, map_add]

/-- `derivX` preserves negation. -/
@[simp] theorem derivX_neg {A : Type*} [CommRing A] (p : Polynomial (PowerSeries A)) :
    derivX (-p) = -derivX p := by
  refine poly_ext fun k ↦ ?_; simp [coeff_derivX, map_neg]

/-- `derivX` preserves subtraction. -/
@[simp] theorem derivX_sub {A : Type*} [CommRing A] (p q : Polynomial (PowerSeries A)) :
    derivX (p - q) = derivX p - derivX q := by
  refine poly_ext fun k ↦ ?_; simp [coeff_derivX, map_sub]

/-- `derivX` on a $y$-constant polynomial `C s` is `C (PowerSeries.derivative s)`. -/
@[simp] theorem derivX_C {A : Type*} [CommRing A] (s : PowerSeries A) :
    derivX (Polynomial.C s) = Polynomial.C (PowerSeries.derivative s) := by
  refine poly_ext fun k ↦ ?_
  rw [coeff_derivX, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

/-- `derivX` on `Polynomial.X` (the variable $y$) is `0`. -/
@[simp] theorem derivX_X {A : Type*} [CommRing A] :
    derivX (Polynomial.X : Polynomial (PowerSeries A)) = 0 := by
  refine poly_ext fun k ↦ ?_
  rw [coeff_derivX, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

/-- Leibniz rule for `derivX`. -/
theorem derivX_mul {A : Type*} [CommRing A] (p q : Polynomial (PowerSeries A)) :
    derivX (p * q) = derivX p * q + p * derivX q := by
  classical
  refine poly_ext fun k ↦ ?_
  rw [coeff_derivX, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [coeff_derivX, coeff_derivX, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    mul_comm (q.coeff ij.2)]
  ring

/-- `derivX` commutes with `Polynomial.derivative` (the $y$-derivative). -/
theorem derivX_derivative {A : Type*} [CommRing A] (p : Polynomial (PowerSeries A)) :
    derivX p.derivative = (derivX p).derivative := by
  refine poly_ext fun k ↦ ?_
  rw [coeff_derivX, Polynomial.coeff_derivative, Polynomial.coeff_derivative, coeff_derivX,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show PowerSeries.derivative ((k : PowerSeries A) + 1) = 0 from by
      rw [show ((k : PowerSeries A) + 1) = PowerSeries.C ((k : A) + 1) by simp,
        PowerSeries.derivative_C],
    mul_zero, zero_add, mul_comm]

/-- `derivX` commutes with `Finset.sum`. -/
theorem derivX_sum {A ι : Type*} [CommRing A] (s : Finset ι)
    (f : ι → Polynomial (PowerSeries A)) :
    derivX (∑ i ∈ s, f i) = ∑ i ∈ s, derivX (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, derivX_add, ih]

/-- Product rule for `derivX` over a `Finset`. -/
theorem derivX_prod {A ι : Type*} [CommRing A] [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial (PowerSeries A)) :
    derivX (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * derivX (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, derivX_mul, ih, Finset.sum_insert hi, Finset.erase_insert hi,
      Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert (by simp [hi])]
      ring

/-- Coefficientwise ring maps commute with `PowerSeries.derivative`. -/
theorem map_powerSeries_derivative {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (s : PowerSeries A) :
    PowerSeries.map φ (PowerSeries.derivative s) =
      PowerSeries.derivative (PowerSeries.map φ s) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    PowerSeries.coeff_map, map_mul, map_add, map_natCast, map_one]

/-- Coefficientwise ring maps commute with `derivX`. -/
theorem map_derivX {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (p : Polynomial (PowerSeries A)) :
    (derivX p).map (PowerSeries.map φ) = derivX (p.map (PowerSeries.map φ)) := by
  refine poly_ext fun k ↦ ?_
  rw [Polynomial.coeff_map, coeff_derivX, coeff_derivX, Polynomial.coeff_map,
    map_powerSeries_derivative]

/-- `xyCoeff` of a sum is the sum of `xyCoeff`. -/
theorem xyCoeff_sum {A ι : Type*} [Semiring A] (s : Finset ι)
    (f : ι → Polynomial (PowerSeries A)) (j k : ℕ) :
    xyCoeff (∑ i ∈ s, f i) j k = ∑ i ∈ s, xyCoeff (f i) j k := by
  rw [xyCoeff, show (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k from
    map_sum (Polynomial.lcoeff _ k) _ _, map_sum]
  rfl

/-- `xyCoeff` of a product is a double antidiagonal sum (`main.tex:441-444`). -/
theorem xyCoeff_mul {A : Type*} [Semiring A] (p q : Polynomial (PowerSeries A)) (j k : ℕ) :
    xyCoeff (p * q) j k =
      ∑ ab ∈ Finset.antidiagonal k, ∑ cd ∈ Finset.antidiagonal j,
        xyCoeff p cd.1 ab.1 * xyCoeff q cd.2 ab.2 := by
  simp only [xyCoeff, Polynomial.coeff_mul, map_sum, PowerSeries.coeff_mul]

/-- `xyCoeff` of `derivX p` at `(j, k)` is `(j + 1) * xyCoeff p (j + 1) k`. -/
theorem xyCoeff_derivX {A : Type*} [CommRing A] (p : Polynomial (PowerSeries A)) (j k : ℕ) :
    xyCoeff (derivX p) j k = xyCoeff p (j + 1) k * ((j : A) + 1) := by
  simp only [xyCoeff, coeff_derivX, PowerSeries.coeff_derivative]

/-- `xyCoeff` of `p.derivative` at `(j, k)` is `xyCoeff p j (k + 1) * (k + 1)`. -/
theorem xyCoeff_derivative {A : Type*} [CommRing A] (p : Polynomial (PowerSeries A)) (j k : ℕ) :
    xyCoeff p.derivative j k = xyCoeff p j (k + 1) * ((k : A) + 1) := by
  simp only [xyCoeff, Polynomial.coeff_derivative]
  rw [show ((k : PowerSeries A) + 1) = PowerSeries.C ((k : A) + 1) by simp,
    mul_comm, PowerSeries.coeff_C_mul, mul_comm]

/-! ### 2. Lecerf's Linear System $D_{\mathbf{z}, \sigma}$ and `lem_degree_bound` -/

/-- The ray-specialized linear factor $g_i = y - \lambda_i(z_1 x, \dots, z_n x)$ in
$\mathbb{K}[\mathbf{z}][[x]][y]$ (`main.tex:411`). -/
@[expose] noncomputable def gFactor {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (i : Fin d) :
    Polynomial (PowerSeries (MvPolynomial (Fin n) K)) :=
  Polynomial.X - Polynomial.C (substRay (lam i))

/-- Explicit linear-factor formula for `gFactor lam i`. -/
theorem gFactor_eq_X_sub_C {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (i : Fin d) :
    gFactor lam i = Polynomial.X - Polynomial.C (substRay (lam i)) := rfl

/-- The cofactor $\hat{g}_i = \prod_{j \ne i} g_j$ in $\mathbb{K}[\mathbf{z}][[x]][y]$
(`main.tex:411`). -/
@[expose] noncomputable def gCofactor {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (i : Fin d) :
    Polynomial (PowerSeries (MvPolynomial (Fin n) K)) :=
  ∏ j ∈ Finset.univ.erase i, gFactor lam j

/-- Explicit product formula for `gCofactor lam i`. -/
theorem gCofactor_eq_prod {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (i : Fin d) :
    gCofactor lam i = ∏ j ∈ Finset.univ.erase i, gFactor lam j := rfl

/-- The $y$-derivative of $g_i = y - \lambda_i(\mathbf{z}x)$ is $1$. -/
@[simp] theorem derivative_gFactor {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (i : Fin d) :
    (gFactor lam i).derivative = 1 := by
  simp [gFactor]

/-- Index type for the equations of Lecerf's linear system $D_{\mathbf{z}, \sigma}$
(`defn:system`, `main.tex:416-426`). Left indices correspond to the $\partial_y$ equations
($k \le d - 1, d \le j + k \le \sigma - 1$) and right indices correspond to the $\partial_x$
equations ($k \le d - 1, j \le \sigma - 2, d \le j + k \le \sigma - 1$). -/
abbrev LecerfEqIdx (d σ : ℕ) : Type :=
  { p : ℕ × ℕ // p.2 ≤ d - 1 ∧ d ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ σ - 1 } ⊕
  { p : ℕ × ℕ // p.2 ≤ d - 1 ∧ p.1 ≤ σ - 2 ∧ d ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ σ - 1 }

/-- Entry $(r, i)$ of Lecerf's linear system $D_{\mathbf{z}, \sigma}$ in $\mathbb{K}[\mathbf{z}]$
(`defn:system`, `main.tex:416-426`). -/
@[expose] noncomputable def lecerfEntryPoly {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (σ : ℕ) (r : LecerfEqIdx d σ) (i : Fin d) :
    MvPolynomial (Fin n) K :=
  match r with
  | Sum.inl p => xyCoeff (gCofactor lam i * (gFactor lam i).derivative) p.1.1 p.1.2
  | Sum.inr p => xyCoeff (gCofactor lam i * derivX (gFactor lam i)) p.1.1 p.1.2

/-- Formula for the `Sum.inl` ($\partial_y$) entries of `lecerfEntryPoly`. -/
theorem lecerfEntryPoly_inl {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (σ : ℕ)
    (p : { p : ℕ × ℕ // p.2 ≤ d - 1 ∧ d ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ σ - 1 }) (i : Fin d) :
    lecerfEntryPoly lam σ (Sum.inl p) i =
      xyCoeff (gCofactor lam i * (gFactor lam i).derivative) p.1.1 p.1.2 := rfl

/-- Formula for the `Sum.inr` ($\partial_x$) entries of `lecerfEntryPoly`. -/
theorem lecerfEntryPoly_inr {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (σ : ℕ)
    (p : { p : ℕ × ℕ // p.2 ≤ d - 1 ∧ p.1 ≤ σ - 2 ∧ d ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ σ - 1 })
    (i : Fin d) :
    lecerfEntryPoly lam σ (Sum.inr p) i =
      xyCoeff (gCofactor lam i * derivX (gFactor lam i)) p.1.1 p.1.2 := rfl

/-- Membership in the solution space of $D_{\mathbf{z}, \sigma}$ over $\mathbb{K}(\mathbf{z})$
(`defn:system`, `main.tex:418-425`). -/
@[expose] def IsLecerfSolZ {K : Type*} [Field K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (σ : ℕ)
    (ℓ : Fin d → FractionRing (MvPolynomial (Fin n) K)) : Prop :=
  ∀ r : LecerfEqIdx d σ,
    ∑ i : Fin d, algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (lecerfEntryPoly lam σ r i) * ℓ i = 0

/-- Equationwise characterization of `IsLecerfSolZ`. -/
theorem isLecerfSolZ_iff {K : Type*} [Field K] {n d : ℕ}
    {lam : Fin d → MvPowerSeries (Fin n) K} {σ : ℕ}
    {ℓ : Fin d → FractionRing (MvPolynomial (Fin n) K)} :
    IsLecerfSolZ lam σ ℓ ↔
      ∀ r : LecerfEqIdx d σ,
        ∑ i : Fin d, algebraMap (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K)) (lecerfEntryPoly lam σ r i) * ℓ i = 0 :=
  Iff.rfl

/-- Membership in the solution space of the specialized system $D_{\mathbf{a}, \sigma}$ over
$\mathbb{K}$ (`main.tex:451-460`). -/
@[expose] def IsLecerfSolSpec {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (σ : ℕ) (a : Fin n → K) (ℓ : Fin d → K) : Prop :=
  ∀ r : LecerfEqIdx d σ,
    ∑ i : Fin d, MvPolynomial.eval a (lecerfEntryPoly lam σ r i) * ℓ i = 0

/-- Indicator vector $\delta_S \in R^d$ for a subset $S \subseteq \mathrm{Fin}\, d$
(`main.tex:462-468`). -/
@[expose] def indicatorVec {R : Type*} [Zero R] [One R] {d : ℕ} (S : Finset (Fin d)) :
    Fin d → R :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Coordinate formula for `indicatorVec S`. -/
theorem indicatorVec_apply {R : Type*} [Zero R] [One R] {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    indicatorVec (R := R) S i = if i ∈ S then 1 else 0 := rfl

private lemma totalDegree_xyCoeff_mul_le {K : Type*} [CommRing K] {n : ℕ}
    {p q : Polynomial (PowerSeries (MvPolynomial (Fin n) K))} {c₁ c₂ : ℕ}
    (hp : ∀ j k, (xyCoeff p j k).totalDegree ≤ j + c₁)
    (hq : ∀ j k, (xyCoeff q j k).totalDegree ≤ j + c₂) (j k : ℕ) :
    (xyCoeff (p * q) j k).totalDegree ≤ j + (c₁ + c₂) := by
  rw [xyCoeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun ab _ ↦ ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun cd hcd ↦ ?_)
  have hsum : cd.1 + cd.2 = j := Finset.mem_antidiagonal.mp hcd
  calc (xyCoeff p cd.1 ab.1 * xyCoeff q cd.2 ab.2).totalDegree
      ≤ (xyCoeff p cd.1 ab.1).totalDegree + (xyCoeff q cd.2 ab.2).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ (cd.1 + c₁) + (cd.2 + c₂) := add_le_add (hp cd.1 ab.1) (hq cd.2 ab.2)
    _ = j + (c₁ + c₂) := by omega

private lemma totalDegree_xyCoeff_gFactor_le {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (i : Fin d) (j k : ℕ) :
    (xyCoeff (gFactor lam i) j k).totalDegree ≤ j := by
  rcases k with _ | _ | k
  · simp only [xyCoeff, gFactor, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub, map_neg, MvPolynomial.totalDegree_neg]
    exact totalDegree_coeff_substRay_le (lam i) j
  · have hc1 : (gFactor lam i).coeff 1 = 1 := by simp [gFactor]
    change (PowerSeries.coeff j ((gFactor lam i).coeff 1)).totalDegree ≤ j
    rw [hc1, PowerSeries.coeff_one]
    split_ifs <;> simp
  · have hc2 : (gFactor lam i).coeff (k + 2) = 0 := by
      rw [gFactor, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    change (PowerSeries.coeff j ((gFactor lam i).coeff (k + 2))).totalDegree ≤ j
    rw [hc2]; simp

private lemma totalDegree_xyCoeff_derivX_gFactor_le {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (i : Fin d) (j k : ℕ) :
    (xyCoeff (derivX (gFactor lam i)) j k).totalDegree ≤ j + 1 := by
  rw [xyCoeff_derivX]
  calc (xyCoeff (gFactor lam i) (j + 1) k * ((j : MvPolynomial (Fin n) K) + 1)).totalDegree
      ≤ (xyCoeff (gFactor lam i) (j + 1) k).totalDegree +
          ((j : MvPolynomial (Fin n) K) + 1).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ (j + 1) + 0 := add_le_add (totalDegree_xyCoeff_gFactor_le lam i (j + 1) k) (by
        rw [show ((j : MvPolynomial (Fin n) K) + 1) = MvPolynomial.C ((j : K) + 1) by simp,
          MvPolynomial.totalDegree_C])
    _ = j + 1 := by omega

private lemma totalDegree_xyCoeff_gCofactor_le {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (i : Fin d) (j k : ℕ) :
    (xyCoeff (gCofactor lam i) j k).totalDegree ≤ j := by
  suffices ∀ s : Finset (Fin d), ∀ j k,
      (xyCoeff (∏ m ∈ s, gFactor lam m) j k).totalDegree ≤ j from
    this (Finset.univ.erase i) j k
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro j k
    simp only [Finset.prod_empty, xyCoeff, Polynomial.coeff_one]
    split_ifs
    · simp only [PowerSeries.coeff_one]; split_ifs <;> simp
    · simp
  | insert m s hm ih =>
    intro j k
    rw [Finset.prod_insert hm]
    simpa using totalDegree_xyCoeff_mul_le (c₁ := 0) (c₂ := 0)
      (fun j' k' ↦ by simpa using totalDegree_xyCoeff_gFactor_le lam m j' k')
      (fun j' k' ↦ by simpa using ih j' k') j k

/-- Lemma 4.2 (`lem:degree-bound`, `main.tex:429-447`): for every $i \in [d]$ and $(j, k)$,
$\mathrm{coeff}(\hat{g}_i \partial_y g_i, x^j y^k)$ has $\mathbf{z}$-degree at most $j$, and
$\mathrm{coeff}(\hat{g}_i \partial_x g_i, x^j y^k)$ has $\mathbf{z}$-degree at most $j + 1$. -/
theorem lem_degree_bound {K : Type*} [CommRing K] {n d : ℕ}
    (lam : Fin d → MvPowerSeries (Fin n) K) (i : Fin d) (j k : ℕ) :
    (xyCoeff (gCofactor lam i * (gFactor lam i).derivative) j k).totalDegree ≤ j ∧
      (xyCoeff (gCofactor lam i * derivX (gFactor lam i)) j k).totalDegree ≤ j + 1 := by
  refine ⟨?_, ?_⟩
  · rw [derivative_gFactor, mul_one]
    exact totalDegree_xyCoeff_gCofactor_le lam i j k
  · simpa using totalDegree_xyCoeff_mul_le (c₁ := 0) (c₂ := 1)
      (fun j' k' ↦ by simpa using totalDegree_xyCoeff_gCofactor_le lam i j' k')
      (fun j' k' ↦ totalDegree_xyCoeff_derivX_gFactor_le lam i j' k') j k

/-- Every entry of Lecerf's linear system $D_{\mathbf{z}, \sigma}$ has $\mathbf{z}$-degree at most
$\sigma - 1$ (`main.tex:510-511`). -/
theorem totalDegree_lecerfEntryPoly_le {K : Type*} [CommRing K] {n d : ℕ} (hd : 1 ≤ d)
    (lam : Fin d → MvPowerSeries (Fin n) K) (σ : ℕ) (r : LecerfEqIdx d σ) (i : Fin d) :
    (lecerfEntryPoly lam σ r i).totalDegree ≤ σ - 1 := by
  rcases r with ⟨⟨j, k⟩, _, _, hjk⟩ | ⟨⟨j, k⟩, _, hj, hdj, hjk⟩
  · exact (lem_degree_bound lam i j k).1.trans (by omega)
  · exact (lem_degree_bound lam i j k).2.trans (by omega)

/-! ### 3. Weighted Sylvester Degree Bound -/

/-- Weighted degree bound on the polynomial resultant: if $f, g \in (A[x])[y]$ satisfy
$\deg_x(\mathrm{coeff}_k f) + k \le m$ and $\deg_x(\mathrm{coeff}_k g) + k \le n$ for all
nonzero coefficients, then $\deg_x(\mathrm{Res}_{m, n}(f, g)) \le m \cdot n$. -/
theorem natDegree_resultant_weighted_le {A : Type*} [CommRing A]
    {f g : Polynomial (Polynomial A)} {m n : ℕ}
    (hf : ∀ k, f.coeff k ≠ 0 → (f.coeff k).natDegree + k ≤ m)
    (hg : ∀ k, g.coeff k ≠ 0 → (g.coeff k).natDegree + k ≤ n) :
    (f.resultant g m n).natDegree ≤ m * n := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  have hsmul : (Equiv.Perm.sign σ • ∏ x : Fin (m + n), f.sylvester g m n (σ x) x).natDegree ≤
      (∏ x : Fin (m + n), f.sylvester g m n (σ x) x).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
    · rw [h1, one_smul]
    · rw [hneg, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
        Polynomial.natDegree_neg]
  refine hsmul.trans ?_
  by_cases hprod0 : (∏ x : Fin (m + n), f.sylvester g m n (σ x) x) = 0
  · rw [hprod0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hfac_ne : ∀ x : Fin (m + n), f.sylvester g m n (σ x) x ≠ 0 := by
    intro x hx
    exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ x) hx)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hbound : ∀ x : Fin (m + n),
      ((f.sylvester g m n (σ x) x).natDegree : ℤ) ≤
        (if (x : ℕ) < m then (n : ℤ) else 0) + (x : ℤ) - (σ x : ℤ) := by
    intro x
    have hne := hfac_ne x
    by_cases hx : (x : ℕ) < m
    · rw [Polynomial.sylvester_apply_of_lt f g (σ x) x hx] at hne ⊢
      have hcond : (x : ℕ) ≤ (σ x : ℕ) ∧ (σ x : ℕ) ≤ (x : ℕ) + n := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hne
        exact hne rfl
      simp only [hcond, and_self, ↓reduceIte] at hne ⊢
      have hdeg := hg ((σ x : ℕ) - (x : ℕ)) hne
      simp only [hx, ↓reduceIte]
      omega
    · have hge : m ≤ (x : ℕ) := Nat.le_of_not_lt hx
      rw [Polynomial.sylvester_apply_of_le f g (σ x) x hge] at hne ⊢
      have hcond : (x : ℕ) ≤ (σ x : ℕ) + m ∧ (σ x : ℕ) ≤ (x : ℕ) := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hne
        exact hne rfl
      simp only [hcond, and_self, ↓reduceIte] at hne ⊢
      have hdeg := hf ((σ x : ℕ) + m - (x : ℕ)) hne
      simp only [hx, ↓reduceIte, zero_add]
      omega
  have hsum_int : ((∑ x : Fin (m + n), (f.sylvester g m n (σ x) x).natDegree : ℕ) : ℤ) ≤
      ((m * n : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    calc ∑ x : Fin (m + n), ((f.sylvester g m n (σ x) x).natDegree : ℤ)
        ≤ ∑ x : Fin (m + n), ((if (x : ℕ) < m then (n : ℤ) else 0) + (x : ℤ) - (σ x : ℤ)) :=
          Finset.sum_le_sum fun x _ ↦ hbound x
      _ = (∑ x : Fin (m + n), if (x : ℕ) < m then (n : ℤ) else 0) +
            ((∑ x : Fin (m + n), (x : ℤ)) - ∑ x : Fin (m + n), (σ x : ℤ)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
      _ = ((m * n : ℕ) : ℤ) := by
          have hperm : ∑ x : Fin (m + n), (σ x : ℤ) = ∑ x : Fin (m + n), (x : ℤ) :=
            Equiv.sum_comp σ (fun y : Fin (m + n) ↦ (y : ℤ))
          have hcnt : (∑ x : Fin (m + n), if (x : ℕ) < m then (n : ℤ) else 0) =
              ((m * n : ℕ) : ℤ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.filter fun x : Fin (m + n) ↦ (x : ℕ) < m).card = m := by
              refine Finset.card_bij (fun (x : Fin (m + n)) (hx : x ∈ _) ↦
                (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin m)) ?_ ?_ ?_ |>.trans (Fintype.card_fin m)
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ hab; exact Fin.ext (by simpa using congr_arg Fin.val hab)
              · intro y _; exact ⟨Fin.castAdd n y, by simp, by ext; rfl⟩
            rw [hcard, Nat.cast_mul]
          rw [hperm, sub_self, add_zero, hcnt]
  exact_mod_cast hsum_int

/-! ### 4. Bivariate Embedding, Chain Rule, and Constant-Series Descent -/

/-- Embed a bivariate polynomial $p \in \mathbb{K}[x, y]$ into $\mathbb{K}[x][y]$ via
`finLastEquiv K 1` and `MvPolynomial.finOneEquiv`. -/
@[expose] noncomputable def bivToPolyXY {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2) K) : Polynomial (Polynomial K) :=
  (finLastEquiv K 1 p).map
    (MvPolynomial.aeval (R := K) (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial K))).toRingHom

/-- Explicit `Polynomial.map` formula for `bivToPolyXY p`. -/
theorem bivToPolyXY_eq_map {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    bivToPolyXY p = (finLastEquiv K 1 p).map
      (MvPolynomial.aeval (R := K) (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial K))).toRingHom :=
  rfl

/-- Embed a bivariate polynomial $p \in \mathbb{K}[x, y]$ into $\mathbb{K}[[x]][y]$. -/
@[expose] noncomputable def bivToPS {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2) K) : Polynomial (PowerSeries K) :=
  (bivToPolyXY p).map (Polynomial.coeToPowerSeries.ringHom)

/-- Explicit `Polynomial.map` formula for `bivToPS p`. -/
theorem bivToPS_eq_map {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    bivToPS p = (bivToPolyXY p).map Polynomial.coeToPowerSeries.ringHom := rfl

/-- Helper lemma `bivToPS_eq_finLast` for Lecerf's criterion. -/
theorem bivToPS_eq_finLast {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    bivToPS p = (finLastEquiv K 1 p).map
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (PowerSeries.X : PowerSeries K))).toRingHom := by
  rw [bivToPS, bivToPolyXY, Polynomial.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp

/-- Helper lemma `bivToPolyXY_mul` for Lecerf's criterion. -/
theorem bivToPolyXY_mul {K : Type*} [CommRing K] (p q : MvPolynomial (Fin 2) K) :
    bivToPolyXY (p * q) = bivToPolyXY p * bivToPolyXY q := by
  simp [bivToPolyXY, map_mul, Polynomial.map_mul]

/-- Helper lemma `bivToPolyXY_add` for Lecerf's criterion. -/
theorem bivToPolyXY_add {K : Type*} [CommRing K] (p q : MvPolynomial (Fin 2) K) :
    bivToPolyXY (p + q) = bivToPolyXY p + bivToPolyXY q := by
  simp [bivToPolyXY, map_add, Polynomial.map_add]

/-- Helper lemma `bivToPS_mul` for Lecerf's criterion. -/
theorem bivToPS_mul {K : Type*} [CommRing K] (p q : MvPolynomial (Fin 2) K) :
    bivToPS (p * q) = bivToPS p * bivToPS q := by
  simp [bivToPS, bivToPolyXY_mul, Polynomial.map_mul]

/-- Helper lemma `bivToPS_add` for Lecerf's criterion. -/
theorem bivToPS_add {K : Type*} [CommRing K] (p q : MvPolynomial (Fin 2) K) :
    bivToPS (p + q) = bivToPS p + bivToPS q := by
  simp [bivToPS, bivToPolyXY_add, Polynomial.map_add]

/-- Helper lemma `bivToPolyXY_injective` for Lecerf's criterion. -/
theorem bivToPolyXY_injective {K : Type*} [CommRing K] :
    Function.Injective (bivToPolyXY (K := K)) := by
  have hev : Function.Injective
      (MvPolynomial.aeval (R := K) (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial K))).toRingHom := by
    have hcomp :
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K)).toRingHom.comp
          (MvPolynomial.aeval (R := K)
            (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial K))).toRingHom =
        RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; rw [Subsingleton.elim i 0]; simp
    exact Function.LeftInverse.injective (fun p ↦ congr_fun (congr_arg DFunLike.coe hcomp) p)
  exact (Polynomial.map_injective _ hev).comp (finLastEquiv K 1).injective

/-- Surjectivity of `bivToPolyXY`. -/
theorem bivToPolyXY_surjective {K : Type*} [CommRing K] :
    Function.Surjective (bivToPolyXY (K := K)) := by
  intro P
  let back : Polynomial K →+* MvPolynomial (Fin 1) K :=
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K)).toRingHom
  refine ⟨(finLastEquiv K 1).symm (P.map back), ?_⟩
  rw [bivToPolyXY, AlgEquiv.apply_symm_apply, Polynomial.map_map]
  have hid :
      (MvPolynomial.aeval (R := K)
        (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial K))).toRingHom.comp back =
      RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r; simp [back]
    · simp [back]
  rw [hid, Polynomial.map_id]

/-- Ring equivalence `MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K)` via `bivToPolyXY`. -/
@[expose] noncomputable def bivRingEquiv {K : Type*} [CommRing K] :
    MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
  RingEquiv.ofBijective
    ({ toFun := bivToPolyXY
       map_one' := by simp [bivToPolyXY]
       map_mul' := bivToPolyXY_mul
       map_zero' := by simp [bivToPolyXY]
       map_add' := bivToPolyXY_add } : MvPolynomial (Fin 2) K →+* Polynomial (Polynomial K))
    ⟨bivToPolyXY_injective, bivToPolyXY_surjective⟩

/-- Helper lemma `totalDegree_coeff_bivToPolyXY_le` for Lecerf's criterion. -/
theorem totalDegree_coeff_bivToPolyXY_le {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2) K) (k : ℕ) (hk : (bivToPolyXY p).coeff k ≠ 0) :
    ((bivToPolyXY p).coeff k).natDegree + k ≤ p.totalDegree := by
  have h1 : (bivToPolyXY p).coeff k =
      MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial K))
        ((finLastEquiv K 1 p).coeff k) := by
    simp [bivToPolyXY, Polynomial.coeff_map]
  have h2 := totalDegree_coeff_finLastEquiv_add_le p k
  have hdeg_le : (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial K))
      ((finLastEquiv K 1 p).coeff k)).natDegree ≤ ((finLastEquiv K 1 p).coeff k).totalDegree := by
    set q := (finLastEquiv K 1 p).coeff k
    rw [q.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_one]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans ?_)
    have hsum : m 0 = m.sum fun _ e ↦ e := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]
    rw [hsum]
    exact Finset.le_sup (f := fun s : Fin 1 →₀ ℕ ↦ s.sum fun _ e ↦ e)
      (by simpa [q] using hm)
  have hne_fin : (finLastEquiv K 1 p).coeff k ≠ 0 := by
    intro h0; rw [h1, h0, map_zero] at hk; exact hk rfl
  rw [h1]
  exact (Nat.add_le_add_right hdeg_le k).trans (h2 hne_fin)

/-- Helper lemma `coeff_zero_bivToPolyXY_eq_evalZeroY` for Lecerf's criterion. -/
theorem coeff_zero_bivToPolyXY_eq_evalZeroY {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2) K) :
    (bivToPolyXY p).map (Polynomial.evalRingHom 0) = evalZeroY p := by
  rw [bivToPolyXY, Polynomial.map_map, evalZeroY_eq_map_finLastEquiv]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp

/-- Helper lemma `bivToPS_coeff_x_zero` for Lecerf's criterion. -/
theorem bivToPS_coeff_x_zero {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    (bivToPS p).map PowerSeries.constantCoeff = evalZeroY p := by
  rw [bivToPS, Polynomial.map_map, ← coeff_zero_bivToPolyXY_eq_evalZeroY p]
  congr 1
  apply Polynomial.ringHom_ext
  · intro r; simp
  · simp

/-- Chain rule for `PowerSeries.derivative` on evaluating `P ∈ K[[x]][y]` at `μ ∈ K[[x]]`:
`d/dx (P(x, μ(x))) = (∂_x P)(x, μ(x)) + (∂_y P)(x, μ(x)) * μ'(x)`. -/
theorem derivative_eval_powerSeries {K : Type*} [CommRing K]
    (P : Polynomial (PowerSeries K)) (μ : PowerSeries K) :
    PowerSeries.derivative (P.eval μ) =
      (derivX P).eval μ + P.derivative.eval μ * PowerSeries.derivative μ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add, derivX_add, hp, hq]
    ring
  | monomial k c =>
    have hpow : PowerSeries.derivative (μ ^ k) =
        ((k : PowerSeries K) * μ ^ (k - 1)) * PowerSeries.derivative μ := by
      cases k with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel]
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ μ (m + 1), Derivation.leibniz, ihm, smul_eq_mul, smul_eq_mul]
          push_cast
          ring
    have hdx : derivX (Polynomial.monomial k c) =
        Polynomial.monomial k (PowerSeries.derivative c) := by
      refine poly_ext fun m ↦ ?_
      rw [coeff_derivX, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
        Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [hdx, Polynomial.eval_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpow]
    ring

/-- Polynomial-in-$x$ derivative acting coefficientwise on $M \in (K[x])[T]$ (outer $T$,
inner $x$). -/
private noncomputable def derivInnerX {K : Type*} [CommRing K]
    (M : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  let _ := Classical.decEq (Polynomial K)
  ∑ k ∈ M.support, Polynomial.monomial k (M.coeff k).derivative

private lemma coeff_derivInnerX {K : Type*} [CommRing K]
    (M : Polynomial (Polynomial K)) (k : ℕ) :
    (derivInnerX M).coeff k = (M.coeff k).derivative := by
  classical
  dsimp [derivInnerX]
  rw [show (∑ m ∈ M.support, Polynomial.monomial m (M.coeff m).derivative).coeff k =
      ∑ m ∈ M.support, (Polynomial.monomial m (M.coeff m).derivative).coeff k from
        map_sum (Polynomial.lcoeff (Polynomial K) k) _ _]
  by_cases hk : k ∈ M.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; rw [Polynomial.coeff_monomial]; simp [hmk]
    · intro h'; exact absurd hk h'
  · rw [Polynomial.notMem_support_iff.mp hk, Polynomial.derivative_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Polynomial.coeff_monomial]
    have hne : m ≠ k := fun h' ↦ hk (h' ▸ hm)
    simp [hne]

/-- Evaluating $M \in (K[x])[T]$ at $(x \mapsto \mathrm{PowerSeries.X}, T \mapsto u)$. -/
@[expose] noncomputable def evalXU {K : Type*} [CommRing K] (u : PowerSeries K)
    (M : Polynomial (Polynomial K)) : PowerSeries K :=
  (M.map Polynomial.coeToPowerSeries.ringHom).eval u

private lemma derivative_evalXU {K : Type*} [CommRing K] (u : PowerSeries K)
    (M : Polynomial (Polynomial K)) :
    PowerSeries.derivative (evalXU u M) =
      evalXU u (derivInnerX M) +
        evalXU u M.derivative * PowerSeries.derivative u := by
  rw [evalXU, derivative_eval_powerSeries, evalXU, evalXU, Polynomial.derivative_map]
  congr 2
  refine poly_ext fun k ↦ ?_
  rw [coeff_derivX, Polynomial.coeff_map, Polynomial.coeff_map, coeff_derivInnerX]
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative]
  change PowerSeries.coeff (n + 1) (↑(M.coeff k) : PowerSeries K) * (↑n + 1) =
    PowerSeries.coeff n (↑(M.coeff k).derivative : PowerSeries K)
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_derivative]

/-- Key constant-series descent lemma: over an algebraically closed field $K$ with
$\mathrm{char}(K) = 0$ or $> B$, if $u \in K[[x]]$ has $u'(x) = 0$ and satisfies a nonzero
polynomial relation $R(x, u(x)) = 0$ of $x$-degree at most $B$, then $u \in K$. -/
theorem exists_eq_C_of_derivative_eq_zero {K : Type*} [Field K] [IsAlgClosed K]
    {B : ℕ} (hchar : ringChar K = 0 ∨ B < ringChar K) {u : PowerSeries K}
    (hu' : PowerSeries.derivative u = 0) {R : Polynomial (Polynomial K)}
    (hR_ne : R ≠ 0) (hR_deg : ∀ k, (R.coeff k).natDegree ≤ B) (hR_root : evalXU u R = 0) :
    ∃ c : K, u = PowerSeries.C c := by
  classical
  let xDeg : Polynomial (Polynomial K) → ℕ := fun M ↦ M.support.sup fun k ↦ (M.coeff k).natDegree
  have hR_xDeg : xDeg R ≤ B := Finset.sup_le fun k _ ↦ hR_deg k
  have hex : ∃ d : ℕ, ∃ M : Polynomial (Polynomial K), M ≠ 0 ∧ xDeg M = d ∧ evalXU u M = 0 :=
    ⟨xDeg R, R, hR_ne, rfl, hR_root⟩
  let d₀ := Nat.find hex
  obtain ⟨M, hM_ne, hM_deg, hM_root⟩ := Nat.find_spec hex
  have hd₀_le : d₀ ≤ B := (Nat.find_min' hex ⟨R, hR_ne, rfl, hR_root⟩).trans hR_xDeg
  have hle_sup : ∀ k ∈ M.support, (M.coeff k).natDegree ≤ d₀ := fun k hk ↦
    (Finset.le_sup (f := fun j ↦ (M.coeff j).natDegree) hk).trans hM_deg.le
  -- Differentiate `M(x, u(x)) = 0` wrt `x`: since `u' = 0`, `(derivInnerX M)(x, u(x)) = 0`.
  have hM'_root : evalXU u (derivInnerX M) = 0 := by
    have h1 := congr_arg PowerSeries.derivative hM_root
    rw [derivative_evalXU, hu', mul_zero, add_zero, map_zero] at h1
    exact h1
  have hM'_zero : derivInnerX M = 0 := by
    by_contra hne
    have hlt : xDeg (derivInnerX M) < d₀ := by
      obtain ⟨k₀, hk₀⟩ := Polynomial.support_nonempty.mpr hne
      have hk₀_ne : (M.coeff k₀).derivative ≠ 0 := by
        rw [Polynomial.mem_support_iff, coeff_derivInnerX] at hk₀; exact hk₀
      have hk₀_pos : 1 ≤ (M.coeff k₀).natDegree := by
        by_contra h0
        have hdeg0 : (M.coeff k₀).natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C] at hk₀_ne
        exact hk₀_ne rfl
      have hk₀_mem : k₀ ∈ M.support := by
        rw [Polynomial.mem_support_iff]
        intro h0; rw [h0, Polynomial.derivative_zero] at hk₀_ne; exact hk₀_ne rfl
      have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by omega) (hle_sup k₀ hk₀_mem)
      rw [Finset.sup_lt_iff hd₀_pos]
      intro k hk
      rw [Polynomial.mem_support_iff, coeff_derivInnerX] at hk
      have hpos : 1 ≤ (M.coeff k).natDegree := by
        by_contra h0
        have hdeg0 : (M.coeff k).natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C] at hk
        exact hk rfl
      have hkM : k ∈ M.support := by
        rw [Polynomial.mem_support_iff]
        intro h0; rw [h0, Polynomial.derivative_zero] at hk; exact hk rfl
      have hle_d0 : (M.coeff k).natDegree ≤ d₀ := hle_sup k hkM
      rw [coeff_derivInnerX]
      calc ((M.coeff k).derivative).natDegree ≤ (M.coeff k).natDegree - 1 :=
            Polynomial.natDegree_derivative_le _
        _ < d₀ := by omega
    exact Nat.find_min hex hlt ⟨derivInnerX M, hne, rfl, hM'_root⟩
  -- Hence every `x`-polynomial coefficient of `M` has derivative `0` and degree `≤ d₀ ≤ B`,
  -- so every coefficient of `M` is a constant in `K`.
  have hconst : ∀ k, (M.coeff k).natDegree = 0 := by
    intro k
    by_contra hne
    have hpos : 1 ≤ (M.coeff k).natDegree := Nat.pos_of_ne_zero hne
    have hkM : k ∈ M.support := by
      rw [Polynomial.mem_support_iff]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hne; exact hne rfl
    have hleB : (M.coeff k).natDegree ≤ B := (hle_sup k hkM).trans hd₀_le
    have hder0 : (M.coeff k).derivative = 0 := by
      have := congr_arg (fun p : Polynomial (Polynomial K) ↦ p.coeff k) hM'_zero
      rw [coeff_derivInnerX, Polynomial.coeff_zero] at this
      exact this
    have hc := congr_arg (fun q : Polynomial K ↦ q.coeff ((M.coeff k).natDegree - 1)) hder0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hpos,
      ← Polynomial.leadingCoeff, ← Nat.cast_add_one, Nat.sub_add_cancel hpos] at hc
    have hlc_ne : (M.coeff k).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hkM)
    have hcast_ne : ((M.coeff k).natDegree : K) ≠ 0 := by
      intro h0
      have hdvd : ringChar K ∣ (M.coeff k).natDegree := (ringChar.spec K _).mp h0
      rcases hchar with h0' | hlt
      · rw [h0', zero_dvd_iff] at hdvd; omega
      · have := Nat.le_of_dvd hpos hdvd; omega
    exact mul_ne_zero hlc_ne hcast_ne hc
  -- Extract nonzero `M₀ : Polynomial K` with `M₀.eval u = 0` in `PowerSeries K`.
  let M₀ : Polynomial K := M.map (Polynomial.evalRingHom 0)
  have hM_eq : M = M₀.map Polynomial.C := by
    refine poly_ext fun k ↦ ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (hconst k)]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have hM₀_ne : M₀ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hM_eq; exact hM_ne hM_eq
  have hM₀_root : (M₀.map PowerSeries.C).eval u = 0 := by
    rw [evalXU, hM_eq, Polynomial.map_map] at hM_root
    have hcomp : Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C =
        (PowerSeries.C : K →+* PowerSeries K) := by
      ext r; simp
    rwa [hcomp] at hM_root
  have hspl : M₀.Splits := IsAlgClosed.splits M₀
  have hfac := hspl.eq_prod_roots
  rw [hfac, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod, Multiset.map_map] at hM₀_root
  have hlc_ne : PowerSeries.C M₀.leadingCoeff ≠ (0 : PowerSeries K) := by
    intro h0
    have := congr_arg PowerSeries.constantCoeff h0
    simp [Polynomial.leadingCoeff_ne_zero.mpr hM₀_ne] at this
  have hprod0 := (mul_eq_zero.mp hM₀_root).resolve_left hlc_ne
  rw [Multiset.prod_eq_zero_iff] at hprod0
  obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp hprod0
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
  exact ⟨r, sub_eq_zero.mp hr⟩

/-- Swap outer and inner variables of `R : Polynomial (Polynomial K)`. -/
@[expose] noncomputable def swapPoly {K : Type*} [CommRing K]
    (R : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  let _ := Classical.decEq K
  let _ := Classical.decEq (Polynomial K)
  ∑ i ∈ R.support, ∑ j ∈ (R.coeff i).support,
    Polynomial.monomial j (Polynomial.monomial i ((R.coeff i).coeff j))

/-- Helper lemma `coeff_coeff_swapPoly` for Lecerf's criterion. -/
theorem coeff_coeff_swapPoly {K : Type*} [CommRing K]
    (R : Polynomial (Polynomial K)) (j i : ℕ) :
    ((swapPoly R).coeff j).coeff i = (R.coeff i).coeff j := by
  classical
  dsimp [swapPoly]
  rw [show (∑ a ∈ R.support, ∑ b ∈ (R.coeff a).support,
      Polynomial.monomial b (Polynomial.monomial a ((R.coeff a).coeff b))).coeff j =
    ∑ a ∈ R.support, (∑ b ∈ (R.coeff a).support,
      Polynomial.monomial b (Polynomial.monomial a ((R.coeff a).coeff b))).coeff j from
      map_sum (Polynomial.lcoeff (Polynomial K) j) _ _,
    show (∑ a ∈ R.support, (∑ b ∈ (R.coeff a).support,
      Polynomial.monomial b (Polynomial.monomial a ((R.coeff a).coeff b))).coeff j).coeff i =
    ∑ a ∈ R.support, ((∑ b ∈ (R.coeff a).support,
      Polynomial.monomial b (Polynomial.monomial a ((R.coeff a).coeff b))).coeff j).coeff i from
      map_sum (Polynomial.lcoeff K i) _ _]
  have hinner : ∀ a, ((∑ b ∈ (R.coeff a).support,
      Polynomial.monomial b (Polynomial.monomial a ((R.coeff a).coeff b))).coeff j).coeff i =
      if a = i then (R.coeff a).coeff j else 0 := by
    intro a
    rw [show (∑ b ∈ (R.coeff a).support,
        Polynomial.monomial b (Polynomial.monomial a ((R.coeff a).coeff b))).coeff j =
      ∑ b ∈ (R.coeff a).support,
        (Polynomial.monomial b (Polynomial.monomial a ((R.coeff a).coeff b))).coeff j from
        map_sum (Polynomial.lcoeff (Polynomial K) j) _ _]
    by_cases hj : j ∈ (R.coeff a).support
    · rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_monomial, Finsupp.single_apply]
      · intro b _ hbj; rw [Polynomial.coeff_monomial]; simp [hbj]
      · intro h'; exact absurd hj h'
    · rw [Finset.sum_eq_zero (fun b hb ↦ by
        rw [Polynomial.coeff_monomial]; have : b ≠ j := fun h ↦ hj (h ▸ hb); simp [this]),
        Polynomial.coeff_zero, Polynomial.notMem_support_iff.mp hj]
      split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun a _ ↦ hinner a]
  by_cases hi : i ∈ R.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; simp [hai]
    · intro h'; exact absurd hi h'
  · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hai : a ≠ i := fun h ↦ hi (h ▸ ha)
    simp [hai]

private lemma swapPoly_add {K : Type*} [CommRing K] (p q : Polynomial (Polynomial K)) :
    swapPoly (p + q) = swapPoly p + swapPoly q := by
  refine poly_ext fun j ↦ poly_ext fun i ↦ ?_
  rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_coeff_swapPoly, coeff_coeff_swapPoly,
    coeff_coeff_swapPoly, Polynomial.coeff_add, Polynomial.coeff_add]

private lemma swapPoly_monomial_monomial {K : Type*} [CommRing K] (i j : ℕ) (c : K) :
    swapPoly (Polynomial.monomial i (Polynomial.monomial j c)) =
      Polynomial.monomial j (Polynomial.monomial i c) := by
  refine poly_ext fun j' ↦ poly_ext fun i' ↦ ?_
  rw [coeff_coeff_swapPoly, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h3
  · subst h1; subst h2; simp
  · subst h1; rw [Polynomial.coeff_monomial, Finsupp.single_apply]; simp [h2]
  · rw [Polynomial.coeff_zero, Polynomial.coeff_monomial, Finsupp.single_apply]; simp [h1]
  · rw [Polynomial.coeff_zero, Polynomial.coeff_zero]

private lemma evalXU_add {K : Type*} [CommRing K] (u : PowerSeries K)
    (p q : Polynomial (Polynomial K)) :
    evalXU u (p + q) = evalXU u p + evalXU u q := by
  simp [evalXU, Polynomial.map_add]

/-- Helper lemma `evalXU_swapPoly` for Lecerf's criterion. -/
theorem evalXU_swapPoly {K : Type*} [CommRing K] (u : PowerSeries K)
    (R : Polynomial (Polynomial K)) :
    evalXU u (swapPoly R) =
      (R.map (Polynomial.eval₂RingHom PowerSeries.C u)).eval PowerSeries.X := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [swapPoly_add, evalXU_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial i q =>
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, swapPoly_add, evalXU_add, ha, hb, Polynomial.map_add,
        Polynomial.eval_add]
    | monomial j c =>
      rw [swapPoly_monomial_monomial, evalXU, Polynomial.map_monomial, Polynomial.eval_monomial,
        Polynomial.map_monomial, Polynomial.eval_monomial]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      have h1 : Polynomial.coeToPowerSeries.ringHom (Polynomial.monomial i c) =
          PowerSeries.C c * PowerSeries.X ^ i := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp
      rw [h1]
      ring

/-! ### 5. Bivariate Lecerf Theorem (`thm:lecerf` Item 2) -/

/-- Monic bivariate polynomial dividing a polynomial satisfying Hypothesis (H) also has
`totalDegree = y-degree` and `evalZeroY` splitting into distinct linear factors. -/
theorem monic_biv_factor_properties {K : Type*} [Field K] {d : ℕ}
    {h h_r : MvPolynomial (Fin 2) K} (hH : SatisfiesHypH h) (hdeg : h.totalDegree = d)
    (hdvd : h_r ∣ h) (hmon : (finLastEquiv K 1 h_r).Monic) :
    h_r.totalDegree = (finLastEquiv K 1 h_r).natDegree ∧
      (bivToPolyXY h_r).Monic ∧
      (bivToPolyXY h_r).natDegree = h_r.totalDegree := by
  obtain ⟨q, hq⟩ := hdvd
  have hh_ne : h ≠ 0 := by intro h0; have := hH.one_le_totalDegree; simp [h0] at this
  have hhr_ne : h_r ≠ 0 := fun h0 ↦ hh_ne (by rw [hq, h0, zero_mul])
  have hq_ne : q ≠ 0 := fun h0 ↦ hh_ne (by rw [hq, h0, mul_zero])
  have htot : h_r.totalDegree + q.totalDegree = d := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hhr_ne hq_ne, ← hq, hdeg]
  have hfin : finLastEquiv K 1 h = finLastEquiv K 1 h_r * finLastEquiv K 1 q := by
    rw [hq, map_mul]
  have hq_fin_ne : finLastEquiv K 1 q ≠ 0 := fun h0 ↦ hq_ne ((finLastEquiv K 1).injective
    (h0.trans (map_zero _).symm))
  have hnat : (finLastEquiv K 1 h_r).natDegree + (finLastEquiv K 1 q).natDegree = d := by
    rw [← hmon.natDegree_mul' hq_fin_ne, ← hfin, natDegree_finLastEquiv,
      hH.degreeOf_y_eq_totalDegree, hdeg]
  have hle1 : (finLastEquiv K 1 h_r).natDegree ≤ h_r.totalDegree := by
    rw [natDegree_finLastEquiv]; exact MvPolynomial.degreeOf_le_totalDegree _ _
  have hle2 : (finLastEquiv K 1 q).natDegree ≤ q.totalDegree := by
    rw [natDegree_finLastEquiv]; exact MvPolynomial.degreeOf_le_totalDegree _ _
  have heq : h_r.totalDegree = (finLastEquiv K 1 h_r).natDegree := by omega
  refine ⟨heq, hmon.map _, ?_⟩
  rw [bivToPolyXY, hmon.natDegree_map, ← heq]

/-- If an irreducible monic bivariate polynomial $h_r \in K[x, y]$ and $P \in K[x, y]$ both vanish
at $(x, \mu(x))$ in $K[[x]]$, then $h_r \mid P$ in $K[x, y]$. -/
theorem dvd_of_eval_powerSeries_eq_zero {K : Type*} [Field K]
    {h_r P : MvPolynomial (Fin 2) K} (hirr : Irreducible h_r)
    (hmon : (bivToPolyXY h_r).Monic) {μ : PowerSeries K}
    (hh_root : (bivToPS h_r).eval μ = 0) (hP_root : (bivToPS P).eval μ = 0) :
    h_r ∣ P := by
  classical
  let hrXY := bivToPolyXY h_r
  let PXY := bivToPolyXY P
  let r := PXY %ₘ hrXY
  let q := PXY /ₘ hrXY
  have hdiv : r + hrXY * q = PXY := Polynomial.modByMonic_add_div PXY hrXY
  have hr_root : (r.map Polynomial.coeToPowerSeries.ringHom).eval μ = 0 := by
    have h1 := congr_arg (fun T : Polynomial (Polynomial K) ↦
      (T.map Polynomial.coeToPowerSeries.ringHom).eval μ) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
      Polynomial.eval_mul] at h1
    change (r.map _).eval μ + (bivToPS h_r).eval μ * _ = (bivToPS P).eval μ at h1
    rw [hh_root, zero_mul, add_zero, hP_root] at h1
    exact h1
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hhr_ne1 : hrXY ≠ 1 := by
      intro h1
      have : h_r = 1 := bivToPolyXY_injective (by simpa [hrXY, bivToPolyXY] using h1)
      exact hirr.not_isUnit (this ▸ isUnit_one)
    have hr_lt : r.natDegree < hrXY.natDegree := Polynomial.natDegree_modByMonic_lt PXY hmon hhr_ne1
    -- `hrXY` and `r` share root `μ` in `PowerSeries K`, so `Res(hrXY, r) = 0` in `K[x]`.
    have hres_ps : (bivToPS h_r).resultant (r.map Polynomial.coeToPowerSeries.ringHom)
        hrXY.natDegree r.natDegree = 0 := by
      have hdvd_hr : (Polynomial.X - Polynomial.C μ) ∣ bivToPS h_r :=
        Polynomial.dvd_iff_isRoot.mpr hh_root
      obtain ⟨q₁, hq₁⟩ := hdvd_hr
      have hmon_ps : (bivToPS h_r).Monic := hmon.map _
      have hdeg_ps : (bivToPS h_r).natDegree = hrXY.natDegree := hmon.natDegree_map _
      have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hmon_ps.ne_zero (by rw [hq₁, h0, mul_zero])
      have hdeg_q1 : hrXY.natDegree = 1 + q₁.natDegree := by
        rw [← hdeg_ps, hq₁, (Polynomial.monic_X_sub_C μ).natDegree_mul' hq₁_ne,
          Polynomial.natDegree_X_sub_C]
      have hdeg_r : (r.map Polynomial.coeToPowerSeries.ringHom).natDegree ≤ r.natDegree :=
        Polynomial.natDegree_map_le
      rw [hq₁, hdeg_q1, Polynomial.resultant_mul_left_of_natDegree_le
        (Polynomial.natDegree_X_sub_C μ).le le_rfl hdeg_r,
        Polynomial.resultant_X_sub_C_left _ _ μ hdeg_r, hr_root, zero_mul]
    have hres_K : hrXY.resultant r hrXY.natDegree r.natDegree = 0 := by
      have hinj : Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := K)) := by
        intro a b h
        ext n
        have := congr_arg (PowerSeries.coeff n) h
        simpa using this
      apply hinj
      rw [map_zero, ← Polynomial.resultant_map_map]
      exact hres_ps
    -- Over `RatFunc K`, `hrXY` is irreducible by Gauss's lemma, yet not coprime to `r`.
    have hirr_XY : Irreducible hrXY := (MulEquiv.irreducible_iff bivRingEquiv.toMulEquiv).mpr hirr
    have hirr_rat : Irreducible (hrXY.map (algebraMap (Polynomial K) (RatFunc K))) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hmon.isPrimitive).mp
        hirr_XY
    have hres_rat : (hrXY.map (algebraMap (Polynomial K) (RatFunc K))).resultant
        (r.map (algebraMap (Polynomial K) (RatFunc K))) = 0 := by
      have hd1 : (hrXY.map (algebraMap (Polynomial K) (RatFunc K))).natDegree = hrXY.natDegree :=
        hmon.natDegree_map _
      have hd2 : (r.map (algebraMap (Polynomial K) (RatFunc K))).natDegree = r.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K) r
      change Polynomial.resultant _ _ _ _ = 0
      rw [hd1, hd2, Polynomial.resultant_map_map, hres_K, map_zero]
    have hnot_cop : ¬ IsCoprime (hrXY.map (algebraMap (Polynomial K) (RatFunc K)))
        (r.map (algebraMap (Polynomial K) (RatFunc K))) := by
      rw [← Polynomial.isUnit_resultant_iff_isCoprime (hmon.map _), hres_rat]
      exact not_isUnit_zero
    -- Since `hrXY` is irreducible in `RatFunc K [y]` and not coprime to `r`, `hrXY ∣ r` in `RatFunc
    -- K [y]`.
    have hg_ne : r.map (algebraMap (Polynomial K) (RatFunc K)) ≠ 0 :=
      fun h0 ↦ hr_ne (Polynomial.map_injective _ (RatFunc.algebraMap_injective K)
        (h0.trans (Polynomial.map_zero _).symm))
    have hdvd_rat : hrXY.map (algebraMap (Polynomial K) (RatFunc K)) ∣
        r.map (algebraMap (Polynomial K) (RatFunc K)) := by
      let h_rat := hrXY.map (algebraMap (Polynomial K) (RatFunc K))
      let r_rat := r.map (algebraMap (Polynomial K) (RatFunc K))
      set g := EuclideanDomain.gcd h_rat r_rat
      have hg_not_u : ¬ IsUnit g := by
        intro hu
        apply hnot_cop
        obtain ⟨u, hu_eq⟩ := hu
        refine ⟨(u⁻¹ : (Polynomial (RatFunc K))ˣ) * EuclideanDomain.gcdA h_rat r_rat,
          (u⁻¹ : (Polynomial (RatFunc K))ˣ) * EuclideanDomain.gcdB h_rat r_rat, ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab h_rat r_rat
        calc (u⁻¹ : (Polynomial (RatFunc K))ˣ) * EuclideanDomain.gcdA h_rat r_rat * h_rat +
              (u⁻¹ : (Polynomial (RatFunc K))ˣ) * EuclideanDomain.gcdB h_rat r_rat * r_rat
            = (u⁻¹ : (Polynomial (RatFunc K))ˣ) * (h_rat * EuclideanDomain.gcdA h_rat r_rat +
                r_rat * EuclideanDomain.gcdB h_rat r_rat) := by ring
          _ = (u⁻¹ : (Polynomial (RatFunc K))ˣ) * (u : Polynomial (RatFunc K)) := by
              dsimp only [g] at hu_eq
              rw [← hbez, ← hu_eq]
          _ = 1 := Units.inv_mul u
      obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_left h_rat r_rat
      have ht_u : IsUnit t := (hirr_rat.isUnit_or_isUnit ht).resolve_left hg_not_u
      have hassoc : h_rat ∣ g := by
        obtain ⟨u, hu⟩ := ht_u
        exact ⟨(u⁻¹ : (Polynomial (RatFunc K))ˣ), by
          rw [ht, mul_assoc, ← hu, Units.mul_inv, mul_one]⟩
      exact hassoc.trans (EuclideanDomain.gcd_dvd_right h_rat r_rat)
    have hle := Polynomial.natDegree_le_of_dvd hdvd_rat hg_ne
    rw [hmon.natDegree_map _,
      Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K) r] at hle
    dsimp only [hrXY] at hr_lt
    omega
  rw [hr0, zero_add] at hdiv
  obtain ⟨q_biv, hq_biv⟩ := bivToPolyXY_surjective q
  refine ⟨q_biv, bivToPolyXY_injective ?_⟩
  rw [bivToPolyXY_mul, hq_biv, hdiv]

/-- Linear independence of indicator vectors of pairwise disjoint nonempty subsets of `Fin d`. -/
theorem linearIndependent_indicatorVec {R : Type*} [Ring R] {d s : ℕ}
    (S : Fin s → Finset (Fin d))
    (hne : ∀ r : Fin s, (S r).Nonempty)
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂)) :
    LinearIndependent R (fun r : Fin s ↦ (indicatorVec (S r) : Fin d → R)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  obtain ⟨i, hi⟩ := hne r
  have hval := congr_fun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single r] at hval
  · simpa [indicatorVec, hi] using hval
  · intro t _ htr
    have hni : i ∉ S t := Finset.disjoint_left.mp (hdisj htr.symm) hi
    simp [indicatorVec, hni]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma xyCoeff_bivToPS_eq_zero_of_lt_totalDegree {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 2) K) {j k : ℕ} (hjk : p.totalDegree < j + k) :
    xyCoeff (bivToPS p) j k = 0 := by
  rw [xyCoeff, bivToPS, Polynomial.coeff_map]
  change PowerSeries.coeff j (↑((bivToPolyXY p).coeff k) : PowerSeries K) = 0
  rw [Polynomial.coeff_coe]
  by_cases hk : (bivToPolyXY p).coeff k = 0
  · rw [hk, Polynomial.coeff_zero]
  · have hdeg := totalDegree_coeff_bivToPolyXY_le p k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma xyCoeff_mul_eq_zero_of_le {A : Type*} [Semiring A]
    {p q : Polynomial (PowerSeries A)} {dp dq : ℕ}
    (hp : ∀ j k, dp < j + k → xyCoeff p j k = 0)
    (hq : ∀ j k, dq < j + k → xyCoeff q j k = 0)
    {j k : ℕ} (hjk : dp + dq < j + k) :
    xyCoeff (p * q) j k = 0 := by
  rw [xyCoeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun cd hcd ↦ ?_
  have hab' : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
  have hcd' : cd.1 + cd.2 = j := Finset.mem_antidiagonal.mp hcd
  by_cases h1 : dp < cd.1 + ab.1
  · rw [hp cd.1 ab.1 h1, zero_mul]
  · have h2 : dq < cd.2 + ab.2 := by omega
    rw [hq cd.2 ab.2 h2, mul_zero]

/-- Helper lemma `xyCoeff_bivToPS_mul_deriv_eq_zero` for Lecerf's criterion. -/
theorem xyCoeff_bivToPS_mul_deriv_eq_zero {K : Type*} [CommRing K]
    {q p : MvPolynomial (Fin 2) K} {d : ℕ} (hsum : q.totalDegree + p.totalDegree ≤ d)
    {j k : ℕ} (hjk : d ≤ j + k) :
    xyCoeff (bivToPS q * (bivToPS p).derivative) j k = 0 ∧
      xyCoeff (bivToPS q * derivX (bivToPS p)) j k = 0 := by
  have hp_y : ∀ j' k', p.totalDegree - 1 < j' + k' → xyCoeff (bivToPS p).derivative j' k' = 0 := by
    intro j' k' h'
    rw [xyCoeff_derivative]
    by_cases hp0 : p.totalDegree = 0
    · have h0 : xyCoeff (bivToPS p) j' (k' + 1) = 0 :=
        xyCoeff_bivToPS_eq_zero_of_lt_totalDegree p (by omega)
      rw [h0, zero_mul]
    · have h0 : xyCoeff (bivToPS p) j' (k' + 1) = 0 :=
        xyCoeff_bivToPS_eq_zero_of_lt_totalDegree p (by omega)
      rw [h0, zero_mul]
  have hp_x : ∀ j' k', p.totalDegree - 1 < j' + k' → xyCoeff (derivX (bivToPS p)) j' k' = 0 := by
    intro j' k' h'
    rw [xyCoeff_derivX]
    have h0 : xyCoeff (bivToPS p) (j' + 1) k' = 0 :=
      xyCoeff_bivToPS_eq_zero_of_lt_totalDegree p (by omega)
    rw [h0, zero_mul]
  by_cases hp0 : p.totalDegree = 0
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp0
    have hbivC : bivToPS p = Polynomial.C (PowerSeries.C (p.coeff 0)) := by
      rw [hp0, bivToPS, bivToPolyXY]
      have hcomm := AlgEquiv.commutes (finLastEquiv K 1) (p.coeff 0)
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
        (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
      have h1 : finLastEquiv K 1 (MvPolynomial.C (p.coeff 0)) =
          Polynomial.C (MvPolynomial.C (p.coeff 0)) := by
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
      rw [h1]; simp
    rw [hbivC, Polynomial.derivative_C, derivX_C, PowerSeries.derivative_C, map_zero, mul_zero]
    simp [xyCoeff]
  · have hlt : q.totalDegree + (p.totalDegree - 1) < j + k := by omega
    exact ⟨xyCoeff_mul_eq_zero_of_le (fun _ _ h ↦ xyCoeff_bivToPS_eq_zero_of_lt_totalDegree q h)
        hp_y hlt,
      xyCoeff_mul_eq_zero_of_le (fun _ _ h ↦ xyCoeff_bivToPS_eq_zero_of_lt_totalDegree q h)
        hp_x hlt⟩

/-- Closedness identity in `K[[x]][y]`: for linear factors `h_i = y - μ_i(x)` with product `h` and
cofactors `hhat_i = ∏_{j ≠ i} h_j`, any linear combination `H = ∑ ℓ_i hhat_i ∂_y h_i`,
`G = ∑ ℓ_i hhat_i ∂_x h_i` satisfies `h (∂_y G - ∂_x H) = G ∂_y h - H ∂_x h`. -/
theorem closedness_identity {K : Type*} [CommRing K] {d : ℕ}
    (μ : Fin d → PowerSeries K) (ℓ : Fin d → K) :
    let h_f : Fin d → Polynomial (PowerSeries K) := fun i ↦ Polynomial.X - Polynomial.C (μ i)
    let h : Polynomial (PowerSeries K) := ∏ i : Fin d, h_f i
    let hhat : Fin d → Polynomial (PowerSeries K) := fun i ↦ ∏ j ∈ Finset.univ.erase i, h_f j
    let H : Polynomial (PowerSeries K) :=
      ∑ i : Fin d, Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * (h_f i).derivative)
    let G : Polynomial (PowerSeries K) :=
      ∑ i : Fin d, Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * derivX (h_f i))
    h * (G.derivative - derivX H) = G * h.derivative - H * derivX h := by
  intro h_f h hhat H G
  have hterm : ∀ i : Fin d,
      h * ((hhat i * derivX (h_f i)).derivative - derivX (hhat i * (h_f i).derivative)) =
        (hhat i * derivX (h_f i)) * h.derivative -
          (hhat i * (h_f i).derivative) * derivX h := by
    intro i
    have hsplit : h = hhat i * h_f i := by
      dsimp [h, hhat]
      rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hdy_i : (h_f i).derivative = 1 := by simp [h_f]
    have hdx_i : derivX (h_f i) = -Polynomial.C (PowerSeries.derivative (μ i)) := by
      simp [h_f]
    have hdy_dx : (derivX (h_f i)).derivative = 0 := by rw [hdx_i]; simp
    have hdx_dy : derivX (h_f i).derivative = 0 := by rw [hdy_i]; simp
    have hdh_y : h.derivative = (hhat i).derivative * h_f i + hhat i * (h_f i).derivative := by
      rw [hsplit, Polynomial.derivative_mul]
    have hdh_x : derivX h = derivX (hhat i) * h_f i + hhat i * derivX (h_f i) := by
      rw [hsplit, derivX_mul]
    rw [Polynomial.derivative_mul, hdy_dx, mul_zero, add_zero, derivX_mul, hdx_dy, mul_zero,
      add_zero, hdh_y, hdh_x]
    conv_lhs => rw [hsplit]
    ring
  have hG_dy : G.derivative =
      ∑ i : Fin d, Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * derivX (h_f i)).derivative := by
    dsimp [G]
    rw [Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  have hH_dx : derivX H =
      ∑ i : Fin d, Polynomial.C (PowerSeries.C (ℓ i)) * derivX (hhat i * (h_f i).derivative) := by
    dsimp [H]
    rw [derivX_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [derivX_mul, derivX_C, PowerSeries.derivative_C, map_zero, zero_mul, zero_add]
  rw [hG_dy, hH_dx, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc h * (Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * derivX (h_f i)).derivative -
          Polynomial.C (PowerSeries.C (ℓ i)) * derivX (hhat i * (h_f i).derivative))
      = Polynomial.C (PowerSeries.C (ℓ i)) *
          (h * ((hhat i * derivX (h_f i)).derivative -
            derivX (hhat i * (h_f i).derivative))) := by ring
    _ = Polynomial.C (PowerSeries.C (ℓ i)) *
          ((hhat i * derivX (h_f i)) * h.derivative -
            (hhat i * (h_f i).derivative) * derivX h) := by rw [hterm i]
    _ = Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * derivX (h_f i)) * h.derivative -
          Polynomial.C (PowerSeries.C (ℓ i)) * (hhat i * (h_f i).derivative) * derivX h := by
        ring

/-- `bivToPolyXY` commutes with finite sums. -/
theorem bivToPolyXY_sum {K ι : Type*} [CommRing K] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) :
    bivToPolyXY (∑ i ∈ s, f i) = ∑ i ∈ s, bivToPolyXY (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bivToPolyXY]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, bivToPolyXY_add, ih]

private lemma bivToPolyXY_monomial_xy {K : Type*} [CommRing K] (c : K) (j k : ℕ) :
    bivToPolyXY (MvPolynomial.C c * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ k) =
      Polynomial.C (Polynomial.monomial j c) * Polynomial.X ^ k := by
  simp only [bivToPolyXY, map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow,
    show (1 : Fin 2) = Fin.last 1 from rfl, finLastEquiv_X_last, Polynomial.map_X,
    show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, finLastEquiv_X_castSucc, Polynomial.map_C]
  have hC : finLastEquiv K 1 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    have hcomm := AlgEquiv.commutes (finLastEquiv K 1) c
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
      (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
    simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
  rw [hC, Polynomial.map_C, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul,
    Polynomial.C_pow]
  simp

/-- Truncate `P : Polynomial (PowerSeries K)` to total degree `≤ d - 1` as a bivariate polynomial
in `MvPolynomial (Fin 2) K`. -/
@[expose] noncomputable def truncBiv {K : Type*} [CommRing K] (d : ℕ)
    (P : Polynomial (PowerSeries K)) : MvPolynomial (Fin 2) K :=
  ∑ k ∈ Finset.range d, ∑ j ∈ Finset.range (d - k),
    MvPolynomial.C (xyCoeff P j k) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ k

private lemma bivToPolyXY_truncBiv {K : Type*} [CommRing K] (d : ℕ)
    (P : Polynomial (PowerSeries K)) :
    bivToPolyXY (truncBiv d P) = ∑ k ∈ Finset.range d,
      Polynomial.monomial k
        (∑ j ∈ Finset.range (d - k), Polynomial.monomial j (xyCoeff P j k)) := by
  dsimp only [truncBiv]
  rw [bivToPolyXY_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bivToPolyXY_sum, ← Polynomial.C_mul_X_pow_eq_monomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ bivToPolyXY_monomial_xy (xyCoeff P j k) j k

/-- Helper lemma `xyCoeff_bivToPS_truncBiv` for Lecerf's criterion. -/
theorem xyCoeff_bivToPS_truncBiv {K : Type*} [CommRing K] (d : ℕ)
    (P : Polynomial (PowerSeries K)) (j k : ℕ) :
    xyCoeff (bivToPS (truncBiv d P)) j k = if j + k < d then xyCoeff P j k else 0 := by
  have hbiv := bivToPolyXY_truncBiv d P
  rw [xyCoeff, bivToPS, Polynomial.coeff_map]
  change PowerSeries.coeff j (↑((bivToPolyXY (truncBiv d P)).coeff k) : PowerSeries K) = _
  rw [Polynomial.coeff_coe, hbiv]
  rw [show (∑ k' ∈ Finset.range d, Polynomial.monomial k'
      (∑ j' ∈ Finset.range (d - k'), Polynomial.monomial j' (xyCoeff P j' k'))).coeff k =
    ∑ k' ∈ Finset.range d, (Polynomial.monomial k'
      (∑ j' ∈ Finset.range (d - k'), Polynomial.monomial j' (xyCoeff P j' k'))).coeff k from
      map_sum (Polynomial.lcoeff (Polynomial K) k) _ _]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
      rw [show (∑ j' ∈ Finset.range (d - k), Polynomial.monomial j' (xyCoeff P j' k)).coeff j =
        ∑ j' ∈ Finset.range (d - k), (Polynomial.monomial j' (xyCoeff P j' k)).coeff j from
          map_sum (Polynomial.lcoeff K j) _ _]
      by_cases hj : j < d - k
      · have hjk : j + k < d := by omega
        simp only [hjk, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; rw [Polynomial.coeff_monomial]; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · have hjk : ¬ j + k < d := by omega
        simp only [hjk, ↓reduceIte]
        refine Finset.sum_eq_zero fun j' hj' ↦ ?_
        rw [Polynomial.coeff_monomial]
        have hne : j' ≠ j := by have := Finset.mem_range.mp hj'; omega
        simp [hne]
    · intro k' _ hne; rw [Polynomial.coeff_monomial]; simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · have hjk : ¬ j + k < d := by omega
    simp only [hjk, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun k' hk' ↦ by
      rw [Polynomial.coeff_monomial]
      have hne : k' ≠ k := by have := Finset.mem_range.mp hk'; omega
      simp [hne]), Polynomial.coeff_zero]

/-- Helper lemma `totalDegree_truncBiv_le` for Lecerf's criterion. -/
theorem totalDegree_truncBiv_le {K : Type*} [CommRing K] {d : ℕ} (hd : 1 ≤ d)
    (P : Polynomial (PowerSeries K)) :
    (truncBiv d P).totalDegree ≤ d - 1 := by
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · rw [Subsingleton.elim (truncBiv d P) 0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  dsimp only [truncBiv]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  have hk' : k < d := Finset.mem_range.mp hk
  have hj' : j < d - k := Finset.mem_range.mp hj
  have h1 : (MvPolynomial.C (xyCoeff P j k) * (MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) K) ^ j * (MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) K) ^ k).totalDegree ≤
      (MvPolynomial.C (xyCoeff P j k) * (MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) K) ^ j).totalDegree +
      ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ k).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h2 : (MvPolynomial.C (xyCoeff P j k) * (MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) K) ^ j).totalDegree ≤
      (MvPolynomial.C (xyCoeff P j k)).totalDegree +
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ j).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have hC : (MvPolynomial.C (xyCoeff P j k) : MvPolynomial (Fin 2) K).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hX0 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ j).totalDegree ≤ j := by
    have h := MvPolynomial.totalDegree_pow
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) j
    simpa only [MvPolynomial.totalDegree_X, mul_one] using h
  have hX1 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ k).totalDegree ≤ k := by
    have h := MvPolynomial.totalDegree_pow
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) k
    simpa only [MvPolynomial.totalDegree_X, mul_one] using h
  omega


end Papers.arxiv_2402_11915
