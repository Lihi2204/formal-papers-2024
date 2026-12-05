/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Franco Vivaldi, "Bezier
   curves and the Takagi function", arXiv:2401.16178, https://arxiv.org/abs/2401.16178, DOI:
   https://doi.org/10.1016/j.bulsci.2024.103543. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Bernstein

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# de Casteljau Subdivision, Homogeneous Block Forms, and Pascal Conjugacy

This module formalizes the algebraic theory of Bézier curve subdivision and its iterated
function system representations over an arbitrary commutative ring $R$, under standard Lean
axioms.

## Main declarations
* `Papers.arxiv_2401_16178.bernsteinVal`,
  `Papers.arxiv_2401_16178.eval_bernsteinPolynomial_eq_bernsteinVal`,
  `Papers.arxiv_2401_16178.sum_bernsteinVal_eq_one`.
* `Papers.arxiv_2401_16178.deCasteljauPoint`,
  `Papers.arxiv_2401_16178.deCasteljauPoint_eq_sum_bernstein`,
  `Papers.arxiv_2401_16178.leftSubdivPoint`, `Papers.arxiv_2401_16178.rightSubdivPoint`,
  `Papers.arxiv_2401_16178.leftSubdivMat`, `Papers.arxiv_2401_16178.rightSubdivMat`,
  `Papers.arxiv_2401_16178.leftSubdivMat_mulVec_one`,
  `Papers.arxiv_2401_16178.rightSubdivMat_mulVec_one`,
  `Papers.arxiv_2401_16178.isUnit_det_leftSubdivMat`,
  `Papers.arxiv_2401_16178.isUnit_det_rightSubdivMat`.
* `Papers.arxiv_2401_16178.homogBlockI`, `Papers.arxiv_2401_16178.homogBlockII`,
  `Papers.arxiv_2401_16178.homogBlockIII`, `Papers.arxiv_2401_16178.homogBlockIV`,
  `Papers.arxiv_2401_16178.antiDiagMat`,
  `Papers.arxiv_2401_16178.schaeferGoldmanMat`,
  `Papers.arxiv_2401_16178.det_schaeferGoldmanMat`,
  `Papers.arxiv_2401_16178.conj_leftSubdivMat_homogBlockII`,
  `Papers.arxiv_2401_16178.conj_rightSubdivMat_homogBlockII`.
* `Papers.arxiv_2401_16178.pascalMat`, `Papers.arxiv_2401_16178.pascalInvMat`,
  `Papers.arxiv_2401_16178.pascalInvMat_mul_pascalMat`,
  `Papers.arxiv_2401_16178.pascalMat_mul_pascalInvMat`,
  `Papers.arxiv_2401_16178.bezierConjugateSum`,
  `Papers.arxiv_2401_16178.bezierUpperTriangEntry`,
  `Papers.arxiv_2401_16178.pascalInvMat_mul_leftSubdivMat_mul_pascalMat`,
  `Papers.arxiv_2401_16178.pascalInvMat_mul_rightSubdivMat_mul_pascalMat`,
  `Papers.arxiv_2401_16178.bezierConjugateSum_succ_succ_eq`,
  `Papers.arxiv_2401_16178.bezierConjugateSum_succ_succ_succ`,
  `Papers.arxiv_2401_16178.bezierConjugateSum_diag_succ`.

## Source correspondence
Section 3 of Lenka Ptáčková and Franco Vivaldi,
*Bézier curves and the Takagi function* (`arXiv:2401.16178`):
* de Casteljau algorithm & subdivision matrices:
  `Papers.arxiv_2401_16178.deCasteljauPoint`, `Papers.arxiv_2401_16178.leftSubdivPoint`,
  `Papers.arxiv_2401_16178.rightSubdivPoint`, `Papers.arxiv_2401_16178.leftSubdivMat`,
  `Papers.arxiv_2401_16178.rightSubdivMat`.
* Homogeneous block representations & Schaefer–Goldman similarity:
  `Papers.arxiv_2401_16178.homogBlockI`–`homogBlockIV`,
  `Papers.arxiv_2401_16178.antiDiagMat`, `Papers.arxiv_2401_16178.schaeferGoldmanMat`,
  `Papers.arxiv_2401_16178.det_schaeferGoldmanMat`.
* Simultaneous upper-triangularization and Corollary: `Papers.arxiv_2401_16178.pascalMat`,
  `Papers.arxiv_2401_16178.pascalInvMat`,
  `Papers.arxiv_2401_16178.pascalInvMat_mul_leftSubdivMat_mul_pascalMat`,
  `Papers.arxiv_2401_16178.pascalInvMat_mul_rightSubdivMat_mul_pascalMat`,
  `Papers.arxiv_2401_16178.bezierConjugateSum_succ_succ_eq`,
  `Papers.arxiv_2401_16178.bezierConjugateSum_succ_succ_succ`,
  `Papers.arxiv_2401_16178.bezierConjugateSum_diag_succ`,
  `Papers.arxiv_2401_16178.erratum_cor_identities_counterexample`.

## Formalization notes
* Corollary (`\label{eq:Identities}`, `Takagi_bulsci_final.tex`, lines 860–872): the second
  displayed identity writes $T^{(n+1)}_{j+1,j+1} = (1 - t)\,T^{(n)}_{i,j}$
  ($i, j = 0, \dots, n$), whereas $T^{(n)}_{i,j}$ depends on $i$ (vanishing for $i > j$ and
  equaling $(1 - t)^j$ for $i = j$, so that $(1 - t)\,T^{(n)}_{j,j} = (1 - t)^{j+1}$). The
  counterexample at $n = 1, j = 1, i = 0, t = 0$ is `erratum_cor_identities_counterexample`,
  and the intended single-character LHS repair
  $T^{(n+1)}_{i+1,j+1} = (1 - t)\,T^{(n)}_{i,j}$ for all $0 \le i, j \le n$ is
  `bezierConjugateSum_succ_succ_succ` (with diagonal case $i = j$ in
  `bezierConjugateSum_diag_succ`; see `Papers/arxiv_2401_16178/README.md`).
-/

public section

namespace Papers.arxiv_2401_16178

open scoped Matrix

/-! ### Bernstein Basis Polynomials -/

/-- Value $B_j^n(t) = \binom{n}{j} t^j (1 - t)^{n - j}$ of the $j$-th degree-$n$ Bernstein
basis polynomial at parameter $t$. -/
def bernsteinVal {R : Type*} [CommRing R] (n j : ℕ) (t : R) : R :=
  (n.choose j : R) * t ^ j * (1 - t) ^ (n - j)

/-- Unfolding lemma for `bernsteinVal`. -/
theorem bernsteinVal_def {R : Type*} [CommRing R] (n j : ℕ) (t : R) :
    bernsteinVal n j t = (n.choose j : R) * t ^ j * (1 - t) ^ (n - j) := by
  unfold bernsteinVal; rfl

/-- Out-of-range Bernstein basis values vanish when $n < j$. -/
@[simp]
theorem bernsteinVal_of_lt {R : Type*} [CommRing R] {n j : ℕ} (h : n < j) (t : R) :
    bernsteinVal n j t = 0 := by
  simp [bernsteinVal_def, Nat.choose_eq_zero_of_lt h]

/-- At degree $0$ and index $0$, $B_0^0(t) = 1$. -/
theorem bernsteinVal_zero_zero {R : Type*} [CommRing R] (t : R) :
    bernsteinVal 0 0 t = 1 := by
  simp [bernsteinVal_def]

/-- Left boundary Bernstein polynomial $B_0^n(t) = (1 - t)^n$. -/
@[simp]
theorem bernsteinVal_zero_right {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    bernsteinVal n 0 t = (1 - t) ^ n := by
  simp [bernsteinVal_def]

/-- Right boundary Bernstein polynomial $B_n^n(t) = t^n$. -/
@[simp]
theorem bernsteinVal_self {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    bernsteinVal n n t = t ^ n := by
  simp [bernsteinVal_def]

/-- Evaluation of Mathlib's `bernsteinPolynomial R n j` at $t$ equals `bernsteinVal n j t`. -/
theorem eval_bernsteinPolynomial_eq_bernsteinVal {R : Type*} [CommRing R]
    (n j : ℕ) (t : R) :
    (bernsteinPolynomial R n j).eval t = bernsteinVal n j t := by
  simp [bernsteinPolynomial, bernsteinVal_def]

/-- Partition of unity $\sum_{j=0}^n B_j^n(t) = 1$ for Bernstein basis values. -/
theorem sum_bernsteinVal_eq_one {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    ∑ j ∈ Finset.range (n + 1), bernsteinVal n j t = 1 := by
  have h := add_pow t (1 - t) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bernsteinVal_def]
  ring

/-- Pascal recurrence $B_{j+1}^{n+1}(t) = t\,B_j^n(t) + (1 - t)\,B_{j+1}^n(t)$. -/
theorem bernsteinVal_succ {R : Type*} [CommRing R] (n j : ℕ) (t : R) :
    bernsteinVal (n + 1) (j + 1) t =
      t * bernsteinVal n j t + (1 - t) * bernsteinVal n (j + 1) t := by
  rcases lt_trichotomy j n with hlt | rfl | hgt
  · have h1 : n + 1 - (j + 1) = n - j := by omega
    have h2 : n - j = (n - (j + 1)) + 1 := by omega
    simp only [bernsteinVal_def, Nat.choose_succ_succ, Nat.cast_add, h1]
    rw [h2, pow_succ t j, pow_succ (1 - t) (n - (j + 1))]
    ring
  · simp [pow_succ']
  · have h1 : n + 1 < j + 1 := by omega
    have h2 : n < j + 1 := by omega
    simp [bernsteinVal_of_lt h1, bernsteinVal_of_lt hgt, bernsteinVal_of_lt h2]

/-! ### Recursive de Casteljau Algorithm and Subdivision Matrices -/

/-- Recursive de Casteljau interpolation point $\mathbf{p}_i^k(t)$ at level $k$ and index $i$. -/
def deCasteljauPoint {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ → V) (t : R) : ℕ → ℕ → V
  | 0, i => p i
  | k + 1, i => (1 - t) • deCasteljauPoint p t k i + t • deCasteljauPoint p t k (i + 1)

/-- At level $0$, `deCasteljauPoint` returns the original control point $\mathbf{p}_i$. -/
@[simp]
theorem deCasteljauPoint_zero {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ → V) (t : R) (i : ℕ) :
    deCasteljauPoint p t 0 i = p i := by
  simp [deCasteljauPoint]

/-- Step recurrence $\mathbf{p}_i^{k+1}(t) = (1-t)\mathbf{p}_i^k(t) + t\mathbf{p}_{i+1}^k(t)$. -/
theorem deCasteljauPoint_succ {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ → V) (t : R) (k i : ℕ) :
    deCasteljauPoint p t (k + 1) i =
      (1 - t) • deCasteljauPoint p t k i + t • deCasteljauPoint p t k (i + 1) := by
  simp [deCasteljauPoint]

/-- Equivalence of the de Casteljau pyramid point $\mathbf{p}_i^k(t)$ with the Bernstein-basis
combination $\sum_{j=0}^k B_j^k(t)\,\mathbf{p}_{i+j}$. -/
theorem deCasteljauPoint_eq_sum_bernstein {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ → V) (t : R) (k i : ℕ) :
    deCasteljauPoint p t k i = ∑ j ∈ Finset.range (k + 1), bernsteinVal k j t • p (i + j) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [deCasteljauPoint_succ, ih i, ih (i + 1), Finset.smul_sum, Finset.smul_sum]
    have hsplit1 :
        ∑ j ∈ Finset.range (k + 1), (1 - t) • (bernsteinVal k j t • p (i + j)) =
          ((1 - t) * bernsteinVal k 0 t) • p i +
            ∑ j ∈ Finset.range k,
              ((1 - t) * bernsteinVal k (j + 1) t) • p (i + (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp [smul_smul, add_comm]
    have hsplit2 :
        ∑ j ∈ Finset.range (k + 1), t • (bernsteinVal k j t • p (i + 1 + j)) =
          (∑ j ∈ Finset.range k, (t * bernsteinVal k j t) • p (i + (j + 1))) +
            (t * bernsteinVal k k t) • p (i + (k + 1)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, show i + 1 + j = i + (j + 1) by omega]
      · rw [smul_smul, show i + 1 + k = i + (k + 1) by omega]
    rw [hsplit1, hsplit2]
    have hrhs1 :
        ∑ j ∈ Finset.range (k + 2), bernsteinVal (k + 1) j t • p (i + j) =
          bernsteinVal (k + 1) 0 t • p i +
            ∑ j ∈ Finset.range (k + 1), bernsteinVal (k + 1) (j + 1) t • p (i + (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      exact add_comm _ _
    rw [hrhs1, Finset.sum_range_succ]
    have h0 : (1 - t) * bernsteinVal k 0 t = bernsteinVal (k + 1) 0 t := by
      simp [pow_succ']
    have htop : t * bernsteinVal k k t = bernsteinVal (k + 1) (k + 1) t := by
      simp [pow_succ']
    have hmid :
        (∑ j ∈ Finset.range k,
          (((1 - t) * bernsteinVal k (j + 1) t) • p (i + (j + 1)) +
            (t * bernsteinVal k j t) • p (i + (j + 1)))) =
          ∑ j ∈ Finset.range k, bernsteinVal (k + 1) (j + 1) t • p (i + (j + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul, bernsteinVal_succ, add_comm]
    rw [h0, htop, ← add_assoc, add_assoc (bernsteinVal (k + 1) 0 t • p i),
      ← Finset.sum_add_distrib, hmid, add_assoc]

/-- Apex evaluation $\mathbf{p}_0^n(t) = \sum_{j=0}^n B_j^n(t)\,\mathbf{p}_j$. -/
theorem deCasteljauPoint_top_eq_sum_bernstein {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (p : ℕ → V) (t : R) (n : ℕ) :
    deCasteljauPoint p t n 0 = ∑ j ∈ Finset.range (n + 1), bernsteinVal n j t • p j := by
  simpa using deCasteljauPoint_eq_sum_bernstein p t n 0

/-- Left subdivision control point $\mathbf{l}_i(t) = \sum_{j=0}^i B_j^i(t)\,\mathbf{p}_j$. -/
def leftSubdivPoint {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ → V) (t : R) (i : ℕ) : V :=
  ∑ j ∈ Finset.range (i + 1), bernsteinVal i j t • p j

/-- Unfolding lemma for `leftSubdivPoint`. -/
theorem leftSubdivPoint_def {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ → V) (t : R) (i : ℕ) :
    leftSubdivPoint p t i = ∑ j ∈ Finset.range (i + 1), bernsteinVal i j t • p j := by
  unfold leftSubdivPoint; rfl

/-- Left subdivision control points coincide with the left edge $\mathbf{p}_0^i(t)$ of the
de Casteljau pyramid. -/
theorem leftSubdivPoint_eq_deCasteljauPoint {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (p : ℕ → V) (t : R) (i : ℕ) :
    leftSubdivPoint p t i = deCasteljauPoint p t i 0 := by
  rw [leftSubdivPoint_def, deCasteljauPoint_top_eq_sum_bernstein]

/-- Right subdivision control point
$\mathbf{r}_i(t) = \sum_{j=i}^n B_{n-j}^{n-i}(t)\,\mathbf{p}_{i+n-j}$. -/
def rightSubdivPoint {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ → V) (t : R) (n i : ℕ) : V :=
  ∑ j ∈ Finset.Icc i n, bernsteinVal (n - i) (n - j) t • p (i + n - j)

/-- Unfolding lemma for `rightSubdivPoint`. -/
theorem rightSubdivPoint_def {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ → V) (t : R) (n i : ℕ) :
    rightSubdivPoint p t n i =
      ∑ j ∈ Finset.Icc i n, bernsteinVal (n - i) (n - j) t • p (i + n - j) := by
  unfold rightSubdivPoint; rfl

/-- Reindexed form $\mathbf{r}_i(t) = \sum_{j=i}^n B_{j-i}^{n-i}(t)\,\mathbf{p}_j$ of the
right subdivision control points. -/
theorem rightSubdivPoint_eq_sum_Icc {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p : ℕ → V) (t : R) (n i : ℕ) :
    rightSubdivPoint p t n i =
      ∑ j ∈ Finset.Icc i n, bernsteinVal (n - i) (j - i) t • p j := by
  rw [rightSubdivPoint_def]
  refine Finset.sum_bij (fun j _ ↦ i + n - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨i + n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    congr 2
    omega

/-- Right subdivision control points coincide with the right edge $\mathbf{p}_i^{n-i}(t)$ of
the de Casteljau pyramid. -/
theorem rightSubdivPoint_eq_deCasteljauPoint {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (p : ℕ → V) (t : R) {n i : ℕ} (hin : i ≤ n) :
    rightSubdivPoint p t n i = deCasteljauPoint p t (n - i) i := by
  rw [rightSubdivPoint_eq_sum_Icc p t n i, deCasteljauPoint_eq_sum_bernstein]
  refine Finset.sum_bij (fun j _ ↦ j - i) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨i + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    congr 2
    omega

/-- Left de Casteljau subdivision matrix $\mathbf{L}(t)$ of size $(n + 1) \times (n + 1)$,
with lower-triangular entries $\mathbf{L}(t)_{i,j} = B_j^i(t)$ for $j \le i$. -/
def leftSubdivMat {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ if j.1 ≤ i.1 then bernsteinVal i.1 j.1 t else 0

/-- Unfolding lemma for `leftSubdivMat`. -/
theorem leftSubdivMat_def {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    leftSubdivMat n t =
      Matrix.of fun i j ↦ if j.1 ≤ i.1 then bernsteinVal i.1 j.1 t else 0 := by
  unfold leftSubdivMat; rfl

/-- Entry formula for `leftSubdivMat`. -/
@[simp, grind =]
theorem leftSubdivMat_apply {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (i j : Fin (n + 1)) :
    leftSubdivMat n t i j = if j.1 ≤ i.1 then bernsteinVal i.1 j.1 t else 0 := by
  unfold leftSubdivMat; rfl

/-- Right de Casteljau subdivision matrix $\mathbf{R}(t)$ of size $(n + 1) \times (n + 1)$,
with upper-triangular entries $\mathbf{R}(t)_{i,j} = B_{j-i}^{n-i}(t)$ for $i \le j$. -/
def rightSubdivMat {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 then bernsteinVal (n - i.1) (j.1 - i.1) t else 0

/-- Unfolding lemma for `rightSubdivMat`. -/
theorem rightSubdivMat_def {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    rightSubdivMat n t =
      Matrix.of fun i j ↦ if i.1 ≤ j.1 then bernsteinVal (n - i.1) (j.1 - i.1) t else 0 := by
  unfold rightSubdivMat; rfl

/-- Entry formula for `rightSubdivMat`. -/
@[simp, grind =]
theorem rightSubdivMat_apply {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (i j : Fin (n + 1)) :
    rightSubdivMat n t i j =
      if i.1 ≤ j.1 then bernsteinVal (n - i.1) (j.1 - i.1) t else 0 := by
  unfold rightSubdivMat; rfl

/-- Multiplying a control-point vector by `leftSubdivMat n t` yields `leftSubdivPoint`. -/
theorem leftSubdivMat_mulVec_eq_leftSubdivPoint {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (p : ℕ → R) (i : Fin (n + 1)) :
    (leftSubdivMat n t *ᵥ fun j : Fin (n + 1) ↦ p j.1) i = leftSubdivPoint p t i.1 := by
  simp only [Matrix.mulVec, dotProduct, leftSubdivMat_apply, leftSubdivPoint_def, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (if j ≤ i.1 then bernsteinVal i.1 j t else 0) * p j) (n + 1)]
  have hi : i.1 + 1 ≤ n + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_mono hi)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [show j ≤ i.1 by omega]
  · intro j _ hj
    rw [Finset.mem_range] at hj
    simp [show ¬ j ≤ i.1 by omega]

/-- Multiplying a control-point vector by `rightSubdivMat n t` yields `rightSubdivPoint`. -/
theorem rightSubdivMat_mulVec_eq_rightSubdivPoint {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (p : ℕ → R) (i : Fin (n + 1)) :
    (rightSubdivMat n t *ᵥ fun j : Fin (n + 1) ↦ p j.1) i = rightSubdivPoint p t n i.1 := by
  rw [rightSubdivPoint_eq_sum_Icc p t n i.1]
  simp only [Matrix.mulVec, dotProduct, rightSubdivMat_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (if i.1 ≤ j then bernsteinVal (n - i.1) (j - i.1) t else 0) * p j) (n + 1)]
  have hsub : Finset.Icc i.1 n ⊆ Finset.range (n + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    simp [hj.1]
  · intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Icc] at hj2
    simp [show ¬ i.1 ≤ j by omega]

/-- Row-stochasticity of $\mathbf{L}(t)$: the all-ones vector is an eigenvector with
eigenvalue $1$. -/
theorem leftSubdivMat_mulVec_one {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    leftSubdivMat n t *ᵥ (fun _ ↦ (1 : R)) = fun _ ↦ 1 := by
  ext i
  rw [leftSubdivMat_mulVec_eq_leftSubdivPoint n t (fun _ ↦ (1 : R)) i]
  simpa [leftSubdivPoint_def] using sum_bernsteinVal_eq_one i.1 t

/-- Row-stochasticity of $\mathbf{R}(t)$: the all-ones vector is an eigenvector with
eigenvalue $1$. -/
theorem rightSubdivMat_mulVec_one {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    rightSubdivMat n t *ᵥ (fun _ ↦ (1 : R)) = fun _ ↦ 1 := by
  ext i
  rw [rightSubdivMat_mulVec_eq_rightSubdivPoint n t (fun _ ↦ (1 : R)) i,
    rightSubdivPoint_eq_deCasteljauPoint (fun _ ↦ (1 : R)) t (by omega : i.1 ≤ n),
    deCasteljauPoint_eq_sum_bernstein]
  simpa using sum_bernsteinVal_eq_one (n - i.1) t

/-- $\mathbf{L}(t)$ is lower triangular (`BlockTriangular OrderDual.toDual`). -/
theorem leftSubdivMat_isLowerTriangular {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (leftSubdivMat n t).BlockTriangular OrderDual.toDual := by
  intro i j hij
  change i.1 < j.1 at hij
  rw [leftSubdivMat_apply]
  split_ifs with h
  · exact absurd h (Nat.not_le_of_gt hij)
  · rfl

/-- $\mathbf{R}(t)$ is upper triangular. -/
theorem rightSubdivMat_isUpperTriangular {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (rightSubdivMat n t).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [show ¬ i.1 ≤ j.1 by omega]

/-- Diagonal entries $\mathbf{L}(t)_{i,i} = t^i$. -/
theorem leftSubdivMat_diag {R : Type*} [CommRing R] (n : ℕ) (t : R) (i : Fin (n + 1)) :
    leftSubdivMat n t i i = t ^ i.1 := by
  simp

/-- Diagonal entries $\mathbf{R}(t)_{i,i} = (1 - t)^{n - i}$. -/
theorem rightSubdivMat_diag {R : Type*} [CommRing R] (n : ℕ) (t : R) (i : Fin (n + 1)) :
    rightSubdivMat n t i i = (1 - t) ^ (n - i.1) := by
  simp

/-- Determinant of the lower-triangular left subdivision matrix $\mathbf{L}(t)$. -/
theorem det_leftSubdivMat {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (leftSubdivMat n t).det = ∏ i : Fin (n + 1), t ^ i.1 := by
  rw [(leftSubdivMat_isLowerTriangular n t).det_eq_prod_diag OrderDual.toDual.injective]
  simp

/-- Determinant of the upper-triangular right subdivision matrix $\mathbf{R}(t)$. -/
theorem det_rightSubdivMat {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (rightSubdivMat n t).det = ∏ i : Fin (n + 1), (1 - t) ^ (n - i.1) := by
  rw [(rightSubdivMat_isUpperTriangular n t).det_eq_prod_diag fun _ _ h ↦ h]
  simp

/-- $\mathbf{L}(t)$ has unit determinant whenever $t$ is a unit. -/
theorem isUnit_det_leftSubdivMat {R : Type*} [CommRing R] {n : ℕ} {t : R} (ht : IsUnit t) :
    IsUnit (leftSubdivMat n t).det := by
  rw [det_leftSubdivMat]
  exact Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
    fun i _ ↦ ht.pow i.1

/-- $\mathbf{R}(t)$ has unit determinant whenever $1 - t$ is a unit. -/
theorem isUnit_det_rightSubdivMat {R : Type*} [CommRing R] {n : ℕ} {t : R} (ht : IsUnit (1 - t)) :
    IsUnit (rightSubdivMat n t).det := by
  rw [det_rightSubdivMat]
  exact Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
    fun i _ ↦ ht.pow (n - i.1)

/-! ### Homogeneous Block Matrix Forms I–IV and Schaefer–Goldman Similarity -/

/-- Type-I homogeneous block matrix $\begin{pmatrix} A & b \\ 0 & 1 \end{pmatrix}$ of size
$(n + 1) \times (n + 1)$ acting on column vectors with homogeneous component in the last
coordinate. -/
def homogBlockI {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ A i' j') j) i

/-- Type-II homogeneous block matrix $\begin{pmatrix} A & 0 \\ b & 1 \end{pmatrix}$ of size
$(n + 1) \times (n + 1)$ acting on row vectors with homogeneous component in the last
coordinate. -/
def homogBlockII {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 b j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A i' j') j) i

/-- Type-III homogeneous block matrix $\begin{pmatrix} 1 & b \\ 0 & A \end{pmatrix}$ of size
$(n + 1) \times (n + 1)$ acting on row vectors with homogeneous component in the first
coordinate. -/
def homogBlockIII {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 b j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i

/-- Type-IV homogeneous block matrix $\begin{pmatrix} 1 & 0 \\ b & A \end{pmatrix}$ of size
$(n + 1) \times (n + 1)$ acting on column vectors with homogeneous component in the first
coordinate. -/
def homogBlockIV {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (b i') (fun j' ↦ A i' j') j) i

/-- Unfolding lemma for `homogBlockI`. -/
theorem homogBlockI_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    homogBlockI A b = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ A i' j') j) i := by
  unfold homogBlockI; rfl

/-- Unfolding lemma for `homogBlockII`. -/
theorem homogBlockII_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    homogBlockII A b = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 b j)
        (fun i' ↦ Fin.lastCases 0 (fun j' ↦ A i' j') j) i := by
  unfold homogBlockII; rfl

/-- Unfolding lemma for `homogBlockIII`. -/
theorem homogBlockIII_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    homogBlockIII A b = Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 b j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i := by
  unfold homogBlockIII; rfl

/-- Unfolding lemma for `homogBlockIV`. -/
theorem homogBlockIV_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    homogBlockIV A b = Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases (b i') (fun j' ↦ A i' j') j) i := by
  unfold homogBlockIV; rfl

/-- Transposition relates type-I and type-II homogeneous block forms. -/
theorem homogBlockI_transpose {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    (homogBlockI A b)ᵀ = homogBlockII Aᵀ b := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [homogBlockI_def, homogBlockII_def]

/-- Transposition relates type-III and type-IV homogeneous block forms. -/
theorem homogBlockIII_transpose {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    (homogBlockIII A b)ᵀ = homogBlockIV Aᵀ b := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [homogBlockIII_def, homogBlockIV_def]

/-- Anti-diagonal reversal matrix $\mathbf{J}$ of size $(n + 1) \times (n + 1)$ with ones on
the secondary diagonal $i + j = n$. -/
def antiDiagMat {R : Type*} [CommRing R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ if i.1 + j.1 = n then 1 else 0

/-- Unfolding lemma for `antiDiagMat`. -/
theorem antiDiagMat_def {R : Type*} [CommRing R] (n : ℕ) :
    antiDiagMat (R := R) n = Matrix.of fun i j ↦ if i.1 + j.1 = n then 1 else 0 := by
  unfold antiDiagMat; rfl

/-- Entry formula for `antiDiagMat`. -/
@[simp, grind =]
theorem antiDiagMat_apply {R : Type*} [CommRing R] (n : ℕ) (i j : Fin (n + 1)) :
    antiDiagMat (R := R) n i j = if i.1 + j.1 = n then 1 else 0 := by
  unfold antiDiagMat; rfl

/-- The anti-diagonal matrix is an involution: $\mathbf{J}^2 = \mathbf{I}_{n+1}$. -/
theorem antiDiagMat_mul_self {R : Type*} [CommRing R] (n : ℕ) :
    antiDiagMat (R := R) n * antiDiagMat n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, antiDiagMat_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨n - i.1, by omega⟩]
  · simp only [Fin.ext_iff, show i.1 + (n - i.1) = n by omega, ↓reduceIte, one_mul]
    by_cases hij : i.1 = j.1
    · simp [hij, show n - j.1 + j.1 = n by omega]
    · simp [hij, show n - i.1 + j.1 ≠ n by omega]
  · intro k _ hk
    have hk' : k.1 ≠ n - i.1 := fun h ↦ hk (Fin.ext h)
    simp [show i.1 + k.1 ≠ n by omega]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Conjugating a matrix by `antiDiagMat n` reverses both rows and columns via `Fin.rev`. -/
theorem antiDiagMat_mul_mul_antiDiagMat {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    antiDiagMat (R := R) n * M * antiDiagMat n = M.submatrix Fin.rev Fin.rev := by
  ext i j
  simp only [Matrix.mul_apply, antiDiagMat_apply, Matrix.submatrix_apply, Fin.rev]
  rw [Finset.sum_eq_single ⟨n - j.1, by omega⟩]
  · rw [Finset.sum_eq_single ⟨n - i.1, by omega⟩]
    · simp [show i.1 + (n - i.1) = n by omega, show n - j.1 + j.1 = n by omega]
    · intro k _ hk
      have hk' : k.1 ≠ n - i.1 := fun h ↦ hk (Fin.ext h)
      simp [show i.1 + k.1 ≠ n by omega]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · intro l _ hl
    have hl' : l.1 ≠ n - j.1 := fun h ↦ hl (Fin.ext h)
    simp [show l.1 + j.1 ≠ n by omega]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Anti-diagonal conjugation sends type-I homogeneous block form to type-IV form. -/
theorem antiDiagMat_mul_homogBlockI_mul_antiDiagMat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    antiDiagMat (R := R) n * homogBlockI A b * antiDiagMat n =
      homogBlockIV (A.submatrix Fin.rev Fin.rev) (b ∘ Fin.rev) := by
  rw [antiDiagMat_mul_mul_antiDiagMat]
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [homogBlockI_def, homogBlockIV_def, Fin.rev_zero, Fin.rev_succ]

/-- Anti-diagonal conjugation sends type-II homogeneous block form to type-III form. -/
theorem antiDiagMat_mul_homogBlockII_mul_antiDiagMat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    antiDiagMat (R := R) n * homogBlockII A b * antiDiagMat n =
      homogBlockIII (A.submatrix Fin.rev Fin.rev) (b ∘ Fin.rev) := by
  rw [antiDiagMat_mul_mul_antiDiagMat]
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [homogBlockII_def, homogBlockIII_def, Fin.rev_zero, Fin.rev_succ]

/-- Any $(n + 1) \times (n + 1)$ matrix whose last column is $\mathbf{e}_n$ has type-II
homogeneous block form. -/
theorem eq_homogBlockII_of_col_last {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hcol : ∀ i, M i (Fin.last n) = Pi.single (M := fun _ : Fin (n + 1) ↦ R) (Fin.last n) 1 i) :
    M = homogBlockII (M.submatrix Fin.castSucc Fin.castSucc)
      (fun j ↦ M (Fin.last n) (Fin.castSucc j)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simpa [homogBlockII_def] using hcol (Fin.last n)
  · simp [homogBlockII_def]
  · simpa [homogBlockII_def, Fin.castSucc_ne_last] using hcol (Fin.castSucc i')
  · simp [homogBlockII_def]

/-- Schaefer–Goldman basis-change matrix $\mathbf{P}$ built from a control-point vector
$\mathbf{p} \in R^{n+1}$ ($n \ge 1$): column $0$ is $\mathbf{p}$, middle columns
$0 < j < n$ are $\mathbf{e}_{j-1}$, and column $n$ is the all-ones vector. -/
def schaeferGoldmanMat {R : Type*} [CommRing R] {n : ℕ} (_hn : 1 ≤ n)
    (p : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    if j.1 = 0 then p i else if j.1 = n then 1 else if i.1 + 1 = j.1 then 1 else 0

/-- Unfolding lemma for `schaeferGoldmanMat`. -/
theorem schaeferGoldmanMat_def {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → R) :
    schaeferGoldmanMat hn p = Matrix.of fun i j ↦
      if j.1 = 0 then p i else if j.1 = n then 1 else if i.1 + 1 = j.1 then 1 else 0 := by
  unfold schaeferGoldmanMat; rfl

/-- Entry formula for `schaeferGoldmanMat`. -/
@[simp, grind =]
theorem schaeferGoldmanMat_apply {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → R) (i j : Fin (n + 1)) :
    schaeferGoldmanMat hn p i j =
      if j.1 = 0 then p i else if j.1 = n then 1 else if i.1 + 1 = j.1 then 1 else 0 := by
  unfold schaeferGoldmanMat; rfl

/-- Column $0$ of `schaeferGoldmanMat hn p` is `p`. -/
theorem schaeferGoldmanMat_col_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → R) (i : Fin (n + 1)) :
    schaeferGoldmanMat hn p i 0 = p i := by
  simp

/-- Middle columns $0 < j < n$ of `schaeferGoldmanMat hn p` are standard basis vectors
$\mathbf{e}_{j-1}$. -/
theorem schaeferGoldmanMat_col_mid {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → R) (i j : Fin (n + 1)) (hj0 : 0 < j.1) (hjn : j.1 < n) :
    schaeferGoldmanMat hn p i j =
      Pi.single (M := fun _ : Fin (n + 1) ↦ R) ⟨j.1 - 1, by omega⟩ 1 i := by
  simp only [schaeferGoldmanMat_apply, show j.1 ≠ 0 by omega, ↓reduceIte,
    show j.1 ≠ n by omega, Pi.single_apply, Fin.ext_iff]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Last column of `schaeferGoldmanMat hn p` is the all-ones vector. -/
theorem schaeferGoldmanMat_col_last {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → R) (i : Fin (n + 1)) :
    schaeferGoldmanMat hn p i (Fin.last n) = 1 := by
  simp [show n ≠ 0 by omega]

/-- Determinant of the Schaefer–Goldman matrix:
$\det \mathbf{P} = (-1)^{n - 1} (p_{n - 1} - p_n)$. -/
theorem det_schaeferGoldmanMat {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → R) :
    (schaeferGoldmanMat hn p).det =
      (-1 : R) ^ (n - 1) * (p ⟨n - 1, by omega⟩ - p ⟨n, by omega⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    rw [Matrix.det_fin_two]
    simp [schaeferGoldmanMat_apply]
  | succ m ih =>
    rw [Matrix.det_succ_column _ ⟨1, by omega⟩]
    rw [Finset.sum_eq_single 0]
    · have hsub :
          (schaeferGoldmanMat (by omega : 1 ≤ m + 1 + 1) p).submatrix
              (Fin.succAbove 0) (Fin.succAbove ⟨1, by omega⟩) =
            schaeferGoldmanMat (by omega : 1 ≤ m + 1) (fun r : Fin (m + 2) ↦ p r.succ) := by
        ext r c
        simp only [Matrix.submatrix_apply, schaeferGoldmanMat_apply, Fin.succAbove_zero]
        by_cases hc0 : c.1 = 0
        · have hc_eq : c = 0 := Fin.ext hc0
          subst hc_eq
          simp
        · have hc_ne : c ≠ 0 := fun h ↦ hc0 (congrArg Fin.val h)
          obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.mpr hc_ne
          have hlt : (⟨1, by omega⟩ : Fin (m + 1 + 1 + 1)) ≤ c'.succ.castSucc := by
            rw [Fin.le_def]
            simp
          rw [Fin.succAbove_of_le_castSucc _ _ hlt]
          simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, add_left_inj]
      rw [hsub, ih]
      simp only [Fin.val_zero, zero_add, pow_one, schaeferGoldmanMat_apply, one_ne_zero,
        ↓reduceIte, show (1 : ℕ) ≠ m + 1 + 1 by omega, mul_one, Fin.succ_mk]
      have hp2 :
          (⟨m.succ + 1, by omega⟩ : Fin ((m + 1).succ + 1)) =
            ⟨(m + 1).succ, by omega⟩ := by
        ext; simp
      simp only [hp2, Nat.succ_sub_one, pow_succ']
      ring
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [schaeferGoldmanMat_apply, hi0]
    · intro h
      exact False.elim (h (Finset.mem_univ _))

/-- Invertibility criterion for `schaeferGoldmanMat hn p`: $\det \mathbf{P}$ is a unit if and
only if $p_{n - 1} - p_n$ is a unit. -/
theorem isUnit_det_schaeferGoldmanMat_iff {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → R) :
    IsUnit (schaeferGoldmanMat hn p).det ↔ IsUnit (p ⟨n - 1, by omega⟩ - p ⟨n, by omega⟩) := by
  rw [det_schaeferGoldmanMat, IsUnit.mul_iff]
  exact and_iff_right (IsUnit.pow (n - 1) isUnit_neg_one)

/-- Similarity of a row-stochastic matrix by an invertible matrix $\mathbf{P}$ whose last
column is all ones produces a type-II homogeneous block matrix. -/
theorem conj_rowStochastic_homogBlockII {R : Type*} [CommRing R] {n : ℕ}
    (M P : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hM : M *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (hP_col : ∀ i, P i (Fin.last n) = 1)
    (hP_inv : IsUnit P.det) :
    P⁻¹ * M * P = homogBlockII
      ((P⁻¹ * M * P).submatrix Fin.castSucc Fin.castSucc)
      (fun j ↦ (P⁻¹ * M * P) (Fin.last n) (Fin.castSucc j)) := by
  refine eq_homogBlockII_of_col_last _ fun i ↦ ?_
  have hMP : ∀ k, (M * P) k (Fin.last n) = P k (Fin.last n) := fun k ↦ by
    rw [Matrix.mul_apply, hP_col]
    simpa [Matrix.mulVec, dotProduct, hP_col] using congrFun hM k
  calc
    (P⁻¹ * M * P) i (Fin.last n) = (P⁻¹ * (M * P)) i (Fin.last n) := by rw [Matrix.mul_assoc]
    _ = ∑ k, P⁻¹ i k * (M * P) k (Fin.last n) := Matrix.mul_apply
    _ = ∑ k, P⁻¹ i k * P k (Fin.last n) := Finset.sum_congr rfl fun k _ ↦ by rw [hMP k]
    _ = (P⁻¹ * P) i (Fin.last n) := Matrix.mul_apply.symm
    _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i (Fin.last n) := by
        rw [Matrix.nonsing_inv_mul P hP_inv]
    _ = Pi.single (M := fun _ : Fin (n + 1) ↦ R) (Fin.last n) 1 i := by
        simp [Matrix.one_apply, Pi.single_apply]

/-- Left subdivision conjugacy $\mathbf{P}^{-1} \mathbf{L}(t) \mathbf{P}$ has type-II
homogeneous block form whenever $p_{n - 1} - p_n$ is a unit. -/
theorem conj_leftSubdivMat_homogBlockII {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → R) (hp : IsUnit (p ⟨n - 1, by omega⟩ - p ⟨n, by omega⟩)) (t : R) :
    let P := schaeferGoldmanMat hn p
    P⁻¹ * leftSubdivMat n t * P = homogBlockII
      ((P⁻¹ * leftSubdivMat n t * P).submatrix Fin.castSucc Fin.castSucc)
      (fun j ↦ (P⁻¹ * leftSubdivMat n t * P) (Fin.last n) (Fin.castSucc j)) :=
  conj_rowStochastic_homogBlockII (leftSubdivMat n t) (schaeferGoldmanMat hn p)
    (leftSubdivMat_mulVec_one n t) (schaeferGoldmanMat_col_last hn p)
    ((isUnit_det_schaeferGoldmanMat_iff hn p).mpr hp)

/-- Right subdivision conjugacy $\mathbf{P}^{-1} \mathbf{R}(t) \mathbf{P}$ has type-II
homogeneous block form whenever $p_{n - 1} - p_n$ is a unit. -/
theorem conj_rightSubdivMat_homogBlockII {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → R) (hp : IsUnit (p ⟨n - 1, by omega⟩ - p ⟨n, by omega⟩)) (t : R) :
    let P := schaeferGoldmanMat hn p
    P⁻¹ * rightSubdivMat n t * P = homogBlockII
      ((P⁻¹ * rightSubdivMat n t * P).submatrix Fin.castSucc Fin.castSucc)
      (fun j ↦ (P⁻¹ * rightSubdivMat n t * P) (Fin.last n) (Fin.castSucc j)) :=
  conj_rowStochastic_homogBlockII (rightSubdivMat n t) (schaeferGoldmanMat hn p)
    (rightSubdivMat_mulVec_one n t) (schaeferGoldmanMat_col_last hn p)
    ((isUnit_det_schaeferGoldmanMat_iff hn p).mpr hp)

/-! ### Pascal Eigenvector Matrix and Simultaneous Upper-Triangularization -/

/-- Lower-triangular Pascal eigenvector matrix $\mathbf{S}$ of size $(n + 1) \times (n + 1)$
with entries $\mathbf{S}_{i,j} = \binom{i}{j}$. -/
def pascalMat {R : Type*} [CommRing R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ (i.1.choose j.1 : R)

/-- Unfolding lemma for `pascalMat`. -/
theorem pascalMat_def {R : Type*} [CommRing R] (n : ℕ) :
    pascalMat (R := R) n = Matrix.of fun i j ↦ (i.1.choose j.1 : R) := by
  unfold pascalMat; rfl

/-- Entry formula for `pascalMat`. -/
@[simp, grind =]
theorem pascalMat_apply {R : Type*} [CommRing R] (n : ℕ) (i j : Fin (n + 1)) :
    pascalMat (R := R) n i j = (i.1.choose j.1 : R) := by
  unfold pascalMat; rfl

/-- Signed lower-triangular Pascal inverse matrix $\mathbf{S}^{-1}$ of size
$(n + 1) \times (n + 1)$ with entries $\mathbf{S}^{-1}_{i,j} = (-1)^{i+j} \binom{i}{j}$. -/
def pascalInvMat {R : Type*} [CommRing R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ (-1 : R) ^ (i.1 + j.1) * (i.1.choose j.1 : R)

/-- Unfolding lemma for `pascalInvMat`. -/
theorem pascalInvMat_def {R : Type*} [CommRing R] (n : ℕ) :
    pascalInvMat (R := R) n =
      Matrix.of fun i j ↦ (-1 : R) ^ (i.1 + j.1) * (i.1.choose j.1 : R) := by
  unfold pascalInvMat; rfl

/-- Entry formula for `pascalInvMat`. -/
@[simp, grind =]
theorem pascalInvMat_apply {R : Type*} [CommRing R] (n : ℕ) (i j : Fin (n + 1)) :
    pascalInvMat (R := R) n i j = (-1 : R) ^ (i.1 + j.1) * (i.1.choose j.1 : R) := by
  unfold pascalInvMat; rfl

/-- Left inverse identity $\mathbf{S}^{-1} \mathbf{S} = \mathbf{I}_{n+1}$. -/
theorem pascalInvMat_mul_pascalMat {R : Type*} [CommRing R] (n : ℕ) :
    pascalInvMat (R := R) n * pascalMat n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, pascalInvMat_apply, pascalMat_apply, Matrix.one_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (-1 : R) ^ (i.1 + k) * (i.1.choose k : R) * (k.choose j.1 : R)) (n + 1)]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 < k
    · simp [Nat.choose_eq_zero_of_lt hik]
    · simp [Nat.choose_eq_zero_of_lt (by omega : k < j.1)]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.ext heq) h), Finset.sum_eq_single i.1]
    · simp [heq, ← two_mul, pow_mul]
    · intro k _ hk
      by_cases hik : i.1 < k
      · simp [Nat.choose_eq_zero_of_lt hik]
      · simp [Nat.choose_eq_zero_of_lt (by omega : k < j.1)]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hsub : Finset.Icc j.1 i.1 ⊆ Finset.range (n + 1) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · have hterm :
          ∑ k ∈ Finset.Icc j.1 i.1, (-1 : R) ^ (i.1 + k) * (i.1.choose k : R) * (k.choose j.1 : R) =
            (i.1.choose j.1 : R) * (-1 : R) ^ (i.1 + j.1) *
              ∑ m ∈ Finset.range (i.1 - j.1 + 1),
                (-1 : R) ^ m * 1 ^ (i.1 - j.1 - m) * ((i.1 - j.1).choose m : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - j.1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ h
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨j.1 + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hchoose : (i.1.choose k : R) * (k.choose j.1 : R) =
              (i.1.choose j.1 : R) * ((i.1 - j.1).choose (k - j.1) : R) := by
            simpa only [Nat.cast_mul] using
              congrArg (Nat.cast : ℕ → R) (Nat.choose_mul hk.1)
          have hpow : (-1 : R) ^ (i.1 + k) = (-1 : R) ^ (i.1 + j.1) * (-1 : R) ^ (k - j.1) := by
            rw [← pow_add, show i.1 + k = i.1 + j.1 + (k - j.1) by omega]
          simp only [one_pow, mul_one]
          calc
            (-1 : R) ^ (i.1 + k) * (i.1.choose k : R) * (k.choose j.1 : R)
              = (-1 : R) ^ (i.1 + k) * ((i.1.choose k : R) * (k.choose j.1 : R)) := by ring
            _ = (-1 : R) ^ (i.1 + j.1) * (-1 : R) ^ (k - j.1) *
                  ((i.1.choose j.1 : R) * ((i.1 - j.1).choose (k - j.1) : R)) := by
                rw [hchoose, hpow]
            _ = (i.1.choose j.1 : R) * (-1 : R) ^ (i.1 + j.1) *
                  ((-1 : R) ^ (k - j.1) * ((i.1 - j.1).choose (k - j.1) : R)) := by ring
      rw [hterm, ← add_pow (-1 : R) 1 (i.1 - j.1), neg_add_cancel,
        zero_pow (by omega : i.1 - j.1 ≠ 0), mul_zero]
    · intro k _ hk
      rw [Finset.mem_Icc] at hk
      by_cases hik : i.1 < k
      · simp [Nat.choose_eq_zero_of_lt hik]
      · simp [Nat.choose_eq_zero_of_lt (by omega : k < j.1)]

/-- Right inverse identity $\mathbf{S} \mathbf{S}^{-1} = \mathbf{I}_{n+1}$. -/
theorem pascalMat_mul_pascalInvMat {R : Type*} [CommRing R] (n : ℕ) :
    pascalMat (R := R) n * pascalInvMat n = 1 := by
  have hleft := pascalInvMat_mul_pascalMat (R := R) n
  have hunit : IsUnit (pascalMat (R := R) n).det := Matrix.isUnit_det_of_left_inverse hleft
  have hinv : pascalInvMat (R := R) n = (pascalMat n)⁻¹ := by
    rw [← Matrix.mul_one (pascalInvMat n), ← Matrix.mul_nonsing_inv (pascalMat n) hunit,
      ← Matrix.mul_assoc, hleft, Matrix.one_mul]
  rw [hinv]
  exact Matrix.mul_nonsing_inv (pascalMat n) hunit

/-- Eigenvector matrix equation
$\mathbf{L}(t) \mathbf{S} = \mathbf{S}\,\mathrm{diag}(1, t, \dots, t^n)$. -/
theorem leftSubdivMat_mul_pascalMat {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    leftSubdivMat n t * pascalMat n =
      pascalMat n * Matrix.diagonal (fun i : Fin (n + 1) ↦ t ^ i.1) := by
  ext i j
  simp only [Matrix.mul_apply, leftSubdivMat_apply, pascalMat_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (if k ≤ i.1 then bernsteinVal i.1 k t else 0) * (k.choose j.1 : R)) (n + 1)]
  rcases lt_or_ge i.1 j.1 with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hki
    · simp [Nat.choose_eq_zero_of_lt (by omega : k < j.1)]
    · simp
  · have hsub : Finset.Icc j.1 i.1 ⊆ Finset.range (n + 1) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · have hterm :
          ∑ k ∈ Finset.Icc j.1 i.1,
            (if k ≤ i.1 then bernsteinVal i.1 k t else 0) * (k.choose j.1 : R) =
            (i.1.choose j.1 : R) * t ^ j.1 *
              ∑ m ∈ Finset.range (i.1 - j.1 + 1), bernsteinVal (i.1 - j.1) m t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - j.1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ h
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨j.1 + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk.2 h)]
          have hchoose : (i.1.choose k : R) * (k.choose j.1 : R) =
              (i.1.choose j.1 : R) * ((i.1 - j.1).choose (k - j.1) : R) := by
            simpa only [Nat.cast_mul] using
              congrArg (Nat.cast : ℕ → R) (Nat.choose_mul hk.1)
          have ht : t ^ k = t ^ j.1 * t ^ (k - j.1) := by
            rw [← pow_add, show j.1 + (k - j.1) = k by omega]
          have h1t : i.1 - k = (i.1 - j.1) - (k - j.1) := by omega
          simp only [bernsteinVal_def, h1t]
          calc
            (i.1.choose k : R) * t ^ k * (1 - t) ^ ((i.1 - j.1) - (k - j.1)) * (k.choose j.1 : R)
              = ((i.1.choose k : R) * (k.choose j.1 : R)) * t ^ k *
                  (1 - t) ^ ((i.1 - j.1) - (k - j.1)) := by ring
            _ = (i.1.choose j.1 : R) * ((i.1 - j.1).choose (k - j.1) : R) *
                  (t ^ j.1 * t ^ (k - j.1)) * (1 - t) ^ ((i.1 - j.1) - (k - j.1)) := by
                rw [hchoose, ht]
            _ = (i.1.choose j.1 : R) * t ^ j.1 *
                  (((i.1 - j.1).choose (k - j.1) : R) * t ^ (k - j.1) *
                    (1 - t) ^ ((i.1 - j.1) - (k - j.1))) := by ring
      rw [hterm, sum_bernsteinVal_eq_one, mul_one]
    · intro k _ hk
      rw [Finset.mem_Icc] at hk
      split_ifs with hki
      · simp [Nat.choose_eq_zero_of_lt (by omega : k < j.1)]
      · simp

/-- Simultaneous diagonalization $\mathbf{S}^{-1} \mathbf{L}(t) \mathbf{S} =
\mathrm{diag}(1, t, \dots, t^n)$ of the left subdivision matrix. -/
theorem pascalInvMat_mul_leftSubdivMat_mul_pascalMat {R : Type*} [CommRing R]
    (n : ℕ) (t : R) :
    pascalInvMat n * leftSubdivMat n t * pascalMat n =
      Matrix.diagonal (fun i : Fin (n + 1) ↦ t ^ i.1) := by
  rw [Matrix.mul_assoc, leftSubdivMat_mul_pascalMat, ← Matrix.mul_assoc,
    pascalInvMat_mul_pascalMat, Matrix.one_mul]

/-- Double-sum expansion
$T^{(n)}_{i,j} = \sum_{l=0}^n \sum_{k=0}^n (-1)^{i+l}\binom{i}{l} B^{n-l}_{k-l}(t)\binom{k}{j}$
for the $(i, j)$ entry of $\mathbf{S}^{-1} \mathbf{R}(t) \mathbf{S}$. -/
def bezierConjugateSum {R : Type*} [CommRing R] (n : ℕ) (t : R) (i j : ℕ) : R :=
  ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
    (-1 : R) ^ (i + l) * (i.choose l : R) *
      (if l ≤ k then bernsteinVal (n - l) (k - l) t else 0) * (k.choose j : R)

/-- Unfolding lemma for `bezierConjugateSum`. -/
theorem bezierConjugateSum_def {R : Type*} [CommRing R] (n : ℕ) (t : R) (i j : ℕ) :
    bezierConjugateSum n t i j =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (i + l) * (i.choose l : R) *
          (if l ≤ k then bernsteinVal (n - l) (k - l) t else 0) * (k.choose j : R) := by
  unfold bezierConjugateSum; rfl

/-- Closed-form upper-triangular entry
$\hat T^{(n)}_{i,j} = \binom{n-i}{n-j} t^{j-i} (1-t)^i$ for $i \le j \le n$ (and $0$
otherwise). Guarding $j \le n$ avoids `Nat.sub` truncation in `n - j`, matching `\label{eq:hatT}`
and the $\mathbb{Z}$-binomial convention $\hat T^{(n)}_{i,j} = 0$ for $j > n$ (in particular
$\hat T^{(n)}_{i,n+1} = 0$). -/
def bezierUpperTriangEntry {R : Type*} [CommRing R] (n : ℕ) (t : R) (i j : ℕ) : R :=
  if i ≤ j ∧ j ≤ n then ((n - i).choose (n - j) : R) * t ^ (j - i) * (1 - t) ^ i else 0

/-- Unfolding lemma for `bezierUpperTriangEntry`. -/
theorem bezierUpperTriangEntry_def {R : Type*} [CommRing R] (n : ℕ) (t : R) (i j : ℕ) :
    bezierUpperTriangEntry n t i j =
      if i ≤ j ∧ j ≤ n then ((n - i).choose (n - j) : R) * t ^ (j - i) * (1 - t) ^ i else 0 := by
  unfold bezierUpperTriangEntry; rfl

/-- Out-of-range closed-form entries $\hat T^{(n)}_{i,j}$ vanish when $n < j$. -/
theorem bezierUpperTriangEntry_of_lt {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i j : ℕ} (h : n < j) :
    bezierUpperTriangEntry n t i j = 0 := by
  simp [bezierUpperTriangEntry_def, show ¬ (i ≤ j ∧ j ≤ n) by omega]

/-- Vanishing of `bezierUpperTriangEntry n t i (n + 1)`. -/
@[simp]
theorem bezierUpperTriangEntry_right_succ {R : Type*} [CommRing R] (n : ℕ) (t : R) (i : ℕ) :
    bezierUpperTriangEntry n t i (n + 1) = 0 :=
  bezierUpperTriangEntry_of_lt n t (Nat.lt_succ_self n)

/-- Below-diagonal closed-form entries $\hat T^{(n)}_{i,j}$ vanish when $j < i$. -/
theorem bezierUpperTriangEntry_of_gt {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i j : ℕ} (h : j < i) :
    bezierUpperTriangEntry n t i j = 0 := by
  simp [bezierUpperTriangEntry_def, show ¬ (i ≤ j ∧ j ≤ n) by omega]

/-- Entry $(i, j)$ of $\mathbf{S}^{-1} \mathbf{R}(t) \mathbf{S}$ equals
`bezierConjugateSum n t i.1 j.1`. -/
theorem pascalInvMat_mul_rightSubdivMat_mul_pascalMat_apply {R : Type*} [CommRing R]
    (n : ℕ) (t : R) (i j : Fin (n + 1)) :
    (pascalInvMat (R := R) n * rightSubdivMat n t * pascalMat (R := R) n) i j =
      bezierConjugateSum n t i.1 j.1 := by
  simp only [Matrix.mul_apply, pascalInvMat_apply, rightSubdivMat_apply, pascalMat_apply,
    Finset.sum_mul, bezierConjugateSum_def]
  rw [Finset.sum_comm, Fin.sum_univ_eq_sum_range
    (fun l ↦ ∑ x : Fin (n + 1),
      ((-1 : R) ^ (i.1 + l) * (i.1.choose l : R) *
        (if l ≤ x.1 then bernsteinVal (n - l) (x.1 - l) t else 0)) * (x.1.choose j.1 : R))]
  refine Finset.sum_congr rfl fun l _ ↦ Fin.sum_univ_eq_sum_range
    (fun k ↦
      ((-1 : R) ^ (i.1 + l) * (i.1.choose l : R) *
        (if l ≤ k then bernsteinVal (n - l) (k - l) t else 0)) * (k.choose j.1 : R)) (n + 1)

/-- Vanishing of `bezierConjugateSum n t i (n + 1)`. -/
@[simp]
theorem bezierConjugateSum_right_succ {R : Type*} [CommRing R] (n : ℕ) (t : R) (i : ℕ) :
    bezierConjugateSum n t i (n + 1) = 0 := by
  simp only [bezierConjugateSum_def]
  refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simp [Nat.choose_eq_zero_of_lt (by omega : k < n + 1)]

/-- First-row formula $T^{(n)}_{0,j} = \binom{n}{j} t^j$ for $j \le n$. -/
theorem bezierConjugateSum_zero_left {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {j : ℕ} (hjn : j ≤ n) :
    bezierConjugateSum n t 0 j = (n.choose j : R) * t ^ j := by
  simp only [bezierConjugateSum_def, zero_add]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_le, ↓reduceIte,
      Nat.sub_zero, one_mul]
    have hsub : Finset.Icc j n ⊆ Finset.range (n + 1) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · have hterm :
          ∑ k ∈ Finset.Icc j n, bernsteinVal n k t * (k.choose j : R) =
            (n.choose j : R) * t ^ j *
              ∑ m ∈ Finset.range (n - j + 1), bernsteinVal (n - j) m t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - j) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ h
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨j + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hchoose : (n.choose k : R) * (k.choose j : R) =
              (n.choose j : R) * ((n - j).choose (k - j) : R) := by
            simpa only [Nat.cast_mul] using
              congrArg (Nat.cast : ℕ → R) (Nat.choose_mul hk.1)
          have ht : t ^ k = t ^ j * t ^ (k - j) := by
            rw [← pow_add, show j + (k - j) = k by omega]
          have h1t : n - k = (n - j) - (k - j) := by omega
          simp only [bernsteinVal_def, h1t]
          calc
            (n.choose k : R) * t ^ k * (1 - t) ^ ((n - j) - (k - j)) * (k.choose j : R)
              = ((n.choose k : R) * (k.choose j : R)) * t ^ k *
                  (1 - t) ^ ((n - j) - (k - j)) := by ring
            _ = (n.choose j : R) * ((n - j).choose (k - j) : R) * (t ^ j * t ^ (k - j)) *
                  (1 - t) ^ ((n - j) - (k - j)) := by rw [hchoose, ht]
            _ = (n.choose j : R) * t ^ j *
                  (((n - j).choose (k - j) : R) * t ^ (k - j) *
                    (1 - t) ^ ((n - j) - (k - j))) := by ring
      rw [hterm, sum_bernsteinVal_eq_one, mul_one]
    · intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Icc] at hk2
      have hkj : k < j := by omega
      simp [Nat.choose_eq_zero_of_lt hkj]
  · intro l _ hl
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < l)]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- First-column formula $T^{(n)}_{i,0} = \delta_{i,0}$ for $i \le n$. -/
theorem bezierConjugateSum_zero_right {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i : ℕ} (hin : i ≤ n) :
    bezierConjugateSum n t i 0 = if i = 0 then 1 else 0 := by
  simp only [bezierConjugateSum_def, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hinner : ∀ l ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (i + l) * (i.choose l : R) *
          (if l ≤ k then bernsteinVal (n - l) (k - l) t else 0)) =
        (-1 : R) ^ (i + l) * (i.choose l : R) := fun l hl ↦ by
    rw [Finset.mem_range] at hl
    rw [← Finset.mul_sum]
    suffices hsum :
        (∑ k ∈ Finset.range (n + 1),
          if l ≤ k then bernsteinVal (n - l) (k - l) t else 0) = 1 by
      rw [hsum, mul_one]
    have hsub : Finset.Icc l n ⊆ Finset.range (n + 1) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · have hbij :
          ∑ k ∈ Finset.Icc l n, (if l ≤ k then bernsteinVal (n - l) (k - l) t else 0) =
            ∑ m ∈ Finset.range (n - l + 1), bernsteinVal (n - l) m t := by
        refine Finset.sum_bij (fun k _ ↦ k - l) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ h
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨l + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk.1 h)]
      rw [hbij, sum_bernsteinVal_eq_one]
    · intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Icc] at hk2
      simp [show ¬ l ≤ k by omega]
  rw [Finset.sum_congr rfl hinner]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single 0]
    · simp
    · intro l _ hl
      simp [Nat.choose_eq_zero_of_lt (by omega : 0 < l)]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
    have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · have hterm :
          ∑ l ∈ Finset.range (i + 1), (-1 : R) ^ (i + l) * (i.choose l : R) =
            (-1 : R) ^ i *
              ∑ l ∈ Finset.range (i + 1), (-1 : R) ^ l * 1 ^ (i - l) * (i.choose l : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [pow_add, one_pow, mul_one, mul_assoc]
      rw [hterm, ← add_pow (-1 : R) 1 i, neg_add_cancel, zero_pow hi0, mul_zero]
    · intro l _ hl
      rw [Finset.mem_range] at hl
      simp [Nat.choose_eq_zero_of_lt (by omega : i < l)]

/-- Last-column formula $T^{(n)}_{i,n} = t^{n - i}(1 - t)^i$ for $i \le n$. -/
theorem bezierConjugateSum_right_self {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i : ℕ} (hin : i ≤ n) :
    bezierConjugateSum n t i n = t ^ (n - i) * (1 - t) ^ i := by
  simp only [bezierConjugateSum_def]
  have hinner : ∀ l ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ (i + l) * (i.choose l : R) *
          (if l ≤ k then bernsteinVal (n - l) (k - l) t else 0) * (k.choose n : R)) =
        (-1 : R) ^ (i + l) * (i.choose l : R) * t ^ (n - l) := fun l hl ↦ by
    rw [Finset.mem_range] at hl
    rw [Finset.sum_eq_single n]
    · simp [show l ≤ n by omega]
    · intro k hk hkn
      rw [Finset.mem_range] at hk
      simp [Nat.choose_eq_zero_of_lt (by omega : k < n)]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  rw [Finset.sum_congr rfl hinner]
  have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · have hterm :
        ∑ l ∈ Finset.range (i + 1), (-1 : R) ^ (i + l) * (i.choose l : R) * t ^ (n - l) =
          t ^ (n - i) *
            ∑ m ∈ Finset.range (i + 1), (-t) ^ m * 1 ^ (i - m) * (i.choose m : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun l _ ↦ i - l) ?_ ?_ ?_ ?_
      · intro l hl
        rw [Finset.mem_range] at hl ⊢
        omega
      · intro l₁ hl₁ l₂ hl₂ h
        rw [Finset.mem_range] at hl₁ hl₂
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨i - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro l hl
        rw [Finset.mem_range] at hl
        have hsign : (-1 : R) ^ (i + l) = (-1 : R) ^ (i - l) := by
          rw [show i + l = (i - l) + 2 * l by omega, pow_add, pow_mul]
          norm_num
        have ht : t ^ (n - l) = t ^ (n - i) * t ^ (i - l) := by
          rw [← pow_add, show (n - i) + (i - l) = n - l by omega]
        rw [hsign, ht, Nat.choose_symm (show l ≤ i by omega), one_pow, mul_one, neg_pow]
        ring
    rw [hterm, ← add_pow (-t) (1 : R) i, neg_add_eq_sub]
  · intro l _ hl
    rw [Finset.mem_range] at hl
    simp [Nat.choose_eq_zero_of_lt (by omega : i < l)]

/-- Pascal-type recursion
$T^{(n+1)}_{i+1,j+1} + T^{(n+1)}_{i,j+1} = T^{(n)}_{i,j+1} + T^{(n)}_{i,j}$
satisfied by the double sums `bezierConjugateSum`. -/
theorem bezierConjugateSum_recursion {R : Type*} [CommRing R] (n : ℕ) (t : R) (i j : ℕ) :
    bezierConjugateSum (n + 1) t (i + 1) (j + 1) + bezierConjugateSum (n + 1) t i (j + 1) =
      bezierConjugateSum n t i (j + 1) + bezierConjugateSum n t i j := by
  simp only [bezierConjugateSum_def, ← Finset.sum_add_distrib]
  rw [Finset.sum_range_succ']
  have hl0 :
      (∑ k ∈ Finset.range (n + 2),
        ((-1 : R) ^ (i + 1 + 0) * ((i + 1).choose 0 : R) *
            (if 0 ≤ k then bernsteinVal (n + 1 - 0) (k - 0) t else 0) * (k.choose (j + 1) : R) +
          (-1 : R) ^ (i + 0) * (i.choose 0 : R) *
            (if 0 ≤ k then bernsteinVal (n + 1 - 0) (k - 0) t else 0) * (k.choose (j + 1) : R))) =
        0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, zero_le, ↓reduceIte, Nat.sub_zero,
      add_zero]
    rw [pow_succ']
    ring
  rw [hl0, add_zero]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_range_succ']
  have hk0 :
      ((-1 : R) ^ (i + 1 + (l + 1)) * ((i + 1).choose (l + 1) : R) *
          (if l + 1 ≤ 0 then bernsteinVal (n + 1 - (l + 1)) (0 - (l + 1)) t else 0) *
            ((0 : ℕ).choose (j + 1) : R) +
        (-1 : R) ^ (i + (l + 1)) * (i.choose (l + 1) : R) *
          (if l + 1 ≤ 0 then bernsteinVal (n + 1 - (l + 1)) (0 - (l + 1)) t else 0) *
            ((0 : ℕ).choose (j + 1) : R)) = 0 := by
    split_ifs with h
    · omega
    · simp
  rw [hk0, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  have h1 : n + 1 - (l + 1) = n - l := by omega
  have h2 : k + 1 - (l + 1) = k - l := by omega
  have hle : (l + 1 ≤ k + 1) ↔ (l ≤ k) := by omega
  have hsign1 : (-1 : R) ^ (i + 1 + (l + 1)) = (-1 : R) ^ (i + l) := by
    rw [show i + 1 + (l + 1) = i + l + 2 by omega, pow_add]
    norm_num
  have hsign2 : (-1 : R) ^ (i + (l + 1)) = -(-1 : R) ^ (i + l) := by
    rw [show i + (l + 1) = i + l + 1 by omega, pow_succ']
    ring
  simp only [Nat.choose_succ_succ, Nat.cast_add, h1, h2, hle, hsign1, hsign2]
  split_ifs <;> ring

/-- Recursion
$\hat T^{(n+1)}_{i+1,j+1} + \hat T^{(n+1)}_{i,j+1} = \hat T^{(n)}_{i,j+1} + \hat T^{(n)}_{i,j}$
for $i \le n$ and $j \le n$. -/
theorem bezierUpperTriangEntry_recursion {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i j : ℕ} (hin : i ≤ n) (hjn : j ≤ n) :
    bezierUpperTriangEntry (n + 1) t (i + 1) (j + 1) +
        bezierUpperTriangEntry (n + 1) t i (j + 1) =
      bezierUpperTriangEntry n t i (j + 1) + bezierUpperTriangEntry n t i j := by
  rcases eq_or_lt_of_le hjn with hjn_eq | hjn_lt
  · rw [hjn_eq, bezierUpperTriangEntry_right_succ, zero_add]
    have h1 : i + 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 := ⟨Nat.succ_le_succ hin, le_rfl⟩
    have h2 : i ≤ n + 1 ∧ n + 1 ≤ n + 1 := ⟨Nat.le_succ_of_le hin, le_rfl⟩
    have h3 : i ≤ n ∧ n ≤ n := ⟨hin, le_rfl⟩
    simp only [bezierUpperTriangEntry_def, h1, h2, h3, and_self, ↓reduceIte, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [show n + 1 - (i + 1) = n - i by omega,
      show n + 1 - i = (n - i) + 1 by omega, pow_succ' t (n - i), pow_succ' (1 - t) i]
    ring
  · have hjn_le : j ≤ n := hjn_lt.le
    have hjn1 : j + 1 ≤ n := hjn_lt
    simp only [bezierUpperTriangEntry_def, Nat.add_le_add_iff_right, hjn_le, hjn1, and_true]
    rcases lt_trichotomy j i with hlt | heq | hgt
    · by_cases hij1 : i = j + 1
      · subst hij1
        simp only [show ¬ j + 1 ≤ j by omega, le_refl, ↓reduceIte, zero_add, add_zero,
          Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero, one_mul]
      · simp only [show ¬ i ≤ j + 1 by omega, show ¬ i ≤ j by omega, ↓reduceIte, add_zero]
    · subst heq
      simp only [le_refl, show j ≤ j + 1 by omega, ↓reduceIte]
      have hsub1 : n + 1 - (j + 1) = n - j := by omega
      have hsub2 : n + 1 - j = (n - j) + 1 := by omega
      have hsub3 : n - j = (n - (j + 1)) + 1 := by omega
      rw [hsub1, hsub2, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
      have hc : (((n - j) + 1).choose (n - j) : R) =
          1 + ((n - j).choose (n - (j + 1)) : R) := by
        rw [hsub3, Nat.choose_succ_succ, Nat.choose_self, Nat.cast_add]
        ring
      rw [hc, show j + 1 - j = 1 by omega, pow_one, pow_succ' (1 - t) j, Nat.sub_self, pow_zero,
        one_mul]
      ring
    · simp only [hgt.le, show i ≤ j + 1 by omega, ↓reduceIte]
      have hsub1 : n + 1 - (i + 1) = n - i := by omega
      have hsub2 : n + 1 - (j + 1) = n - j := by omega
      have hsub3 : n + 1 - i = (n - i) + 1 := by omega
      have hsub4 : n - j = (n - (j + 1)) + 1 := by omega
      rw [hsub1, hsub2, hsub3]
      have hchoose : (((n - i) + 1).choose (n - j) : R) =
          ((n - i).choose (n - j) : R) + ((n - i).choose (n - (j + 1)) : R) := by
        rw [hsub4, Nat.choose_succ_succ, Nat.cast_add, add_comm]
      rw [hchoose, show j + 1 - (i + 1) = j - i by omega,
        show j + 1 - i = (j - i) + 1 by omega, pow_succ' t (j - i), pow_succ' (1 - t) i]
      ring

/-- Equality $T^{(n)}_{i,j} = \hat T^{(n)}_{i,j}$ for all $0 \le i, j \le n$. -/
theorem bezierConjugateSum_eq_bezierUpperTriangEntry {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i j : ℕ} (hin : i ≤ n) (hjn : j ≤ n) :
    bezierConjugateSum n t i j = bezierUpperTriangEntry n t i j := by
  induction n generalizing i j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    rw [bezierConjugateSum_zero_left 0 t (le_refl 0)]
    simp [bezierUpperTriangEntry]
  | succ n ih =>
    induction i generalizing j with
    | zero =>
      rw [bezierConjugateSum_zero_left (n + 1) t hjn]
      simp [bezierUpperTriangEntry, hjn, Nat.choose_symm hjn]
    | succ i ihi =>
      cases j with
      | zero =>
        rw [bezierConjugateSum_zero_right (n + 1) t hin]
        simp [bezierUpperTriangEntry]
      | succ j =>
        rcases eq_or_lt_of_le hjn with hjn_eq | hjn_lt
        · have hj_eq : j = n := Nat.succ.inj hjn_eq
          subst hj_eq
          rw [bezierConjugateSum_right_self (j + 1) t hin]
          simp [bezierUpperTriangEntry, hin]
        · have hrecT := bezierConjugateSum_recursion n t i j
          have hrecHat := bezierUpperTriangEntry_recursion n t (by omega : i ≤ n) (by omega : j ≤ n)
          rw [ihi (by omega : i ≤ n + 1) (by omega : j + 1 ≤ n + 1),
            ih (by omega : i ≤ n) (by omega : j + 1 ≤ n),
            ih (by omega : i ≤ n) (by omega : j ≤ n)] at hrecT
          exact add_right_cancel (hrecT.trans hrecHat.symm)

/-- Closed-form upper-triangular conjugation formula
$(\mathbf{S}^{-1} \mathbf{R}(t) \mathbf{S})_{i,j} = \hat T^{(n)}_{i,j}$
for the right subdivision matrix. -/
theorem pascalInvMat_mul_rightSubdivMat_mul_pascalMat {R : Type*} [CommRing R]
    (n : ℕ) (t : R) (i j : Fin (n + 1)) :
    (pascalInvMat (R := R) n * rightSubdivMat n t * pascalMat (R := R) n) i j =
      bezierUpperTriangEntry n t i.1 j.1 := by
  rw [pascalInvMat_mul_rightSubdivMat_mul_pascalMat_apply,
    bezierConjugateSum_eq_bezierUpperTriangEntry n t (by omega) (by omega)]

/-- $\mathbf{S}^{-1} \mathbf{R}(t) \mathbf{S}$ is upper triangular. -/
theorem pascalInvMat_mul_rightSubdivMat_mul_pascalMat_isUpperTriangular
    {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (pascalInvMat (R := R) n * rightSubdivMat n t * pascalMat (R := R) n).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  rw [pascalInvMat_mul_rightSubdivMat_mul_pascalMat]
  exact bezierUpperTriangEntry_of_gt n t hij

/-- Diagonal entries $(\mathbf{S}^{-1} \mathbf{R}(t) \mathbf{S})_{i,i} = (1 - t)^i$. -/
@[simp]
theorem pascalInvMat_mul_rightSubdivMat_mul_pascalMat_diag
    {R : Type*} [CommRing R] (n : ℕ) (t : R) (i : Fin (n + 1)) :
    (pascalInvMat (R := R) n * rightSubdivMat n t * pascalMat (R := R) n) i i = (1 - t) ^ i.1 := by
  rw [pascalInvMat_mul_rightSubdivMat_mul_pascalMat]
  simp [bezierUpperTriangEntry_def, show i.1 ≤ n by omega]

/-- First double-sum identity
$T^{(n)}_{i+1,j+1} = (1 - t)\,T^{(n)}_{i,j} - t\,T^{(n)}_{i+1,j}$ for $i < n$ and $j \le n$. -/
theorem bezierConjugateSum_succ_succ_eq {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i j : ℕ} (hin : i < n) (hjn : j ≤ n) :
    bezierConjugateSum n t (i + 1) (j + 1) =
      (1 - t) * bezierConjugateSum n t i j - t * bezierConjugateSum n t (i + 1) j := by
  rw [bezierConjugateSum_eq_bezierUpperTriangEntry n t (by omega : i ≤ n) hjn,
    bezierConjugateSum_eq_bezierUpperTriangEntry n t (by omega : i + 1 ≤ n) hjn]
  rcases eq_or_lt_of_le hjn with hjn_eq | hjn_lt
  · rw [hjn_eq, bezierConjugateSum_right_succ]
    simp only [bezierUpperTriangEntry_def, hin.le, le_refl, and_self, ↓reduceIte,
      show i + 1 ≤ n by omega, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [show n - i = (n - (i + 1)) + 1 by omega, pow_succ' t (n - (i + 1)),
      pow_succ' (1 - t) i]
    ring
  · rw [bezierConjugateSum_eq_bezierUpperTriangEntry n t (by omega : i + 1 ≤ n)
      (by omega : j + 1 ≤ n)]
    have hjn1 : j + 1 ≤ n := hjn_lt
    simp only [bezierUpperTriangEntry_def, hjn_lt.le, hjn1, and_true]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
      ring
    · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
      simp [pow_succ' (1 - t) j]
    · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega)]
      have hsub1 : n - i = (n - (i + 1)) + 1 := by omega
      have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
      have hchoose : ((n - i).choose (n - j) : R) =
          ((n - (i + 1)).choose (n - j) : R) + ((n - (i + 1)).choose (n - (j + 1)) : R) := by
        rw [hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add, add_comm]
      rw [hchoose, show j + 1 - (i + 1) = j - i by omega,
        show j - i = (j - (i + 1)) + 1 by omega, pow_succ' t (j - (i + 1)),
        pow_succ' (1 - t) i]
      ring

/-- Second double-sum identity (sharp two-index repair of the LHS typo
$T^{(n+1)}_{j+1,j+1} \mapsto T^{(n+1)}_{i+1,j+1}$ in Corollary `\label{eq:Identities}`):
$T^{(n+1)}_{i+1,j+1} = (1 - t)\,T^{(n)}_{i,j}$ for all $0 \le i, j \le n$. -/
theorem bezierConjugateSum_succ_succ_succ {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i j : ℕ} (hin : i ≤ n) (hjn : j ≤ n) :
    bezierConjugateSum (n + 1) t (i + 1) (j + 1) =
      (1 - t) * bezierConjugateSum n t i j := by
  rw [bezierConjugateSum_eq_bezierUpperTriangEntry (n + 1) t (by omega) (by omega),
    bezierConjugateSum_eq_bezierUpperTriangEntry n t hin hjn]
  simp only [bezierUpperTriangEntry_def, Nat.add_le_add_iff_right]
  by_cases hij : i ≤ j
  · simp only [hij, hjn, and_self, ↓reduceIte, Nat.add_sub_add_right, pow_succ']
    ring
  · simp [hij]

/-- Diagonal case $i = j$ of the second double-sum identity:
$T^{(n+1)}_{j+1,j+1} = (1 - t)\,T^{(n)}_{j,j}$ for $j \le n$. -/
theorem bezierConjugateSum_diag_succ {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {j : ℕ} (hjn : j ≤ n) :
    bezierConjugateSum (n + 1) t (j + 1) (j + 1) =
      (1 - t) * bezierConjugateSum n t j j := by
  exact bezierConjugateSum_succ_succ_succ n t hjn hjn

/-- Counterexample to the literal second identity $T^{(n+1)}_{j+1,j+1} = (1 - t)\,T^{(n)}_{i,j}$
($i = 0, \dots, n$) in Corollary (`\label{eq:Identities}`, `Takagi_bulsci_final.tex`,
lines 860–872): at $n = 1$, $j = 1$, $i = 0$, and $t = (0 : \mathbb{Q})$,
$T^{(2)}_{2,2} = 1 \ne 0 = (1 - 0)\,T^{(1)}_{0,1}$. -/
theorem erratum_cor_identities_counterexample :
    bezierConjugateSum 2 (0 : ℚ) 2 2 ≠ (1 - (0 : ℚ)) * bezierConjugateSum 1 (0 : ℚ) 0 1 := by
  rw [bezierConjugateSum_eq_bezierUpperTriangEntry 2 (0 : ℚ) (by omega) (by omega),
    bezierConjugateSum_eq_bezierUpperTriangEntry 1 (0 : ℚ) (by omega) (by omega)]
  simp [bezierUpperTriangEntry_def]

end Papers.arxiv_2401_16178
