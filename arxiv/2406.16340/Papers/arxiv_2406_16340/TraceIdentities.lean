module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. I. Krivoruchenko, "Eigenvectors in terms
   of reduced complements of minor determinants", arXiv:2406.16340 (v1),
   https://arxiv.org/abs/2406.16340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Papers.arxiv_2406_16340.ReducedComplement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Trace Identities and Complete Bell Polynomial Expansions

This module formalizes Section 4.4 and Appendix B of M. I. Krivoruchenko, *Eigenvectors in terms
of reduced complements of minor determinants* (`arXiv:2406.16340v1`): the Newton–Bell bridge
expressing coefficients of `det (1 - X A)` via complete exponential Bell polynomials evaluated at
$x_l = -(l - 1)! \mathrm{Tr}[\mathbf{A}^l]$, the partition-sum and Bell-polynomial expansions
for diagonal sums of principal minors (Appendix B, Theorem 6, Corollary 4, Example 4), and the
trace and Bell-polynomial identities for reduced order-one complements and the adjugate matrix
(Section 4.4, Theorem 4, Corollary 2, Example 2).

## Main declarations

* `partitionsSet`, `mem_partitionsSet_iff`, `mem_partitionsSet_sub_iff`: the finite set of
  non-negative integer solutions $(k_1, \dots, k_m)$ to $\sum_{l=1}^m l k_l = m$
  (Eqs. `\label{main eq constraint}` and `\label{main det eq constraint}`).
* `traceBellArg`: the trace sequence $x_l = -(l - 1)! \mathrm{Tr}[\mathbf{A}^l]$.
* `completeBellPoly_div_factorial_eq_sum_partitions`, `completeBellPoly_traceBellArg_div_factorial`:
  partition-sum expansion of $\frac{1}{m!} B_m(x_1, \dots, x_m)$ (Section 4.4, L1039–1053).
* `factorial_mul_coeff_charpolyRev_eq_completeBellPoly`, `coeff_charpolyRev_eq_completeBellPoly`,
  `coeff_charpolyRev_eq_sum_partitions`: Newton–Bell correspondence for `Matrix.charpolyRev`.
* `principalMinorSum_eq_completeBellPoly`, `reducedComplement_zero_eq_completeBellPoly`:
  Bell-polynomial identity for diagonal sums of principal minors
  (Appendix B, Corollary 4, Eq. `\label{main det eq plus}`).
* `principalMinorSum_eq_sum_partitions`, `reducedComplement_zero_eq_sum_partitions`:
  trace partition expansion for diagonal sums of principal minors
  (Appendix B, Theorem 6, Eq. `\label{main det eq}`).
* `det_eq_completeBellPoly`, `det_eq_sum_partitions`, `principalMinorSum_two`,
  `principalMinorSum_three`, `principalMinorSum_four`,
  `reducedComplement_zero_of_sub_eq_one`, `reducedComplement_zero_of_sub_eq_two`,
  `reducedComplement_zero_of_sub_eq_three`, `reducedComplement_zero_of_sub_eq_four`:
  particular cases $n - s = 1, 2, 3, 4$ and $n - s = n$ (Appendix B, Example 4).
* `reducedComplement_one_eq_completeBellPoly`, `reducedComplement_one_matrix_eq_completeBellPoly`:
  Bell-polynomial identity for reduced order-one complements
  (Section 4.4, Corollary 2, Eq. `\label{main eq plus}`).
* `reducedComplement_one_eq_sum_partitions`, `reducedComplement_one_matrix_eq_sum_partitions`:
  trace partition identity for reduced order-one complements
  (Section 4.4, Theorem 4, Eq. `\label{main eq}`).
* `adjugate_apply_eq_completeBellPoly`, `adjugate_apply_eq_sum_partitions`,
  `adjugate_eq_completeBellPoly`, `adjugate_eq_sum_partitions`,
  `reducedComplement_one_matrix_of_sub_eq_zero`,
  `reducedComplement_one_matrix_of_sub_eq_one`, `reducedComplement_one_matrix_of_sub_eq_two`,
  `reducedComplement_one_matrix_of_sub_eq_three`:
  particular cases $s = 1$ (adjugate) and $n - s = 0, 1, 2, 3$ (Section 4.4, Example 2).

## Source correspondence

* `main.tex` (`arXiv:2406.16340v1`):
  Section 4.4 Theorem 4, Bell polynomial
  expansion (L1039–1053), Corollary 2, Example 2 (L1066–1097);
  Appendix B Theorem 6,
  Corollary 4, Example 4 (L1417–1448).

## Formalization notes

None for the statements formalized in this module.
-/

namespace Papers.arxiv_2406_16340

open Matrix Finset

private lemma algebraMap_inv_factorial_mul {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (k.factorial : R) = 1 := by
  have hne : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma completeBellPoly_four {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    Combinatorics.completeBellPoly 4 x =
      x 4 + 4 * x 1 * x 3 + 3 * x 2 ^ 2 + 6 * x 1 ^ 2 * x 2 + x 1 ^ 4 := by
  rw [Combinatorics.completeBellPoly_succ_eq_sum_choose 3 x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self,
    Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one,
    Combinatorics.completeBellPoly_two, Combinatorics.completeBellPoly_three,
    show Nat.choose 3 0 = 1 by rfl, show Nat.choose 3 1 = 3 by rfl,
    show Nat.choose 3 2 = 3 by rfl, show Nat.choose 3 3 = 1 by rfl,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma faddeevMatrix_eq_sum_range_reverse {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) (m : ℕ) :
    A.faddeevMatrix m =
      ∑ r ∈ Finset.range (m + 1), A.charpolyRev.coeff (m - r) • A ^ r := by
  rw [Matrix.faddeevMatrix_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h1 : m + 1 - 1 - r = m - r := by omega
  have h2 : m - (m - r) = r := by omega
  rw [h1, h2]

public section

/-! ### Partition constraint set and trace Bell arguments -/

/-- The finite set of non-negative integer tuples `k : Fin m → ℕ` solving the partition constraint
$\sum_{l=1}^{m} l k_l = m$ (Eqs. `\label{main eq constraint}` and
`\label{main det eq constraint}`). -/
def partitionsSet (m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (m + 1)).filter
    (fun k ↦ ∑ l : Fin m, (l.1 + 1) * k l = m)

/-- Definitional expansion of `partitionsSet`. -/
theorem partitionsSet_def (m : ℕ) :
    partitionsSet m =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (m + 1)).filter
        (fun k ↦ ∑ l : Fin m, (l.1 + 1) * k l = m) := by
  unfold partitionsSet; rfl

/-- Exact membership characterization for `partitionsSet`: the upper bound `k l ≤ m` is automatic
from the partition equation $\sum_{l=1}^{m} l k_l = m$. -/
@[simp]
theorem mem_partitionsSet_iff {m : ℕ} {k : Fin m → ℕ} :
    k ∈ partitionsSet m ↔ ∑ l : Fin m, (l.1 + 1) * k l = m := by
  rw [partitionsSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun l ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hle1 : k l ≤ (l.1 + 1) * k l := Nat.le_mul_of_pos_left _ (Nat.succ_pos l.1)
  have hle2 : (l.1 + 1) * k l ≤ ∑ j : Fin m, (j.1 + 1) * k j :=
    Finset.single_le_sum (f := fun j : Fin m ↦ (j.1 + 1) * k j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ l)
  omega

/-- **Section 4.4, Eq. `\label{main eq constraint}`**: For `r ≤ m`, membership in
`partitionsSet (m - r)` is equivalent to $r + \sum_{l=1}^{m - r} l k_l = m$. -/
theorem mem_partitionsSet_sub_iff {m r : ℕ} (hr : r ≤ m) {k : Fin (m - r) → ℕ} :
    k ∈ partitionsSet (m - r) ↔ r + ∑ l : Fin (m - r), (l.1 + 1) * k l = m := by
  rw [mem_partitionsSet_iff]
  omega

/-- At $m = 0$, `partitionsSet 0` is the singleton `{Fin.elim0}`. -/
@[simp]
theorem partitionsSet_zero : partitionsSet 0 = {Fin.elim0} := by
  ext k
  simp only [mem_partitionsSet_iff, Finset.univ_eq_empty, Finset.sum_empty, true_iff,
    Finset.mem_singleton]
  exact Subsingleton.elim k Fin.elim0

/-- The trace argument $x_l = -(l - 1)! \mathrm{Tr}[\mathbf{A}^l]$ appearing in the
complete exponential Bell polynomial representations of Section 4.4 (Corollary 2) and Appendix B
(Corollary 4). -/
def traceBellArg {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (l : ℕ) : R :=
  -(((l - 1).factorial : R) * (A ^ l).trace)

/-- Definitional expansion of `traceBellArg`. -/
theorem traceBellArg_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (l : ℕ) :
    traceBellArg A l = -(((l - 1).factorial : R) * (A ^ l).trace) := by
  unfold traceBellArg; rfl

/-- At positive index `l + 1`, `traceBellArg A (l + 1) = -(l! * Tr[A ^ (l + 1)])`. -/
@[simp]
theorem traceBellArg_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (l : ℕ) :
    traceBellArg A (l + 1) = -((l.factorial : R) * (A ^ (l + 1)).trace) := by
  rw [traceBellArg_def, Nat.add_sub_cancel]

/-- Concrete value $x_1 = -\mathrm{Tr}[\mathbf{A}]$. -/
theorem traceBellArg_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    traceBellArg A 1 = -A.trace := by
  rw [traceBellArg_def]
  simp

/-- Concrete value $x_2 = -\mathrm{Tr}[\mathbf{A}^2]$. -/
theorem traceBellArg_two {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    traceBellArg A 2 = -(A ^ 2).trace := by
  rw [traceBellArg_def]
  simp

/-- Concrete value $x_3 = -2 \mathrm{Tr}[\mathbf{A}^3]$. -/
theorem traceBellArg_three {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    traceBellArg A 3 = -(2 * (A ^ 3).trace) := by
  rw [traceBellArg_def]
  simp

/-- Concrete value $x_4 = -6 \mathrm{Tr}[\mathbf{A}^4]$. -/
theorem traceBellArg_four {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    traceBellArg A 4 = -(6 * (A ^ 4).trace) := by
  rw [traceBellArg_def]
  simp [Nat.factorial]

/-! ### Complete Bell polynomial partition expansion and Newton–Bell bridge -/

/-- **Section 4.4 (L1039–1053)**: Partition-sum expansion of $\frac{1}{m!} B_m(x_1, \dots, x_m)$
over all non-negative integer solutions of $\sum_{l=1}^m l k_l = m$:
$$\frac{1}{m!} B_m(x_1, \dots, x_m) =
  \sum_{\sum_{l=1}^m l k_l = m} \prod_{l=1}^m \frac{x_l^{k_l}}{k_l! (l!)^{k_l}}.$$ -/
theorem completeBellPoly_div_factorial_eq_sum_partitions {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (x : ℕ → R) :
    algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * Combinatorics.completeBellPoly m x =
      ∑ k ∈ partitionsSet m,
        ∏ l : Fin m,
          algebraMap ℚ R ((((k l).factorial * (l.1 + 1).factorial ^ (k l) : ℕ) : ℚ)⁻¹) *
            x (l.1 + 1) ^ (k l) := by
  rw [Combinatorics.completeBellPoly_eq_sum_fin m x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfac :
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
          algebraMap ℚ R ((m.factorial : ℚ) / ∏ l : Fin m, ((k l).factorial : ℚ)) =
        ∏ l : Fin m, algebraMap ℚ R (((k l).factorial : ℚ)⁻¹) := by
    rw [← map_mul, ← map_prod]
    congr 1
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hm, one_mul, Finset.prod_inv_distrib]
  rw [← mul_assoc, hfac]
  simp_rw [mul_pow, ← map_pow]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, ← map_mul]
  congr 2
  push_cast
  rw [mul_inv, inv_pow]

/-- Partition-sum evaluation of $\frac{1}{m!} B_m(x_1, \dots, x_m)$ at
$x_l = -(l - 1)! \mathrm{Tr}[\mathbf{A}^l]$, cancelling the $(l - 1)!$ factors against $l!$:
$$\frac{1}{m!} B_m(x_1, \dots, x_m) =
  \sum_{\sum_{l=1}^m l k_l = m} \prod_{l=1}^m
    \frac{(-1)^{k_l}}{k_l! l^{k_l}} \mathrm{Tr}[\mathbf{A}^l]^{k_l}.$$ -/
theorem completeBellPoly_traceBellArg_div_factorial {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (m : ℕ) :
    algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
        Combinatorics.completeBellPoly m (traceBellArg A) =
      ∑ k ∈ partitionsSet m,
        ∏ l : Fin m,
          algebraMap ℚ R ((((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹) *
            (-1 : R) ^ (k l) * (A ^ (l.1 + 1)).trace ^ (k l) := by
  rw [completeBellPoly_div_factorial_eq_sum_partitions]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
  rw [traceBellArg_succ,
    show -((l.1.factorial : R) * (A ^ (l.1 + 1)).trace) =
      (l.1.factorial : R) * ((-1 : R) * (A ^ (l.1 + 1)).trace) by ring,
    mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_pow,
    ← map_mul]
  congr 2
  have hq :
      (((k l).factorial * (l.1 + 1).factorial ^ (k l) : ℕ) : ℚ)⁻¹ *
          (l.1.factorial : ℚ) ^ (k l) =
        (((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹ := by
    have hf : (l.1.factorial : ℚ) ^ (k l) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l.1))
    rw [Nat.factorial_succ l.1]
    push_cast
    rw [mul_pow, ← mul_assoc, mul_inv, mul_assoc, inv_mul_cancel₀ hf, mul_one]
  rw [hq]

/-- **Newton–Bell bridge (integral form)**: For every $m \in \mathbb{N}$ and square matrix `A`
over a commutative $\mathbb{Q}$-algebra `R`,
$m! \cdot [X^m] \det(I - X A) = B_m(x_1, \dots, x_m)$ where
$x_l = -(l - 1)! \mathrm{Tr}[\mathbf{A}^l]$. -/
theorem factorial_mul_coeff_charpolyRev_eq_completeBellPoly {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (m : ℕ) :
    (m.factorial : R) * A.charpolyRev.coeff m =
      Combinatorics.completeBellPoly m (traceBellArg A) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      simp [Combinatorics.completeBellPoly_zero]
    | succ n =>
      have hnew := A.mul_coeff_charpolyRev_eq_neg_sum (n + 1)
      have hfac : (((n + 1).factorial : ℕ) : R) = (n.factorial : R) * ((n + 1 : ℕ) : R) := by
        rw [Nat.factorial_succ, mul_comm]; push_cast; rfl
      rw [hfac, mul_assoc, hnew, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
        Combinatorics.completeBellPoly_succ_eq_sum_choose]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ_eq_sub n j
      have hch : (n.factorial : R) =
          (n.choose j : R) * (j.factorial : R) * ((n - j).factorial : R) := by
        rw [← Nat.choose_mul_factorial_mul_factorial hjn]
        push_cast
        rfl
      rw [hsub, ← ih (n - j) (by omega), hch, traceBellArg_succ]
      ring

/-- **Newton–Bell bridge**: The $m$-th coefficient of `A.charpolyRev` equals
$\frac{1}{m!} B_m(x_1, \dots, x_m)$ with $x_l = -(l - 1)! \mathrm{Tr}[\mathbf{A}^l]$. -/
theorem coeff_charpolyRev_eq_completeBellPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (m : ℕ) :
    A.charpolyRev.coeff m =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
        Combinatorics.completeBellPoly m (traceBellArg A) := by
  rw [← factorial_mul_coeff_charpolyRev_eq_completeBellPoly, ← mul_assoc,
    algebraMap_inv_factorial_mul, one_mul]

/-- Partition-sum expansion of the $m$-th coefficient of `A.charpolyRev` in terms of traces of
powers of `A`. -/
theorem coeff_charpolyRev_eq_sum_partitions {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (m : ℕ) :
    A.charpolyRev.coeff m =
      ∑ k ∈ partitionsSet m,
        ∏ l : Fin m,
          algebraMap ℚ R ((((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹) *
            (-1 : R) ^ (k l) * (A ^ (l.1 + 1)).trace ^ (k l) := by
  rw [coeff_charpolyRev_eq_completeBellPoly, completeBellPoly_traceBellArg_div_factorial]

/-! ### Appendix B: Diagonal sums of principal minors (Theorem 6, Corollary 4, Example 4) -/

/-- **Appendix B, Corollary 4 (general order `m`)**: The order-`m` principal minor sum
`A.principalMinorSum m` equals $\frac{(-1)^m}{m!} B_m(x_1, \dots, x_m)$. -/
theorem principalMinorSum_eq_completeBellPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (m : ℕ) :
    A.principalMinorSum m =
      (-1 : R) ^ m * algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
        Combinatorics.completeBellPoly m (traceBellArg A) := by
  rw [Matrix.principalMinorSum_eq_neg_one_pow_mul_coeff_charpolyRev,
    coeff_charpolyRev_eq_completeBellPoly, mul_assoc]

/-- **Appendix B, Corollary 4 (Eq. `\label{main det eq plus}`)**: The diagonal sum of minor
determinants of order $n - s$ equals
$\frac{(-1)^{n - s}}{(n - s)!} B_{n - s}(x_1, \dots, x_{n - s})$ with
$x_l = -(l - 1)! \mathrm{Tr}[\mathbf{A}^l]$. -/
theorem reducedComplement_zero_eq_completeBellPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) :
    reducedComplement A s Fin.elim0 Fin.elim0 =
      (-1 : R) ^ (Fintype.card ι - s) *
        algebraMap ℚ R (((Fintype.card ι - s).factorial : ℚ)⁻¹) *
        Combinatorics.completeBellPoly (Fintype.card ι - s) (traceBellArg A) := by
  rw [reducedComplement_zero_eq_principalMinorSum, principalMinorSum_eq_completeBellPoly]

/-- **Appendix B, Theorem 6 (general order `m`)**: The order-`m` principal minor sum expands over
partitions $\sum_{l=1}^m l k_l = m$ as
$$\sum_{k_1, \dots, k_m} \prod_{l=1}^m
  \frac{(-1)^{k_l + 1}}{l^{k_l} k_l!} \mathrm{Tr}[\mathbf{A}^l]^{k_l}.$$ -/
theorem principalMinorSum_eq_sum_partitions {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (m : ℕ) :
    A.principalMinorSum m =
      ∑ k ∈ partitionsSet m,
        ∏ l : Fin m,
          algebraMap ℚ R ((((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹) *
            (-1 : R) ^ (k l + 1) * (A ^ (l.1 + 1)).trace ^ (k l) := by
  rw [Matrix.principalMinorSum_eq_neg_one_pow_mul_coeff_charpolyRev,
    coeff_charpolyRev_eq_sum_partitions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsign : (-1 : R) ^ m = ∏ _ : Fin m, (-1 : R) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [pow_succ]
  ring

/-- **Appendix B, Theorem 6 (Eqs. `\label{main det eq}` and `\label{main det eq constraint}`)**:
The diagonal sum of minor determinants of order $n - s$ is expressed in terms of traces of powers
of `A` by
$$\frac{1}{(n - s)!} \delta_{i_{s+1} \ldots i_n}^{j_{s+1} \ldots j_n}
  A_{j_{s+1}}^{i_{s+1}} \cdots A_{j_n}^{i_n} =
  \sum_{k_1, \ldots, k_{n-s}} \prod_{l=1}^{n-s}
    \frac{(-1)^{k_l + 1}}{l^{k_l} k_l!} \mathrm{Tr}[\mathbf{A}^l]^{k_l}$$
summed over all non-negative integer solutions of $\sum_{l=1}^{n-s} l k_l = n - s$. -/
theorem reducedComplement_zero_eq_sum_partitions {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) :
    reducedComplement A s Fin.elim0 Fin.elim0 =
      ∑ k ∈ partitionsSet (Fintype.card ι - s),
        ∏ l : Fin (Fintype.card ι - s),
          algebraMap ℚ R ((((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹) *
            (-1 : R) ^ (k l + 1) * (A ^ (l.1 + 1)).trace ^ (k l) := by
  rw [reducedComplement_zero_eq_principalMinorSum, principalMinorSum_eq_sum_partitions]

/-- **Appendix B, Example 4 ($n - s = n$, Bell form)**: Complete exponential Bell polynomial
representation of $\det \mathbf{A}$. -/
theorem det_eq_completeBellPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) :
    A.det =
      (-1 : R) ^ Fintype.card ι *
        algebraMap ℚ R (((Fintype.card ι).factorial : ℚ)⁻¹) *
        Combinatorics.completeBellPoly (Fintype.card ι) (traceBellArg A) := by
  rw [← Matrix.principalMinorSum_card, principalMinorSum_eq_completeBellPoly]

/-- **Appendix B, Example 4 ($n - s = n$, trace partition form)**: Trace partition expansion of
$\det \mathbf{A}$. -/
theorem det_eq_sum_partitions {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) :
    A.det =
      ∑ k ∈ partitionsSet (Fintype.card ι),
        ∏ l : Fin (Fintype.card ι),
          algebraMap ℚ R ((((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹) *
            (-1 : R) ^ (k l + 1) * (A ^ (l.1 + 1)).trace ^ (k l) := by
  rw [← Matrix.principalMinorSum_card, principalMinorSum_eq_sum_partitions]

/-- **Appendix B, Example 4 ($n - s = 2$)**:
$\sum_{|J| = 2} (\det \mathbf{A})_J^J =
\frac{1}{2!}(\mathrm{Tr}[\mathbf{A}]^2 - \mathrm{Tr}[\mathbf{A}^2])$. -/
theorem principalMinorSum_two {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) :
    A.principalMinorSum 2 = algebraMap ℚ R (1 / 2) * (A.trace ^ 2 - (A ^ 2).trace) := by
  rw [principalMinorSum_eq_completeBellPoly, Combinatorics.completeBellPoly_two,
    traceBellArg_one, traceBellArg_two, show (Nat.factorial 2 : ℚ)⁻¹ = 1 / 2 by norm_num]
  ring

/-- **Appendix B, Example 4 ($n - s = 3$)**:
$\sum_{|J| = 3} (\det \mathbf{A})_J^J =
\frac{1}{3!}(\mathrm{Tr}[\mathbf{A}]^3 -
3\mathrm{Tr}[\mathbf{A}]\mathrm{Tr}[\mathbf{A}^2] +
2\mathrm{Tr}[\mathbf{A}^3])$. -/
theorem principalMinorSum_three {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) :
    A.principalMinorSum 3 =
      algebraMap ℚ R (1 / 6) *
        (A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace) := by
  rw [principalMinorSum_eq_completeBellPoly, Combinatorics.completeBellPoly_three,
    traceBellArg_one, traceBellArg_two, traceBellArg_three,
    show (Nat.factorial 3 : ℚ)⁻¹ = 1 / 6 by norm_num [Nat.factorial]]
  ring

/-- **Appendix B, Example 4 ($n - s = 4$)**:
$\sum_{|J| = 4} (\det \mathbf{A})_J^J =
\frac{1}{4!}(\mathrm{Tr}[\mathbf{A}]^4 -
6\mathrm{Tr}[\mathbf{A}^2]\mathrm{Tr}[\mathbf{A}]^2 +
3\mathrm{Tr}[\mathbf{A}^2]^2 +
8\mathrm{Tr}[\mathbf{A}^3]\mathrm{Tr}[\mathbf{A}] -
6\mathrm{Tr}[\mathbf{A}^4])$. -/
theorem principalMinorSum_four {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) :
    A.principalMinorSum 4 =
      algebraMap ℚ R (1 / 24) *
        (A.trace ^ 4 - 6 * (A ^ 2).trace * A.trace ^ 2 + 3 * (A ^ 2).trace ^ 2 +
          8 * (A ^ 3).trace * A.trace - 6 * (A ^ 4).trace) := by
  rw [principalMinorSum_eq_completeBellPoly, completeBellPoly_four,
    traceBellArg_one, traceBellArg_two, traceBellArg_three, traceBellArg_four,
    show (Nat.factorial 4 : ℚ)⁻¹ = 1 / 24 by norm_num [Nat.factorial]]
  ring

/-- **Appendix B, Example 4 ($n - s = 1$, reduced-complement form)**: When $n - s = 1$, the
order-$(0, s)$ reduced complement equals $\mathrm{Tr}[\mathbf{A}]$. -/
theorem reducedComplement_zero_of_sub_eq_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (h : Fintype.card ι - s = 1) :
    reducedComplement A s Fin.elim0 Fin.elim0 = A.trace := by
  rw [reducedComplement_zero_eq_principalMinorSum, h, Matrix.principalMinorSum_one]

/-- **Appendix B, Example 4 ($n - s = 2$, reduced-complement form)**. -/
theorem reducedComplement_zero_of_sub_eq_two {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (h : Fintype.card ι - s = 2) :
    reducedComplement A s Fin.elim0 Fin.elim0 =
      algebraMap ℚ R (1 / 2) * (A.trace ^ 2 - (A ^ 2).trace) := by
  rw [reducedComplement_zero_eq_principalMinorSum, h, principalMinorSum_two]

/-- **Appendix B, Example 4 ($n - s = 3$, reduced-complement form)**. -/
theorem reducedComplement_zero_of_sub_eq_three {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (h : Fintype.card ι - s = 3) :
    reducedComplement A s Fin.elim0 Fin.elim0 =
      algebraMap ℚ R (1 / 6) *
        (A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace) := by
  rw [reducedComplement_zero_eq_principalMinorSum, h, principalMinorSum_three]

/-- **Appendix B, Example 4 ($n - s = 4$, reduced-complement form)**. -/
theorem reducedComplement_zero_of_sub_eq_four {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (h : Fintype.card ι - s = 4) :
    reducedComplement A s Fin.elim0 Fin.elim0 =
      algebraMap ℚ R (1 / 24) *
        (A.trace ^ 4 - 6 * (A ^ 2).trace * A.trace ^ 2 + 3 * (A ^ 2).trace ^ 2 +
          8 * (A ^ 3).trace * A.trace - 6 * (A ^ 4).trace) := by
  rw [reducedComplement_zero_eq_principalMinorSum, h, principalMinorSum_four]

/-! ### Section 4.4: Trace identities for reduced order-one complements -/

/-- **Section 4.4, Corollary 2 (Eq. `\label{main eq plus}`)**: Complete exponential Bell
polynomial representation of the reduced order-one complement:
$$(\underset{s}{\det}\,\mathbf{A})_i^j =
  \sum_{r=0}^{n-s} \frac{(-1)^{n-s}}{(n - s - r)!} (\mathbf{A}^r)_i^j
    B_{n - s - r}(x_1, \ldots, x_{n - s - r}),$$
where $x_l = -(l - 1)! \mathrm{Tr}[\mathbf{A}^l]$. -/
theorem reducedComplement_one_eq_completeBellPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) (j i : ι) :
    reducedComplement A s ![j] ![i] =
      ∑ r ∈ Finset.range (Fintype.card ι - s + 1),
        (-1 : R) ^ (Fintype.card ι - s) *
          algebraMap ℚ R (((Fintype.card ι - s - r).factorial : ℚ)⁻¹) *
          (A ^ r) j i *
          Combinatorics.completeBellPoly (Fintype.card ι - s - r) (traceBellArg A) := by
  rw [reducedComplement_one_eq_faddeevMatrix, faddeevMatrix_eq_sum_range_reverse,
    Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, coeff_charpolyRev_eq_completeBellPoly]
  ring

/-- **Section 4.4, Corollary 2 (matrix form)**: Matrix-level Bell polynomial representation of
`j i ↦ reducedComplement A s ![j] ![i]`. -/
theorem reducedComplement_one_matrix_eq_completeBellPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) :
    Matrix.of (fun j i ↦ reducedComplement A s ![j] ![i]) =
      ∑ r ∈ Finset.range (Fintype.card ι - s + 1),
        ((-1 : R) ^ (Fintype.card ι - s) *
          algebraMap ℚ R (((Fintype.card ι - s - r).factorial : ℚ)⁻¹) *
          Combinatorics.completeBellPoly (Fintype.card ι - s - r) (traceBellArg A)) • A ^ r := by
  ext j i
  rw [Matrix.of_apply, reducedComplement_one_eq_completeBellPoly, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Section 4.4, Theorem 4 (Eqs. `\label{main eq}` and `\label{main eq constraint}`)**:
Trace identity for the reduced order-one complement of minor determinants of order $n - s$:
$$(\underset{s}{\det}\,\mathbf{A})_i^j =
  \sum_{r=0}^{n-s} (-1)^{n-s} (\mathbf{A}^r)_i^j
    \sum_{k_1, \ldots, k_{n-s-r}} \prod_{l=1}^{n-s-r}
      \frac{(-1)^{k_l}}{k_l! l^{k_l}} \mathrm{Tr}[\mathbf{A}^l]^{k_l},$$
where the inner sum runs over all non-negative integer solutions of
$r + \sum_{l=1}^{n - s - r} l k_l = n - s$ (`mem_partitionsSet_sub_iff`). -/
theorem reducedComplement_one_eq_sum_partitions {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) (j i : ι) :
    reducedComplement A s ![j] ![i] =
      ∑ r ∈ Finset.range (Fintype.card ι - s + 1),
        (-1 : R) ^ (Fintype.card ι - s) * (A ^ r) j i *
          ∑ k ∈ partitionsSet (Fintype.card ι - s - r),
            ∏ l : Fin (Fintype.card ι - s - r),
              algebraMap ℚ R ((((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹) *
                (-1 : R) ^ (k l) * (A ^ (l.1 + 1)).trace ^ (k l) := by
  rw [reducedComplement_one_eq_completeBellPoly]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← completeBellPoly_traceBellArg_div_factorial]
  ring

/-- **Section 4.4, Theorem 4 (matrix form)**: Matrix-level trace partition identity for the
reduced order-one complement. -/
theorem reducedComplement_one_matrix_eq_sum_partitions {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) :
    Matrix.of (fun j i ↦ reducedComplement A s ![j] ![i]) =
      ∑ r ∈ Finset.range (Fintype.card ι - s + 1),
        ((-1 : R) ^ (Fintype.card ι - s) *
          ∑ k ∈ partitionsSet (Fintype.card ι - s - r),
            ∏ l : Fin (Fintype.card ι - s - r),
              algebraMap ℚ R ((((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹) *
                (-1 : R) ^ (k l) * (A ^ (l.1 + 1)).trace ^ (k l)) • A ^ r := by
  ext j i
  rw [Matrix.of_apply, reducedComplement_one_eq_sum_partitions, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### Section 4.4, Example 2: Adjugate specialization and low-order cases -/

/-- **Section 4.4, Example 2 ($s = 1$, Bell form)**: Complete exponential Bell polynomial trace
expansion of the adjugate matrix entry `A.adjugate j i`. -/
theorem adjugate_apply_eq_completeBellPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (j i : ι) :
    A.adjugate j i =
      ∑ r ∈ Finset.range (Fintype.card ι),
        (-1 : R) ^ (Fintype.card ι - 1) *
          algebraMap ℚ R (((Fintype.card ι - 1 - r).factorial : ℚ)⁻¹) *
          (A ^ r) j i *
          Combinatorics.completeBellPoly (Fintype.card ι - 1 - r) (traceBellArg A) := by
  have : Nonempty ι := ⟨j⟩
  have hcard : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  rw [← reducedComplement_one_one_eq_adjugate, reducedComplement_one_eq_completeBellPoly, hcard]

/-- **Section 4.4, Example 2 ($s = 1$, trace partition form)**: Trace partition expansion of the
adjugate matrix entry `A.adjugate j i`. -/
theorem adjugate_apply_eq_sum_partitions {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (j i : ι) :
    A.adjugate j i =
      ∑ r ∈ Finset.range (Fintype.card ι),
        (-1 : R) ^ (Fintype.card ι - 1) * (A ^ r) j i *
          ∑ k ∈ partitionsSet (Fintype.card ι - 1 - r),
            ∏ l : Fin (Fintype.card ι - 1 - r),
              algebraMap ℚ R ((((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹) *
                (-1 : R) ^ (k l) * (A ^ (l.1 + 1)).trace ^ (k l) := by
  have : Nonempty ι := ⟨j⟩
  have hcard : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  rw [← reducedComplement_one_one_eq_adjugate, reducedComplement_one_eq_sum_partitions, hcard]

/-- **Section 4.4, Example 2 ($s = 1$, matrix Bell form)**: Matrix-level Bell polynomial
representation of `A.adjugate`. -/
theorem adjugate_eq_completeBellPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) :
    A.adjugate =
      ∑ r ∈ Finset.range (Fintype.card ι),
        ((-1 : R) ^ (Fintype.card ι - 1) *
          algebraMap ℚ R (((Fintype.card ι - 1 - r).factorial : ℚ)⁻¹) *
          Combinatorics.completeBellPoly (Fintype.card ι - 1 - r) (traceBellArg A)) • A ^ r := by
  ext j i
  rw [adjugate_apply_eq_completeBellPoly, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Section 4.4, Example 2 ($s = 1$, matrix trace partition form)**: Matrix-level trace
partition expansion of `A.adjugate`. -/
theorem adjugate_eq_sum_partitions {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) :
    A.adjugate =
      ∑ r ∈ Finset.range (Fintype.card ι),
        ((-1 : R) ^ (Fintype.card ι - 1) *
          ∑ k ∈ partitionsSet (Fintype.card ι - 1 - r),
            ∏ l : Fin (Fintype.card ι - 1 - r),
              algebraMap ℚ R ((((k l).factorial * (l.1 + 1) ^ (k l) : ℕ) : ℚ)⁻¹) *
                (-1 : R) ^ (k l) * (A ^ (l.1 + 1)).trace ^ (k l)) • A ^ r := by
  ext j i
  rw [adjugate_apply_eq_sum_partitions, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Section 4.4, Example 2 ($n - s = 0$)**: When $n - s = 0$, the reduced order-one complement
matrix is the identity matrix $\mathbf{I}$. -/
theorem reducedComplement_one_matrix_of_sub_eq_zero {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (h : Fintype.card ι - s = 0) :
    Matrix.of (fun j i ↦ reducedComplement A s ![j] ![i]) = 1 := by
  ext j i
  rw [Matrix.of_apply, reducedComplement_one_eq_faddeevMatrix, h, pow_zero, one_mul,
    Matrix.faddeevMatrix_zero]

/-- **Section 4.4, Example 2 ($n - s = 1$)**: When $n - s = 1$, the reduced order-one complement
matrix equals $\mathrm{Tr}[\mathbf{A}]\mathbf{I} - \mathbf{A}$. -/
theorem reducedComplement_one_matrix_of_sub_eq_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (h : Fintype.card ι - s = 1) :
    Matrix.of (fun j i ↦ reducedComplement A s ![j] ![i]) =
      A.trace • (1 : Matrix ι ι R) - A := by
  rw [reducedComplement_one_matrix_eq_completeBellPoly, h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
    Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one, traceBellArg_one]
  ext j i
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Section 4.4, Example 2 ($n - s = 2$)**: When $n - s = 2$, the reduced order-one complement
matrix equals
$\frac{1}{2}(\mathrm{Tr}[\mathbf{A}]^2 - \mathrm{Tr}[\mathbf{A}^2])\mathbf{I} -
\mathrm{Tr}[\mathbf{A}]\mathbf{A} + \mathbf{A}^2$. -/
theorem reducedComplement_one_matrix_of_sub_eq_two {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (h : Fintype.card ι - s = 2) :
    Matrix.of (fun j i ↦ reducedComplement A s ![j] ![i]) =
      (algebraMap ℚ R (1 / 2) * (A.trace ^ 2 - (A ^ 2).trace)) • (1 : Matrix ι ι R) -
        A.trace • A + A ^ 2 := by
  rw [reducedComplement_one_matrix_eq_completeBellPoly, h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    show 2 - 1 = 1 by rfl, Nat.sub_self, pow_zero, pow_one,
    Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one,
    Combinatorics.completeBellPoly_two, traceBellArg_one, traceBellArg_two,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
    show (Nat.factorial 2 : ℚ)⁻¹ = 1 / 2 by norm_num [Nat.factorial]]
  ext j i
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Section 4.4, Example 2 ($n - s = 3$)**: When $n - s = 3$, the reduced order-one complement
matrix equals
$$\frac{1}{6}\bigl(\mathrm{Tr}[\mathbf{A}]^3 -
  3\mathrm{Tr}[\mathbf{A}]\mathrm{Tr}[\mathbf{A}^2] +
  2\mathrm{Tr}[\mathbf{A}^3]\bigr)\mathbf{I} -
  \frac{1}{2}\bigl(\mathrm{Tr}[\mathbf{A}]^2 - \mathrm{Tr}[\mathbf{A}^2]\bigr)
    \mathbf{A} +
  \mathrm{Tr}[\mathbf{A}]\mathbf{A}^2 - \mathbf{A}^3.$$ -/
theorem reducedComplement_one_matrix_of_sub_eq_three {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (h : Fintype.card ι - s = 3) :
    Matrix.of (fun j i ↦ reducedComplement A s ![j] ![i]) =
      (algebraMap ℚ R (1 / 6) *
          (A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace)) •
          (1 : Matrix ι ι R) -
        (algebraMap ℚ R (1 / 2) * (A.trace ^ 2 - (A ^ 2).trace)) • A +
        A.trace • A ^ 2 - A ^ 3 := by
  rw [reducedComplement_one_matrix_eq_completeBellPoly, h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, pow_zero, pow_one,
    Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one,
    Combinatorics.completeBellPoly_two, Combinatorics.completeBellPoly_three,
    traceBellArg_one, traceBellArg_two, traceBellArg_three,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
    show (Nat.factorial 2 : ℚ)⁻¹ = 1 / 2 by norm_num [Nat.factorial],
    show (Nat.factorial 3 : ℚ)⁻¹ = 1 / 6 by norm_num [Nat.factorial]]
  ext j i
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end

end Papers.arxiv_2406_16340
