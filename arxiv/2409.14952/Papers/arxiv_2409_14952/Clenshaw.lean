module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Behnam Hashemi, "The
   Laurent-Horner method for validated evaluation of Chebyshev expansions", arXiv:2409.14952,
   https://arxiv.org/abs/2409.14952, DOI: https://doi.org/10.1016/j.aml.2019.106113. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv

/-!
# Chebyshev Expansions, Clenshaw Recurrence, and Companion Dynamical System

Formalization of the Chebyshev expansion representation, Clenshaw backward recurrence, and
two-dimensional companion linear dynamical system from Section 1 of Jared L. Aurentz and
Behnam Hashemi, *The Laurent-Horner method for validated evaluation of Chebyshev expansions*
(`AML_AML-D-19-01680.tex`, `arXiv:2409.14952`):

1. **Finite Chebyshev expansions**: `chebyshevExpansionPoly R n c` representing
   $p(x) = \sum_{k=0}^n c_k T_k(x)$ over any commutative ring $R$, bridged over $\mathbb{R}$ to
   `Polynomial.Chebyshev.chebyshevSeries` and to the trigonometric formula
   $\sum_{k=0}^n c_k \cos(k \arccos x)$ on $[-1, 1]$.
2. **Clenshaw backward recurrence**: well-founded definition `clenshawCoeff n c x k` with
   terminal conditions $b_{n+1} = b_{n+2} = 0$, recurrence $b_k = 2 x b_{k+1} - b_{k+2} + c_k$ for
   $k \le n$, output `clenshawEval n c x = b_0 - b_1 x`, and the correctness theorem
   `clenshawEval_eq_eval_chebyshevExpansionPoly` over any commutative ring (and
   `clenshawEval_eq_chebyshevSeries` over $\mathbb{R}$).
3. **Companion dynamical system**: the $2 \times 2$ companion matrix
   `clenshawCompanion x = Matrix.of ![![2 * x, -1], ![1, 0]]`, state vector
   `clenshawState n c x k = ![b_k, b_{k+1}]`, and forcing vector `clenshawForcing c k = ![c_k, 0]`,
   proving the step relation $\hat{b}_k = M \hat{b}_{k+1} + \hat{c}_k$, unrolled matrix-power
   formula $\hat{b}_0 = \sum_{k=0}^n M^k \hat{c}_k$, output dot product `![1, -x] ⬝ᵥ b̂_0`, and a
   concrete degree-3 witness.

## Main declarations

* Finite Chebyshev expansions: `Polynomial.Chebyshev.chebyshevExpansionPoly`,
  `Polynomial.Chebyshev.chebyshevExpansionPoly_def`,
  `Polynomial.Chebyshev.chebyshevExpansionPoly_zero`,
  `Polynomial.Chebyshev.eval_chebyshevExpansionPoly`,
  `Polynomial.Chebyshev.eval_chebyshevExpansionPoly_real_eq_chebyshevSeries`,
  `Polynomial.Chebyshev.eval_chebyshevExpansionPoly_Icc_eq_sum_cos_arccos`.
* Clenshaw recurrence and correctness: `Polynomial.Chebyshev.clenshawCoeff`,
  `Polynomial.Chebyshev.clenshawCoeff_def`, `Polynomial.Chebyshev.clenshawCoeff_of_gt`,
  `Polynomial.Chebyshev.clenshawCoeff_add_one`, `Polynomial.Chebyshev.clenshawCoeff_add_two`,
  `Polynomial.Chebyshev.clenshawCoeff_le`, `Polynomial.Chebyshev.clenshawCoeff_self`,
  `Polynomial.Chebyshev.clenshawEval`, `Polynomial.Chebyshev.clenshawEval_def`,
  `Polynomial.Chebyshev.clenshawEval_zero`,
  `Polynomial.Chebyshev.clenshawEval_eq_eval_chebyshevExpansionPoly`,
  `Polynomial.Chebyshev.clenshawEval_eq_chebyshevSeries`,
  `Polynomial.Chebyshev.clenshawEval_Icc_eq_sum_cos_arccos`.
* Companion dynamical system: `Polynomial.Chebyshev.clenshawCompanion`,
  `Polynomial.Chebyshev.clenshawCompanion_def`, `Polynomial.Chebyshev.clenshawCompanion_apply`,
  `Polynomial.Chebyshev.clenshawCompanion_00`, `Polynomial.Chebyshev.clenshawCompanion_01`,
  `Polynomial.Chebyshev.clenshawCompanion_10`, `Polynomial.Chebyshev.clenshawCompanion_11`,
  `Polynomial.Chebyshev.clenshawCompanion_map`, `Polynomial.Chebyshev.clenshawState`,
  `Polynomial.Chebyshev.clenshawState_def`, `Polynomial.Chebyshev.clenshawState_zero_idx`,
  `Polynomial.Chebyshev.clenshawState_one_idx`, `Polynomial.Chebyshev.clenshawForcing`,
  `Polynomial.Chebyshev.clenshawForcing_def`, `Polynomial.Chebyshev.clenshawForcing_zero_idx`,
  `Polynomial.Chebyshev.clenshawForcing_one_idx`,
  `Polynomial.Chebyshev.clenshawState_add_one_eq_zero`,
  `Polynomial.Chebyshev.clenshawState_eq_companion_mulVec_add`,
  `Polynomial.Chebyshev.clenshawState_zero_eq_sum_pow`,
  `Polynomial.Chebyshev.clenshawEval_eq_clenshawState_dotProduct`,
  `Polynomial.Chebyshev.clenshawEval_eq_dotProduct_clenshawState`,
  `Polynomial.Chebyshev.clenshawEval_eq_dotProduct_sum_pow`,
  `Polynomial.Chebyshev.clenshawEval_deg_three_witness`.

## Source correspondence

* `AML_AML-D-19-01680.tex` (`arXiv:2409.14952`), Section 1
  (`lines 50–109`):
  - Equation (1) (`\label{ChebExpand: eq}`, `lines 51–57`):
    `Polynomial.Chebyshev.chebyshevExpansionPoly`,
    `Polynomial.Chebyshev.eval_chebyshevExpansionPoly`,
    `Polynomial.Chebyshev.eval_chebyshevExpansionPoly_real_eq_chebyshevSeries`,
    `Polynomial.Chebyshev.eval_chebyshevExpansionPoly_Icc_eq_sum_cos_arccos`.
  - Equation (2) (`\label{clenshawRec:eq}`, `lines 64–73`):
    `Polynomial.Chebyshev.clenshawCoeff`, `Polynomial.Chebyshev.clenshawCoeff_add_one`,
    `Polynomial.Chebyshev.clenshawCoeff_add_two`, `Polynomial.Chebyshev.clenshawCoeff_le`,
    `Polynomial.Chebyshev.clenshawEval`,
    `Polynomial.Chebyshev.clenshawEval_eq_eval_chebyshevExpansionPoly`,
    `Polynomial.Chebyshev.clenshawEval_eq_chebyshevSeries`.
  - Equation (3) (`\label{dynamicalSys:eq}`, `lines 74–109`):
    `Polynomial.Chebyshev.clenshawCompanion`, `Polynomial.Chebyshev.clenshawState`,
    `Polynomial.Chebyshev.clenshawForcing`,
    `Polynomial.Chebyshev.clenshawState_add_one_eq_zero`,
    `Polynomial.Chebyshev.clenshawState_eq_companion_mulVec_add`,
    `Polynomial.Chebyshev.clenshawState_zero_eq_sum_pow`,
    `Polynomial.Chebyshev.clenshawEval_eq_dotProduct_clenshawState`,
    `Polynomial.Chebyshev.clenshawEval_eq_dotProduct_sum_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14952

open Polynomial.Chebyshev
open scoped Matrix Polynomial

/-! ### Section 1: Finite Chebyshev Expansions -/

section ChebyshevExpansion

/-- Finite Chebyshev expansion polynomial `∑ k ∈ Finset.range (n + 1), C (c k) * T R k` of
degree at most `n` over a commutative ring `R`. -/
noncomputable def chebyshevExpansionPoly (R : Type*) [CommRing R] (n : ℕ) (c : ℕ → R) :
    R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * T R (k : ℤ)

/-- Definitional expansion of `chebyshevExpansionPoly`. -/
theorem chebyshevExpansionPoly_def (R : Type*) [CommRing R] (n : ℕ) (c : ℕ → R) :
    chebyshevExpansionPoly R n c =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * T R (k : ℤ) :=
  rfl

/-- Degree-0 Chebyshev expansion reduces to the constant polynomial `C (c 0)`. -/
@[simp]
theorem chebyshevExpansionPoly_zero (R : Type*) [CommRing R] (c : ℕ → R) :
    chebyshevExpansionPoly R 0 c = Polynomial.C (c 0) := by
  simp [chebyshevExpansionPoly_def]

/-- Pointwise evaluation of a finite Chebyshev expansion polynomial over a commutative ring `R`. -/
@[simp]
theorem eval_chebyshevExpansionPoly {R : Type*} [CommRing R] (n : ℕ) (c : ℕ → R) (x : R) :
    (chebyshevExpansionPoly R n c).eval x =
      ∑ k ∈ Finset.range (n + 1), c k * (T R (k : ℤ)).eval x := by
  rw [chebyshevExpansionPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Pointwise evaluation of `chebyshevExpansionPoly ℝ n c` agrees with `chebyshevSeries` on
`Finset.range (n + 1)`. -/
theorem eval_chebyshevExpansionPoly_real_eq_chebyshevSeries (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (chebyshevExpansionPoly ℝ n c).eval x = chebyshevSeries (Finset.range (n + 1)) c x := by
  rw [eval_chebyshevExpansionPoly, chebyshevSeries_def]

/-- Trigonometric representation of a finite real Chebyshev expansion on `[-1, 1]`:
`(chebyshevExpansionPoly ℝ n c).eval x = ∑ k ∈ Finset.range (n + 1), c k * cos (k * arccos x)`. -/
theorem eval_chebyshevExpansionPoly_Icc_eq_sum_cos_arccos (n : ℕ) (c : ℕ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chebyshevExpansionPoly ℝ n c).eval x =
      ∑ k ∈ Finset.range (n + 1), c k * Real.cos ((k : ℝ) * Real.arccos x) := by
  rw [eval_chebyshevExpansionPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_T_eq_cos_arccos k hx]

end ChebyshevExpansion

/-! ### Section 2: Clenshaw Backward Recurrence -/

section ClenshawRecurrence

/-- Backward Clenshaw recurrence coefficients for evaluating a degree-`n` Chebyshev expansion with
coefficients `c` at `x`: `0` for `k > n`, and `2 * x * b_{k + 1} - b_{k + 2} + c_k` for
`k ≤ n`. -/
def clenshawCoeff {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) (k : ℕ) : R :=
  if n < k then 0
  else 2 * x * clenshawCoeff n c x (k + 1) - clenshawCoeff n c x (k + 2) + c k
termination_by n + 1 - k
decreasing_by all_goals omega

/-- Unfolding equation for `clenshawCoeff`. -/
theorem clenshawCoeff_def {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) (k : ℕ) :
    clenshawCoeff n c x k =
      if n < k then 0
      else 2 * x * clenshawCoeff n c x (k + 1) - clenshawCoeff n c x (k + 2) + c k := by
  rw [clenshawCoeff]

/-- Vanishing of `clenshawCoeff n c x k` above the truncation degree `n`. -/
theorem clenshawCoeff_of_gt {R : Type*} [Ring R] {n : ℕ} {c : ℕ → R} {x : R} {k : ℕ}
    (hk : n < k) : clenshawCoeff n c x k = 0 := by
  rw [clenshawCoeff_def]
  simp [hk]

/-- Terminal condition `b_{n + 1} = 0` for the backward Clenshaw recurrence. -/
@[simp]
theorem clenshawCoeff_add_one {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawCoeff n c x (n + 1) = 0 :=
  clenshawCoeff_of_gt (by omega)

/-- Terminal condition `b_{n + 2} = 0` for the backward Clenshaw recurrence. -/
@[simp]
theorem clenshawCoeff_add_two {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawCoeff n c x (n + 2) = 0 :=
  clenshawCoeff_of_gt (by omega)

/-- Backward Clenshaw recurrence relation for indices `k ≤ n`. -/
theorem clenshawCoeff_le {R : Type*} [Ring R] {n : ℕ} {c : ℕ → R} {x : R} {k : ℕ}
    (hk : k ≤ n) :
    clenshawCoeff n c x k =
      2 * x * clenshawCoeff n c x (k + 1) - clenshawCoeff n c x (k + 2) + c k := by
  rw [clenshawCoeff_def]
  simp [not_lt.mpr hk]

/-- Initial backward Clenshaw coefficient at the truncation degree: `b_n = c_n`. -/
@[simp]
theorem clenshawCoeff_self {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawCoeff n c x n = c n := by
  rw [clenshawCoeff_le (le_refl n)]
  simp

/-- Clenshaw evaluation `b_0 - b_1 * x` of a degree-`n` Chebyshev expansion with coefficients `c`
at `x`. -/
def clenshawEval {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) : R :=
  clenshawCoeff n c x 0 - clenshawCoeff n c x 1 * x

/-- Definitional formula for `clenshawEval`. -/
theorem clenshawEval_def {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawEval n c x = clenshawCoeff n c x 0 - clenshawCoeff n c x 1 * x :=
  rfl

/-- Degree-0 Clenshaw evaluation reduces to `c 0`. -/
@[simp]
theorem clenshawEval_zero {R : Type*} [Ring R] (c : ℕ → R) (x : R) :
    clenshawEval 0 c x = c 0 := by
  rw [clenshawEval_def]
  simp

/-- Fundamental correctness theorem for Clenshaw's backward recurrence: over any commutative ring
`R`, `clenshawEval n c x` equals `(chebyshevExpansionPoly R n c).eval x`. -/
theorem clenshawEval_eq_eval_chebyshevExpansionPoly {R : Type*} [CommRing R]
    (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawEval n c x = (chebyshevExpansionPoly R n c).eval x := by
  let S : ℕ → R := fun m ↦
    clenshawCoeff n c x m * (T R (m : ℤ)).eval x -
      clenshawCoeff n c x (m + 1) * (T R ((m : ℤ) - 1)).eval x
  have hS0 : S 0 = clenshawEval n c x := by
    simp [S, clenshawEval_def]
  have hSn1 : S (n + 1) = 0 := by
    simp [S]
  have hstep : ∀ k ∈ Finset.range (n + 1),
      c k * (T R (k : ℤ)).eval x = S k - S (k + 1) := fun k hk ↦ by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hT : (T R ((k : ℤ) + 1)).eval x =
        2 * x * (T R (k : ℤ)).eval x - (T R ((k : ℤ) - 1)).eval x := by
      have h := congrArg (Polynomial.eval x) (T_add_one R (k : ℤ))
      simpa using h
    have hb : clenshawCoeff n c x k =
        2 * x * clenshawCoeff n c x (k + 1) - clenshawCoeff n c x (k + 2) + c k :=
      clenshawCoeff_le hk_le
    dsimp only [S]
    push_cast
    rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring, hT, hb]
    ring
  rw [eval_chebyshevExpansionPoly, Finset.sum_congr rfl hstep, Finset.sum_range_sub', hS0,
    hSn1, sub_zero]

/-- Over `ℝ`, Clenshaw evaluation agrees with `chebyshevSeries (Finset.range (n + 1)) c x`. -/
theorem clenshawEval_eq_chebyshevSeries (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    clenshawEval n c x = chebyshevSeries (Finset.range (n + 1)) c x := by
  rw [clenshawEval_eq_eval_chebyshevExpansionPoly,
    eval_chebyshevExpansionPoly_real_eq_chebyshevSeries]

/-- Trigonometric Clenshaw identity on `[-1, 1]`:
`clenshawEval n c x = ∑ k ∈ Finset.range (n + 1), c k * cos (k * arccos x)`. -/
theorem clenshawEval_Icc_eq_sum_cos_arccos (n : ℕ) (c : ℕ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    clenshawEval n c x =
      ∑ k ∈ Finset.range (n + 1), c k * Real.cos ((k : ℝ) * Real.arccos x) := by
  rw [clenshawEval_eq_eval_chebyshevExpansionPoly,
    eval_chebyshevExpansionPoly_Icc_eq_sum_cos_arccos n c hx]

end ClenshawRecurrence

/-! ### Section 3: Companion Linear Dynamical System -/

section CompanionSystem

/-- The `2 × 2` companion matrix `Matrix.of ![![2 * x, -1], ![1, 0]]` governing the Clenshaw
backward recurrence as a first-order linear dynamical system. -/
def clenshawCompanion {R : Type*} [Ring R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![2 * x, -1], ![1, 0]]

/-- Definitional formula for `clenshawCompanion`. -/
theorem clenshawCompanion_def {R : Type*} [Ring R] (x : R) :
    clenshawCompanion x = Matrix.of ![![2 * x, -1], ![1, 0]] :=
  rfl

/-- Entrywise application formula for `clenshawCompanion`. -/
theorem clenshawCompanion_apply {R : Type*} [Ring R] (x : R) (i j : Fin 2) :
    clenshawCompanion x i j = ![![2 * x, -1], ![1, 0]] i j :=
  rfl

/-- Top-left entry `(0, 0)` of `clenshawCompanion x` equals `2 * x`. -/
@[simp]
theorem clenshawCompanion_00 {R : Type*} [Ring R] (x : R) :
    clenshawCompanion x 0 0 = 2 * x :=
  rfl

/-- Top-right entry `(0, 1)` of `clenshawCompanion x` equals `-1`. -/
@[simp]
theorem clenshawCompanion_01 {R : Type*} [Ring R] (x : R) :
    clenshawCompanion x 0 1 = -1 :=
  rfl

/-- Bottom-left entry `(1, 0)` of `clenshawCompanion x` equals `1`. -/
@[simp]
theorem clenshawCompanion_10 {R : Type*} [Ring R] (x : R) :
    clenshawCompanion x 1 0 = 1 :=
  rfl

/-- Bottom-right entry `(1, 1)` of `clenshawCompanion x` equals `0`. -/
@[simp]
theorem clenshawCompanion_11 {R : Type*} [Ring R] (x : R) :
    clenshawCompanion x 1 1 = 0 :=
  rfl

/-- Compatibility of `clenshawCompanion` with entrywise ring homomorphisms. -/
@[simp]
theorem clenshawCompanion_map {R S F : Type*} [Ring R] [Ring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (x : R) :
    (clenshawCompanion x).map f = clenshawCompanion (f x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [map_ofNat]

/-- Two-dimensional Clenshaw state vector `![b_k, b_{k + 1}]` at index `k`. -/
def clenshawState {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) (k : ℕ) : Fin 2 → R :=
  ![clenshawCoeff n c x k, clenshawCoeff n c x (k + 1)]

/-- Definitional formula for `clenshawState`. -/
theorem clenshawState_def {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) (k : ℕ) :
    clenshawState n c x k = ![clenshawCoeff n c x k, clenshawCoeff n c x (k + 1)] :=
  rfl

/-- Zeroth coordinate of `clenshawState n c x k` equals `clenshawCoeff n c x k`. -/
@[simp]
theorem clenshawState_zero_idx {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) (k : ℕ) :
    clenshawState n c x k 0 = clenshawCoeff n c x k :=
  rfl

/-- First coordinate of `clenshawState n c x k` equals `clenshawCoeff n c x (k + 1)`. -/
@[simp]
theorem clenshawState_one_idx {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) (k : ℕ) :
    clenshawState n c x k 1 = clenshawCoeff n c x (k + 1) :=
  rfl

/-- Two-dimensional forcing vector `![c_k, 0]` in the companion dynamical system for the Clenshaw
recurrence. -/
def clenshawForcing {R : Type*} [Zero R] (c : ℕ → R) (k : ℕ) : Fin 2 → R :=
  ![c k, 0]

/-- Definitional formula for `clenshawForcing`. -/
theorem clenshawForcing_def {R : Type*} [Zero R] (c : ℕ → R) (k : ℕ) :
    clenshawForcing c k = ![c k, 0] :=
  rfl

/-- Zeroth coordinate of `clenshawForcing c k` equals `c k`. -/
@[simp]
theorem clenshawForcing_zero_idx {R : Type*} [Zero R] (c : ℕ → R) (k : ℕ) :
    clenshawForcing c k 0 = c k :=
  rfl

/-- First coordinate of `clenshawForcing c k` equals `0`. -/
@[simp]
theorem clenshawForcing_one_idx {R : Type*} [Zero R] (c : ℕ → R) (k : ℕ) :
    clenshawForcing c k 1 = 0 :=
  rfl

/-- Terminal boundary condition for the Clenshaw state vector: `clenshawState n c x (n + 1) = 0`. -/
@[simp]
theorem clenshawState_add_one_eq_zero {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawState n c x (n + 1) = 0 := by
  ext i
  fin_cases i <;> simp

/-- Companion dynamical system step: for every `k ≤ n`, `clenshawState n c x k` equals
`clenshawCompanion x *ᵥ clenshawState n c x (k + 1) + clenshawForcing c k`. -/
theorem clenshawState_eq_companion_mulVec_add {R : Type*} [Ring R] {n : ℕ} {c : ℕ → R}
    {x : R} {k : ℕ} (hk : k ≤ n) :
    clenshawState n c x k =
      clenshawCompanion x *ᵥ clenshawState n c x (k + 1) + clenshawForcing c k := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, clenshawCoeff_le hk, sub_eq_add_neg]
  · simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]

/-- Unrolled matrix-power formula for the initial Clenshaw state vector over any ring `R`:
`clenshawState n c x 0` equals
`∑ k ∈ Finset.range (n + 1), (clenshawCompanion x ^ k) *ᵥ clenshawForcing c k`. -/
theorem clenshawState_zero_eq_sum_pow {R : Type*} [Ring R] (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawState n c x 0 =
      ∑ k ∈ Finset.range (n + 1), (clenshawCompanion x ^ k) *ᵥ clenshawForcing c k := by
  have hgen : ∀ d ≤ n + 1, clenshawState n c x (n + 1 - d) =
      ∑ k ∈ Finset.range d, (clenshawCompanion x ^ k) *ᵥ clenshawForcing c (n + 1 - d + k) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      have hd_le : d ≤ n + 1 := Nat.le_of_succ_le hd
      have hj_le : n + 1 - (d + 1) ≤ n := by omega
      have hj_succ : n + 1 - (d + 1) + 1 = n + 1 - d := by omega
      rw [clenshawState_eq_companion_mulVec_add hj_le, hj_succ, ih hd_le, Matrix.mulVec_sum,
        Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx : n + 1 - (d + 1) + (k + 1) = n + 1 - d + k := by omega
        rw [Matrix.mulVec_mulVec, ← pow_succ', hidx]
      · simp
  simpa using hgen (n + 1) (le_refl _)

/-- Right dot-product extraction of Clenshaw evaluation from the initial state vector over any
ring `R`: `clenshawEval n c x = clenshawState n c x 0 ⬝ᵥ ![1, -x]`. -/
theorem clenshawEval_eq_clenshawState_dotProduct {R : Type*} [Ring R]
    (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawEval n c x = clenshawState n c x 0 ⬝ᵥ ![1, -x] := by
  rw [clenshawEval_def, dotProduct, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Output dot-product extraction of Clenshaw evaluation from the initial state vector over any
commutative ring `R`: `clenshawEval n c x = ![1, -x] ⬝ᵥ clenshawState n c x 0`. -/
theorem clenshawEval_eq_dotProduct_clenshawState {R : Type*} [CommRing R]
    (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawEval n c x = ![1, -x] ⬝ᵥ clenshawState n c x 0 := by
  rw [clenshawEval_eq_clenshawState_dotProduct, dotProduct_comm]

/-- Direct matrix-power expansion of Clenshaw evaluation over any commutative ring `R`:
`clenshawEval n c x` equals
`![1, -x] ⬝ᵥ ∑ k ∈ Finset.range (n + 1), (clenshawCompanion x ^ k) *ᵥ clenshawForcing c k`. -/
theorem clenshawEval_eq_dotProduct_sum_pow {R : Type*} [CommRing R]
    (n : ℕ) (c : ℕ → R) (x : R) :
    clenshawEval n c x =
      ![1, -x] ⬝ᵥ ∑ k ∈ Finset.range (n + 1), (clenshawCompanion x ^ k) *ᵥ clenshawForcing c k := by
  rw [clenshawEval_eq_dotProduct_clenshawState, clenshawState_zero_eq_sum_pow]

end CompanionSystem

/-! ### Section 4: Concrete Degree-3 Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness for the degree-3 Chebyshev expansion
`1 + 2 T_1(x) - T_2(x) + 3 T_3(x) = 12 x^3 - 2 x^2 - 7 x + 2`, verified via `clenshawEval`,
`chebyshevSeries`, and the unrolled companion dynamical system. -/
theorem clenshawEval_deg_three_witness (x : ℝ) :
    let c : ℕ → ℝ := fun k ↦
      if k = 0 then 1 else if k = 1 then 2 else if k = 2 then -1 else if k = 3 then 3 else 0
    clenshawEval 3 c x = 12 * x ^ 3 - 2 * x ^ 2 - 7 * x + 2 ∧
      chebyshevSeries (Finset.range 4) c x = 12 * x ^ 3 - 2 * x ^ 2 - 7 * x + 2 ∧
      clenshawEval 3 c x = chebyshevSeries (Finset.range 4) c x ∧
      ![1, -x] ⬝ᵥ (∑ k ∈ Finset.range 4, (clenshawCompanion x ^ k) *ᵥ clenshawForcing c k) =
        12 * x ^ 3 - 2 * x ^ 2 - 7 * x + 2 := by
  intro c
  have hb3 : clenshawCoeff 3 c x 3 = 3 := by
    rw [clenshawCoeff_self]
    norm_num [c]
  have hb2 : clenshawCoeff 3 c x 2 = 6 * x - 1 := by
    rw [clenshawCoeff_le (by omega), hb3, clenshawCoeff_add_one]
    norm_num [c]
    ring
  have hb1 : clenshawCoeff 3 c x 1 = 12 * x ^ 2 - 2 * x - 1 := by
    rw [clenshawCoeff_le (by omega), hb2, hb3]
    norm_num [c]
    ring
  have hb0 : clenshawCoeff 3 c x 0 = 24 * x ^ 3 - 4 * x ^ 2 - 8 * x + 2 := by
    rw [clenshawCoeff_le (by omega), hb1, hb2]
    norm_num [c]
    ring
  have heval : clenshawEval 3 c x = 12 * x ^ 3 - 2 * x ^ 2 - 7 * x + 2 := by
    rw [clenshawEval_def, hb0, hb1]
    ring
  have hseries : chebyshevSeries (Finset.range 4) c x = 12 * x ^ 3 - 2 * x ^ 2 - 7 * x + 2 := by
    rw [chebyshevSeries_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hT3 : (T ℝ (3 : ℤ)).eval x = 4 * x ^ 3 - 3 * x := by
      have h := congrArg (Polynomial.eval x) (T_add_two ℝ 1)
      simp only [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_two, T_one,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_pow, Polynomial.eval_one] at h
      linarith
    have hT2 : (T ℝ (2 : ℤ)).eval x = 2 * x ^ 2 - 1 := by
      simp [T_two]
    simp [c, hT2, hT3]
    ring
  refine ⟨heval, hseries, clenshawEval_eq_chebyshevSeries 3 c x, ?_⟩
  rw [← clenshawEval_eq_dotProduct_sum_pow]
  exact heval

end Witness

end Papers.arxiv_2409_14952
