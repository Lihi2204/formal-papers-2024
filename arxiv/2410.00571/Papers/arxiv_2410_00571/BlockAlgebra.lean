module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Savita Chaturvedi and Amit N. Kumar,
"Distribution of a Unified (k_1,k_2,...,k_m)-run", arXiv:2410.00571v1 (2024),
https://arxiv.org/abs/2410.00571. Original paper copyright (c) 2024 Savita Chaturvedi and
Amit N. Kumar, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
original authors is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Block-Interaction Matrices and Rational Generating Polynomials for Unified Runs

This module develops the formal power series, block-interaction matrix algebra, rational
denominator polynomials, subset expansions, and analytic evaluation bridges underlying the
exact and waiting-time generating functions for unified $(k_1, k_2, \ldots, k_m)$-runs in
independent multi-state trials.

We formalize Kong's block-interaction generating series `kongGF g W` via `(kongMatrix g W)⁻¹` over
`PowerSeries ℝ`, prove invertibility when all block series have zero constant term, establish a
linear-system solver lemma, and evaluate the concrete $6 \times 6$, $7 \times 7$, and $5 \times 5$
interaction matrices for two-state runs, right-end run patterns, and the multi-state inductive
step. We then construct the numerator and denominator polynomials in `Polynomial ℝ`, prove the
expansion of $\prod_{i=2}^{m-1} (1 - p_i z)$ in terms of `alphaCoeff`, expand
$(1 - z) \prod_{i=2}^{m-1} (1 - p_i z)$ for all $m \ge 2$, and expand
$\prod_{i=1}^m ((p_i z)^{\ell_i} - (p_i z)^{k_i + 1})$ over all $2^m$ subsets of `Fin m`. Finally,
we prove the analytic bridge identifying $\sum_{n=0}^\infty [z^n] F \cdot z^n$ with $P(z) / Q(z)$
whenever `Q.toPowerSeries * F = P.toPowerSeries`, the series is summable at `z`, and
`Q.eval z ≠ 0`.

## Main declarations

* `Papers.«arxiv-2410.00571».kongMatrix`,
  `Papers.«arxiv-2410.00571».constantCoeff_det_kongMatrix`,
  `Papers.«arxiv-2410.00571».isUnit_det_kongMatrix`,
  `Papers.«arxiv-2410.00571».isUnit_kongMatrix`: Kong's $r \times r$ block-interaction matrix over
  `PowerSeries ℝ` and its invertibility.
* `Papers.«arxiv-2410.00571».kongGF`, `Papers.«arxiv-2410.00571».kongGF_eq_one_add_matrix_mul`,
  `Papers.«arxiv-2410.00571».inv_kongMatrix_mulVec_eq_of_mulVec`,
  `Papers.«arxiv-2410.00571».kongGF_eq_of_mulVec`: Kong's system generating series $1 + \mathbf{e}
  M^{-1} \mathbf{g}$ and its linear-system solver.
* `Papers.«arxiv-2410.00571».twoStateInteraction`, `Papers.«arxiv-2410.00571».kongGF_twoState`:
  closed-form evaluation of the $6 \times 6$ two-state run interaction matrix.
* `Papers.«arxiv-2410.00571».twoStateRightEndInteraction`,
  `Papers.«arxiv-2410.00571».kongGF_twoStateRightEnd`,
  `Papers.«arxiv-2410.00571».kongRightEnd_twoState`: affine decomposition in `u` of the $7 \times
  7$ two-state right-end interaction system.
* `Papers.«arxiv-2410.00571».stepRightEndInteraction`,
  `Papers.«arxiv-2410.00571».kongGF_stepRightEnd`, `Papers.«arxiv-2410.00571».kongRightEnd_step`:
  affine decomposition in `u` of the $6 \times 6$ inductive right-end interaction system.
* `Papers.«arxiv-2410.00571».multiStateStepInteraction`,
  `Papers.«arxiv-2410.00571».kongGF_multiState_step`: closed-form evaluation of the $5 \times 5$
  multi-state inductive step matrix.
* `Papers.«arxiv-2410.00571».internalFactorPoly`, `Papers.«arxiv-2410.00571».alphaCoeff`,
  `Papers.«arxiv-2410.00571».natDegree_internalFactorPoly_le`,
  `Papers.«arxiv-2410.00571».internalFactorPoly_eq_one_add_sum`,
  `Papers.«arxiv-2410.00571».coeff_one_sub_X_mul_internalFactorPoly`: the internal factor polynomial
  $\prod_{i=2}^{m-1} (1 - p_i z)$, its coefficients $\alpha_j$, and the coefficients of
  $(1 - z) \prod_{i=2}^{m-1} (1 - p_i z)$.
* `Papers.«arxiv-2410.00571».blockDiffPoly`, `Papers.«arxiv-2410.00571».runProdPoly`,
  `Papers.«arxiv-2410.00571».subsetDeg`, `Papers.«arxiv-2410.00571».subsetWeight`,
  `Papers.«arxiv-2410.00571».runProdPoly_eq_sum_subsets`,
  `Papers.«arxiv-2410.00571».coeff_runProdPoly`, `Papers.«arxiv-2410.00571».le_subsetDeg`: the run
  block-difference product polynomial and its exact $2^m$-subset monomial expansion.
* `Papers.«arxiv-2410.00571».doubleGFDenPoly`, `Papers.«arxiv-2410.00571».rightEndDenPoly`,
  `Papers.«arxiv-2410.00571».waitingDenPoly`: the denominator polynomials and unit properties of
  their power-series coercions.
* `Papers.«arxiv-2410.00571».tsum_coeff_mul_eval_eq_of_poly_mul`,
  `Papers.«arxiv-2410.00571».hasSum_coeff_eq_div_of_poly_mul`,
  `Papers.«arxiv-2410.00571».tsum_coeff_eq_div_of_poly_mul`,
  `Papers.«arxiv-2410.00571».summable_coeff_mul_pow_of_le_const`: analytic evaluation bridges from
  polynomial identities in `PowerSeries ℝ` to convergent real power series.

## Source correspondence

* Section 1 (`\label{11:sec1}`, Eq. `\label{11:eq1}` of `arXiv:2410.00571v1`): `kongMatrix`,
  `isUnit_det_kongMatrix`, `kongGF`, `kongGF_eq_one_add_matrix_mul`, `kongGF_eq_of_mulVec`.
* Section 2, proof of `\label{11:th1}`: `twoStateInteraction`, `kongGF_twoState`.
* Section 2, proof of `\label{11:th2}` and Eq. `\label{11:eq11}`: `twoStateRightEndInteraction`,
  `kongRightEnd_twoState`, `stepRightEndInteraction`, `kongRightEnd_step`, `rightEndDenPoly`.
* Section 2, proof of `\label{11:th3}`: `multiStateStepInteraction`, `kongGF_multiState_step`,
  `doubleGFDenPoly`.
* Section 2, Eq. `\label{11:41}` and `\label{11:cor3}`: `internalFactorPoly`, `alphaCoeff`,
  `internalFactorPoly_eq_one_add_sum`, `coeff_one_sub_X_mul_internalFactorPoly`, `blockDiffPoly`,
  `runProdPoly`, `runProdPoly_eq_sum_subsets`.
* Section 3 (`\label{11:sec3}`, `\label{11:th4}`): `waitingDenPoly`,
  `waitingDenPoly_eq_doubleGFDenPoly_zero`, `one_sub_one_sub_X_mul_doubleGFDenPoly_zero_inv`.
-/

public section

namespace Papers.arxiv_2410_00571


/-! ### Part 1: Kong's Block-Interaction Matrix Formula -/

/-- Kong's $r \times r$ block-interaction matrix over `PowerSeries ℝ`, with `1` on the main
diagonal and `-g i * PowerSeries.C (W i j)` off the diagonal. -/
noncomputable def kongMatrix {r : ℕ} (g : Fin r → PowerSeries ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) (PowerSeries ℝ) :=
  Matrix.of fun i j ↦ if i = j then 1 else -g i * PowerSeries.C (W i j)

/-- Unfolding identity for `kongMatrix`. -/
theorem kongMatrix_def {r : ℕ} (g : Fin r → PowerSeries ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    kongMatrix g W = Matrix.of fun i j ↦ if i = j then 1 else -g i * PowerSeries.C (W i j) := by
  rfl

@[simp, grind =]
theorem kongMatrix_apply {r : ℕ} (g : Fin r → PowerSeries ℝ) (W : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) :
    kongMatrix g W i j = if i = j then 1 else -g i * PowerSeries.C (W i j) := by rfl

/-- If every block generating series `g i` has zero constant term, then `(kongMatrix g W).det`
has constant term `1`. -/
theorem constantCoeff_det_kongMatrix {r : ℕ} {g : Fin r → PowerSeries ℝ}
    (W : Matrix (Fin r) (Fin r) ℝ) (hg : ∀ i, PowerSeries.constantCoeff (g i) = 0) :
    PowerSeries.constantCoeff (kongMatrix g W).det = 1 := by
  rw [RingHom.map_det]
  suffices hM : (PowerSeries.constantCoeff (R := ℝ)).mapMatrix (kongMatrix g W) = 1 by
    rw [hM, Matrix.det_one]
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, kongMatrix_apply, Matrix.one_apply]
  split_ifs <;> simp [hg i]

/-- If every block generating series `g i` has zero constant term, then `(kongMatrix g W).det`
is a unit in `PowerSeries ℝ`. -/
theorem isUnit_det_kongMatrix {r : ℕ} {g : Fin r → PowerSeries ℝ}
    (W : Matrix (Fin r) (Fin r) ℝ) (hg : ∀ i, PowerSeries.constantCoeff (g i) = 0) :
    IsUnit (kongMatrix g W).det :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_det_kongMatrix W hg]; exact isUnit_one

/-- If every block generating series `g i` has zero constant term, then `kongMatrix g W` is
an invertible matrix over `PowerSeries ℝ`. -/
theorem isUnit_kongMatrix {r : ℕ} {g : Fin r → PowerSeries ℝ}
    (W : Matrix (Fin r) (Fin r) ℝ) (hg : ∀ i, PowerSeries.constantCoeff (g i) = 0) :
    IsUnit (kongMatrix g W) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_kongMatrix W hg)

/-- Kong's system generating series `1 + ∑ i, ((kongMatrix g W)⁻¹.mulVec g) i`. -/
noncomputable def kongGF {r : ℕ} (g : Fin r → PowerSeries ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) : PowerSeries ℝ :=
  1 + ∑ i : Fin r, ((kongMatrix g W)⁻¹.mulVec g) i

/-- Unfolding identity for `kongGF`. -/
theorem kongGF_def {r : ℕ} (g : Fin r → PowerSeries ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    kongGF g W = 1 + ∑ i : Fin r, ((kongMatrix g W)⁻¹.mulVec g) i := by rfl

/-- Matrix-product formulation `1 + (e * M⁻¹ * g) 0 0` of `kongGF`. -/
theorem kongGF_eq_one_add_matrix_mul {r : ℕ} (g : Fin r → PowerSeries ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) :
    kongGF g W =
      1 + (Matrix.of (fun (_ : Fin 1) (_ : Fin r) ↦ (1 : PowerSeries ℝ)) *
        (kongMatrix g W)⁻¹ * Matrix.of (fun (i : Fin r) (_ : Fin 1) ↦ g i)) 0 0 := by
  rw [kongGF_def, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Unique-solution formula for `(kongMatrix g W)⁻¹.mulVec g` when every `g i` has zero constant
term and `(kongMatrix g W).mulVec v = g`. -/
theorem inv_kongMatrix_mulVec_eq_of_mulVec {r : ℕ} {g v : Fin r → PowerSeries ℝ}
    {W : Matrix (Fin r) (Fin r) ℝ} (hg : ∀ i, PowerSeries.constantCoeff (g i) = 0)
    (hv : (kongMatrix g W).mulVec v = g) :
    (kongMatrix g W)⁻¹.mulVec g = v := by
  calc
    (kongMatrix g W)⁻¹.mulVec g
        = (kongMatrix g W)⁻¹.mulVec ((kongMatrix g W).mulVec v) := by rw [hv]
    _ = ((kongMatrix g W)⁻¹ * kongMatrix g W).mulVec v := by rw [Matrix.mulVec_mulVec]
    _ = v := by rw [Matrix.nonsing_inv_mul _ (isUnit_det_kongMatrix W hg), Matrix.one_mulVec]

/-- Linear-system evaluation of `kongGF`: if every `g i` has zero constant term and `v` solves
`(kongMatrix g W).mulVec v = g`, then `kongGF g W = 1 + ∑ i, v i`. -/
theorem kongGF_eq_of_mulVec {r : ℕ} {g v : Fin r → PowerSeries ℝ}
    {W : Matrix (Fin r) (Fin r) ℝ} (hg : ∀ i, PowerSeries.constantCoeff (g i) = 0)
    (hv : (kongMatrix g W).mulVec v = g) :
    kongGF g W = 1 + ∑ i : Fin r, v i := by
  rw [kongGF_def, inv_kongMatrix_mulVec_eq_of_mulVec hg hv]

private lemma add_one_sub_mul_inv {X D : PowerSeries ℝ} (hD : D * D⁻¹ = 1) :
    X + (1 - D) * (X * D⁻¹) = X * D⁻¹ := by
  calc
    X + (1 - D) * (X * D⁻¹) = X + X * D⁻¹ - X * (D * D⁻¹) := by ring
    _ = X * D⁻¹ := by rw [hD]; ring

/-- Interaction matrix of size $6 \times 6$ for a two-state unified run, with `0` within `{0,1,2}`
and `{3,4,5}`, weight `w` at `(2, 5)`, and `1` between distinct state groups elsewhere. -/
def twoStateInteraction (w : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < 3 ∧ 3 ≤ j.1 then if i = 2 ∧ j = 5 then w else 1
    else if 3 ≤ i.1 ∧ j.1 < 3 then 1 else 0

/-- Unfolding identity for `twoStateInteraction`. -/
theorem twoStateInteraction_def (w : ℝ) :
    twoStateInteraction w = Matrix.of fun i j ↦
      if i.1 < 3 ∧ 3 ≤ j.1 then if i = 2 ∧ j = 5 then w else 1
      else if 3 ≤ i.1 ∧ j.1 < 3 then 1 else 0 := by rfl

@[simp, grind =]
theorem twoStateInteraction_apply (w : ℝ) (i j : Fin 6) :
    twoStateInteraction w i j =
      if i.1 < 3 ∧ 3 ≤ j.1 then if i = 2 ∧ j = 5 then w else 1
      else if 3 ≤ i.1 ∧ j.1 < 3 then 1 else 0 := by rfl

/-- Closed-form evaluation of `kongGF` for the $6 \times 6$ two-state block-interaction matrix. -/
theorem kongGF_twoState {g11 g12 g13 g21 g22 g23 : PowerSeries ℝ} (w : ℝ)
    (hg11 : PowerSeries.constantCoeff g11 = 0) (hg12 : PowerSeries.constantCoeff g12 = 0)
    (hg13 : PowerSeries.constantCoeff g13 = 0) (hg21 : PowerSeries.constantCoeff g21 = 0)
    (hg22 : PowerSeries.constantCoeff g22 = 0) (hg23 : PowerSeries.constantCoeff g23 = 0) :
    kongGF ![g11, g12, g13, g21, g22, g23] (twoStateInteraction w) =
      (1 + (g11 + g12 + g13)) * (1 + (g21 + g22 + g23)) *
        (1 - (g11 + g12 + g13) * (g21 + g22 + g23) -
          PowerSeries.C (w - 1) * g13 * g23)⁻¹ := by
  set S1 : PowerSeries ℝ := g11 + g12 + g13
  set S2 : PowerSeries ℝ := g21 + g22 + g23
  set D : PowerSeries ℝ := 1 - S1 * S2 - PowerSeries.C (w - 1) * g13 * g23
  have hDinv : D * D⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel D (by simp [D, S1, S2, hg11, hg12, hg13, hg21, hg22, hg23])
  set A1 : PowerSeries ℝ := (1 + S1) * D⁻¹
  let v : Fin 6 → PowerSeries ℝ :=
    ![g11 * (1 + S2 * A1), g12 * (1 + S2 * A1),
      g13 * (1 + S2 * A1 + PowerSeries.C (w - 1) * g23 * A1), g21 * A1, g22 * A1, g23 * A1]
  have hv_sum1 : 1 + (v 0 + v 1 + v 2) = A1 := by
    refine (?_ : _ = (1 + S1) + (1 - D) * ((1 + S1) * D⁻¹)).trans (add_one_sub_mul_inv hDinv)
    simp only [v, S1, D, A1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hv_u1 : v 0 + v 1 + v 2 = A1 - 1 := by linear_combination hv_sum1
  have hg_all : ∀ i : Fin 6,
      PowerSeries.constantCoeff (![g11, g12, g13, g21, g22, g23] i) = 0 := by
    intro i; fin_cases i <;> simp [hg11, hg12, hg13, hg21, hg22, hg23]
  have hv_sol :
      (kongMatrix ![g11, g12, g13, g21, g22, g23] (twoStateInteraction w)).mulVec v =
        ![g11, g12, g13, g21, g22, g23] := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, kongMatrix_apply,
      twoStateInteraction_apply]
    fin_cases i
    · simp [v, S2]; ring
    · simp [v, S2]; ring
    · simp [v, S2, map_sub]; ring
    · have hv3 : v 3 = g21 * A1 := rfl; simp [hv3]; linear_combination -g21 * hv_u1
    · have hv4 : v 4 = g22 * A1 := rfl; simp [hv4]; linear_combination -g22 * hv_u1
    · have hv5 : v 5 = g23 * A1 := rfl; simp [hv5]; linear_combination -g23 * hv_u1
  rw [kongGF_eq_of_mulVec hg_all hv_sol, Fin.sum_univ_six]
  calc
    1 + (v 0 + v 1 + v 2 + v 3 + v 4 + v 5)
        = (1 + (v 0 + v 1 + v 2)) + (v 3 + v 4 + v 5) := by ring
    _ = A1 + (g21 * A1 + g22 * A1 + g23 * A1) := by rw [hv_sum1]; simp [v]
    _ = (1 + S1) * (1 + S2) * D⁻¹ := by simp only [A1, S2]; ring

/-- Interaction matrix of size $7 \times 7$ tracking two-state runs at the right end of a sequence
via an absorbing terminal block at index `6` and interaction weight `u` at `(2, 6)`. -/
def twoStateRightEndInteraction (u : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < 3 ∧ 3 ≤ j.1 then if i = 2 ∧ j = 6 then u else 1
    else if (3 ≤ i.1 ∧ i.1 < 6) ∧ j.1 < 3 then 1 else 0

/-- Unfolding identity for `twoStateRightEndInteraction`. -/
theorem twoStateRightEndInteraction_def (u : ℝ) :
    twoStateRightEndInteraction u = Matrix.of fun i j ↦
      if i.1 < 3 ∧ 3 ≤ j.1 then if i = 2 ∧ j = 6 then u else 1
      else if (3 ≤ i.1 ∧ i.1 < 6) ∧ j.1 < 3 then 1 else 0 := by rfl

@[simp, grind =]
theorem twoStateRightEndInteraction_apply (u : ℝ) (i j : Fin 7) :
    twoStateRightEndInteraction u i j =
      if i.1 < 3 ∧ 3 ≤ j.1 then if i = 2 ∧ j = 6 then u else 1
      else if (3 ≤ i.1 ∧ i.1 < 6) ∧ j.1 < 3 then 1 else 0 := by rfl

/-- Explicit affine-linear evaluation in `u` of `kongGF` for the $7 \times 7$ two-state right-end
interaction matrix. -/
theorem kongGF_twoStateRightEnd {g11 g12 g13 g21 g22 g23 : PowerSeries ℝ} (u : ℝ)
    (hg11 : PowerSeries.constantCoeff g11 = 0) (hg12 : PowerSeries.constantCoeff g12 = 0)
    (hg13 : PowerSeries.constantCoeff g13 = 0) (hg21 : PowerSeries.constantCoeff g21 = 0)
    (hg22 : PowerSeries.constantCoeff g22 = 0) (hg23 : PowerSeries.constantCoeff g23 = 0) :
    kongGF ![g11, g12, g13, g21, g22, g23, g23] (twoStateRightEndInteraction u) =
      ((1 + (g11 + g12 + g13) + (g11 + g12) * g23) * (1 + (g21 + g22 + g23)) *
          (1 - (g11 + g12 + g13) * (g21 + g22 + g23))⁻¹ + g23) +
        PowerSeries.C u *
          (g13 * g23 * (1 + (g21 + g22 + g23)) *
            (1 - (g11 + g12 + g13) * (g21 + g22 + g23))⁻¹) := by
  set S1 : PowerSeries ℝ := g11 + g12 + g13
  set S2 : PowerSeries ℝ := g21 + g22 + g23
  set D : PowerSeries ℝ := 1 - S1 * S2
  have hDinv : D * D⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel D (by simp [D, S1, S2, hg11, hg12, hg13, hg21, hg22, hg23])
  set N1 : PowerSeries ℝ := 1 + S1 + (g11 + g12) * g23 + PowerSeries.C u * g13 * g23
  set A1 : PowerSeries ℝ := N1 * D⁻¹
  let v : Fin 7 → PowerSeries ℝ :=
    ![g11 * (1 + S2 * A1 + g23), g12 * (1 + S2 * A1 + g23),
      g13 * (1 + S2 * A1 + PowerSeries.C u * g23), g21 * A1, g22 * A1, g23 * A1, g23]
  have hv_sum1 : 1 + (v 0 + v 1 + v 2) = A1 := by
    refine (?_ : _ = N1 + (1 - D) * (N1 * D⁻¹)).trans (add_one_sub_mul_inv hDinv)
    simp only [v, S1, D, N1, A1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hv_u1 : v 0 + v 1 + v 2 = A1 - 1 := by linear_combination hv_sum1
  have hg_all : ∀ i : Fin 7,
      PowerSeries.constantCoeff (![g11, g12, g13, g21, g22, g23, g23] i) = 0 := by
    intro i; fin_cases i <;> simp [hg11, hg12, hg13, hg21, hg22, hg23]
  have hv_sol :
      (kongMatrix ![g11, g12, g13, g21, g22, g23, g23]
        (twoStateRightEndInteraction u)).mulVec v =
        ![g11, g12, g13, g21, g22, g23, g23] := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, kongMatrix_apply,
      twoStateRightEndInteraction_apply]
    fin_cases i
    · simp [v, S2]; ring
    · simp [v, S2]; ring
    · simp [v, S2]; ring
    · have hv3 : v 3 = g21 * A1 := rfl; simp [hv3]; linear_combination -g21 * hv_u1
    · have hv4 : v 4 = g22 * A1 := rfl; simp [hv4]; linear_combination -g22 * hv_u1
    · have hv5 : v 5 = g23 * A1 := rfl; simp [hv5]; linear_combination -g23 * hv_u1
    · simp [v]
  rw [kongGF_eq_of_mulVec hg_all hv_sol, Fin.sum_univ_seven]
  calc
    1 + (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6)
        = (1 + (v 0 + v 1 + v 2)) + (v 3 + v 4 + v 5) + v 6 := by ring
    _ = A1 + (g21 * A1 + g22 * A1 + g23 * A1) + g23 := by rw [hv_sum1]; simp [v]
    _ = ((1 + S1 + (g11 + g12) * g23) * (1 + S2) * D⁻¹ + g23) +
          PowerSeries.C u * (g13 * g23 * (1 + S2) * D⁻¹) := by simp only [A1, N1, S2]; ring

/-- Affine decomposition of the $7 \times 7$ two-state right-end `kongGF` around `u = 0`, showing
that its `PowerSeries.C u`-coefficient equals `g13 * g23 * (1 + S2) * (1 - S1 * S2)⁻¹`. -/
theorem kongRightEnd_twoState {g11 g12 g13 g21 g22 g23 : PowerSeries ℝ} (u : ℝ)
    (hg11 : PowerSeries.constantCoeff g11 = 0) (hg12 : PowerSeries.constantCoeff g12 = 0)
    (hg13 : PowerSeries.constantCoeff g13 = 0) (hg21 : PowerSeries.constantCoeff g21 = 0)
    (hg22 : PowerSeries.constantCoeff g22 = 0) (hg23 : PowerSeries.constantCoeff g23 = 0) :
    kongGF ![g11, g12, g13, g21, g22, g23, g23] (twoStateRightEndInteraction u) =
      kongGF ![g11, g12, g13, g21, g22, g23, g23] (twoStateRightEndInteraction 0) +
        PowerSeries.C u *
          (g13 * g23 * (1 + (g21 + g22 + g23)) *
            (1 - (g11 + g12 + g13) * (g21 + g22 + g23))⁻¹) := by
  rw [kongGF_twoStateRightEnd u hg11 hg12 hg13 hg21 hg22 hg23,
    kongGF_twoStateRightEnd 0 hg11 hg12 hg13 hg21 hg22 hg23]
  simp

/-- Interaction matrix of size $6 \times 6$ for the inductive step of right-end run generating
functions, with an absorbing terminal block at index `5` and interaction weight `u` at `(1, 5)`. -/
def stepRightEndInteraction (u : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < 2 ∧ 2 ≤ j.1 then if i = 1 ∧ j = 5 then u else 1
    else if (2 ≤ i.1 ∧ i.1 < 5) ∧ j.1 < 2 then 1 else 0

/-- Unfolding identity for `stepRightEndInteraction`. -/
theorem stepRightEndInteraction_def (u : ℝ) :
    stepRightEndInteraction u = Matrix.of fun i j ↦
      if i.1 < 2 ∧ 2 ≤ j.1 then if i = 1 ∧ j = 5 then u else 1
      else if (2 ≤ i.1 ∧ i.1 < 5) ∧ j.1 < 2 then 1 else 0 := by rfl

@[simp, grind =]
theorem stepRightEndInteraction_apply (u : ℝ) (i j : Fin 6) :
    stepRightEndInteraction u i j =
      if i.1 < 2 ∧ 2 ≤ j.1 then if i = 1 ∧ j = 5 then u else 1
      else if (2 ≤ i.1 ∧ i.1 < 5) ∧ j.1 < 2 then 1 else 0 := by rfl

/-- Explicit affine-linear evaluation in `u` of `kongGF` for the $6 \times 6$ inductive right-end
interaction matrix. -/
theorem kongGF_stepRightEnd {N Y gk1 gk2 gk3 : PowerSeries ℝ} (u : ℝ)
    (hN : PowerSeries.constantCoeff N = 0) (hY : PowerSeries.constantCoeff Y = 0)
    (h1 : PowerSeries.constantCoeff gk1 = 0) (h2 : PowerSeries.constantCoeff gk2 = 0)
    (h3 : PowerSeries.constantCoeff gk3 = 0) :
    kongGF ![N, Y, gk1, gk2, gk3, gk3] (stepRightEndInteraction u) =
      ((1 + Y + N + N * gk3) * (1 + (gk1 + gk2 + gk3)) *
          (1 - (gk1 + gk2 + gk3) * (Y + N))⁻¹ + gk3) +
        PowerSeries.C u *
          (gk3 * Y * (1 + (gk1 + gk2 + gk3)) *
            (1 - (gk1 + gk2 + gk3) * (Y + N))⁻¹) := by
  set Sk : PowerSeries ℝ := gk1 + gk2 + gk3
  set D : PowerSeries ℝ := 1 - Sk * (Y + N)
  have hDinv : D * D⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel D (by simp [D, Sk, hN, hY, h1, h2, h3])
  set N0 : PowerSeries ℝ := 1 + Y + N + N * gk3 + PowerSeries.C u * Y * gk3
  set A0 : PowerSeries ℝ := N0 * D⁻¹
  let v : Fin 6 → PowerSeries ℝ :=
    ![N * (1 + Sk * A0 + gk3), Y * (1 + Sk * A0 + PowerSeries.C u * gk3),
      gk1 * A0, gk2 * A0, gk3 * A0, gk3]
  have hv_sum0 : 1 + (v 0 + v 1) = A0 := by
    refine (?_ : _ = N0 + (1 - D) * (N0 * D⁻¹)).trans (add_one_sub_mul_inv hDinv)
    simp only [v, D, N0, A0, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hv_u0 : v 0 + v 1 = A0 - 1 := by linear_combination hv_sum0
  have hg_all : ∀ i : Fin 6,
      PowerSeries.constantCoeff (![N, Y, gk1, gk2, gk3, gk3] i) = 0 := by
    intro i; fin_cases i <;> simp [hN, hY, h1, h2, h3]
  have hv_sol :
      (kongMatrix ![N, Y, gk1, gk2, gk3, gk3] (stepRightEndInteraction u)).mulVec v =
        ![N, Y, gk1, gk2, gk3, gk3] := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, kongMatrix_apply,
      stepRightEndInteraction_apply]
    fin_cases i
    · simp [v, Sk]; ring
    · simp [v, Sk]; ring
    · have hv2 : v 2 = gk1 * A0 := rfl; simp [hv2]; linear_combination -gk1 * hv_u0
    · have hv3 : v 3 = gk2 * A0 := rfl; simp [hv3]; linear_combination -gk2 * hv_u0
    · have hv4 : v 4 = gk3 * A0 := rfl; simp [hv4]; linear_combination -gk3 * hv_u0
    · simp [v]
  rw [kongGF_eq_of_mulVec hg_all hv_sol, Fin.sum_univ_six]
  calc
    1 + (v 0 + v 1 + v 2 + v 3 + v 4 + v 5)
        = (1 + (v 0 + v 1)) + (v 2 + v 3 + v 4) + v 5 := by ring
    _ = A0 + (gk1 * A0 + gk2 * A0 + gk3 * A0) + gk3 := by rw [hv_sum0]; simp [v]
    _ = ((1 + Y + N + N * gk3) * (1 + Sk) * D⁻¹ + gk3) +
          PowerSeries.C u * (gk3 * Y * (1 + Sk) * D⁻¹) := by simp only [A0, N0, Sk]; ring

/-- Affine decomposition of the $6 \times 6$ inductive right-end `kongGF` around `u = 0`, showing
that its `PowerSeries.C u`-coefficient equals `gk3 * Y * (1 + Sk) * (1 - Sk * (Y + N))⁻¹`. -/
theorem kongRightEnd_step {N Y gk1 gk2 gk3 : PowerSeries ℝ} (u : ℝ)
    (hN : PowerSeries.constantCoeff N = 0) (hY : PowerSeries.constantCoeff Y = 0)
    (h1 : PowerSeries.constantCoeff gk1 = 0) (h2 : PowerSeries.constantCoeff gk2 = 0)
    (h3 : PowerSeries.constantCoeff gk3 = 0) :
    kongGF ![N, Y, gk1, gk2, gk3, gk3] (stepRightEndInteraction u) =
      kongGF ![N, Y, gk1, gk2, gk3, gk3] (stepRightEndInteraction 0) +
        PowerSeries.C u *
          (gk3 * Y * (1 + (gk1 + gk2 + gk3)) *
            (1 - (gk1 + gk2 + gk3) * (Y + N))⁻¹) := by
  rw [kongGF_stepRightEnd u hN hY h1 h2 h3, kongGF_stepRightEnd 0 hN hY h1 h2 h3]
  simp

/-- Interaction matrix of size $5 \times 5$ for the multi-state run inductive step, pairing
prefix series `[N, Y]` at `{0, 1}` with block series `[g1, g2, g3]` at `{2, 3, 4}` and weight `w`
at `(1, 4)`. -/
def multiStateStepInteraction (w : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < 2 ∧ 2 ≤ j.1 then if i = 1 ∧ j = 4 then w else 1
    else if 2 ≤ i.1 ∧ j.1 < 2 then 1 else 0

/-- Unfolding identity for `multiStateStepInteraction`. -/
theorem multiStateStepInteraction_def (w : ℝ) :
    multiStateStepInteraction w = Matrix.of fun i j ↦
      if i.1 < 2 ∧ 2 ≤ j.1 then if i = 1 ∧ j = 4 then w else 1
      else if 2 ≤ i.1 ∧ j.1 < 2 then 1 else 0 := by rfl

@[simp, grind =]
theorem multiStateStepInteraction_apply (w : ℝ) (i j : Fin 5) :
    multiStateStepInteraction w i j =
      if i.1 < 2 ∧ 2 ≤ j.1 then if i = 1 ∧ j = 4 then w else 1
      else if 2 ≤ i.1 ∧ j.1 < 2 then 1 else 0 := by rfl

/-- Closed-form evaluation of `kongGF` for the $5 \times 5$ multi-state inductive step matrix. -/
theorem kongGF_multiState_step {N Y g1 g2 g3 : PowerSeries ℝ} (w : ℝ)
    (hN : PowerSeries.constantCoeff N = 0) (hY : PowerSeries.constantCoeff Y = 0)
    (h1 : PowerSeries.constantCoeff g1 = 0) (h2 : PowerSeries.constantCoeff g2 = 0)
    (h3 : PowerSeries.constantCoeff g3 = 0) :
    kongGF ![N, Y, g1, g2, g3] (multiStateStepInteraction w) =
      (1 + Y + N) * (1 + (g1 + g2 + g3)) *
        (1 - (Y + N) * (g1 + g2 + g3) - PowerSeries.C (w - 1) * Y * g3)⁻¹ := by
  set S : PowerSeries ℝ := g1 + g2 + g3
  set D : PowerSeries ℝ := 1 - (Y + N) * S - PowerSeries.C (w - 1) * Y * g3
  have hDinv : D * D⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel D (by simp [D, S, hN, hY, h1, h2, h3])
  set A0 : PowerSeries ℝ := (1 + Y + N) * D⁻¹
  let v : Fin 5 → PowerSeries ℝ :=
    ![N * (1 + S * A0), Y * (1 + S * A0 + PowerSeries.C (w - 1) * g3 * A0),
      g1 * A0, g2 * A0, g3 * A0]
  have hv_sum0 : 1 + (v 0 + v 1) = A0 := by
    refine (?_ : _ = (1 + Y + N) + (1 - D) * ((1 + Y + N) * D⁻¹)).trans (add_one_sub_mul_inv hDinv)
    simp only [v, D, A0, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hv_u0 : v 0 + v 1 = A0 - 1 := by linear_combination hv_sum0
  have hg_all : ∀ i : Fin 5,
      PowerSeries.constantCoeff (![N, Y, g1, g2, g3] i) = 0 := by
    intro i; fin_cases i <;> simp [hN, hY, h1, h2, h3]
  have hv_sol :
      (kongMatrix ![N, Y, g1, g2, g3] (multiStateStepInteraction w)).mulVec v =
        ![N, Y, g1, g2, g3] := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, kongMatrix_apply,
      multiStateStepInteraction_apply]
    fin_cases i
    · simp [v, S]; ring
    · simp [v, S, map_sub]; ring
    · have hv2 : v 2 = g1 * A0 := rfl; simp [hv2]; linear_combination -g1 * hv_u0
    · have hv3 : v 3 = g2 * A0 := rfl; simp [hv3]; linear_combination -g2 * hv_u0
    · have hv4 : v 4 = g3 * A0 := rfl; simp [hv4]; linear_combination -g3 * hv_u0
  rw [kongGF_eq_of_mulVec hg_all hv_sol, Fin.sum_univ_five]
  calc
    1 + (v 0 + v 1 + v 2 + v 3 + v 4) = (1 + (v 0 + v 1)) + (v 2 + v 3 + v 4) := by ring
    _ = A0 + (g1 * A0 + g2 * A0 + g3 * A0) := by rw [hv_sum0]; simp [v]
    _ = (1 + Y + N) * (1 + S) * D⁻¹ := by simp only [A0, S]; ring

/-! ### Part 2: Rational Polynomials, `alphaCoeff`, and Subset Expansion -/

/-- Internal factor polynomial $\prod_{i=2}^{m-1} (1 - p_i z)$ indexed over `Fin m`. -/
noncomputable def internalFactorPoly (m : ℕ) (p : Fin m → ℝ) : Polynomial ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
    (1 - Polynomial.C (p i) * Polynomial.X)

/-- Unfolding identity for `internalFactorPoly`. -/
theorem internalFactorPoly_def (m : ℕ) (p : Fin m → ℝ) :
    internalFactorPoly m p =
      ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
        (1 - Polynomial.C (p i) * Polynomial.X) := by rfl

@[simp, grind =]
theorem eval_internalFactorPoly (m : ℕ) (p : Fin m → ℝ) (z : ℝ) :
    (internalFactorPoly m p).eval z =
      ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m), (1 - p i * z) := by
  simp [internalFactorPoly, Polynomial.eval_prod]

/-- Coefficient $\alpha_j = [z^j] \prod_{i=2}^{m-1} (1 - p_i z)$ of `internalFactorPoly m p`. -/
noncomputable def alphaCoeff (m : ℕ) (p : Fin m → ℝ) (j : ℕ) : ℝ :=
  (internalFactorPoly m p).coeff j

/-- Unfolding identity for `alphaCoeff`. -/
theorem alphaCoeff_def (m : ℕ) (p : Fin m → ℝ) (j : ℕ) :
    alphaCoeff m p j = (internalFactorPoly m p).coeff j := by rfl

@[simp]
theorem coeff_zero_internalFactorPoly (m : ℕ) (p : Fin m → ℝ) :
    (internalFactorPoly m p).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_internalFactorPoly]; simp

@[simp, grind =]
theorem alphaCoeff_zero (m : ℕ) (p : Fin m → ℝ) :
    alphaCoeff m p 0 = 1 :=
  coeff_zero_internalFactorPoly m p

/-- The polynomial `internalFactorPoly m p` has degree at most `m - 2`. -/
theorem natDegree_internalFactorPoly_le (m : ℕ) (p : Fin m → ℝ) :
    (internalFactorPoly m p).natDegree ≤ m - 2 := by
  rw [internalFactorPoly]
  set s := Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m)
  have hfac : ∀ i : Fin m, (1 - Polynomial.C (p i) * Polynomial.X).natDegree ≤ 1 := fun i ↦ by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, zero_le, sup_of_le_right]
    exact Polynomial.natDegree_mul_le.trans (by simp)
  have hcard : s.card ≤ m - 2 := by
    have hinj : Set.InjOn (fun i : Fin m ↦ i.1) ↑s := fun _ _ _ _ hij ↦ Fin.ext hij
    have hmaps : Set.MapsTo (fun i : Fin m ↦ i.1) ↑s ↑(Finset.Ico 1 (m - 1)) := fun i hi ↦ by
      simp only [s, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.coe_Ico, Set.mem_Ico] at hi ⊢
      omega
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (by simp; omega)
  refine (Polynomial.natDegree_prod_le s _).trans ?_
  exact (Finset.sum_le_card_nsmul s _ 1 fun i _ ↦ hfac i).trans (by simpa using hcard)

/-- `alphaCoeff m p j` vanishes whenever `m - 2 < j`. -/
theorem alphaCoeff_eq_zero_of_gt {m : ℕ} (p : Fin m → ℝ) {j : ℕ} (hj : m - 2 < j) :
    alphaCoeff m p j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_internalFactorPoly_le m p) hj)

/-- Polynomial expansion `internalFactorPoly m p = 1 + ∑_{j=1}^{m-2} α_j z^j`. -/
theorem internalFactorPoly_eq_one_add_sum (m : ℕ) (p : Fin m → ℝ) :
    internalFactorPoly m p =
      1 + ∑ j ∈ Finset.Icc 1 (m - 2), Polynomial.monomial j (alphaCoeff m p j) := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rcases eq_or_ne k 0 with rfl | hk0
  · have hsum0 :
        (∑ x ∈ Finset.Icc 1 (m - 2), (Finsupp.single x (alphaCoeff m p x)) 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx).1; omega
        simp [hx0]
    simp [hsum0]
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hk : k ≤ m - 2
    · have hmem : k ∈ Finset.Icc 1 (m - 2) :=
        Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hk⟩
      rw [Finset.sum_eq_single k]
      · simp [alphaCoeff]
      · intro j _ hjk; simp [hjk]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · exact alphaCoeff_eq_zero_of_gt p (Nat.lt_of_not_ge hk)
      · intro j hj
        have hjk : j ≠ k := by have := (Finset.mem_Icc.mp hj).2; omega
        simp [hjk]

/-- Pointwise evaluation form of `internalFactorPoly_eq_one_add_sum`. -/
theorem eval_internalFactorPoly_eq_one_add_sum (m : ℕ) (p : Fin m → ℝ) (z : ℝ) :
    (internalFactorPoly m p).eval z =
      1 + ∑ j ∈ Finset.Icc 1 (m - 2), alphaCoeff m p j * z ^ j := by
  conv_lhs => rw [internalFactorPoly_eq_one_add_sum m p]
  simp [Polynomial.eval_finsetSum]

/-- The constant term of `(1 - X) * internalFactorPoly m p` equals `1`. -/
theorem coeff_one_sub_X_mul_internalFactorPoly_zero (m : ℕ) (p : Fin m → ℝ) :
    ((1 - Polynomial.X) * internalFactorPoly m p).coeff 0 = 1 := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub, coeff_zero_internalFactorPoly,
    Polynomial.coeff_X_mul_zero, sub_zero]

/-- For `1 ≤ j`, the degree-`j` coefficient of `(1 - X) * internalFactorPoly m p` is
`alphaCoeff m p j - alphaCoeff m p (j - 1)`. -/
theorem coeff_one_sub_X_mul_internalFactorPoly_of_le {m : ℕ} (p : Fin m → ℝ) {j : ℕ}
    (hj1 : 1 ≤ j) :
    ((1 - Polynomial.X) * internalFactorPoly m p).coeff j =
      alphaCoeff m p j - alphaCoeff m p (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul]; rfl

/-- For `2 ≤ m`, the degree-`(m - 1)` coefficient of `(1 - X) * internalFactorPoly m p` is
`-alphaCoeff m p (m - 2)`. -/
theorem coeff_one_sub_X_mul_internalFactorPoly_sub_one {m : ℕ} (p : Fin m → ℝ) (hm : 2 ≤ m) :
    ((1 - Polynomial.X) * internalFactorPoly m p).coeff (m - 1) = -alphaCoeff m p (m - 2) := by
  rw [coeff_one_sub_X_mul_internalFactorPoly_of_le p (by omega),
    alphaCoeff_eq_zero_of_gt p (by omega), show m - 1 - 1 = m - 2 by omega, zero_sub]

/-- For `2 ≤ m` and `m ≤ j`, the degree-`j` coefficient of `(1 - X) * internalFactorPoly m p`
vanishes. -/
theorem coeff_one_sub_X_mul_internalFactorPoly_of_ge {m : ℕ} (p : Fin m → ℝ) (hm : 2 ≤ m)
    {j : ℕ} (hj : m ≤ j) :
    ((1 - Polynomial.X) * internalFactorPoly m p).coeff j = 0 := by
  rw [coeff_one_sub_X_mul_internalFactorPoly_of_le p (by omega),
    alphaCoeff_eq_zero_of_gt p (by omega), alphaCoeff_eq_zero_of_gt p (by omega), sub_zero]

/-- Complete piecewise formula for all coefficients of `(1 - X) * internalFactorPoly m p`
whenever `2 ≤ m`. -/
theorem coeff_one_sub_X_mul_internalFactorPoly {m : ℕ} (p : Fin m → ℝ) (hm : 2 ≤ m) (j : ℕ) :
    ((1 - Polynomial.X) * internalFactorPoly m p).coeff j =
      if j = 0 then 1
      else if j ≤ m - 2 then alphaCoeff m p j - alphaCoeff m p (j - 1)
      else if j = m - 1 then -alphaCoeff m p (m - 2)
      else 0 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · simp only [hj0, ↓reduceIte]
    by_cases hjle : j ≤ m - 2
    · simp only [hjle, ↓reduceIte]
      exact coeff_one_sub_X_mul_internalFactorPoly_of_le p (Nat.one_le_iff_ne_zero.mpr hj0)
    · simp only [hjle, ↓reduceIte]
      by_cases hjm : j = m - 1
      · subst hjm; simp [coeff_one_sub_X_mul_internalFactorPoly_sub_one p hm]
      · simp only [hjm, ↓reduceIte]
        exact coeff_one_sub_X_mul_internalFactorPoly_of_ge p hm (by omega)

/-- Monomial decomposition of `(1 - X) * internalFactorPoly m p` for `2 ≤ m`. -/
theorem one_sub_X_mul_internalFactorPoly_eq {m : ℕ} (p : Fin m → ℝ) (hm : 2 ≤ m) :
    (1 - Polynomial.X) * internalFactorPoly m p =
      1 + (∑ j ∈ Finset.Icc 1 (m - 2),
          Polynomial.monomial j (alphaCoeff m p j - alphaCoeff m p (j - 1))) -
        Polynomial.monomial (m - 1) (alphaCoeff m p (m - 2)) := by
  ext j
  rw [coeff_one_sub_X_mul_internalFactorPoly p hm j, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rcases eq_or_ne j 0 with rfl | hj0
  · have hsum0 :
        (∑ x ∈ Finset.Icc 1 (m - 2),
          if x = 0 then alphaCoeff m p x - alphaCoeff m p (x - 1) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx).1; omega
        simp [hx0]
    simp [show m - 1 ≠ 0 by omega, hsum0]
  · simp only [hj0, ↓reduceIte, zero_add]
    by_cases hjle : j ≤ m - 2
    · have hmem : j ∈ Finset.Icc 1 (m - 2) :=
        Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hj0, hjle⟩
      simp only [hjle, ↓reduceIte, show m - 1 ≠ j by omega, sub_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hnot; exact absurd hmem hnot
    · simp only [hjle, ↓reduceIte]
      have hsum0 :
          (∑ x ∈ Finset.Icc 1 (m - 2),
            if x = j then alphaCoeff m p x - alphaCoeff m p (x - 1) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxj : x ≠ j := by have := (Finset.mem_Icc.mp hx).2; omega
          simp [hxj]
      rw [hsum0, zero_sub]
      by_cases hjm : j = m - 1
      · subst hjm; simp
      · simp [hjm, Ne.symm hjm]

private lemma toPowerSeries_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    (∑ i ∈ s, f i).toPowerSeries = ∑ i ∈ s, (f i).toPowerSeries :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

private lemma coeff_monomial_toPowerSeries_mul (d : ℕ) (c : ℝ) (F : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((Polynomial.monomial d c).toPowerSeries * F) =
      if d ≤ n then c * PowerSeries.coeff (n - d) F else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

/-- Coefficient extraction for `((1 - X) * internalFactorPoly m p).toPowerSeries * F` at degree
`n` when `2 ≤ m` and `m - 1 ≤ n`. -/
theorem coeff_one_sub_X_mul_internalFactorPoly_toPowerSeries_mul {m : ℕ} (p : Fin m → ℝ)
    (hm : 2 ≤ m) (F : PowerSeries ℝ) {n : ℕ} (hn : m - 1 ≤ n) :
    PowerSeries.coeff n (((1 - Polynomial.X) * internalFactorPoly m p).toPowerSeries * F) =
      PowerSeries.coeff n F +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) * PowerSeries.coeff (n - j) F) -
        alphaCoeff m p (m - 2) * PowerSeries.coeff (n - (m - 1)) F := by
  rw [one_sub_X_mul_internalFactorPoly_eq p hm, Polynomial.coe_sub, Polynomial.coe_add,
    Polynomial.coe_one, toPowerSeries_finsetSum, sub_mul, add_mul, one_mul, Finset.sum_mul,
    map_sub, map_add, map_sum, coeff_monomial_toPowerSeries_mul, ite_eq_left hn]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := by have := (Finset.mem_Icc.mp hj).2; omega
  rw [coeff_monomial_toPowerSeries_mul, ite_eq_left hjn]

/-- Single-state run block difference polynomial `(p z)^ℓ - (p z)^(k + 1)`. -/
noncomputable def blockDiffPoly (p : ℝ) (ℓ k : ℕ) : Polynomial ℝ :=
  Polynomial.monomial ℓ (p ^ ℓ) - Polynomial.monomial (k + 1) (p ^ (k + 1))

/-- Unfolding identity for `blockDiffPoly`. -/
theorem blockDiffPoly_def (p : ℝ) (ℓ k : ℕ) :
    blockDiffPoly p ℓ k =
      Polynomial.monomial ℓ (p ^ ℓ) - Polynomial.monomial (k + 1) (p ^ (k + 1)) := by rfl

/-- Representation of `blockDiffPoly p ℓ k` as `(C p * X)^ℓ - (C p * X)^(k + 1)`. -/
theorem blockDiffPoly_eq_pow_sub_pow (p : ℝ) (ℓ k : ℕ) :
    blockDiffPoly p ℓ k =
      (Polynomial.C p * Polynomial.X) ^ ℓ - (Polynomial.C p * Polynomial.X) ^ (k + 1) := by
  rw [blockDiffPoly, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    map_pow, map_pow, ← mul_pow, ← mul_pow]

@[simp, grind =]
theorem eval_blockDiffPoly (p : ℝ) (ℓ k : ℕ) (z : ℝ) :
    (blockDiffPoly p ℓ k).eval z = (p * z) ^ ℓ - (p * z) ^ (k + 1) := by
  rw [blockDiffPoly_eq_pow_sub_pow]; simp

/-- Power-series coercion of `blockDiffPoly p ℓ k`. -/
theorem toPowerSeries_blockDiffPoly (p : ℝ) (ℓ k : ℕ) :
    (blockDiffPoly p ℓ k).toPowerSeries =
      (PowerSeries.C p * PowerSeries.X) ^ ℓ - (PowerSeries.C p * PowerSeries.X) ^ (k + 1) := by
  rw [blockDiffPoly_eq_pow_sub_pow]; push_cast; rfl

/-- When `1 ≤ ℓ`, `blockDiffPoly p ℓ k` has zero constant term. -/
theorem coeff_zero_blockDiffPoly (p : ℝ) {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) :
    (blockDiffPoly p ℓ k).coeff 0 = 0 := by
  simp [blockDiffPoly, Polynomial.coeff_monomial, show ℓ ≠ 0 by omega]

/-- Product polynomial $\prod_{i=1}^m ((p_i z)^{\ell_i} - (p_i z)^{k_i + 1})$ for a unified
multi-state run. -/
noncomputable def runProdPoly (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) : Polynomial ℝ :=
  ∏ i : Fin m, blockDiffPoly (p i) (ℓ i) (k i)

/-- Unfolding identity for `runProdPoly`. -/
theorem runProdPoly_def (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) :
    runProdPoly m p ℓ k = ∏ i : Fin m, blockDiffPoly (p i) (ℓ i) (k i) := by rfl

@[simp, grind =]
theorem eval_runProdPoly (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) (z : ℝ) :
    (runProdPoly m p ℓ k).eval z =
      ∏ i : Fin m, ((p i * z) ^ ℓ i - (p i * z) ^ (k i + 1)) := by
  simp [runProdPoly, Polynomial.eval_prod]

/-- Power-series coercion of `runProdPoly`. -/
theorem toPowerSeries_runProdPoly (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) :
    (runProdPoly m p ℓ k).toPowerSeries =
      ∏ i : Fin m, ((PowerSeries.C (p i) * PowerSeries.X) ^ ℓ i -
        (PowerSeries.C (p i) * PowerSeries.X) ^ (k i + 1)) := by
  simp only [runProdPoly, ← toPowerSeries_blockDiffPoly]
  exact map_prod Polynomial.coeToPowerSeries.ringHom _ _

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `runProdPoly m p ℓ k` has zero constant term. -/
theorem coeff_zero_runProdPoly {m : ℕ} (p : Fin m → ℝ) {ℓ k : Fin m → ℕ}
    (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    (runProdPoly m p ℓ k).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_runProdPoly]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
  have h0 : ℓ ⟨0, hm⟩ ≠ 0 := by have := hℓ ⟨0, hm⟩; omega
  simp [zero_pow h0]

/-- Monomial degree $\sum_{i \notin S} \ell_i + \sum_{i \in S} (k_i + 1)$ associated to a subset
`S : Finset (Fin m)` in the expansion of `runProdPoly`. -/
def subsetDeg {m : ℕ} (ℓ k : Fin m → ℕ) (S : Finset (Fin m)) : ℕ :=
  ∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1)

/-- Unfolding identity for `subsetDeg`. -/
theorem subsetDeg_def {m : ℕ} (ℓ k : Fin m → ℕ) (S : Finset (Fin m)) :
    subsetDeg ℓ k S = ∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1) := by rfl

@[simp]
theorem subsetDeg_empty {m : ℕ} (ℓ k : Fin m → ℕ) :
    subsetDeg ℓ k ∅ = ∑ i : Fin m, ℓ i := by simp [subsetDeg]

@[simp]
theorem subsetDeg_univ {m : ℕ} (ℓ k : Fin m → ℕ) :
    subsetDeg ℓ k Finset.univ = ∑ i : Fin m, (k i + 1) := by simp [subsetDeg]

/-- Signed probability weight $(-1)^{|S|} (\prod_{i \notin S} p_i^{\ell_i})
(\prod_{i \in S} p_i^{k_i + 1})$ associated to `S : Finset (Fin m)` in `runProdPoly`. -/
def subsetWeight {m : ℕ} (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) (S : Finset (Fin m)) : ℝ :=
  (-1 : ℝ) ^ S.card * (∏ i ∈ Sᶜ, p i ^ ℓ i) * (∏ i ∈ S, p i ^ (k i + 1))

/-- Unfolding identity for `subsetWeight`. -/
theorem subsetWeight_def {m : ℕ} (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) (S : Finset (Fin m)) :
    subsetWeight p ℓ k S =
      (-1 : ℝ) ^ S.card * (∏ i ∈ Sᶜ, p i ^ ℓ i) * (∏ i ∈ S, p i ^ (k i + 1)) := by rfl

@[simp]
theorem subsetWeight_empty {m : ℕ} (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) :
    subsetWeight p ℓ k ∅ = ∏ i : Fin m, p i ^ ℓ i := by simp [subsetWeight]

@[simp]
theorem subsetWeight_univ {m : ℕ} (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) :
    subsetWeight p ℓ k Finset.univ = (-1 : ℝ) ^ m * ∏ i : Fin m, p i ^ (k i + 1) := by
  simp [subsetWeight]

private lemma prod_monomial_eq {ι : Type*} (s : Finset ι) (d : ι → ℕ) (c : ι → ℝ) :
    ∏ i ∈ s, Polynomial.monomial (d i) (c i) =
      Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
        Polynomial.monomial_mul_monomial]

/-- Complete $2^m$-subset expansion of `runProdPoly m p ℓ k`. -/
theorem runProdPoly_eq_sum_subsets (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) :
    runProdPoly m p ℓ k =
      ∑ S : Finset (Fin m), Polynomial.monomial (subsetDeg ℓ k S) (subsetWeight p ℓ k S) := by
  rw [runProdPoly]
  have hterm : ∀ i : Fin m, blockDiffPoly (p i) (ℓ i) (k i) =
      Polynomial.monomial (k i + 1) (-p i ^ (k i + 1)) +
        Polynomial.monomial (ℓ i) (p i ^ ℓ i) := fun i ↦ by
    rw [blockDiffPoly, map_neg, sub_eq_neg_add]
  simp_rw [hterm]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.compl_eq_univ_sdiff, prod_monomial_eq, prod_monomial_eq,
    Polynomial.monomial_mul_monomial, Finset.prod_neg]
  congr 1
  · simp [subsetDeg, add_comm]
  · simp only [subsetWeight]; ring

/-- Degree-`n` coefficient of `runProdPoly m p ℓ k` as a sum over subsets of degree `n`. -/
theorem coeff_runProdPoly (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) (n : ℕ) :
    (runProdPoly m p ℓ k).coeff n =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S = n),
        subsetWeight p ℓ k S := by
  rw [runProdPoly_eq_sum_subsets, Polynomial.finsetSum_coeff, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.coeff_monomial, Finsupp.single_apply]

/-- Coefficient extraction for `(runProdPoly m p ℓ k).toPowerSeries * F` as a sum over subsets
with `subsetDeg ℓ k S ≤ n`. -/
theorem coeff_runProdPoly_toPowerSeries_mul (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ)
    (F : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((runProdPoly m p ℓ k).toPowerSeries * F) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
        subsetWeight p ℓ k S * PowerSeries.coeff (n - subsetDeg ℓ k S) F := by
  rw [runProdPoly_eq_sum_subsets, toPowerSeries_finsetSum, Finset.sum_mul, map_sum,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ coeff_monomial_toPowerSeries_mul _ _ _ _

/-- Under `∀ i, ℓ i ≤ k i`, every subset degree `subsetDeg ℓ k S` is at least `∑ i, ℓ i`. -/
theorem le_subsetDeg {m : ℕ} {ℓ k : Fin m → ℕ} (hℓk : ∀ i, ℓ i ≤ k i)
    (S : Finset (Fin m)) :
    ∑ i : Fin m, ℓ i ≤ subsetDeg ℓ k S := by
  rw [subsetDeg, ← Finset.sum_compl_add_sum S ℓ]
  gcongr with i _
  exact (hℓk i).trans (Nat.le_succ _)

/-- Under `∀ i, ℓ i ≤ k i`, `subsetDeg ℓ k S = ∑ i, ℓ i` holds if and only if `S = ∅`. -/
theorem subsetDeg_eq_sum_iff_empty {m : ℕ} {ℓ k : Fin m → ℕ} (hℓk : ∀ i, ℓ i ≤ k i)
    (S : Finset (Fin m)) :
    subsetDeg ℓ k S = ∑ i : Fin m, ℓ i ↔ S = ∅ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hlt : ∑ i ∈ S, ℓ i < ∑ i ∈ S, (k i + 1) :=
      Finset.sum_lt_sum (fun i _ ↦ (hℓk i).trans (Nat.le_succ _))
        ⟨i₀, hi₀, Nat.lt_succ_of_le (hℓk i₀)⟩
    have htot : ∑ i : Fin m, ℓ i < subsetDeg ℓ k S := by
      rw [subsetDeg, ← Finset.sum_compl_add_sum S ℓ]; omega
    omega
  · rintro rfl; exact subsetDeg_empty ℓ k

/-- Two-state intended-domain witness showing that `runProdPoly 2 ![1 / 2, 1 / 2] ![1, 1] ![1, 1]`
has nonzero degree-`3` coefficient `-(1 / 4)` from singleton subsets `{0}` and `{1}`, whereas the
empty and full subsets have degrees `2` and `4`. -/
theorem runProdPoly_two_coeff_three_ne_zero :
    (runProdPoly 2 ![1 / 2, 1 / 2] ![1, 1] ![1, 1]).coeff 3 = -(1 / 4 : ℝ) ∧
      (-(1 / 4 : ℝ)) ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  rw [runProdPoly, Fin.prod_univ_two]
  simp only [blockDiffPoly, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sub_mul, mul_sub, mul_sub]
  simp only [Polynomial.monomial_mul_monomial, Polynomial.coeff_sub, Polynomial.coeff_monomial]
  norm_num

/-- Denominator polynomial `(1 - z) ∏_{i=2}^{m-1} (1 - p_i z) - (w - 1) ∏_{i=1}^m ((p_i z)^{ℓ_i} -
(p_i z)^{k_i + 1})` of the double generating function for a unified multi-state run. -/
noncomputable def doubleGFDenPoly (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) (w : ℝ) :
    Polynomial ℝ :=
  (1 - Polynomial.X) * internalFactorPoly m p - Polynomial.C (w - 1) * runProdPoly m p ℓ k

/-- Unfolding identity for `doubleGFDenPoly`. -/
theorem doubleGFDenPoly_def (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) (w : ℝ) :
    doubleGFDenPoly m p ℓ k w =
      (1 - Polynomial.X) * internalFactorPoly m p -
        Polynomial.C (w - 1) * runProdPoly m p ℓ k := by rfl

@[simp, grind =]
theorem eval_doubleGFDenPoly (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) (w z : ℝ) :
    (doubleGFDenPoly m p ℓ k w).eval z =
      (1 - z) * (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
        (1 - p i * z)) -
        (w - 1) * ∏ i : Fin m, ((p i * z) ^ ℓ i - (p i * z) ^ (k i + 1)) := by
  simp [doubleGFDenPoly]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `doubleGFDenPoly m p ℓ k w` has constant term `1`. -/
theorem coeff_zero_doubleGFDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ k : Fin m → ℕ} (w : ℝ)
    (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    (doubleGFDenPoly m p ℓ k w).coeff 0 = 1 := by
  rw [doubleGFDenPoly, Polynomial.coeff_sub, coeff_one_sub_X_mul_internalFactorPoly_zero,
    Polynomial.coeff_C_mul, coeff_zero_runProdPoly p hm hℓ, mul_zero, sub_zero]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(doubleGFDenPoly m p ℓ k w).toPowerSeries` has constant
coefficient `1`. -/
theorem constantCoeff_toPowerSeries_doubleGFDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ k : Fin m → ℕ}
    (w : ℝ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    PowerSeries.constantCoeff (doubleGFDenPoly m p ℓ k w).toPowerSeries = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_doubleGFDenPoly p w hm hℓ]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(doubleGFDenPoly m p ℓ k w).toPowerSeries` has nonzero
constant coefficient. -/
theorem constantCoeff_toPowerSeries_doubleGFDenPoly_ne_zero {m : ℕ} (p : Fin m → ℝ)
    {ℓ k : Fin m → ℕ} (w : ℝ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    PowerSeries.constantCoeff (doubleGFDenPoly m p ℓ k w).toPowerSeries ≠ 0 := by
  rw [constantCoeff_toPowerSeries_doubleGFDenPoly p w hm hℓ]; exact one_ne_zero

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(doubleGFDenPoly m p ℓ k w).toPowerSeries` is a unit in
`PowerSeries ℝ`. -/
theorem isUnit_toPowerSeries_doubleGFDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ k : Fin m → ℕ}
    (w : ℝ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    IsUnit (doubleGFDenPoly m p ℓ k w).toPowerSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_toPowerSeries_doubleGFDenPoly p w hm hℓ]; exact isUnit_one

/-- Denominator polynomial `(1 - (∑_i p_i) z) ∏_{i=2}^m (1 - p_i z)` of the right-end run
generating function. -/
noncomputable def rightEndDenPoly (m : ℕ) (p : Fin m → ℝ) : Polynomial ℝ :=
  (1 - Polynomial.C (∑ i : Fin m, p i) * Polynomial.X) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
      (1 - Polynomial.C (p i) * Polynomial.X)

/-- Unfolding identity for `rightEndDenPoly`. -/
theorem rightEndDenPoly_def (m : ℕ) (p : Fin m → ℝ) :
    rightEndDenPoly m p =
      (1 - Polynomial.C (∑ i : Fin m, p i) * Polynomial.X) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
          (1 - Polynomial.C (p i) * Polynomial.X) := by rfl

@[simp, grind =]
theorem eval_rightEndDenPoly (m : ℕ) (p : Fin m → ℝ) (z : ℝ) :
    (rightEndDenPoly m p).eval z =
      (1 - (∑ i : Fin m, p i) * z) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1), (1 - p i * z) := by
  rw [rightEndDenPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
  congr 1
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

@[simp]
theorem coeff_zero_rightEndDenPoly (m : ℕ) (p : Fin m → ℝ) :
    (rightEndDenPoly m p).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_rightEndDenPoly]; simp

/-- `(rightEndDenPoly m p).toPowerSeries` has constant coefficient `1`. -/
theorem constantCoeff_toPowerSeries_rightEndDenPoly (m : ℕ) (p : Fin m → ℝ) :
    PowerSeries.constantCoeff (rightEndDenPoly m p).toPowerSeries = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_rightEndDenPoly]

/-- `(rightEndDenPoly m p).toPowerSeries` has nonzero constant coefficient. -/
theorem constantCoeff_toPowerSeries_rightEndDenPoly_ne_zero (m : ℕ) (p : Fin m → ℝ) :
    PowerSeries.constantCoeff (rightEndDenPoly m p).toPowerSeries ≠ 0 := by
  rw [constantCoeff_toPowerSeries_rightEndDenPoly]; exact one_ne_zero

/-- `(rightEndDenPoly m p).toPowerSeries` is a unit in `PowerSeries ℝ`. -/
theorem isUnit_toPowerSeries_rightEndDenPoly (m : ℕ) (p : Fin m → ℝ) :
    IsUnit (rightEndDenPoly m p).toPowerSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_toPowerSeries_rightEndDenPoly]; exact isUnit_one

/-- Inductive identification of `internalFactorPoly (m + 1) p` with the product over
`{i : Fin m | 1 ≤ i.1}` along `Fin.castSucc`. -/
theorem internalFactorPoly_succ (m : ℕ) (p : Fin (m + 1) → ℝ) :
    internalFactorPoly (m + 1) p =
      ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
        (1 - Polynomial.C (p (Fin.castSucc i)) * Polynomial.X) := by
  rw [internalFactorPoly]
  refine Finset.prod_bij
    (fun j hj ↦ ⟨j.1, Nat.lt_of_succ_lt_succ (Finset.mem_filter.mp hj).2.2⟩) ?_ ?_ ?_ ?_
  · intro j hj; simp [(Finset.mem_filter.mp hj).2.1]
  · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  · intro i hi
    refine ⟨Fin.castSucc i, ?_, by ext; rfl⟩
    simp [(Finset.mem_filter.mp hi).2, i.isLt]
  · intro j hj
    have hcast :
        Fin.castSucc ⟨j.1, Nat.lt_of_succ_lt_succ (Finset.mem_filter.mp hj).2.2⟩ = j := by
      ext; rfl
    rw [hcast]

/-- Inductive factorization of `runProdPoly (m + 1) p ℓ k` along `Fin.castSucc` and `Fin.last m`. -/
theorem runProdPoly_succ (m : ℕ) (p : Fin (m + 1) → ℝ) (ℓ k : Fin (m + 1) → ℕ) :
    runProdPoly (m + 1) p ℓ k =
      runProdPoly m (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc) (k ∘ Fin.castSucc) *
        blockDiffPoly (p (Fin.last m)) (ℓ (Fin.last m)) (k (Fin.last m)) := by
  rw [runProdPoly, Fin.prod_univ_castSucc, runProdPoly]; rfl

/-- Relation between `rightEndDenPoly m (p ∘ Fin.castSucc)` and `internalFactorPoly (m + 1) p`. -/
theorem rightEndDenPoly_castSucc_eq (m : ℕ) (p : Fin (m + 1) → ℝ) :
    rightEndDenPoly m (p ∘ Fin.castSucc) =
      (1 - Polynomial.C (∑ i : Fin m, p (Fin.castSucc i)) * Polynomial.X) *
        internalFactorPoly (m + 1) p := by
  rw [rightEndDenPoly, internalFactorPoly_succ]; rfl

/-- For `1 ≤ m`, `rightEndDenPoly (m + 1) p` factors into the total-probability linear factor,
`internalFactorPoly (m + 1) p`, and `1 - C (p (Fin.last m)) * X`. -/
theorem rightEndDenPoly_succ {m : ℕ} (p : Fin (m + 1) → ℝ) (hm : 1 ≤ m) :
    rightEndDenPoly (m + 1) p =
      (1 - Polynomial.C (∑ i : Fin (m + 1), p i) * Polynomial.X) *
        internalFactorPoly (m + 1) p *
        (1 - Polynomial.C (p (Fin.last m)) * Polynomial.X) := by
  rw [rightEndDenPoly, internalFactorPoly_succ, mul_assoc]
  congr 1
  have hsplit :
      Finset.univ.filter (fun j : Fin (m + 1) ↦ 1 ≤ j.1) =
        insert (Fin.last m)
          ((Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1)).map
            ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine Fin.lastCases (by simp [hm]) (fun i ↦ ?_) j
    simp [Fin.val_castSucc, Fin.castSucc_ne_last]
  have hnotmem : Fin.last m ∉
      (Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1)).map
        ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by simp [Fin.castSucc_ne_last]
  rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]; rfl

/-- Denominator polynomial `(1 - z) ∏_{i=2}^{m-1} (1 - p_i z) + ∏_{i=1}^m ((p_i z)^{ℓ_i} -
(p_i z)^{k_i + 1})` of the waiting-time probability generating function. -/
noncomputable def waitingDenPoly (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) : Polynomial ℝ :=
  (1 - Polynomial.X) * internalFactorPoly m p + runProdPoly m p ℓ k

/-- Unfolding identity for `waitingDenPoly`. -/
theorem waitingDenPoly_def (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) :
    waitingDenPoly m p ℓ k =
      (1 - Polynomial.X) * internalFactorPoly m p + runProdPoly m p ℓ k := by rfl

/-- `waitingDenPoly m p ℓ k` coincides with `doubleGFDenPoly m p ℓ k 0`. -/
theorem waitingDenPoly_eq_doubleGFDenPoly_zero (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) :
    waitingDenPoly m p ℓ k = doubleGFDenPoly m p ℓ k 0 := by
  simp [waitingDenPoly, doubleGFDenPoly, sub_eq_add_neg]

@[simp, grind =]
theorem eval_waitingDenPoly (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) (z : ℝ) :
    (waitingDenPoly m p ℓ k).eval z =
      (1 - z) * (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
        (1 - p i * z)) +
        ∏ i : Fin m, ((p i * z) ^ ℓ i - (p i * z) ^ (k i + 1)) := by
  simp [waitingDenPoly]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `waitingDenPoly m p ℓ k` has constant term `1`. -/
theorem coeff_zero_waitingDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ k : Fin m → ℕ}
    (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    (waitingDenPoly m p ℓ k).coeff 0 = 1 := by
  rw [waitingDenPoly_eq_doubleGFDenPoly_zero]
  exact coeff_zero_doubleGFDenPoly p 0 hm hℓ

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(waitingDenPoly m p ℓ k).toPowerSeries` has constant
coefficient `1`. -/
theorem constantCoeff_toPowerSeries_waitingDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ k : Fin m → ℕ}
    (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    PowerSeries.constantCoeff (waitingDenPoly m p ℓ k).toPowerSeries = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_waitingDenPoly p hm hℓ]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(waitingDenPoly m p ℓ k).toPowerSeries` has nonzero
constant coefficient. -/
theorem constantCoeff_toPowerSeries_waitingDenPoly_ne_zero {m : ℕ} (p : Fin m → ℝ)
    {ℓ k : Fin m → ℕ} (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    PowerSeries.constantCoeff (waitingDenPoly m p ℓ k).toPowerSeries ≠ 0 := by
  rw [constantCoeff_toPowerSeries_waitingDenPoly p hm hℓ]; exact one_ne_zero

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(waitingDenPoly m p ℓ k).toPowerSeries` is a unit in
`PowerSeries ℝ`. -/
theorem isUnit_toPowerSeries_waitingDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ k : Fin m → ℕ}
    (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    IsUnit (waitingDenPoly m p ℓ k).toPowerSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_toPowerSeries_waitingDenPoly p hm hℓ]; exact isUnit_one

/-- Formal power-series identity `1 - (1 - X) Φ(0, X) = B(X) / waitingDenPoly(X)` linking the
zero-occurrence slice of the double generating function to the first-passage waiting-time
generating series. -/
theorem one_sub_one_sub_X_mul_doubleGFDenPoly_zero_inv {m : ℕ} (p : Fin m → ℝ)
    {ℓ k : Fin m → ℕ} (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    1 - (1 - PowerSeries.X) *
        ((internalFactorPoly m p).toPowerSeries *
          (doubleGFDenPoly m p ℓ k 0).toPowerSeries⁻¹) =
      (runProdPoly m p ℓ k).toPowerSeries * (waitingDenPoly m p ℓ k).toPowerSeries⁻¹ := by
  rw [← waitingDenPoly_eq_doubleGFDenPoly_zero]
  have hW : PowerSeries.constantCoeff (waitingDenPoly m p ℓ k).toPowerSeries ≠ 0 :=
    constantCoeff_toPowerSeries_waitingDenPoly_ne_zero p hm hℓ
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hW, sub_mul, one_mul, mul_assoc, mul_assoc,
    PowerSeries.inv_mul_cancel _ hW, mul_one]
  have hdef : (waitingDenPoly m p ℓ k).toPowerSeries =
      (1 - PowerSeries.X) * (internalFactorPoly m p).toPowerSeries +
        (runProdPoly m p ℓ k).toPowerSeries := by
    rw [waitingDenPoly]; push_cast; rfl
  rw [hdef]; ring

/-! ### Part 3: Analytic Evaluation Bridge (`PowerSeries ℝ` to `HasSum` / `tsum` on `ℝ`) -/

private lemma hasSum_poly_coeff_mul_pow (R : Polynomial ℝ) (z : ℝ) :
    HasSum (fun n ↦ R.coeff n * z ^ n) (R.eval z) := by
  rw [Polynomial.eval_eq_sum_range]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  have hdeg : R.natDegree < n := by simp only [Finset.mem_range, not_lt] at hn; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]

/-- If `Q.toPowerSeries * F = P.toPowerSeries` in `PowerSeries ℝ` and the real power series
`∑' n, coeff n F * z ^ n` is summable, then multiplying its sum by `Q.eval z` gives `P.eval z`. -/
theorem tsum_coeff_mul_eval_eq_of_poly_mul {F : PowerSeries ℝ} {P Q : Polynomial ℝ}
    (hQP : Q.toPowerSeries * F = P.toPowerSeries) {z : ℝ}
    (hsum : Summable (fun n ↦ PowerSeries.coeff n F * z ^ n)) :
    (∑' n, PowerSeries.coeff n F * z ^ n) * Q.eval z = P.eval z := by
  have hQ_hasSum : HasSum (fun n ↦ Q.coeff n * z ^ n) (Q.eval z) :=
    hasSum_poly_coeff_mul_pow Q z
  have hP_hasSum : HasSum (fun n ↦ P.coeff n * z ^ n) (P.eval z) :=
    hasSum_poly_coeff_mul_pow P z
  have hf_norm : Summable (fun n ↦ ‖PowerSeries.coeff n F * z ^ n‖) :=
    summable_norm_iff.mpr hsum
  have hQ_norm : Summable (fun n ↦ ‖Q.coeff n * z ^ n‖) :=
    summable_norm_iff.mpr hQ_hasSum.summable
  rw [mul_comm, ← hQ_hasSum.tsum_eq, ← hP_hasSum.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hQ_norm hf_norm]
  congr 1 with n
  have hcoeff : P.coeff n = PowerSeries.coeff n (Q.toPowerSeries * F) := by
    rw [hQP, Polynomial.coeff_coe]
  rw [hcoeff, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rw [Polynomial.coeff_coe]
  calc
    (Q.coeff kl.1 * z ^ kl.1) * (PowerSeries.coeff kl.2 F * z ^ kl.2)
        = Q.coeff kl.1 * PowerSeries.coeff kl.2 F * (z ^ kl.1 * z ^ kl.2) := by ring
    _ = Q.coeff kl.1 * PowerSeries.coeff kl.2 F * z ^ n := by rw [← pow_add, hadd]

/-- If `Q.toPowerSeries * F = P.toPowerSeries` in `PowerSeries ℝ`, the real power series of `F`
at `z` is summable, and `Q.eval z ≠ 0`, then `HasSum (fun n ↦ coeff n F * z ^ n)
(P.eval z / Q.eval z)`. -/
theorem hasSum_coeff_eq_div_of_poly_mul {F : PowerSeries ℝ} {P Q : Polynomial ℝ}
    (hQP : Q.toPowerSeries * F = P.toPowerSeries) {z : ℝ}
    (hsum : Summable (fun n ↦ PowerSeries.coeff n F * z ^ n)) (hQ : Q.eval z ≠ 0) :
    HasSum (fun n ↦ PowerSeries.coeff n F * z ^ n) (P.eval z / Q.eval z) := by
  have htsum : (∑' n, PowerSeries.coeff n F * z ^ n) = P.eval z / Q.eval z :=
    (eq_div_iff hQ).mpr (tsum_coeff_mul_eval_eq_of_poly_mul hQP hsum)
  exact htsum ▸ hsum.hasSum

/-- `tsum` version of `hasSum_coeff_eq_div_of_poly_mul`. -/
theorem tsum_coeff_eq_div_of_poly_mul {F : PowerSeries ℝ} {P Q : Polynomial ℝ}
    (hQP : Q.toPowerSeries * F = P.toPowerSeries) {z : ℝ}
    (hsum : Summable (fun n ↦ PowerSeries.coeff n F * z ^ n)) (hQ : Q.eval z ≠ 0) :
    (∑' n, PowerSeries.coeff n F * z ^ n) = P.eval z / Q.eval z :=
  (hasSum_coeff_eq_div_of_poly_mul hQP hsum hQ).tsum_eq

/-- Bounded coefficients imply absolute convergence of `∑' n, coeff n F * z ^ n` on the open
unit disk `|z| < 1`. -/
theorem summable_coeff_mul_pow_of_le_const {F : PowerSeries ℝ} {z : ℝ}
    (hF : ∃ C : ℝ, ∀ n, |PowerSeries.coeff n F| ≤ C) (hz : |z| < 1) :
    Summable (fun n ↦ PowerSeries.coeff n F * z ^ n) := by
  obtain ⟨C, hC⟩ := hF
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left C) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (abs_nonneg z) n)

end Papers.arxiv_2410_00571
