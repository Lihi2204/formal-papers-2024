module

/- Source paper attribution (adapted work):
   Adapted from: Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek,
   "Explicit inverse of symmetric, tridiagonal near Toeplitz matrices with
   strictly diagonally dominant Toeplitz part", arXiv:2406.01035 (v1),
   https://arxiv.org/abs/2406.01035. Copyright (c) 2024 Bakytzhan Kurmanbek,
   Yogi Erlangga, and Yerlan Amanbek, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Tactic.Positivity

/-!
# Symmetric Tridiagonal Near-Toeplitz Matrices and Capacitance Inversion

Symmetric tridiagonal Toeplitz and near-Toeplitz matrix families, fixed-point contraction theory
for discretized nonlinear boundary value problems, symmetry and centrosymmetry of inverses,
Sherman–Morrison–Woodbury capacitance formulas for entries, traces, and row sums, alternating-sign
diagonal conjugation relating the `b < -2` and `b > 2` regimes, and positive definiteness when
`b > 2`, `bt ≥ 1`, and `n ≥ 3`.

## Main declarations

* **Tridiagonal Toeplitz and near-Toeplitz matrices**: `Matrix.toeplitzTridiag`,
  `Matrix.nearToeplitzTridiag`, `Matrix.scaledNearToeplitzTridiag`, `Matrix.cornerBasisMatrix`,
  `Matrix.nearToeplitzTridiag_self`, `Matrix.scaledNearToeplitzTridiag_eq_neg_smul`,
  `Matrix.nearToeplitzTridiag_eq_add_rankTwo`.
* **Nonlinear fixed-point iteration**: `Matrix.nearToeplitzFixedPointStep`,
  `Matrix.norm_nearToeplitzFixedPointStep_sub_le`,
  `Matrix.contractingWith_nearToeplitzFixedPointStep`,
  `Matrix.existsUnique_mulVec_eq_smul_of_norm_inv_lt`.
* **Symmetry and centrosymmetry**: `Matrix.isSymm_toeplitzTridiag`,
  `Matrix.isSymm_nearToeplitzTridiag`, `Matrix.isSymm_scaledNearToeplitzTridiag`,
  `Matrix.IsSymm.transpose_inv`, `Matrix.IsSymm.inv_apply`,
  `Matrix.toeplitzTridiag_rev`, `Matrix.nearToeplitzTridiag_rev`,
  `Matrix.toeplitzTridiag_inv_rev`, `Matrix.nearToeplitzTridiag_inv_rev`.
* **Capacitance matrix and Sherman–Morrison–Woodbury formulas**:
  `Matrix.nearToeplitzCapacitance`, `Matrix.nearToeplitzDelta`,
  `Matrix.nearToeplitzDelta_eq_sq_sub_sq`,
  `Matrix.isUnit_nearToeplitzTridiag_iff_delta_ne_zero`,
  `Matrix.nearToeplitzTridiag_inv_eq_woodbury`,
  `Matrix.nearToeplitzTridiag_inv_apply_eq`,
  `Matrix.trace_nearToeplitzTridiag_inv_eq`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_eq`.
* **Alternating-sign conjugation and `ℓ^∞` operator norm**: `Matrix.tridiagSignDiag`,
  `Matrix.toeplitzTridiag_eq_neg_conj`, `Matrix.nearToeplitzTridiag_eq_neg_conj`,
  `Matrix.isUnit_toeplitzTridiag_neg_iff`, `Matrix.isUnit_nearToeplitzTridiag_neg_iff`,
  `Matrix.nearToeplitzTridiag_inv_apply_neg`,
  `Matrix.nearToeplitzTridiag_inv_apply_neg_of_le`,
  `Matrix.trace_nearToeplitzTridiag_inv_neg`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_neg`,
  `Matrix.linfty_opNorm_le_iff_of_nonneg`.
* **Positive definiteness and invertibility**:
  `Matrix.dotProduct_nearToeplitzTridiag_two_one_mulVec`,
  `Matrix.posDef_nearToeplitzTridiag`, `Matrix.posDef_toeplitzTridiag`,
  `Matrix.isUnit_nearToeplitzTridiag_of_one_le`,
  `Matrix.isUnit_nearToeplitzTridiag_of_le_neg_one`,
  `Matrix.isUnit_toeplitzTridiag_of_two_lt`,
  `Matrix.isUnit_toeplitzTridiag_of_lt_neg_two`.

## Source correspondence

* `\label{eq:nonlinear}` and Section 1 fixed-point motivation:
  `Matrix.nearToeplitzFixedPointStep`, `Matrix.norm_nearToeplitzFixedPointStep_sub_le`,
  `Matrix.contractingWith_nearToeplitzFixedPointStep`,
  `Matrix.existsUnique_mulVec_eq_smul_of_norm_inv_lt`.
* `\label{eq:matrixTn}`: `Matrix.toeplitzTridiag`, `Matrix.nearToeplitzTridiag`,
  `Matrix.scaledNearToeplitzTridiag`, `Matrix.scaledNearToeplitzTridiag_eq_neg_smul`.
* `\label{eq:rank-2}`: `Matrix.cornerBasisMatrix`, `Matrix.nearToeplitzTridiag_eq_add_rankTwo`.
* `\label{eq:invTtilde}`: `Matrix.nearToeplitzCapacitance`, `Matrix.nearToeplitzDelta`,
  `Matrix.nearToeplitzDelta_eq_sq_sub_sq`,
  `Matrix.isUnit_nearToeplitzTridiag_iff_delta_ne_zero`,
  `Matrix.nearToeplitzTridiag_inv_eq_woodbury`.
* `\label{eq:wtt}`: `Matrix.nearToeplitzTridiag_inv_apply_eq`.
* `\label{eq:traceTt}`: `Matrix.trace_nearToeplitzTridiag_inv_eq`.
* `\label{eq:rowsumTt}`: `Matrix.sum_nearToeplitzTridiag_inv_row_eq`.
* Section 3 positivity quadratic-form decomposition:
  `Matrix.dotProduct_nearToeplitzTridiag_two_one_mulVec`,
  `Matrix.posDef_nearToeplitzTridiag`, `Matrix.isUnit_nearToeplitzTridiag_of_one_le`.
* Section `\label{sec:b<-2}` and `\label{theor_upper_bound_3}` alternating-sign conjugation:
  `Matrix.tridiagSignDiag`, `Matrix.nearToeplitzTridiag_eq_neg_conj`,
  `Matrix.nearToeplitzTridiag_inv_apply_neg`,
  `Matrix.nearToeplitzTridiag_inv_apply_neg_of_le`,
  `Matrix.trace_nearToeplitzTridiag_inv_neg`,
  `Matrix.linfty_opNorm_nearToeplitzTridiag_inv_neg`,
  `Matrix.isUnit_nearToeplitzTridiag_of_le_neg_one`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01035

open Matrix
open scoped Matrix Matrix.Norms.Operator NNReal

/-! ### 1. Symmetric Tridiagonal Toeplitz and Near-Toeplitz Matrices -/

/-- The `n × n` symmetric tridiagonal Toeplitz matrix `tridiag(-1, b, -1)` with `b` on the main
diagonal, `-1` on the first subdiagonal and superdiagonal, and `0` elsewhere. -/
def toeplitzTridiag (n : ℕ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then b else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

/-- Definitional equation for `Matrix.toeplitzTridiag`. -/
theorem toeplitzTridiag_def (n : ℕ) (b : ℝ) :
    toeplitzTridiag n b =
      Matrix.of fun i j ↦
        if i = j then b else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl

@[simp, grind =]
theorem toeplitzTridiag_apply (n : ℕ) (b : ℝ) (i j : Fin n) :
    toeplitzTridiag n b i j =
      if i = j then b else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl

/-- The `n × n` normalized symmetric tridiagonal near-Toeplitz matrix with corner diagonal entries
`bt` at indices `0` and `n - 1`, interior diagonal entries `b`, `-1` on the first subdiagonal and
superdiagonal, and `0` elsewhere. -/
def nearToeplitzTridiag (n : ℕ) (b bt : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then bt else b)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

/-- Definitional equation for `Matrix.nearToeplitzTridiag`. -/
theorem nearToeplitzTridiag_def (n : ℕ) (b bt : ℝ) :
    nearToeplitzTridiag n b bt =
      Matrix.of fun i j ↦
        if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then bt else b)
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl

@[simp, grind =]
theorem nearToeplitzTridiag_apply (n : ℕ) (b bt : ℝ) (i j : Fin n) :
    nearToeplitzTridiag n b bt i j =
      if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then bt else b)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl

/-- When the corner parameter `bt` equals `b`, `Matrix.nearToeplitzTridiag` reduces to
`Matrix.toeplitzTridiag`. -/
@[simp, grind =]
theorem nearToeplitzTridiag_self (n : ℕ) (b : ℝ) :
    nearToeplitzTridiag n b b = toeplitzTridiag n b := by
  ext i j; simp

/-- The `n × n` unnormalized symmetric tridiagonal near-Toeplitz matrix with corner diagonal
entries `bBar` at indices `0` and `n - 1`, interior diagonal entries `bHat`, `cHat` on the first
subdiagonal and superdiagonal, and `0` elsewhere. -/
def scaledNearToeplitzTridiag (n : ℕ) (bBar bHat cHat : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then bBar else bHat)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then cHat else 0

/-- Definitional equation for `Matrix.scaledNearToeplitzTridiag`. -/
theorem scaledNearToeplitzTridiag_def (n : ℕ) (bBar bHat cHat : ℝ) :
    scaledNearToeplitzTridiag n bBar bHat cHat =
      Matrix.of fun i j ↦
        if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then bBar else bHat)
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then cHat else 0 := rfl

@[simp, grind =]
theorem scaledNearToeplitzTridiag_apply (n : ℕ) (bBar bHat cHat : ℝ) (i j : Fin n) :
    scaledNearToeplitzTridiag n bBar bHat cHat i j =
      if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then bBar else bHat)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then cHat else 0 := rfl

/-- Factorization of the unnormalized near-Toeplitz tridiagonal matrix by `-cHat` when
`cHat ≠ 0`. -/
theorem scaledNearToeplitzTridiag_eq_neg_smul (n : ℕ) (bBar bHat : ℝ) {cHat : ℝ}
    (hc : cHat ≠ 0) :
    scaledNearToeplitzTridiag n bBar bHat cHat =
      (-cHat) • nearToeplitzTridiag n (-bHat / cHat) (-bBar / cHat) := by
  ext i j
  simp only [scaledNearToeplitzTridiag_apply, Matrix.smul_apply, nearToeplitzTridiag_apply,
    smul_eq_mul]
  split_ifs
  · field_simp [hc]
  · field_simp [hc]
  · ring
  · ring

/-- The `n × 2` corner basis matrix `U` whose columns indicate row `0` and row `n - 1`
(satisfying `i.1 = 0` and `i.1 + 1 = n`, respectively). -/
def cornerBasisMatrix (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i c ↦
    if c = 0 then (if i.1 = 0 then 1 else 0) else (if i.1 + 1 = n then 1 else 0)

/-- Definitional equation for `Matrix.cornerBasisMatrix`. -/
theorem cornerBasisMatrix_def (n : ℕ) :
    cornerBasisMatrix n =
      Matrix.of fun i c ↦
        if c = 0 then (if i.1 = 0 then 1 else 0) else (if i.1 + 1 = n then 1 else 0) := rfl

@[simp, grind =]
theorem cornerBasisMatrix_apply (n : ℕ) (i : Fin n) (c : Fin 2) :
    cornerBasisMatrix n i c =
      if c = 0 then (if i.1 = 0 then 1 else 0) else (if i.1 + 1 = n then 1 else 0) := rfl

/-- Rank-2 corner perturbation decomposition of `Matrix.nearToeplitzTridiag` over
`Matrix.toeplitzTridiag` for `2 ≤ n`. -/
theorem nearToeplitzTridiag_eq_add_rankTwo {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzTridiag n b bt =
      toeplitzTridiag n b + (bt - b) • (cornerBasisMatrix n * (cornerBasisMatrix n)ᵀ) := by
  ext i j
  simp only [nearToeplitzTridiag_apply, Matrix.add_apply, toeplitzTridiag_apply,
    Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    cornerBasisMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hi0 : i.1 = 0
    · have hin : i.1 + 1 ≠ n := by omega
      rw [ite_eq_left (Or.inl hi0), ite_eq_left hi0, ite_eq_right hin]; ring
    · by_cases hin : i.1 + 1 = n
      · rw [ite_eq_left (Or.inr hin), ite_eq_right hi0, ite_eq_left hin]; ring
      · have hneither : ¬ (i.1 = 0 ∨ i.1 + 1 = n) := by tauto
        rw [ite_eq_right hneither, ite_eq_right hi0, ite_eq_right hin]; ring
  · rw [ite_eq_right hij, ite_eq_right hij]
    have h0 : (if i.1 = 0 then (1 : ℝ) else 0) * (if j.1 = 0 then 1 else 0) = 0 := by
      split_ifs with hi0 hj0
      · exact False.elim (hij (Fin.ext (hi0.trans hj0.symm)))
      all_goals ring
    have hn1 : (if i.1 + 1 = n then (1 : ℝ) else 0) * (if j.1 + 1 = n then 1 else 0) = 0 := by
      split_ifs with hin hjn
      · exact False.elim (hij (Fin.ext (by omega)))
      all_goals ring
    rw [h0, hn1]; ring

/-! ### 2. Nonlinear Fixed-Point Iteration Motivation -/

/-- Fixed-point operator `u ↦ h ^ 2 • (A⁻¹ *ᵥ f u)` associated with the discretized nonlinear
system `A *ᵥ u = h ^ 2 • f u`. -/
noncomputable def nearToeplitzFixedPointStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) : Fin n → ℝ :=
  h ^ 2 • (A⁻¹ *ᵥ f u)

/-- Definitional equation for `Matrix.nearToeplitzFixedPointStep`. -/
theorem nearToeplitzFixedPointStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    nearToeplitzFixedPointStep A h f = fun u ↦ h ^ 2 • (A⁻¹ *ᵥ f u) := rfl

@[simp, grind =]
theorem nearToeplitzFixedPointStep_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) :
    nearToeplitzFixedPointStep A h f u = h ^ 2 • (A⁻¹ *ᵥ f u) := rfl

/-- In the `ℓ^∞` vector norm and induced `ℓ^∞` matrix operator norm, a `LipschitzWith Lc`
nonlinearity `f` makes `Matrix.nearToeplitzFixedPointStep A h f` Lipschitz with constant
`h ^ 2 * ‖A⁻¹‖ * Lc`. -/
theorem norm_nearToeplitzFixedPointStep_sub_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Lc : ℝ≥0} (hf : LipschitzWith Lc f) (u v : Fin n → ℝ) :
    ‖nearToeplitzFixedPointStep A h f u - nearToeplitzFixedPointStep A h f v‖ ≤
      h ^ 2 * ‖A⁻¹‖ * (Lc : ℝ) * ‖u - v‖ := by
  have hsub :
      nearToeplitzFixedPointStep A h f u - nearToeplitzFixedPointStep A h f v =
        h ^ 2 • (A⁻¹ *ᵥ (f u - f v)) := by
    rw [nearToeplitzFixedPointStep_apply, nearToeplitzFixedPointStep_apply, ← smul_sub,
      ← mulVec_sub]
  have hlip : ‖f u - f v‖ ≤ (Lc : ℝ) * ‖u - v‖ := by
    simpa only [dist_eq_norm] using hf.dist_le_mul u v
  calc ‖nearToeplitzFixedPointStep A h f u - nearToeplitzFixedPointStep A h f v‖
      = ‖h ^ 2‖ * ‖A⁻¹ *ᵥ (f u - f v)‖ := by rw [hsub, norm_smul]
    _ = h ^ 2 * ‖A⁻¹ *ᵥ (f u - f v)‖ := by rw [Real.norm_of_nonneg (sq_nonneg h)]
    _ ≤ h ^ 2 * (‖A⁻¹‖ * ‖f u - f v‖) := by gcongr; exact linfty_opNorm_mulVec A⁻¹ (f u - f v)
    _ ≤ h ^ 2 * (‖A⁻¹‖ * ((Lc : ℝ) * ‖u - v‖)) := by gcongr
    _ = h ^ 2 * ‖A⁻¹‖ * (Lc : ℝ) * ‖u - v‖ := by ring

/-- When `f` is `Lc`-Lipschitz in the `ℓ^∞` norm and `h ^ 2 * ‖A⁻¹‖ * Lc < 1`, the fixed-point
operator `Matrix.nearToeplitzFixedPointStep A h f` is a strict contraction on `Fin n → ℝ`. -/
theorem contractingWith_nearToeplitzFixedPointStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) {f : (Fin n → ℝ) → (Fin n → ℝ)} {Lc : ℝ≥0} (hf : LipschitzWith Lc f)
    (hlt : h ^ 2 * ‖A⁻¹‖ * (Lc : ℝ) < 1) :
    ContractingWith ⟨h ^ 2 * ‖A⁻¹‖ * (Lc : ℝ), by positivity⟩
      (nearToeplitzFixedPointStep A h f) := by
  refine ⟨NNReal.coe_lt_coe.mp ?_, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  · rw [NNReal.coe_one]; exact hlt
  · rw [dist_eq_norm, dist_eq_norm]
    exact norm_nearToeplitzFixedPointStep_sub_le A h hf u v

/-- If `A` is invertible, `f` is `Lc`-Lipschitz in the `ℓ^∞` norm, and `h ^ 2 * ‖A⁻¹‖ * Lc < 1`,
then the discrete nonlinear boundary value system `A *ᵥ uStar = h ^ 2 • f uStar` admits a unique
solution `uStar : Fin n → ℝ`. -/
theorem existsUnique_mulVec_eq_smul_of_norm_inv_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (h : ℝ) {f : (Fin n → ℝ) → (Fin n → ℝ)} {Lc : ℝ≥0}
    (hf : LipschitzWith Lc f) (hlt : h ^ 2 * ‖A⁻¹‖ * (Lc : ℝ) < 1) :
    ∃! uStar : Fin n → ℝ, A *ᵥ uStar = h ^ 2 • f uStar := by
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hiff : ∀ u : Fin n → ℝ,
      A *ᵥ u = h ^ 2 • f u ↔ Function.IsFixedPt (nearToeplitzFixedPointStep A h f) u := by
    intro u
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · change h ^ 2 • (A⁻¹ *ᵥ f u) = u
      calc h ^ 2 • (A⁻¹ *ᵥ f u)
          = A⁻¹ *ᵥ (h ^ 2 • f u) := (mulVec_smul A⁻¹ (h ^ 2) (f u)).symm
        _ = A⁻¹ *ᵥ (A *ᵥ u) := by rw [← hu]
        _ = (A⁻¹ * A) *ᵥ u := mulVec_mulVec u A⁻¹ A
        _ = u := by rw [nonsing_inv_mul A hAdet, one_mulVec]
    · change h ^ 2 • (A⁻¹ *ᵥ f u) = u at hu
      calc A *ᵥ u = A *ᵥ (h ^ 2 • (A⁻¹ *ᵥ f u)) := congrArg (A *ᵥ ·) hu.symm
        _ = h ^ 2 • (A *ᵥ (A⁻¹ *ᵥ f u)) := mulVec_smul A (h ^ 2) (A⁻¹ *ᵥ f u)
        _ = h ^ 2 • ((A * A⁻¹) *ᵥ f u) := by rw [mulVec_mulVec]
        _ = h ^ 2 • f u := by rw [mul_nonsing_inv A hAdet, one_mulVec]
  have hcon := contractingWith_nearToeplitzFixedPointStep A h hf hlt
  exact ⟨ContractingWith.fixedPoint (nearToeplitzFixedPointStep A h f) hcon,
    (hiff _).mpr hcon.fixedPoint_isFixedPt,
    fun u hu ↦ hcon.fixedPoint_unique ((hiff u).mp hu)⟩

/-! ### 3. Symmetry and Centrosymmetry -/

/-- The tridiagonal Toeplitz matrix `Matrix.toeplitzTridiag n b` is symmetric. -/
theorem isSymm_toeplitzTridiag (n : ℕ) (b : ℝ) : (toeplitzTridiag n b).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, or_comm]

/-- The near-Toeplitz tridiagonal matrix `Matrix.nearToeplitzTridiag n b bt` is symmetric. -/
theorem isSymm_nearToeplitzTridiag (n : ℕ) (b bt : ℝ) :
    (nearToeplitzTridiag n b bt).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, or_comm]

/-- The unnormalized near-Toeplitz tridiagonal matrix
`Matrix.scaledNearToeplitzTridiag n bBar bHat cHat` is symmetric. -/
theorem isSymm_scaledNearToeplitzTridiag (n : ℕ) (bBar bHat cHat : ℝ) :
    (scaledNearToeplitzTridiag n bBar bHat cHat).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, or_comm]

/-- The nonsingular inverse of a symmetric matrix over a commutative ring equals its own
transpose. -/
theorem IsSymm.transpose_inv {m α : Type*} [Fintype m] [DecidableEq m] [CommRing α]
    {A : Matrix m m α} (hA : A.IsSymm) : (A⁻¹)ᵀ = A⁻¹ :=
  hA.inv.eq

/-- Entrywise symmetry of the nonsingular inverse of a symmetric matrix over a commutative ring. -/
theorem IsSymm.inv_apply {m α : Type*} [Fintype m] [DecidableEq m] [CommRing α]
    {A : Matrix m m α} (hA : A.IsSymm) (i j : m) : A⁻¹ i j = A⁻¹ j i :=
  hA.inv.apply j i

/-- Centrosymmetry of `Matrix.toeplitzTridiag n b` under the index reversal `Fin.rev`. -/
theorem toeplitzTridiag_rev (n : ℕ) (b : ℝ) (i j : Fin n) :
    toeplitzTridiag n b (Fin.rev i) (Fin.rev j) = toeplitzTridiag n b i j := by
  rw [toeplitzTridiag_apply, toeplitzTridiag_apply]
  simp only [Fin.rev_inj]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]
  · have hadj :
        ((Fin.rev i).1 + 1 = (Fin.rev j).1 ∨ (Fin.rev j).1 + 1 = (Fin.rev i).1) ↔
          (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by simp only [Fin.val_rev]; omega
    rw [ite_eq_right hij, ite_eq_right hij]; simp only [hadj]

/-- Centrosymmetry of `Matrix.nearToeplitzTridiag n b bt` under the index reversal `Fin.rev`. -/
theorem nearToeplitzTridiag_rev (n : ℕ) (b bt : ℝ) (i j : Fin n) :
    nearToeplitzTridiag n b bt (Fin.rev i) (Fin.rev j) = nearToeplitzTridiag n b bt i j := by
  rw [nearToeplitzTridiag_apply, nearToeplitzTridiag_apply]
  simp only [Fin.rev_inj]
  by_cases hij : i = j
  · subst hij
    have hcorner :
        ((Fin.rev i).1 = 0 ∨ (Fin.rev i).1 + 1 = n) ↔ (i.1 = 0 ∨ i.1 + 1 = n) := by
      simp only [Fin.val_rev]; omega
    rw [ite_eq_left rfl, ite_eq_left rfl]; simp only [hcorner]
  · have hadj :
        ((Fin.rev i).1 + 1 = (Fin.rev j).1 ∨ (Fin.rev j).1 + 1 = (Fin.rev i).1) ↔
          (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by simp only [Fin.val_rev]; omega
    rw [ite_eq_right hij, ite_eq_right hij]; simp only [hadj]

private lemma inv_rev_of_rev {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, A (Fin.rev i) (Fin.rev j) = A i j) (i j : Fin n) :
    A⁻¹ (Fin.rev i) (Fin.rev j) = A⁻¹ i j := by
  have hsub : A.submatrix Fin.revPerm Fin.revPerm = A := Matrix.ext hA
  have hinv : A⁻¹.submatrix Fin.revPerm Fin.revPerm = A⁻¹ := by
    rw [← inv_submatrix_equiv, hsub]
  exact congr_fun₂ hinv i j

/-- Centrosymmetry of `(Matrix.toeplitzTridiag n b)⁻¹` under `Fin.rev`. -/
theorem toeplitzTridiag_inv_rev (n : ℕ) (b : ℝ) (i j : Fin n) :
    (toeplitzTridiag n b)⁻¹ (Fin.rev i) (Fin.rev j) = (toeplitzTridiag n b)⁻¹ i j :=
  inv_rev_of_rev (toeplitzTridiag_rev n b) i j

/-- Centrosymmetry of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` under `Fin.rev`. -/
theorem nearToeplitzTridiag_inv_rev (n : ℕ) (b bt : ℝ) (i j : Fin n) :
    (nearToeplitzTridiag n b bt)⁻¹ (Fin.rev i) (Fin.rev j) =
      (nearToeplitzTridiag n b bt)⁻¹ i j :=
  inv_rev_of_rev (nearToeplitzTridiag_rev n b bt) i j

/-! ### 4. Capacitance Matrix and Sherman–Morrison–Woodbury Formulas -/

/-- The `2 × 2` capacitance matrix `M = 1 + (bt - b) • (Uᵀ * T_n⁻¹ * U)` associated with the
rank-2 corner perturbation `Matrix.nearToeplitzTridiag n b bt`. -/
noncomputable def nearToeplitzCapacitance (n : ℕ) (b bt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + (bt - b) • ((cornerBasisMatrix n)ᵀ * (toeplitzTridiag n b)⁻¹ * cornerBasisMatrix n)

/-- Definitional equation for `Matrix.nearToeplitzCapacitance`. -/
theorem nearToeplitzCapacitance_def (n : ℕ) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt =
      1 + (bt - b) • ((cornerBasisMatrix n)ᵀ * (toeplitzTridiag n b)⁻¹ * cornerBasisMatrix n) :=
  rfl

/-- Determinant `Δ = det M` of `Matrix.nearToeplitzCapacitance n b bt`. -/
noncomputable def nearToeplitzDelta (n : ℕ) (b bt : ℝ) : ℝ :=
  (nearToeplitzCapacitance n b bt).det

/-- Definitional equation for `Matrix.nearToeplitzDelta`. -/
theorem nearToeplitzDelta_def (n : ℕ) (b bt : ℝ) :
    nearToeplitzDelta n b bt = (nearToeplitzCapacitance n b bt).det := rfl

private def cornerIndex {n : ℕ} (hn : 2 ≤ n) : Fin 2 → Fin n
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨n - 1, by omega⟩

private lemma cornerBasisMatrix_eq_ite {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (c : Fin 2) :
    cornerBasisMatrix n i c = if i = cornerIndex hn c then 1 else 0 := by
  match c with
  | 0 =>
    rw [cornerBasisMatrix_apply, ite_eq_left rfl]
    have hiff : i.1 = 0 ↔ i = cornerIndex hn 0 :=
      ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    simp only [hiff]
  | 1 =>
    rw [cornerBasisMatrix_apply, ite_eq_right one_ne_zero]
    have hiff : i.1 + 1 = n ↔ i = cornerIndex hn 1 := by
      refine ⟨fun h ↦ Fin.ext (by change i.1 = n - 1; omega), fun h ↦ ?_⟩
      have hv : i.1 = n - 1 := congrArg Fin.val h; omega
    simp only [hiff]

private lemma mul_cornerBasisMatrix_apply {m n : ℕ} (hn : 2 ≤ n) (B : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (c : Fin 2) :
    (B * cornerBasisMatrix n) i c = B i (cornerIndex hn c) := by
  rw [Matrix.mul_apply]
  simp only [cornerBasisMatrix_eq_ite hn, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma transpose_cornerBasisMatrix_mul_apply {n m : ℕ} (hn : 2 ≤ n)
    (B : Matrix (Fin n) (Fin m) ℝ) (c : Fin 2) (j : Fin m) :
    ((cornerBasisMatrix n)ᵀ * B) c j = B (cornerIndex hn c) j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, cornerBasisMatrix_eq_ite hn, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma transpose_cornerBasisMatrix_mul_mul_apply {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (c₁ c₂ : Fin 2) :
    ((cornerBasisMatrix n)ᵀ * A * cornerBasisMatrix n) c₁ c₂ =
      A (cornerIndex hn c₁) (cornerIndex hn c₂) := by
  rw [mul_cornerBasisMatrix_apply hn, transpose_cornerBasisMatrix_mul_apply hn]

private lemma rev_first_eq_last {n : ℕ} (hn : 2 ≤ n) :
    Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
  ext; simp [Fin.val_rev]

private lemma toeplitzTridiag_inv_first_first {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  have h := toeplitzTridiag_inv_rev n b ⟨0, by omega⟩ ⟨0, by omega⟩
  rwa [rev_first_eq_last hn, eq_comm] at h

private lemma toeplitzTridiag_inv_first_last {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ :=
  IsSymm.inv_apply (isSymm_toeplitzTridiag n b) ⟨0, by omega⟩ ⟨n - 1, by omega⟩

/-- Top-left `(0, 0)`-entry of `Matrix.nearToeplitzCapacitance n b bt` in terms of the `(0, 0)`
corner of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem nearToeplitzCapacitance_zero_zero_eq_first {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 0 0 =
      1 + (bt - b) * (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  rw [nearToeplitzCapacitance_def]
  simp [transpose_cornerBasisMatrix_mul_mul_apply hn, cornerIndex]

/-- Top-left `(0, 0)`-entry of `Matrix.nearToeplitzCapacitance n b bt` in terms of the
`(n - 1, n - 1)` corner of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem nearToeplitzCapacitance_zero_zero {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 0 0 =
      1 + (bt - b) * (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [nearToeplitzCapacitance_zero_zero_eq_first hn, toeplitzTridiag_inv_first_first hn]

/-- Bottom-right `(1, 1)`-entry of `Matrix.nearToeplitzCapacitance n b bt` in terms of the
`(n - 1, n - 1)` corner of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem nearToeplitzCapacitance_one_one {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 1 1 =
      1 + (bt - b) * (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [nearToeplitzCapacitance_def]
  simp [transpose_cornerBasisMatrix_mul_mul_apply hn, cornerIndex]

/-- Bottom-right `(1, 1)`-entry of `Matrix.nearToeplitzCapacitance n b bt` in terms of the
`(0, 0)` corner of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem nearToeplitzCapacitance_one_one_eq_first {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 1 1 =
      1 + (bt - b) * (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  rw [nearToeplitzCapacitance_one_one hn, ← toeplitzTridiag_inv_first_first hn]

/-- Equality of the two diagonal entries of `Matrix.nearToeplitzCapacitance n b bt` (`2 ≤ n`). -/
theorem nearToeplitzCapacitance_one_one_eq_zero_zero {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 1 1 = nearToeplitzCapacitance n b bt 0 0 := by
  rw [nearToeplitzCapacitance_one_one hn, nearToeplitzCapacitance_zero_zero hn]

/-- Top-right `(0, 1)`-entry of `Matrix.nearToeplitzCapacitance n b bt` in terms of the
`(0, n - 1)` entry of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem nearToeplitzCapacitance_zero_one_eq_first_last {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 0 1 =
      (bt - b) * (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [nearToeplitzCapacitance_def]
  simp [transpose_cornerBasisMatrix_mul_mul_apply hn, cornerIndex]

/-- Top-right `(0, 1)`-entry of `Matrix.nearToeplitzCapacitance n b bt` in terms of the
`(n - 1, 0)` entry of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem nearToeplitzCapacitance_zero_one {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 0 1 =
      (bt - b) * (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  rw [nearToeplitzCapacitance_zero_one_eq_first_last hn, toeplitzTridiag_inv_first_last hn]

/-- Bottom-left `(1, 0)`-entry of `Matrix.nearToeplitzCapacitance n b bt` in terms of the
`(n - 1, 0)` entry of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem nearToeplitzCapacitance_one_zero {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 1 0 =
      (bt - b) * (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  rw [nearToeplitzCapacitance_def]
  simp [transpose_cornerBasisMatrix_mul_mul_apply hn, cornerIndex]

/-- Bottom-left `(1, 0)`-entry of `Matrix.nearToeplitzCapacitance n b bt` in terms of the
`(0, n - 1)` entry of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem nearToeplitzCapacitance_one_zero_eq_first_last {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 1 0 =
      (bt - b) * (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [nearToeplitzCapacitance_one_zero hn, ← toeplitzTridiag_inv_first_last hn]

/-- Equality of the two off-diagonal entries of `Matrix.nearToeplitzCapacitance n b bt`
(`2 ≤ n`). -/
theorem nearToeplitzCapacitance_one_zero_eq_zero_one {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzCapacitance n b bt 1 0 = nearToeplitzCapacitance n b bt 0 1 := by
  rw [nearToeplitzCapacitance_one_zero hn, nearToeplitzCapacitance_zero_one hn]

private lemma nearToeplitzDelta_eq_m00_sq_sub_m01_sq {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzDelta n b bt =
      (nearToeplitzCapacitance n b bt 0 0) ^ 2 -
        (nearToeplitzCapacitance n b bt 0 1) ^ 2 := by
  rw [nearToeplitzDelta_def, det_fin_two, nearToeplitzCapacitance_one_one_eq_zero_zero hn,
    nearToeplitzCapacitance_one_zero_eq_zero_one hn]
  ring

/-- Difference-of-squares formula for the capacitance determinant `Matrix.nearToeplitzDelta` when
`2 ≤ n`. -/
theorem nearToeplitzDelta_eq_sq_sub_sq {n : ℕ} (hn : 2 ≤ n) (b bt : ℝ) :
    nearToeplitzDelta n b bt =
      (1 + (bt - b) * (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) ^ 2 -
        ((bt - b) * (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ ⟨0, by omega⟩) ^ 2 := by
  rw [nearToeplitzDelta_eq_m00_sq_sub_m01_sq hn, nearToeplitzCapacitance_zero_zero hn,
    nearToeplitzCapacitance_zero_one hn]

/-- For `2 ≤ n` and invertible Toeplitz part `Matrix.toeplitzTridiag n b`, the near-Toeplitz
matrix `Matrix.nearToeplitzTridiag n b bt` is invertible if and only if its capacitance
determinant `Matrix.nearToeplitzDelta n b bt` is nonzero. -/
theorem isUnit_nearToeplitzTridiag_iff_delta_ne_zero {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ}
    (hT : IsUnit (toeplitzTridiag n b)) :
    IsUnit (nearToeplitzTridiag n b bt) ↔ nearToeplitzDelta n b bt ≠ 0 := by
  have hrank :
      nearToeplitzTridiag n b bt =
        toeplitzTridiag n b +
          ((bt - b) / (1 : ℝ)) • (cornerBasisMatrix n * (cornerBasisMatrix n)ᵀ) := by
    rw [div_one, nearToeplitzTridiag_eq_add_rankTwo hn b bt]
  rw [hrank, isUnit_add_div_smul_mul_iff (cornerBasisMatrix n) (cornerBasisMatrix n)ᵀ
    one_ne_zero hT, one_smul, ← nearToeplitzCapacitance_def, isUnit_iff_isUnit_det,
    ← nearToeplitzDelta_def, isUnit_iff_ne_zero]

/-- Sherman–Morrison–Woodbury matrix inverse formula for `Matrix.nearToeplitzTridiag n b bt` when
`2 ≤ n` and both `Matrix.toeplitzTridiag n b` and `Matrix.nearToeplitzTridiag n b bt` are
invertible. -/
theorem nearToeplitzTridiag_inv_eq_woodbury {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ}
    (hT : IsUnit (toeplitzTridiag n b)) (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    (nearToeplitzTridiag n b bt)⁻¹ =
      (toeplitzTridiag n b)⁻¹ -
        (bt - b) •
          ((toeplitzTridiag n b)⁻¹ * cornerBasisMatrix n *
            (nearToeplitzCapacitance n b bt)⁻¹ * (cornerBasisMatrix n)ᵀ *
            (toeplitzTridiag n b)⁻¹) := by
  have hrank :
      nearToeplitzTridiag n b bt =
        toeplitzTridiag n b +
          ((bt - b) / (1 : ℝ)) • (cornerBasisMatrix n * (cornerBasisMatrix n)ᵀ) := by
    rw [div_one, nearToeplitzTridiag_eq_add_rankTwo hn b bt]
  have hTt' :
      IsUnit (toeplitzTridiag n b +
        ((bt - b) / (1 : ℝ)) • (cornerBasisMatrix n * (cornerBasisMatrix n)ᵀ)) := by
    rwa [← hrank]
  rw [hrank, woodbury_inv_add_div_smul_mul_of_isUnit one_ne_zero hT hTt', one_smul,
    ← nearToeplitzCapacitance_def]

private lemma nearToeplitzCapacitance_inv_eq {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ}
    (hDelta : nearToeplitzDelta n b bt ≠ 0) :
    (nearToeplitzCapacitance n b bt)⁻¹ =
      (nearToeplitzDelta n b bt)⁻¹ •
        Matrix.of fun r s : Fin 2 ↦
          if r = s then nearToeplitzCapacitance n b bt 0 0
          else -nearToeplitzCapacitance n b bt 0 1 := by
  apply inv_eq_right_inv
  have hdet := nearToeplitzDelta_eq_m00_sq_sub_m01_sq hn b bt
  have h11 := nearToeplitzCapacitance_one_one_eq_zero_zero hn b bt
  have h10 := nearToeplitzCapacitance_one_zero_eq_zero_one hn b bt
  ext r s
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  match r, s with
  | 0, 0 =>
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    calc nearToeplitzCapacitance n b bt 0 0 *
          ((nearToeplitzDelta n b bt)⁻¹ * nearToeplitzCapacitance n b bt 0 0) +
        nearToeplitzCapacitance n b bt 0 1 *
          ((nearToeplitzDelta n b bt)⁻¹ * -nearToeplitzCapacitance n b bt 0 1)
        = (nearToeplitzDelta n b bt)⁻¹ * nearToeplitzDelta n b bt := by rw [hdet]; ring
      _ = 1 := inv_mul_cancel₀ hDelta
  | 0, 1 => simp only [Fin.isValue, zero_ne_one, ↓reduceIte]; ring
  | 1, 0 => simp only [Fin.isValue, one_ne_zero, ↓reduceIte, h10, h11]; ring
  | 1, 1 =>
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, h10, h11]
    calc nearToeplitzCapacitance n b bt 0 1 *
          ((nearToeplitzDelta n b bt)⁻¹ * -nearToeplitzCapacitance n b bt 0 1) +
        nearToeplitzCapacitance n b bt 0 0 *
          ((nearToeplitzDelta n b bt)⁻¹ * nearToeplitzCapacitance n b bt 0 0)
        = (nearToeplitzDelta n b bt)⁻¹ * nearToeplitzDelta n b bt := by rw [hdet]; ring
      _ = 1 := inv_mul_cancel₀ hDelta

/-- Explicit `(i, j)`-entry formula for `(Matrix.nearToeplitzTridiag n b bt)⁻¹` in terms of the
entries of `(Matrix.toeplitzTridiag n b)⁻¹`, `Matrix.nearToeplitzCapacitance`, and
`Matrix.nearToeplitzDelta` (`2 ≤ n`). -/
theorem nearToeplitzTridiag_inv_apply_eq {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ}
    (hT : IsUnit (toeplitzTridiag n b)) (hTt : IsUnit (nearToeplitzTridiag n b bt))
    (i j : Fin n) :
    (nearToeplitzTridiag n b bt)⁻¹ i j =
      (toeplitzTridiag n b)⁻¹ i j -
        (bt - b) / nearToeplitzDelta n b bt *
          ((toeplitzTridiag n b)⁻¹ i ⟨0, by omega⟩ *
              (nearToeplitzCapacitance n b bt 0 0 *
                  (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ j -
                nearToeplitzCapacitance n b bt 0 1 *
                  (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ j) +
            (toeplitzTridiag n b)⁻¹ i ⟨n - 1, by omega⟩ *
              (-nearToeplitzCapacitance n b bt 0 1 *
                  (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ j +
                nearToeplitzCapacitance n b bt 0 0 *
                  (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ j)) := by
  have hDelta : nearToeplitzDelta n b bt ≠ 0 :=
    (isUnit_nearToeplitzTridiag_iff_delta_ne_zero hn hT).mp hTt
  have hprod :
      ((toeplitzTridiag n b)⁻¹ * cornerBasisMatrix n *
          (nearToeplitzCapacitance n b bt)⁻¹ * (cornerBasisMatrix n)ᵀ *
          (toeplitzTridiag n b)⁻¹) i j =
        (∑ c₂ : Fin 2, ∑ c₁ : Fin 2,
          (toeplitzTridiag n b)⁻¹ i (cornerIndex hn c₁) *
            (nearToeplitzCapacitance n b bt)⁻¹ c₁ c₂ *
            (toeplitzTridiag n b)⁻¹ (cornerIndex hn c₂) j) := by
    rw [Matrix.mul_assoc _ (cornerBasisMatrix n)ᵀ (toeplitzTridiag n b)⁻¹, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [transpose_cornerBasisMatrix_mul_apply hn, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c₁ _ ↦ by rw [mul_cornerBasisMatrix_apply hn]
  rw [nearToeplitzTridiag_inv_eq_woodbury hn hT hTt, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, hprod, nearToeplitzCapacitance_inv_eq hn hDelta]
  simp only [Fin.sum_univ_two, Fin.isValue, cornerIndex, Matrix.smul_apply, Matrix.of_apply,
    ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Trace formula for `(Matrix.nearToeplitzTridiag n b bt)⁻¹` in terms of the trace and corner
rows and columns of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem trace_nearToeplitzTridiag_inv_eq {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ}
    (hT : IsUnit (toeplitzTridiag n b)) (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    ((nearToeplitzTridiag n b bt)⁻¹).trace =
      ((toeplitzTridiag n b)⁻¹).trace -
        (bt - b) / nearToeplitzDelta n b bt *
          (nearToeplitzCapacitance n b bt 0 0 *
              ∑ i : Fin n,
                (((toeplitzTridiag n b)⁻¹ i ⟨0, by omega⟩) ^ 2 +
                  ((toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ i) ^ 2) -
            2 * nearToeplitzCapacitance n b bt 0 1 *
              ∑ i : Fin n,
                (toeplitzTridiag n b)⁻¹ i ⟨0, by omega⟩ *
                  (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ i) := by
  have hsymm := isSymm_toeplitzTridiag n b
  have hdiag : ∀ i : Fin n,
      (nearToeplitzTridiag n b bt)⁻¹ i i =
        (toeplitzTridiag n b)⁻¹ i i -
          (bt - b) / nearToeplitzDelta n b bt *
            (nearToeplitzCapacitance n b bt 0 0 *
                (((toeplitzTridiag n b)⁻¹ i ⟨0, by omega⟩) ^ 2 +
                  ((toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ i) ^ 2) -
              2 * nearToeplitzCapacitance n b bt 0 1 *
                ((toeplitzTridiag n b)⁻¹ i ⟨0, by omega⟩ *
                  (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ i)) := by
    intro i
    rw [nearToeplitzTridiag_inv_apply_eq hn hT hTt i i,
      IsSymm.inv_apply hsymm ⟨0, by omega⟩ i, IsSymm.inv_apply hsymm i ⟨n - 1, by omega⟩]; ring
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Formula for the `i`-th row sum of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` in terms of the
row sums and corner columns of `(Matrix.toeplitzTridiag n b)⁻¹` (`2 ≤ n`). -/
theorem sum_nearToeplitzTridiag_inv_row_eq {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ}
    (hT : IsUnit (toeplitzTridiag n b)) (hTt : IsUnit (nearToeplitzTridiag n b bt))
    (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j =
      (∑ j : Fin n, (toeplitzTridiag n b)⁻¹ i j) -
        (bt - b) /
            (nearToeplitzCapacitance n b bt 0 0 + nearToeplitzCapacitance n b bt 0 1) *
          ((toeplitzTridiag n b)⁻¹ i ⟨0, by omega⟩ +
            (toeplitzTridiag n b)⁻¹ i ⟨n - 1, by omega⟩) *
          ∑ j : Fin n, (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ j := by
  have hDelta : nearToeplitzDelta n b bt ≠ 0 :=
    (isUnit_nearToeplitzTridiag_iff_delta_ne_zero hn hT).mp hTt
  have hfac :
      nearToeplitzDelta n b bt =
        (nearToeplitzCapacitance n b bt 0 0 - nearToeplitzCapacitance n b bt 0 1) *
          (nearToeplitzCapacitance n b bt 0 0 + nearToeplitzCapacitance n b bt 0 1) := by
    rw [nearToeplitzDelta_eq_m00_sq_sub_m01_sq hn b bt]; ring
  have hsub_ne :
      nearToeplitzCapacitance n b bt 0 0 - nearToeplitzCapacitance n b bt 0 1 ≠ 0 :=
    left_ne_zero_of_mul (hfac ▸ hDelta)
  have hrow_eq :
      ∑ j : Fin n, (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ j =
        ∑ j : Fin n, (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ j := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j ↦ (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrev := toeplitzTridiag_inv_rev n b ⟨0, by omega⟩ (Fin.rev j)
    rw [rev_first_eq_last hn, Fin.rev_rev] at hrev; exact hrev.symm
  have hcancel :
      (bt - b) / nearToeplitzDelta n b bt *
          (nearToeplitzCapacitance n b bt 0 0 - nearToeplitzCapacitance n b bt 0 1) =
        (bt - b) /
          (nearToeplitzCapacitance n b bt 0 0 + nearToeplitzCapacitance n b bt 0 1) := by
    rw [hfac, div_mul_eq_div_div_swap, div_mul_cancel₀ _ hsub_ne]
  have hterm : ∀ j : Fin n,
      (nearToeplitzTridiag n b bt)⁻¹ i j =
        (toeplitzTridiag n b)⁻¹ i j -
          ((bt - b) / nearToeplitzDelta n b bt *
              ((toeplitzTridiag n b)⁻¹ i ⟨0, by omega⟩ * nearToeplitzCapacitance n b bt 0 0 -
                (toeplitzTridiag n b)⁻¹ i ⟨n - 1, by omega⟩ *
                  nearToeplitzCapacitance n b bt 0 1) *
              (toeplitzTridiag n b)⁻¹ ⟨0, by omega⟩ j +
            (bt - b) / nearToeplitzDelta n b bt *
              ((toeplitzTridiag n b)⁻¹ i ⟨n - 1, by omega⟩ * nearToeplitzCapacitance n b bt 0 0 -
                (toeplitzTridiag n b)⁻¹ i ⟨0, by omega⟩ *
                  nearToeplitzCapacitance n b bt 0 1) *
              (toeplitzTridiag n b)⁻¹ ⟨n - 1, by omega⟩ j) := by
    intro j; rw [nearToeplitzTridiag_inv_apply_eq hn hT hTt i j]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrow_eq]
  rw [← hcancel]; ring

/-! ### 5. Alternating-Sign Conjugation and `ℓ^∞` Operator Norm -/

/-- The `n × n` alternating-sign diagonal matrix `diag(1, -1, 1, -1, ...)` with `(i, i)`-entry
`(-1) ^ i.1`. -/
def tridiagSignDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ (-1 : ℝ) ^ i.1

/-- Definitional equation for `Matrix.tridiagSignDiag`. -/
theorem tridiagSignDiag_def (n : ℕ) :
    tridiagSignDiag n = Matrix.diagonal fun i : Fin n ↦ (-1 : ℝ) ^ i.1 := rfl

@[simp, grind =]
theorem tridiagSignDiag_apply (n : ℕ) (i j : Fin n) :
    tridiagSignDiag n i j = if i = j then (-1 : ℝ) ^ i.1 else 0 :=
  diagonal_apply _ i j

@[simp, grind =]
theorem tridiagSignDiag_mul_self (n : ℕ) :
    tridiagSignDiag n * tridiagSignDiag n = 1 := by
  rw [tridiagSignDiag_def, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin n) (α := ℝ) with i
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma tridiagSignDiag_conj_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (tridiagSignDiag n * A * tridiagSignDiag n) i j = (-1 : ℝ) ^ (i.1 + j.1) * A i j := by
  rw [Matrix.mul_apply]
  simp only [tridiagSignDiag_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.mul_apply, ite_mul, zero_mul, Finset.sum_ite_eq]
  rw [pow_add]; ring

/-- Alternating-sign diagonal conjugation identity relating `Matrix.nearToeplitzTridiag n b bt`
to `-Matrix.nearToeplitzTridiag n (-b) (-bt)`. -/
theorem nearToeplitzTridiag_eq_neg_conj (n : ℕ) (b bt : ℝ) :
    nearToeplitzTridiag n b bt =
      -(tridiagSignDiag n * nearToeplitzTridiag n (-b) (-bt) * tridiagSignDiag n) := by
  ext i j
  rw [Matrix.neg_apply, tridiagSignDiag_conj_apply, nearToeplitzTridiag_apply,
    nearToeplitzTridiag_apply]
  by_cases hij : i = j
  · subst hij
    have hpow : (-1 : ℝ) ^ (i.1 + i.1) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [ite_eq_left rfl, ite_eq_left rfl, hpow, one_mul]
    by_cases hc : i.1 = 0 ∨ i.1 + 1 = n
    · rw [ite_eq_left hc, ite_eq_left hc]; ring
    · rw [ite_eq_right hc, ite_eq_right hc]; ring
  · rw [ite_eq_right hij, ite_eq_right hij]
    by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · have hpow : (-1 : ℝ) ^ (i.1 + j.1) = -1 := by
        rcases hadj with h1 | h2
        · have hsum : i.1 + j.1 = 2 * i.1 + 1 := by omega
          rw [hsum, pow_add, pow_mul]; norm_num
        · have hsum : i.1 + j.1 = 2 * j.1 + 1 := by omega
          rw [hsum, pow_add, pow_mul]; norm_num
      rw [ite_eq_left hadj, hpow]; ring
    · rw [ite_eq_right hadj]; ring

/-- Alternating-sign diagonal conjugation identity relating `Matrix.toeplitzTridiag n b` to
`-Matrix.toeplitzTridiag n (-b)`. -/
theorem toeplitzTridiag_eq_neg_conj (n : ℕ) (b : ℝ) :
    toeplitzTridiag n b = -(tridiagSignDiag n * toeplitzTridiag n (-b) * tridiagSignDiag n) := by
  simpa only [nearToeplitzTridiag_self] using nearToeplitzTridiag_eq_neg_conj n b b

private lemma isUnit_tridiagSignDiag (n : ℕ) : IsUnit (tridiagSignDiag n) :=
  ⟨⟨tridiagSignDiag n, tridiagSignDiag n, tridiagSignDiag_mul_self n,
    tridiagSignDiag_mul_self n⟩, rfl⟩

/-- `Matrix.nearToeplitzTridiag n b bt` is invertible if and only if
`Matrix.nearToeplitzTridiag n (-b) (-bt)` is invertible. -/
theorem isUnit_nearToeplitzTridiag_neg_iff (n : ℕ) (b bt : ℝ) :
    IsUnit (nearToeplitzTridiag n b bt) ↔ IsUnit (nearToeplitzTridiag n (-b) (-bt)) := by
  have haux : ∀ x y : ℝ,
      IsUnit (nearToeplitzTridiag n (-x) (-y)) → IsUnit (nearToeplitzTridiag n x y) := by
    intro x y h
    rw [nearToeplitzTridiag_eq_neg_conj, IsUnit.neg_iff]
    exact ((isUnit_tridiagSignDiag n).mul h).mul (isUnit_tridiagSignDiag n)
  refine ⟨fun h ↦ ?_, haux b bt⟩
  have h' : IsUnit (nearToeplitzTridiag n (- -b) (- -bt)) := by simpa only [neg_neg] using h
  exact haux (-b) (-bt) h'

/-- `Matrix.toeplitzTridiag n b` is invertible if and only if `Matrix.toeplitzTridiag n (-b)` is
invertible. -/
theorem isUnit_toeplitzTridiag_neg_iff (n : ℕ) (b : ℝ) :
    IsUnit (toeplitzTridiag n b) ↔ IsUnit (toeplitzTridiag n (-b)) := by
  simpa only [nearToeplitzTridiag_self] using isUnit_nearToeplitzTridiag_neg_iff n b b

private lemma nearToeplitzTridiag_inv_eq_neg_conj (n : ℕ) (b bt : ℝ) :
    (nearToeplitzTridiag n b bt)⁻¹ =
      -(tridiagSignDiag n * (nearToeplitzTridiag n (-b) (-bt))⁻¹ * tridiagSignDiag n) := by
  by_cases hU : IsUnit (nearToeplitzTridiag n (-b) (-bt))
  · apply inv_eq_right_inv
    have hdet : IsUnit (nearToeplitzTridiag n (-b) (-bt)).det :=
      (isUnit_iff_isUnit_det _).mp hU
    rw [nearToeplitzTridiag_eq_neg_conj n b bt, neg_mul_neg]
    calc (tridiagSignDiag n * nearToeplitzTridiag n (-b) (-bt) * tridiagSignDiag n) *
          (tridiagSignDiag n * (nearToeplitzTridiag n (-b) (-bt))⁻¹ * tridiagSignDiag n)
        = tridiagSignDiag n * nearToeplitzTridiag n (-b) (-bt) *
            (tridiagSignDiag n * tridiagSignDiag n) *
            (nearToeplitzTridiag n (-b) (-bt))⁻¹ * tridiagSignDiag n := by
          simp only [Matrix.mul_assoc]
      _ = tridiagSignDiag n *
            (nearToeplitzTridiag n (-b) (-bt) * (nearToeplitzTridiag n (-b) (-bt))⁻¹) *
            tridiagSignDiag n := by
          rw [tridiagSignDiag_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one, tridiagSignDiag_mul_self]
  · have hU' : ¬ IsUnit (nearToeplitzTridiag n b bt) := by
      rwa [isUnit_nearToeplitzTridiag_neg_iff]
    rw [nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hU'),
      nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hU),
      Matrix.mul_zero, Matrix.zero_mul, neg_zero]

/-- Entrywise alternating-sign relation between `(Matrix.nearToeplitzTridiag n b bt)⁻¹` and
`(Matrix.nearToeplitzTridiag n (-b) (-bt))⁻¹`. -/
theorem nearToeplitzTridiag_inv_apply_neg (n : ℕ) (b bt : ℝ) (i j : Fin n) :
    (nearToeplitzTridiag n b bt)⁻¹ i j =
      -((-1 : ℝ) ^ (i.1 + j.1) * (nearToeplitzTridiag n (-b) (-bt))⁻¹ i j) := by
  rw [nearToeplitzTridiag_inv_eq_neg_conj, Matrix.neg_apply, tridiagSignDiag_conj_apply]

/-- Lower-triangular (`j ≤ i`) alternating-sign relation between
`(Matrix.nearToeplitzTridiag n b bt)⁻¹` and `(Matrix.nearToeplitzTridiag n (-b) (-bt))⁻¹`. -/
theorem nearToeplitzTridiag_inv_apply_neg_of_le (n : ℕ) (b bt : ℝ) {i j : Fin n} (hji : j ≤ i) :
    (nearToeplitzTridiag n b bt)⁻¹ i j =
      (-1 : ℝ) ^ (i.1 - j.1 + 1) * (nearToeplitzTridiag n (-b) (-bt))⁻¹ i j := by
  have hjle : j.1 ≤ i.1 := hji
  have hexp : i.1 + j.1 + 1 = (i.1 - j.1 + 1) + 2 * j.1 := by omega
  have hpow : -((-1 : ℝ) ^ (i.1 + j.1)) = (-1 : ℝ) ^ (i.1 - j.1 + 1) := by
    calc -((-1 : ℝ) ^ (i.1 + j.1))
        = (-1 : ℝ) ^ (i.1 + j.1 + 1) := by rw [pow_succ]; ring
      _ = (-1 : ℝ) ^ ((i.1 - j.1 + 1) + 2 * j.1) := by rw [hexp]
      _ = (-1 : ℝ) ^ (i.1 - j.1 + 1) * ((-1 : ℝ) ^ 2) ^ j.1 := by rw [pow_add, pow_mul]
      _ = (-1 : ℝ) ^ (i.1 - j.1 + 1) := by norm_num
  rw [nearToeplitzTridiag_inv_apply_neg, ← neg_mul, hpow]

/-- Negating `(b, bt)` negates the trace of `(Matrix.nearToeplitzTridiag n b bt)⁻¹`. -/
theorem trace_nearToeplitzTridiag_inv_neg (n : ℕ) (b bt : ℝ) :
    ((nearToeplitzTridiag n b bt)⁻¹).trace = -((nearToeplitzTridiag n (-b) (-bt))⁻¹).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nearToeplitzTridiag_inv_apply_neg]
  have hpow : (-1 : ℝ) ^ (i.1 + i.1) = 1 := by rw [← two_mul, pow_mul]; norm_num
  rw [hpow, one_mul]

/-- Characterization of upper bounds `‖A‖ ≤ C` (`0 ≤ C`) for the induced `ℓ^∞` matrix operator
norm in terms of absolute row sums. -/
theorem linfty_opNorm_le_iff_of_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {C : ℝ}
    (hC : 0 ≤ C) :
    ‖A‖ ≤ C ↔ ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ C := by
  rw [linfty_opNorm_def]
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  have hCeq : (Cnn : ℝ) = C := rfl
  rw [← hCeq, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i))
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, hCeq] using hi
  · rw [← NNReal.coe_le_coe]
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, hCeq] using h i

/-- Negating `(b, bt)` preserves the induced `ℓ^∞` operator norm of
`(Matrix.nearToeplitzTridiag n b bt)⁻¹`. -/
theorem linfty_opNorm_nearToeplitzTridiag_inv_neg (n : ℕ) (b bt : ℝ) :
    ‖(nearToeplitzTridiag n b bt)⁻¹‖ = ‖(nearToeplitzTridiag n (-b) (-bt))⁻¹‖ := by
  have hrow :
      (fun i : Fin n ↦ ∑ j : Fin n, ‖(nearToeplitzTridiag n b bt)⁻¹ i j‖₊) =
        fun i : Fin n ↦ ∑ j : Fin n, ‖(nearToeplitzTridiag n (-b) (-bt))⁻¹ i j‖₊ := by
    funext i
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs,
      nearToeplitzTridiag_inv_apply_neg]
    simp only [abs_neg, abs_mul, abs_pow, abs_one, one_pow, one_mul]
  rw [linfty_opNorm_def, linfty_opNorm_def, hrow]

/-! ### 6. Positive Definiteness for `b > 2`, `bt ≥ 1`, `n ≥ 3` -/

private def diffIncidenceMatrix {n : ℕ} (hn : 2 ≤ n) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun k j ↦
    (if j = ⟨k.1 + 1, by omega⟩ then (1 : ℝ) else 0) -
      (if j = ⟨k.1, by omega⟩ then (1 : ℝ) else 0)

private lemma diffIncidenceMatrix_mulVec {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (k : Fin (n - 1)) :
    (diffIncidenceMatrix hn *ᵥ x) k = x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩ := by
  simp [diffIncidenceMatrix, mulVec, dotProduct, sub_mul, ite_mul]

private lemma sum_fin_indicator_eq {m : ℕ} (P : ℕ → Prop) [DecidablePred P] (Q : Prop)
    [Decidable Q] (k₀ : ℕ) (hk₀ : Q → k₀ < m)
    (hpos : Q → ∀ r < m, P r ↔ r = k₀) (hneg : ¬ Q → ∀ r < m, ¬ P r) :
    (∑ k : Fin m, if P k.1 then (1 : ℝ) else 0) = if Q then 1 else 0 := by
  split_ifs with hQ
  · rw [Finset.sum_eq_single ⟨k₀, hk₀ hQ⟩]
    · exact ite_eq_left ((hpos hQ k₀ (hk₀ hQ)).mpr rfl)
    · intro k _ hk
      exact ite_eq_right fun hp ↦ hk (Fin.ext ((hpos hQ k.1 k.isLt).mp hp))
    · simp
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hneg hQ k.1 k.isLt)

private lemma transpose_diffIncidenceMatrix_mul_self {n : ℕ} (hn : 2 ≤ n) :
    (diffIncidenceMatrix hn)ᵀ * diffIncidenceMatrix hn = nearToeplitzTridiag n 2 1 := by
  ext i j
  rw [Matrix.mul_apply, nearToeplitzTridiag_apply]
  have h1 : ∀ k : Fin (n - 1),
      (diffIncidenceMatrix hn)ᵀ i k * diffIncidenceMatrix hn k j =
        (if k.1 + 1 = i.1 ∧ k.1 + 1 = j.1 then (1 : ℝ) else 0) -
        (if k.1 + 1 = i.1 ∧ k.1 = j.1 then (1 : ℝ) else 0) -
        (if k.1 = i.1 ∧ k.1 + 1 = j.1 then (1 : ℝ) else 0) +
        (if k.1 = i.1 ∧ k.1 = j.1 then (1 : ℝ) else 0) := by
    intro k
    have hi1 : (i = ⟨k.1 + 1, by omega⟩) ↔ k.1 + 1 = i.1 :=
      ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩
    have hi0 : (i = ⟨k.1, by omega⟩) ↔ k.1 = i.1 :=
      ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩
    have hj1 : (j = ⟨k.1 + 1, by omega⟩) ↔ k.1 + 1 = j.1 :=
      ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩
    have hj0 : (j = ⟨k.1, by omega⟩) ↔ k.1 = j.1 :=
      ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩
    have hprod :
        ∀ (P₁ P₀ Q₁ Q₀ : Prop) [Decidable P₁] [Decidable P₀] [Decidable Q₁] [Decidable Q₀],
          ((if P₁ then (1 : ℝ) else 0) - (if P₀ then 1 else 0)) *
            ((if Q₁ then 1 else 0) - (if Q₀ then 1 else 0)) =
          (if P₁ ∧ Q₁ then 1 else 0) - (if P₁ ∧ Q₀ then 1 else 0) -
            (if P₀ ∧ Q₁ then 1 else 0) + (if P₀ ∧ Q₀ then 1 else 0) := by
      intro P₁ P₀ Q₁ Q₀ _ _ _ _
      by_cases p1 : P₁ <;> by_cases p0 : P₀ <;> by_cases q1 : Q₁ <;> by_cases q0 : Q₀ <;>
        simp [p1, p0, q1, q0]
    simp only [Matrix.transpose_apply, diffIncidenceMatrix, Matrix.of_apply, hi1, hi0, hj1, hj0]
    exact hprod _ _ _ _
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 := sum_fin_indicator_eq (m := n - 1) (fun r ↦ r + 1 = i.1 ∧ r + 1 = j.1)
    (i = j ∧ 0 < i.1) (i.1 - 1) (fun ⟨_, hi⟩ ↦ by omega)
    (fun ⟨hij, hi⟩ r _ ↦ by subst hij; omega)
    (fun h r _ ⟨hri, hrj⟩ ↦ h ⟨Fin.ext (by omega), by omega⟩)
  have s2 := sum_fin_indicator_eq (m := n - 1) (fun r ↦ r + 1 = i.1 ∧ r = j.1)
    (j.1 + 1 = i.1) j.1 (fun _ ↦ by omega) (fun h r _ ↦ by omega) (fun h r _ ↦ by omega)
  have s3 := sum_fin_indicator_eq (m := n - 1) (fun r ↦ r = i.1 ∧ r + 1 = j.1)
    (i.1 + 1 = j.1) i.1 (fun _ ↦ by omega) (fun h r _ ↦ by omega) (fun h r _ ↦ by omega)
  have s4 := sum_fin_indicator_eq (m := n - 1) (fun r ↦ r = i.1 ∧ r = j.1)
    (i = j ∧ i.1 + 1 < n) i.1 (fun ⟨_, hi⟩ ↦ by omega)
    (fun ⟨hij, _⟩ r _ ↦ by subst hij; omega)
    (fun h r hr ⟨hri, hrj⟩ ↦ h ⟨Fin.ext (by omega), by omega⟩)
  rw [s1, s2, s3, s4]
  by_cases hij : i = j
  · subst hij
    have hnot1 : ¬ (i.1 + 1 = i.1) := by omega
    rw [ite_eq_left rfl, ite_eq_right hnot1]
    by_cases hi0 : i.1 = 0
    · have hipos : ¬ (i = i ∧ 0 < i.1) := by omega
      have hilt : i = i ∧ i.1 + 1 < n := ⟨rfl, by omega⟩
      rw [ite_eq_left (Or.inl hi0), ite_eq_right hipos, ite_eq_left hilt]; ring
    · by_cases hin : i.1 + 1 = n
      · have hipos : i = i ∧ 0 < i.1 := ⟨rfl, by omega⟩
        have hilt : ¬ (i = i ∧ i.1 + 1 < n) := by omega
        rw [ite_eq_left (Or.inr hin), ite_eq_left hipos, ite_eq_right hilt]; ring
      · have hneither : ¬ (i.1 = 0 ∨ i.1 + 1 = n) := by tauto
        have hipos : i = i ∧ 0 < i.1 := ⟨rfl, by omega⟩
        have hilt : i = i ∧ i.1 + 1 < n := ⟨rfl, by omega⟩
        rw [ite_eq_right hneither, ite_eq_left hipos, ite_eq_left hilt]; ring
  · have hnot_i : ¬ (i = j ∧ 0 < i.1) := fun h ↦ hij h.1
    have hnot_n : ¬ (i = j ∧ i.1 + 1 < n) := fun h ↦ hij h.1
    rw [ite_eq_right hij, ite_eq_right hnot_i, ite_eq_right hnot_n]
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : ¬ (j.1 + 1 = i.1) := by omega
      rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2]; ring
    · by_cases h2 : j.1 + 1 = i.1
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2]; ring
      · have hneither : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by tauto
        rw [ite_eq_right hneither, ite_eq_right h1, ite_eq_right h2]; ring

/-- Sum-of-squared-first-differences identity for the quadratic form of
`Matrix.nearToeplitzTridiag n 2 1` (`2 ≤ n`). -/
theorem dotProduct_nearToeplitzTridiag_two_one_mulVec {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    star x ⬝ᵥ (nearToeplitzTridiag n 2 1 *ᵥ x) =
      ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 := by
  rw [← transpose_diffIncidenceMatrix_mul_self hn, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, star_trivial]
  simp_rw [dotProduct, diffIncidenceMatrix_mulVec hn, sq]

/-- For `3 ≤ n`, `2 < b`, and `1 ≤ bt`, the symmetric near-Toeplitz tridiagonal matrix
`Matrix.nearToeplitzTridiag n b bt` is positive definite. -/
theorem posDef_nearToeplitzTridiag {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt : 1 ≤ bt) :
    (nearToeplitzTridiag n b bt).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_nearToeplitzTridiag n b bt), fun x hx ↦ ?_⟩
  let d : Fin n → ℝ := fun i ↦ if i.1 = 0 ∨ i.1 + 1 = n then bt - 1 else b - 2
  have hdecomp : nearToeplitzTridiag n b bt = nearToeplitzTridiag n 2 1 + diagonal d := by
    ext i j; simp only [nearToeplitzTridiag_apply, Matrix.add_apply, diagonal_apply, d]
    split_ifs <;> ring
  have hd_nonneg : ∀ i : Fin n, 0 ≤ d i := fun i ↦ by simp only [d]; split_ifs <;> linarith
  have hquad :
      star x ⬝ᵥ (nearToeplitzTridiag n b bt *ᵥ x) =
        (∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2) +
          ∑ i : Fin n, d i * (x i) ^ 2 := by
    rw [hdecomp, add_mulVec, dotProduct_add,
      dotProduct_nearToeplitzTridiag_two_one_mulVec (by omega) x]
    congr 1; simp only [star_trivial, dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum1_nonneg :
      0 ≤ ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum2_nonneg : 0 ≤ ∑ i : Fin n, d i * (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd_nonneg i) (sq_nonneg _)
  rw [hquad]
  refine lt_of_le_of_ne (add_nonneg hsum1_nonneg hsum2_nonneg) fun hzero ↦ hx ?_
  have hzero1 :
      ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 = 0 := by linarith
  have hzero2 : ∑ i : Fin n, d i * (x i) ^ 2 = 0 := by linarith
  have hstep : ∀ k : Fin (n - 1), x ⟨k.1 + 1, by omega⟩ = x ⟨k.1, by omega⟩ := fun k ↦
    sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hzero1 k (Finset.mem_univ k)
  have hmid : x ⟨1, by omega⟩ = 0 := by
    have hm0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hd_nonneg i) (sq_nonneg _))).mp
        hzero2 ⟨1, by omega⟩ (Finset.mem_univ _)
    have hd1 : d ⟨1, by omega⟩ = b - 2 := by
      change (if 1 = 0 ∨ 1 + 1 = n then bt - 1 else b - 2) = b - 2; rw [ite_eq_right (by omega)]
    rw [hd1] at hm0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hm0).resolve_left (by linarith))
  have hx0 : x ⟨0, by omega⟩ = 0 := by simpa using (hstep ⟨0, by omega⟩).symm.trans hmid
  have hall : ∀ m : ℕ, (hm : m < n) → x ⟨m, hm⟩ = 0 := by
    intro m; induction m with
    | zero => exact fun _ ↦ hx0
    | succ m ih => exact fun hm ↦ (hstep ⟨m, by omega⟩).trans (ih (by omega))
  ext j; exact hall j.1 j.isLt

/-- For any `n : ℕ` and `2 < b`, the symmetric Toeplitz tridiagonal matrix
`Matrix.toeplitzTridiag n b` is positive definite. -/
theorem posDef_toeplitzTridiag (n : ℕ) {b : ℝ} (hb : 2 < b) :
    (toeplitzTridiag n b).PosDef := by
  rcases n with _ | _ | _ | m
  · rw [posDef_iff_dotProduct_mulVec]
    exact ⟨isHermitian_iff_isSymm.mpr (isSymm_toeplitzTridiag 0 b),
      fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr (isSymm_toeplitzTridiag 1 b), fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by match i with | 0 => exact h0)
    have hq : star x ⬝ᵥ (toeplitzTridiag 1 b *ᵥ x) = b * (x 0) ^ 2 := by
      simp [dotProduct, mulVec]; ring
    rw [hq]; have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0; nlinarith
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr (isSymm_toeplitzTridiag 2 b), fun x hx ↦ ?_⟩
    have hq :
        star x ⬝ᵥ (toeplitzTridiag 2 b *ᵥ x) =
          (x 1 - x 0) ^ 2 + (b - 1) * ((x 0) ^ 2 + (x 1) ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hsum_pos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
      by_contra hle
      have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      have h1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      exact hx (funext fun i ↦ by match i with | 0 => exact h0 | 1 => exact h1)
    rw [hq]; nlinarith [sq_nonneg (x 1 - x 0)]
  · rw [← nearToeplitzTridiag_self]
    exact posDef_nearToeplitzTridiag (by omega) hb (by linarith)

/-- For `3 ≤ n`, `2 < b`, and `1 ≤ bt`, `Matrix.nearToeplitzTridiag n b bt` is invertible. -/
theorem isUnit_nearToeplitzTridiag_of_one_le {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hbt : 1 ≤ bt) :
    IsUnit (nearToeplitzTridiag n b bt) :=
  (posDef_nearToeplitzTridiag hn hb hbt).isUnit

/-- For `3 ≤ n`, `b < -2`, and `bt ≤ -1`, `Matrix.nearToeplitzTridiag n b bt` is invertible. -/
theorem isUnit_nearToeplitzTridiag_of_le_neg_one {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : b < -2) (hbt : bt ≤ -1) :
    IsUnit (nearToeplitzTridiag n b bt) := by
  rw [isUnit_nearToeplitzTridiag_neg_iff]
  exact isUnit_nearToeplitzTridiag_of_one_le hn (by linarith) (by linarith)

/-- For any `n : ℕ` and `2 < b`, `Matrix.toeplitzTridiag n b` is invertible. -/
theorem isUnit_toeplitzTridiag_of_two_lt (n : ℕ) {b : ℝ} (hb : 2 < b) :
    IsUnit (toeplitzTridiag n b) :=
  (posDef_toeplitzTridiag n hb).isUnit

/-- For any `n : ℕ` and `b < -2`, `Matrix.toeplitzTridiag n b` is invertible. -/
theorem isUnit_toeplitzTridiag_of_lt_neg_two (n : ℕ) {b : ℝ} (hb : b < -2) :
    IsUnit (toeplitzTridiag n b) := by
  rw [isUnit_toeplitzTridiag_neg_iff]
  exact isUnit_toeplitzTridiag_of_two_lt n (by linarith)

end Papers.arxiv_2406_01035
