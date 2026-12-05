module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samantha J. Brozak, Sophia Peralta, Tin
   Phan, John D. Nagy, Yang Kuang, "Dynamics of an LPAA model for Tribolium Growth: Insights
   into Population Chaos", arXiv:2411.14603, https://arxiv.org/abs/2411.14603, DOI:
   https://doi.org/10.1137/24M1633881. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2411_14603.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Local Stability, Perron–Frobenius Thresholds, and Finite-Time Lyapunov Exponents for LPAA

This module formalizes the inherent projection matrix, Perron–Frobenius spectral analysis,
extinction steady-state stability and supercritical instability, positive steady-state local
asymptotic stability, and trajectory Jacobian cocycle / rescaled finite-time Lyapunov exponent
theory from Sections 5, 6, and 8 of Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy,
and Yang Kuang, *Dynamics of an LPAA model for Tribolium growth: Insights into population chaos*
(`main.tex`).

1. **LPAA cycle-sparsity irreducibility and primitivity**: any $4 \times 4$ entrywise nonnegative
   real matrix with strictly positive cycle entries `(0, 3)`, `(1, 0)`, `(2, 1)`, and `(3, 2)` is
   irreducible (`Papers.arxiv_2411_14603.isIrreducible_of_lpaaCycle`), and if `(3, 3)` is also
   strictly positive then its sixth power is entrywise strictly positive
   (`Papers.arxiv_2411_14603.pow_six_pos_of_lpaaCycle`) and the matrix is primitive
   (`Papers.arxiv_2411_14603.isPrimitive_of_lpaaCycle`).
2. **Inherent projection matrix, Perron–Frobenius properties, and $R_0$ trichotomy**: the inherent
   projection matrix `Papers.arxiv_2411_14603.lpaaInherentMatrix`, its sixth-power positivity,
   primitivity, and irreducibility, positivity and algebraic simplicity of its Perron root,
   existence and positive-scalar uniqueness of strictly positive right and left Perron
   eigenvectors, strict spectral dominance over all other complex eigenvalues, the exact
   characteristic relation $r^4 - (1 - \mu_a) r^3 = \mu_a R_0$, and the equivalences
   $r < 1 \iff R_0 < 1$, $r = 1 \iff R_0 = 1$, $1 < r \iff 1 < R_0$, and Schur stability
   $\iff R_0 < 1$.
3. **LPAA Jacobian, Fréchet differentiability, and extinction stability / instability**: the
   state-dependent Jacobian `Papers.arxiv_2411_14603.lpaaJacobian`, Fréchet differentiability of
   `lpaaStep` (`Papers.arxiv_2411_14603.hasFDerivAt_lpaaStep`), local asymptotic stability on
   `Fin 4 → ℝ` and global asymptotic stability on $\mathbb{R}_+^4$ of `lpaaExtinctionState` when
   $R_0 < 1$, and Lyapunov instability both relative to $\mathbb{R}_+^4$ and unconditionally when
   $1 < R_0$.
4. **Local asymptotic stability of the positive steady state**: evaluation identities for
   `lpaaJacobian` at `lpaaPositiveState`, strict subinvariance $J(E^*) E^* \le E^*$, the cannibalism
   stability threshold `Papers.arxiv_2411_14603.lpaaLocalStabilityBound`, sixth-power positivity and
   Schur stability of $J(E^*)$, local asymptotic stability of `lpaaPositiveState` when
   $1 < R_0 < \mathrm{lpaaLocalStabilityBound}(\mu_a, c_1, c_2)$ ($c_1, c_2 > 0$), and the $c_2 = 0$
   specialization when $1 < R_0 < e$.
5. **Trajectory Jacobian cocycle and rescaled finite-time Lyapunov exponents**: the $n$-step
   cocycle `Papers.arxiv_2411_14603.lpaaJacobianCocycle` governing the Fréchet derivative of
   `(lpaaStep ...)^[n]`, Dennis et al.'s sequential Frobenius-norm rescaling
   (`Papers.arxiv_2411_14603.rescaledMatrixProduct`, `Papers.arxiv_2411_14603.rescaledNormFactor`),
   exact logarithmic telescoping $(1 / t) \sum_{k < t} \ln s_k = (1 / t) \ln \|J_{t-1} \cdots
   J_0\|$,
   and uniform strictly negative finite-time Lyapunov exponent upper bounds at Schur-stable
   equilibria.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2411_14603`.

- **LPAA 4-cycle sparsity helpers**: `isIrreducible_of_lpaaCycle`, `pow_six_pos_of_lpaaCycle`,
  `isPrimitive_of_lpaaCycle`.
- **Inherent projection matrix & Perron–Frobenius theory**: `lpaaInherentMatrix`,
  `lpaaProjMatrix_at_zero`, `lpaaInherentMatrix_nonneg`, `isIrreducible_lpaaInherentMatrix`,
  `pow_six_lpaaInherentMatrix_pos`, `isPrimitive_lpaaInherentMatrix`,
  `perronRoot_lpaaInherentMatrix_pos`, `rootMultiplicity_perronRoot_lpaaInherentMatrix`,
  `exists_pos_right_left_eigenvectors_lpaaInherentMatrix`,
  `exists_pos_smul_of_right_eigenvector_lpaaInherentMatrix`,
  `exists_pos_smul_of_left_eigenvector_lpaaInherentMatrix`,
  `norm_lt_perronRoot_lpaaInherentMatrix_of_mem_spectrum`,
  `perronRoot_lpaaInherentMatrix_pow_four_sub`, `perronRoot_lpaaInherentMatrix_lt_one_iff`,
  `perronRoot_lpaaInherentMatrix_eq_one_iff`, `one_lt_perronRoot_lpaaInherentMatrix_iff`,
  `isSchurStable_lpaaInherentMatrix_iff`.
- **LPAA Jacobian, Fréchet derivative & extinction stability**: `lpaaJacobian`,
  `continuous_lpaaJacobian`, `lpaaJacobian_zero`, `lpaaJacobian_lpaaExtinctionState`,
  `hasFDerivAt_lpaaStep`, `differentiableAt_lpaaStep`, `differentiable_lpaaStep`,
  `fderiv_lpaaStep`, `isDiscreteLocallyAsymptoticallyStable_lpaaExtinctionState`,
  `isDiscreteGloballyAsymptoticallyStableIn_lpaaExtinctionState`,
  `not_isDiscreteLyapunovStableIn_lpaaExtinctionState`,
  `not_isDiscreteLyapunovStable_lpaaExtinctionState`.
- **Positive steady-state Jacobian & local stability**:
  `lpaaJacobian_lpaaPositiveState_zero_three`, `lpaaJacobian_lpaaPositiveState_three_two`,
  `lpaaJacobian_lpaaPositiveState_three_three`,
  `lpaaJacobian_lpaaPositiveState_mulVec_zero`..`three`, `lpaaLocalStabilityBound`,
  `lpaaPositiveMature_lt_one_div_iff`, `lpaaPositiveMature_lt_one_sub_div_iff`,
  `lt_lpaaLocalStabilityBound_iff`, `lt_one_of_lt_lpaaLocalStabilityBound`,
  `pow_six_lpaaJacobian_lpaaPositiveState_pos`, `isPrimitive_lpaaJacobian_lpaaPositiveState`,
  `isIrreducible_lpaaJacobian_lpaaPositiveState`,
  `perronRoot_lpaaJacobian_lpaaPositiveState_lt_one`,
  `isSchurStable_lpaaJacobian_lpaaPositiveState`,
  `isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState`,
  `isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState_c₂_zero`.
- **Trajectory Jacobian cocycle, Lyapunov exponents & witnesses**: `lpaaJacobianCocycle`,
  `lpaaJacobianCocycle_of_isFixedPt`, `hasFDerivAt_iterate_lpaaStep`,
  `prod_reverse_range_lpaaJacobian_eq_cocycle`, `rescaledMatrixProduct`, `rescaledNormFactor`,
  `prod_reverse_range_smul_inv_eq_rescaledMatrixProduct`,
  `prod_reverse_range_eq_prod_smul_rescaledMatrixProduct`, `prod_rescaledNormFactor_eq_norm_prod`,
  `sum_log_rescaledNormFactor`, `one_div_mul_sum_log_rescaledNormFactor`,
  `one_div_mul_sum_log_rescaledNormFactor_lpaaStep`,
  `exists_neg_lyapunov_bound_of_isFixedPt_of_isSchurStable`,
  `lpaaJacobianCocycle_lpaaPositiveState_ne_zero`, `exists_neg_lyapunov_bound_lpaaPositiveState`,
  `witness_perronFrobenius_lpaaInherentMatrix`, `witness_subcritical_lpaaExtinctionState`,
  `witness_supercritical_lpaaPositiveState`.

## Source correspondence

Corresponds to `arXiv:2411.14603v1` (`main.tex`):

- Section 5, inherent projection matrix and Theorem 5.2 (Perron–Frobenius): general-$n$ theory
  from `TauCeti.LinearAlgebra.Matrix.PerronFrobenius` instantiated onto `lpaaInherentMatrix` via
  `pow_six_lpaaInherentMatrix_pos`, `isPrimitive_lpaaInherentMatrix`,
  `exists_pos_right_left_eigenvectors_lpaaInherentMatrix`,
  `norm_lt_perronRoot_lpaaInherentMatrix_of_mem_spectrum`,
  `perronRoot_lpaaInherentMatrix_lt_one_iff`, `isSchurStable_lpaaInherentMatrix_iff`, and
  `witness_perronFrobenius_lpaaInherentMatrix`.
- Section 5, Theorem 5.1 (stability and instability of $E^0$):
  `isDiscreteLocallyAsymptoticallyStable_lpaaExtinctionState`,
  `isDiscreteGloballyAsymptoticallyStableIn_lpaaExtinctionState`,
  `not_isDiscreteLyapunovStableIn_lpaaExtinctionState`,
  `not_isDiscreteLyapunovStable_lpaaExtinctionState`.
- Section 6, Theorem 6.1 (local asymptotic stability of $E^*$, plus $c_2 = 0$): `lpaaJacobian`,
  `hasFDerivAt_lpaaStep`, `lpaaLocalStabilityBound`, `pow_six_lpaaJacobian_lpaaPositiveState_pos`,
  `perronRoot_lpaaJacobian_lpaaPositiveState_lt_one`,
  `isSchurStable_lpaaJacobian_lpaaPositiveState`,
  `isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState`,
  `isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState_c₂_zero`.
- Section 8 (trajectory Jacobian cocycle & Dennis et al. rescaled Lyapunov exponents):
  `lpaaJacobianCocycle`, `hasFDerivAt_iterate_lpaaStep`, `rescaledMatrixProduct`,
  `rescaledNormFactor`, `one_div_mul_sum_log_rescaledNormFactor_lpaaStep`,
  `exists_neg_lyapunov_bound_of_isFixedPt_of_isSchurStable`,
  `exists_neg_lyapunov_bound_lpaaPositiveState`.
-/

@[expose] public section

open Dynamics Filter Function Matrix Set
open scoped Topology Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2411_14603

/-! ### 1. Irreducibility and Primitivity of the LPAA 4-Cycle Sparsity Pattern -/

section SparsityPattern

/-- Any entrywise nonnegative $4 \times 4$ real matrix with strictly positive cycle entries at
`(0, 3)`, `(1, 0)`, `(2, 1)`, and `(3, 2)` is irreducible, since $0 \to 3 \to 2 \to 1 \to 0$ forms
a spanning directed 4-cycle. -/
theorem isIrreducible_of_lpaaCycle {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hnonneg : ∀ i j, 0 ≤ M i j)
    (h03 : 0 < M 0 3) (h10 : 0 < M 1 0) (h21 : 0 < M 2 1) (h32 : 0 < M 3 2) :
    M.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnonneg]
  have e03 : Matrix.HasAccess M 0 3 := Matrix.hasAccess_of_pos h03
  have e10 : Matrix.HasAccess M 1 0 := Matrix.hasAccess_of_pos h10
  have e21 : Matrix.HasAccess M 2 1 := Matrix.hasAccess_of_pos h21
  have e32 : Matrix.HasAccess M 3 2 := Matrix.hasAccess_of_pos h32
  have e13 : Matrix.HasAccess M 1 3 := e10.trans hnonneg e03
  have e23 : Matrix.HasAccess M 2 3 := e21.trans hnonneg e13
  have e31 : Matrix.HasAccess M 3 1 := e32.trans hnonneg e21
  have e30 : Matrix.HasAccess M 3 0 := e31.trans hnonneg e10
  have e33 : Matrix.HasAccess M 3 3 := e30.trans hnonneg e03
  have hto3 : ∀ i : Fin 4, Matrix.HasAccess M i 3 := fun i ↦ by fin_cases i <;> assumption
  have hfrom3 : ∀ j : Fin 4, Matrix.HasAccess M 3 j := fun j ↦ by fin_cases j <;> assumption
  exact fun i j ↦ (hto3 i).trans hnonneg (hfrom3 j)

private def lpaaDistToThree : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 0

private def lpaaDistFromThree : Fin 4 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

/-- If an entrywise nonnegative $4 \times 4$ real matrix has strictly positive entries at
`(0, 3)`, `(1, 0)`, `(2, 1)`, `(3, 2)`, and `(3, 3)`, then every entry of its sixth power `M ^ 6`
is strictly positive. -/
theorem pow_six_pos_of_lpaaCycle {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hnonneg : ∀ i j, 0 ≤ M i j)
    (h03 : 0 < M 0 3) (h10 : 0 < M 1 0) (h21 : 0 < M 2 1) (h32 : 0 < M 3 2) (h33 : 0 < M 3 3)
    (i j : Fin 4) :
    0 < (M ^ 6) i j := by
  have hloop : ∀ k : ℕ, 0 < (M ^ k) 3 3 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => exact Matrix.pow_apply_add_pos_of_pos hnonneg ih (by simpa using h33)
  have hp1_03 : 0 < (M ^ 1) 0 3 := by simpa using h03
  have hp1_10 : 0 < (M ^ 1) 1 0 := by simpa using h10
  have hp1_21 : 0 < (M ^ 1) 2 1 := by simpa using h21
  have hp1_32 : 0 < (M ^ 1) 3 2 := by simpa using h32
  have hp2_13 : 0 < (M ^ 2) 1 3 := Matrix.pow_apply_add_pos_of_pos hnonneg hp1_10 hp1_03
  have hp3_23 : 0 < (M ^ 3) 2 3 := Matrix.pow_apply_add_pos_of_pos hnonneg hp1_21 hp2_13
  have hp2_31 : 0 < (M ^ 2) 3 1 := Matrix.pow_apply_add_pos_of_pos hnonneg hp1_32 hp1_21
  have hp3_30 : 0 < (M ^ 3) 3 0 := Matrix.pow_apply_add_pos_of_pos hnonneg hp2_31 hp1_10
  have hto3 : 0 < (M ^ lpaaDistToThree i) i 3 ∧ lpaaDistToThree i ≤ 3 := by
    fin_cases i
    · exact ⟨hp1_03, by decide⟩
    · exact ⟨hp2_13, by decide⟩
    · exact ⟨hp3_23, by decide⟩
    · exact ⟨hloop 0, by decide⟩
  have hfrom3 : 0 < (M ^ lpaaDistFromThree j) 3 j ∧ lpaaDistFromThree j ≤ 3 := by
    fin_cases j
    · exact ⟨hp3_30, by decide⟩
    · exact ⟨hp2_31, by decide⟩
    · exact ⟨hp1_32, by decide⟩
    · exact ⟨hloop 0, by decide⟩
  let m : ℕ := 6 - lpaaDistToThree i - lpaaDistFromThree j
  have hsum : lpaaDistToThree i + m + lpaaDistFromThree j = 6 := by
    have := hto3.2
    have := hfrom3.2
    omega
  rw [← hsum]
  exact Matrix.pow_apply_add_pos_of_pos hnonneg
    (Matrix.pow_apply_add_pos_of_pos hnonneg hto3.1 (hloop m)) hfrom3.1

/-- Any entrywise nonnegative $4 \times 4$ real matrix with strictly positive entries at
`(0, 3)`, `(1, 0)`, `(2, 1)`, `(3, 2)`, and `(3, 3)` is primitive. -/
theorem isPrimitive_of_lpaaCycle {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hnonneg : ∀ i j, 0 ≤ M i j)
    (h03 : 0 < M 0 3) (h10 : 0 < M 1 0) (h21 : 0 < M 2 1) (h32 : 0 < M 3 2) (h33 : 0 < M 3 3) :
    M.IsPrimitive :=
  ⟨hnonneg, 6, by omega, pow_six_pos_of_lpaaCycle hnonneg h03 h10 h21 h32 h33⟩

end SparsityPattern

/-! ### 2. Inherent Projection Matrix, Perron–Frobenius Theory, and $R_0$ Trichotomy -/

section InherentMatrix

/-- Inherent $4 \times 4$ projection matrix $P(E^0)$ of the LPAA model at the extinction state,
governing linearized small-population dynamics in the absence of density-dependent cannibalism. -/
noncomputable def lpaaInherentMatrix (b μl μp μa : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  lpaaProjMatrix b μl μp μa 0 0 0

theorem lpaaInherentMatrix_def (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa = lpaaProjMatrix b μl μp μa 0 0 0 := rfl

@[simp, grind =] theorem lpaaInherentMatrix_zero_zero (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 0 0 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_zero_one (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 0 1 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_zero_two (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 0 2 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_zero_three (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 0 3 = b := by simp [lpaaInherentMatrix_def]
@[simp, grind =] theorem lpaaInherentMatrix_one_zero (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 1 0 = 1 - μl := rfl
@[simp, grind =] theorem lpaaInherentMatrix_one_one (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 1 1 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_one_two (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 1 2 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_one_three (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 1 3 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_two_zero (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 2 0 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_two_one (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 2 1 = 1 - μp := rfl
@[simp, grind =] theorem lpaaInherentMatrix_two_two (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 2 2 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_two_three (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 2 3 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_three_zero (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 3 0 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_three_one (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 3 1 = 0 := rfl
@[simp, grind =] theorem lpaaInherentMatrix_three_two (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 3 2 = 1 := by simp [lpaaInherentMatrix_def]
@[simp, grind =] theorem lpaaInherentMatrix_three_three (b μl μp μa : ℝ) :
    lpaaInherentMatrix b μl μp μa 3 3 = 1 - μa := rfl

/-- Evaluating `lpaaProjMatrix` at `0` recovers `lpaaInherentMatrix` for all cannibalism parameters
`c₁` and `c₂`. -/
@[simp, grind =]
theorem lpaaProjMatrix_at_zero (b μl μp μa c₁ c₂ : ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ 0 = lpaaInherentMatrix b μl μp μa := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every entry of `lpaaInherentMatrix b μl μp μa` is nonnegative whenever `0 ≤ b`, `μl ≤ 1`,
`μp ≤ 1`, and `μa ≤ 1`. -/
theorem lpaaInherentMatrix_nonneg {b μl μp μa : ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : μa ≤ 1) (i j : Fin 4) :
    0 ≤ lpaaInherentMatrix b μl μp μa i j := by
  rw [lpaaInherentMatrix_def]
  exact lpaaProjMatrix_nonneg 0 0 0 hb hμl hμp hμa i j

/-- Whenever `0 < b`, `μl < 1`, `μp < 1`, and `μa ≤ 1`, `lpaaInherentMatrix b μl μp μa` is
irreducible. -/
theorem isIrreducible_lpaaInherentMatrix {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa ≤ 1) :
    (lpaaInherentMatrix b μl μp μa).IsIrreducible :=
  isIrreducible_of_lpaaCycle
    (lpaaInherentMatrix_nonneg hb.le hμl.le hμp.le hμa)
    (by simpa using hb)
    (by simpa using sub_pos.mpr hμl)
    (by simpa using sub_pos.mpr hμp)
    (by simp)

/-- Whenever `0 < b`, `μl < 1`, `μp < 1`, and `μa < 1`, the sixth power of
`lpaaInherentMatrix b μl μp μa` has strictly positive entries everywhere. -/
theorem pow_six_lpaaInherentMatrix_pos {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa < 1) (i j : Fin 4) :
    0 < ((lpaaInherentMatrix b μl μp μa) ^ 6) i j :=
  pow_six_pos_of_lpaaCycle
    (lpaaInherentMatrix_nonneg hb.le hμl.le hμp.le hμa.le)
    (by simpa using hb)
    (by simpa using sub_pos.mpr hμl)
    (by simpa using sub_pos.mpr hμp)
    (by simp)
    (by simpa using sub_pos.mpr hμa) i j

/-- Whenever `0 < b`, `μl < 1`, `μp < 1`, and `μa < 1`, `lpaaInherentMatrix b μl μp μa` is
primitive. -/
theorem isPrimitive_lpaaInherentMatrix {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa < 1) :
    (lpaaInherentMatrix b μl μp μa).IsPrimitive :=
  isPrimitive_of_lpaaCycle
    (lpaaInherentMatrix_nonneg hb.le hμl.le hμp.le hμa.le)
    (by simpa using hb)
    (by simpa using sub_pos.mpr hμl)
    (by simpa using sub_pos.mpr hμp)
    (by simp)
    (by simpa using sub_pos.mpr hμa)

/-- Whenever `0 < b`, `μl < 1`, `μp < 1`, and `μa ≤ 1`, the Perron root of
`lpaaInherentMatrix b μl μp μa` is strictly positive. -/
theorem perronRoot_lpaaInherentMatrix_pos {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa ≤ 1) :
    0 < Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) :=
  Matrix.perronRoot_pos_of_isIrreducible (isIrreducible_lpaaInherentMatrix hb hμl hμp hμa)

/-- Existence of normalized strictly positive right and left eigenvectors of `lpaaInherentMatrix`
for `Matrix.perronRoot (lpaaInherentMatrix b μl μp μa)` when `0 < b`, `μl < 1`, `μp < 1`, and
`μa ≤ 1`. -/
theorem exists_pos_right_left_eigenvectors_lpaaInherentMatrix {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa ≤ 1) :
    ∃ u v : Fin 4 → ℝ,
      (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
        lpaaInherentMatrix b μl μp μa *ᵥ u =
          Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) • u ∧
        (lpaaInherentMatrix b μl μp μa)ᵀ *ᵥ v =
          Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) • v ∧
        v ⬝ᵥ u = 1 := by
  have hirr := isIrreducible_lpaaInherentMatrix hb hμl hμp hμa
  obtain ⟨r, u, v, hr, hu, hv, hAu, hvA, hvu⟩ := Matrix.exists_left_right_perron_eigenvectors hirr
  have hreq : Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr.le hu hAu
  rw [hreq]
  exact ⟨u, v, hu, hv, hAu, by rwa [Matrix.mulVec_transpose], hvu⟩

/-- Positive-scalar uniqueness of right Perron eigenvectors of `lpaaInherentMatrix`: every nonzero
entrywise nonnegative right eigenvector is a strictly positive scalar multiple of any strictly
positive right eigenvector `u`. -/
theorem exists_pos_smul_of_right_eigenvector_lpaaInherentMatrix {b μl μp μa r μ : ℝ}
    {u w : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa ≤ 1)
    (hu : ∀ i, 0 < u i) (hAu : lpaaInherentMatrix b μl μp μa *ᵥ u = r • u)
    (hw : 0 ≤ w) (hw0 : w ≠ 0) (hAw : lpaaInherentMatrix b μl μp μa *ᵥ w = μ • w) :
    ∃ c : ℝ, 0 < c ∧ w = c • u :=
  (isIrreducible_lpaaInherentMatrix hb hμl hμp hμa).exists_pos_eq_smul_of_mulVec_eq_smul
    hu hAu hw hw0 hAw

/-- Positive-scalar uniqueness of left Perron eigenvectors of `lpaaInherentMatrix`: every nonzero
entrywise nonnegative left eigenvector (`P₀ᵀ *ᵥ w = μ • w`) is a strictly positive scalar multiple
of any strictly positive left eigenvector `v`. -/
theorem exists_pos_smul_of_left_eigenvector_lpaaInherentMatrix {b μl μp μa r μ : ℝ}
    {v w : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa ≤ 1)
    (hv : ∀ i, 0 < v i) (hAv : (lpaaInherentMatrix b μl μp μa)ᵀ *ᵥ v = r • v)
    (hw : 0 ≤ w) (hw0 : w ≠ 0) (hAw : (lpaaInherentMatrix b μl μp μa)ᵀ *ᵥ w = μ • w) :
    ∃ c : ℝ, 0 < c ∧ w = c • v :=
  (isIrreducible_lpaaInherentMatrix hb hμl hμp hμa).transpose.exists_pos_eq_smul_of_mulVec_eq_smul
    hv hAv hw hw0 hAw

/-- Algebraic simplicity of the Perron root of `lpaaInherentMatrix`: its multiplicity as a root of
the characteristic polynomial equals `1` whenever `0 < b`, `μl < 1`, `μp < 1`, and `μa ≤ 1`. -/
theorem rootMultiplicity_perronRoot_lpaaInherentMatrix {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa ≤ 1) :
    Polynomial.rootMultiplicity (Matrix.perronRoot (lpaaInherentMatrix b μl μp μa))
      (lpaaInherentMatrix b μl μp μa).charpoly = 1 := by
  obtain ⟨u, _, hu, _, hAu, _, _⟩ :=
    exists_pos_right_left_eigenvectors_lpaaInherentMatrix hb hμl hμp hμa
  exact (isIrreducible_lpaaInherentMatrix hb hμl hμp hμa).rootMultiplicity_charpoly_eq_one hu hAu

/-- Strict spectral dominance for `lpaaInherentMatrix`: when `0 < b`, `μl < 1`, `μp < 1`, and
`μa < 1`, every complex eigenvalue `μ` distinct from the Perron root has modulus strictly smaller
than `Matrix.perronRoot (lpaaInherentMatrix b μl μp μa)`. -/
theorem norm_lt_perronRoot_lpaaInherentMatrix_of_mem_spectrum {b μl μp μa : ℝ} {μ : ℂ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa < 1)
    (hμ : μ ∈ spectrum ℂ ((lpaaInherentMatrix b μl μp μa).map Complex.ofRealHom))
    (hμr : μ ≠ (Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) : ℂ)) :
    ‖μ‖ < Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) := by
  obtain ⟨u, _, hu, _, hAu, _, _⟩ :=
    exists_pos_right_left_eigenvectors_lpaaInherentMatrix hb hμl hμp hμa.le
  have hcoe : (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := funext Complex.ofRealHom_eq_coe
  rw [hcoe] at hμ
  exact (isPrimitive_lpaaInherentMatrix hb hμl hμp hμa).norm_lt_of_mem_spectrum hu hAu hμ hμr

/-- Exact characteristic relation satisfied by the Perron root `r` of `lpaaInherentMatrix`:
`r ^ 4 - (1 - μa) * r ^ 3 = μa * lpaaReproductionNumber b μl μp μa` whenever `0 < b`, `μl < 1`,
`μp < 1`, `0 < μa`, and `μa ≤ 1`. -/
theorem perronRoot_lpaaInherentMatrix_pow_four_sub {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1) :
    let r := Matrix.perronRoot (lpaaInherentMatrix b μl μp μa)
    r ^ 4 - (1 - μa) * r ^ 3 = μa * lpaaReproductionNumber b μl μp μa := by
  intro r
  obtain ⟨u, _, hu, _, hAu, _, _⟩ :=
    exists_pos_right_left_eigenvectors_lpaaInherentMatrix hb hμl hμp hμa₁
  have h0 : b * u 3 = r * u 0 := by
    have := congr_fun hAu 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, r] using this
  have h1 : (1 - μl) * u 0 = r * u 1 := by
    have := congr_fun hAu 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, r] using this
  have h2 : (1 - μp) * u 1 = r * u 2 := by
    have := congr_fun hAu 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, r] using this
  have h3 : u 2 + (1 - μa) * u 3 = r * u 3 := by
    have := congr_fun hAu 3
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, r] using this
  have hprod : (r ^ 4 - (1 - μa) * r ^ 3) * u 3 = b * (1 - μl) * (1 - μp) * u 3 := by
    linear_combination
      -r ^ 3 * h3 - r ^ 2 * h2 - r * (1 - μp) * h1 - (1 - μl) * (1 - μp) * h0
  have hcancel : r ^ 4 - (1 - μa) * r ^ 3 = b * (1 - μl) * (1 - μp) :=
    mul_right_cancel₀ (hu 3).ne' hprod
  rw [hcancel, lpaaReproductionNumber_def, mul_div_cancel₀ _ hμa₀.ne']

private lemma exists_pos_factor_perronRoot_lpaaInherentMatrix {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1) :
    ∃ Q > 0,
      (Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) - 1) * Q =
        μa * (lpaaReproductionNumber b μl μp μa - 1) := by
  let r := Matrix.perronRoot (lpaaInherentMatrix b μl μp μa)
  have hr : 0 < r := perronRoot_lpaaInherentMatrix_pos hb hμl hμp hμa₁
  have hchar := perronRoot_lpaaInherentMatrix_pow_four_sub hb hμl hμp hμa₀ hμa₁
  dsimp only at hchar
  refine ⟨r ^ 3 + μa * (r ^ 2 + r + 1), by positivity, ?_⟩
  change (r - 1) * (r ^ 3 + μa * (r ^ 2 + r + 1)) = _
  linear_combination hchar

/-- Subcritical Perron-root threshold: under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, and `μa ≤ 1`,
`Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) < 1` if and only if
`lpaaReproductionNumber b μl μp μa < 1`. -/
theorem perronRoot_lpaaInherentMatrix_lt_one_iff {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1) :
    Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) < 1 ↔
      lpaaReproductionNumber b μl μp μa < 1 := by
  obtain ⟨Q, hQ, hfac⟩ :=
    exists_pos_factor_perronRoot_lpaaInherentMatrix hb hμl hμp hμa₀ hμa₁
  exact ⟨fun hlt ↦ by nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hQ],
    fun hlt ↦ by nlinarith [mul_neg_of_pos_of_neg hμa₀ (sub_neg.mpr hlt)]⟩

/-- Critical Perron-root threshold: under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, and `μa ≤ 1`,
`Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) = 1` if and only if
`lpaaReproductionNumber b μl μp μa = 1`. -/
theorem perronRoot_lpaaInherentMatrix_eq_one_iff {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1) :
    Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) = 1 ↔
      lpaaReproductionNumber b μl μp μa = 1 := by
  obtain ⟨Q, hQ, hfac⟩ :=
    exists_pos_factor_perronRoot_lpaaInherentMatrix hb hμl hμp hμa₀ hμa₁
  exact ⟨fun heq ↦ by nlinarith, fun heq ↦ by nlinarith⟩

/-- Supercritical Perron-root threshold: under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, and
`μa ≤ 1`, `1 < Matrix.perronRoot (lpaaInherentMatrix b μl μp μa)` if and only if
`1 < lpaaReproductionNumber b μl μp μa`. -/
theorem one_lt_perronRoot_lpaaInherentMatrix_iff {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1) :
    1 < Matrix.perronRoot (lpaaInherentMatrix b μl μp μa) ↔
      1 < lpaaReproductionNumber b μl μp μa := by
  obtain ⟨Q, hQ, hfac⟩ :=
    exists_pos_factor_perronRoot_lpaaInherentMatrix hb hμl hμp hμa₀ hμa₁
  exact ⟨fun hgt ↦ by nlinarith [mul_pos (sub_pos.mpr hgt) hQ],
    fun hgt ↦ by nlinarith [mul_pos hμa₀ (sub_pos.mpr hgt)]⟩

/-- Schur stability criterion for `lpaaInherentMatrix`: under `0 < b`, `μl < 1`, `μp < 1`,
`0 < μa`, and `μa ≤ 1`, `lpaaInherentMatrix b μl μp μa` is Schur stable if and only if
`lpaaReproductionNumber b μl μp μa < 1`. -/
theorem isSchurStable_lpaaInherentMatrix_iff {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1) :
    (lpaaInherentMatrix b μl μp μa).IsSchurStable ↔
      lpaaReproductionNumber b μl μp μa < 1 :=
  Matrix.isSchurStable_iff_perronRoot_lt_one.trans
    (perronRoot_lpaaInherentMatrix_lt_one_iff hb hμl hμp hμa₀ hμa₁)

end InherentMatrix

/-! ### 3. LPAA Jacobian, Fréchet Derivative, and Extinction Equilibrium Stability -/

section JacobianAndExtinction

/-- State-dependent $4 \times 4$ Jacobian matrix $J(x)$ of the nonlinear LPAA update map
`lpaaStep b μl μp μa c₁ c₂` at state `x : Fin 4 → ℝ`. -/
noncomputable def lpaaJacobian (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | ⟨0, _⟩, ⟨3, _⟩ => b * (1 - c₁ * x 3) * Real.exp (-c₁ * x 3)
  | ⟨1, _⟩, ⟨0, _⟩ => 1 - μl
  | ⟨2, _⟩, ⟨1, _⟩ => 1 - μp
  | ⟨3, _⟩, ⟨2, _⟩ => Real.exp (-c₂ * x 3)
  | ⟨3, _⟩, ⟨3, _⟩ => -c₂ * x 2 * Real.exp (-c₂ * x 3) + (1 - μa)
  | _, _ => 0

theorem lpaaJacobian_def (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨3, _⟩ => b * (1 - c₁ * x 3) * Real.exp (-c₁ * x 3)
      | ⟨1, _⟩, ⟨0, _⟩ => 1 - μl
      | ⟨2, _⟩, ⟨1, _⟩ => 1 - μp
      | ⟨3, _⟩, ⟨2, _⟩ => Real.exp (-c₂ * x 3)
      | ⟨3, _⟩, ⟨3, _⟩ => -c₂ * x 2 * Real.exp (-c₂ * x 3) + (1 - μa)
      | _, _ => 0 :=
  rfl

@[simp, grind =] theorem lpaaJacobian_zero_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 0 0 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_zero_one (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 0 1 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_zero_two (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 0 2 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_zero_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 0 3 = b * (1 - c₁ * x 3) * Real.exp (-c₁ * x 3) := rfl
@[simp, grind =] theorem lpaaJacobian_one_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 1 0 = 1 - μl := rfl
@[simp, grind =] theorem lpaaJacobian_one_one (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 1 1 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_one_two (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 1 2 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_one_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 1 3 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_two_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 2 0 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_two_one (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 2 1 = 1 - μp := rfl
@[simp, grind =] theorem lpaaJacobian_two_two (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 2 2 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_two_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 2 3 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_three_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 3 0 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_three_one (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 3 1 = 0 := rfl
@[simp, grind =] theorem lpaaJacobian_three_two (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 3 2 = Real.exp (-c₂ * x 3) := rfl
@[simp, grind =] theorem lpaaJacobian_three_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ x 3 3 = -c₂ * x 2 * Real.exp (-c₂ * x 3) + (1 - μa) := rfl

private lemma forall_lpaaJacobian_entries {b μl μp μa c₁ c₂ : ℝ}
    {P : ((Fin 4 → ℝ) → ℝ) → Prop}
    (h0 : P (fun _ ↦ 0))
    (h03 : P (fun x ↦ b * (1 - c₁ * x 3) * Real.exp (-c₁ * x 3)))
    (h10 : P (fun _ ↦ 1 - μl))
    (h21 : P (fun _ ↦ 1 - μp))
    (h32 : P (fun x ↦ Real.exp (-c₂ * x 3)))
    (h33 : P (fun x ↦ -c₂ * x 2 * Real.exp (-c₂ * x 3) + (1 - μa)))
    (i j : Fin 4) :
    P (fun x ↦ lpaaJacobian b μl μp μa c₁ c₂ x i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      lpaaJacobian_zero_zero, lpaaJacobian_zero_one, lpaaJacobian_zero_two,
      lpaaJacobian_zero_three, lpaaJacobian_one_zero, lpaaJacobian_one_one,
      lpaaJacobian_one_two, lpaaJacobian_one_three, lpaaJacobian_two_zero,
      lpaaJacobian_two_one, lpaaJacobian_two_two, lpaaJacobian_two_three,
      lpaaJacobian_three_zero, lpaaJacobian_three_one, lpaaJacobian_three_two,
      lpaaJacobian_three_three] <;> assumption

/-- The LPAA Jacobian matrix `lpaaJacobian b μl μp μa c₁ c₂` depends continuously on the state
vector `x : Fin 4 → ℝ`. -/
theorem continuous_lpaaJacobian (b μl μp μa c₁ c₂ : ℝ) :
    Continuous (lpaaJacobian b μl μp μa c₁ c₂) :=
  continuous_matrix fun i j ↦
    forall_lpaaJacobian_entries (P := Continuous)
      continuous_const (by fun_prop) continuous_const continuous_const
      (by fun_prop) (by fun_prop) i j

/-- At the zero state `0`, the LPAA Jacobian matrix reduces to the inherent projection matrix
`lpaaInherentMatrix b μl μp μa`. -/
@[simp, grind =]
theorem lpaaJacobian_zero (b μl μp μa c₁ c₂ : ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ 0 = lpaaInherentMatrix b μl μp μa := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Evaluating `lpaaJacobian` at `lpaaExtinctionState` yields `lpaaInherentMatrix b μl μp μa`. -/
theorem lpaaJacobian_lpaaExtinctionState (b μl μp μa c₁ c₂ : ℝ) :
    lpaaJacobian b μl μp μa c₁ c₂ lpaaExtinctionState = lpaaInherentMatrix b μl μp μa := by
  rw [lpaaExtinctionState_def, lpaaJacobian_zero]

/-- Fréchet derivative of `lpaaStep`: at every state `x : Fin 4 → ℝ`, `lpaaStep b μl μp μa c₁ c₂`
has Fréchet derivative `(Matrix.mulVecLin (lpaaJacobian b μl μp μa c₁ c₂ x)).toContinuousLinearMap`.
-/
theorem hasFDerivAt_lpaaStep (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (lpaaStep b μl μp μa c₁ c₂)
      (Matrix.mulVecLin (lpaaJacobian b μl μp μa c₁ c₂ x)).toContinuousLinearMap x := by
  rw [hasFDerivAt_pi']
  have hp (k : Fin 4) : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y k) (ContinuousLinearMap.proj k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hp3 := hp 3
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, lpaaStep_zero]
    have hexp1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.exp (-c₁ * y 3))
        (Real.exp (-c₁ * x 3) • ((-c₁) • ContinuousLinearMap.proj (3 : Fin 4))) x :=
      (hp3.const_mul (-c₁)).exp
    refine ((hp3.const_mul b).mul hexp1).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · simp only [Fin.mk_one, lpaaStep_one]
    refine (hp0.const_mul (1 - μl)).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp only [Fin.reduceFinMk, lpaaStep_two]
    refine (hp1.const_mul (1 - μp)).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp only [Fin.reduceFinMk, lpaaStep_three]
    have hexp2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.exp (-c₂ * y 3))
        (Real.exp (-c₂ * x 3) • ((-c₂) • ContinuousLinearMap.proj (3 : Fin 4))) x :=
      (hp3.const_mul (-c₂)).exp
    refine ((hp2.mul hexp2).add (hp3.const_mul (1 - μa))).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- `lpaaStep` is Fréchet differentiable at every state `x : Fin 4 → ℝ`. -/
theorem differentiableAt_lpaaStep (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (lpaaStep b μl μp μa c₁ c₂) x :=
  (hasFDerivAt_lpaaStep b μl μp μa c₁ c₂ x).differentiableAt

/-- `lpaaStep` is Fréchet differentiable everywhere on `Fin 4 → ℝ`. -/
theorem differentiable_lpaaStep (b μl μp μa c₁ c₂ : ℝ) :
    Differentiable ℝ (lpaaStep b μl μp μa c₁ c₂) :=
  fun x ↦ differentiableAt_lpaaStep b μl μp μa c₁ c₂ x

/-- Closed-form expression for `fderiv ℝ (lpaaStep b μl μp μa c₁ c₂) x` in terms of
`lpaaJacobian`. -/
theorem fderiv_lpaaStep (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (lpaaStep b μl μp μa c₁ c₂) x =
      (Matrix.mulVecLin (lpaaJacobian b μl μp μa c₁ c₂ x)).toContinuousLinearMap :=
  (hasFDerivAt_lpaaStep b μl μp μa c₁ c₂ x).fderiv

/-- Local asymptotic stability of the extinction equilibrium `lpaaExtinctionState` on `Fin 4 → ℝ`
in the subcritical regime `lpaaReproductionNumber b μl μp μa < 1` whenever `0 < b`, `μl < 1`,
`μp < 1`, `0 < μa`, and `μa ≤ 1`. -/
theorem isDiscreteLocallyAsymptoticallyStable_lpaaExtinctionState {b μl μp μa : ℝ} (c₁ c₂ : ℝ)
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hR₀ : lpaaReproductionNumber b μl μp μa < 1) :
    IsDiscreteLocallyAsymptoticallyStable (lpaaStep b μl μp μa c₁ c₂) lpaaExtinctionState := by
  have hf := hasFDerivAt_lpaaStep b μl μp μa c₁ c₂ lpaaExtinctionState
  rw [lpaaJacobian_lpaaExtinctionState] at hf
  exact isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (lpaaStep_lpaaExtinctionState b μl μp μa c₁ c₂) hf
    ((isSchurStable_lpaaInherentMatrix_iff hb hμl hμp hμa₀ hμa₁).mpr hR₀)

/-- Global asymptotic stability of the extinction equilibrium `lpaaExtinctionState` on the
nonnegative orthant `{x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}` when `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`,
`μa ≤ 1`, `0 ≤ c₁`, `0 ≤ c₂`, and `lpaaReproductionNumber b μl μp μa < 1`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_lpaaExtinctionState {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hR₀ : lpaaReproductionNumber b μl μp μa < 1) :
    IsDiscreteGloballyAsymptoticallyStableIn (lpaaStep b μl μp μa c₁ c₂)
      {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState := by
  rw [lpaaExtinctionState_def]
  exact isDiscreteGloballyAsymptoticallyStableIn_nonneg_of_le_mulVec
    (lpaaInherentMatrix_nonneg hb.le hμl.le hμp.le hμa₁)
    ((isSchurStable_lpaaInherentMatrix_iff hb hμl hμp hμa₀ hμa₁).mpr hR₀)
    (fun x hx i ↦ lpaaStep_nonneg hb.le hμl.le hμp.le hμa₁ hx i)
    (fun x hx i ↦ by
      simpa only [lpaaProjMatrix_at_zero] using
        lpaaStep_le_lpaaProjMatrix_zero_mulVec μl μp μa hb.le hc₁ hc₂ hx i)

/-- Supercritical instability of the extinction equilibrium relative to the nonnegative orthant:
when `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `μa ≤ 1`, and `1 < lpaaReproductionNumber b μl μp μa`,
`lpaaExtinctionState` is not Lyapunov stable in `{x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem not_isDiscreteLyapunovStableIn_lpaaExtinctionState {b μl μp μa : ℝ} (c₁ c₂ : ℝ)
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    ¬ IsDiscreteLyapunovStableIn (lpaaStep b μl μp μa c₁ c₂)
        {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState := by
  have hstep : lpaaStep b μl μp μa c₁ c₂ = fun x ↦ lpaaProjMatrix b μl μp μa c₁ c₂ x *ᵥ x :=
    funext fun x ↦ (lpaaProjMatrix_mulVec b μl μp μa c₁ c₂ x).symm
  rw [lpaaExtinctionState_def, hstep]
  refine not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt
    (continuous_lpaaProjMatrix b μl μp μa c₁ c₂).continuousAt ?_ ?_
    (fun x _ i j ↦ lpaaProjMatrix_nonneg c₁ c₂ x hb.le hμl.le hμp.le hμa₁ i j)
  · rw [lpaaProjMatrix_at_zero]
    exact isIrreducible_lpaaInherentMatrix hb hμl hμp hμa₁
  · rw [lpaaProjMatrix_at_zero]
    exact (one_lt_perronRoot_lpaaInherentMatrix_iff hb hμl hμp hμa₀ hμa₁).mpr hR₀

/-- Unconditional supercritical Lyapunov instability of `lpaaExtinctionState` on `Fin 4 → ℝ` when
`0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `μa ≤ 1`, and `1 < lpaaReproductionNumber b μl μp μa`. -/
theorem not_isDiscreteLyapunovStable_lpaaExtinctionState {b μl μp μa : ℝ} (c₁ c₂ : ℝ)
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    ¬ IsDiscreteLyapunovStable (lpaaStep b μl μp μa c₁ c₂) lpaaExtinctionState :=
  fun h ↦ not_isDiscreteLyapunovStableIn_lpaaExtinctionState c₁ c₂ hb hμl hμp hμa₀ hμa₁ hR₀
    (h.isDiscreteLyapunovStableIn _)

end JacobianAndExtinction

/-! ### 4. Local Asymptotic Stability of the Positive Steady State -/

section PositiveSteadyState

/-- At the positive steady state `E* = lpaaPositiveState b μl μp μa c₁ c₂`, entry `(0, 3)` of
`lpaaJacobian` equals `E* 0 * (1 / E* 3 - c₁)`. -/
theorem lpaaJacobian_lpaaPositiveState_zero_three {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    lpaaJacobian b μl μp μa c₁ c₂ est 0 3 = est 0 * (1 / est 3 - c₁) := by
  intro est
  have ha₂ : lpaaPositiveMature b μl μp μa c₁ c₂ ≠ 0 :=
    (lpaaPositiveMature_pos hb hμl hμp hμa hc hR₀).ne'
  simp only [est, lpaaJacobian_zero_three, lpaaPositiveState_zero, lpaaPositiveState_three]
  field_simp

/-- At the positive steady state `E* = lpaaPositiveState b μl μp μa c₁ c₂`, entry `(3, 2)` of
`lpaaJacobian` equals `μa * E* 3 / E* 2`. -/
theorem lpaaJacobian_lpaaPositiveState_three_two {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    lpaaJacobian b μl μp μa c₁ c₂ est 3 2 = μa * est 3 / est 2 := by
  intro est
  have he2 : est 2 ≠ 0 := (lpaaPositiveState_pos hb hμl hμp hμa hc hR₀ 2).ne'
  have hbal := lpaaPositiveState_two_mul_exp hb hμl hμp hμa hc.ne'
  change Real.exp (-c₂ * est 3) = μa * est 3 / est 2
  exact eq_div_of_mul_eq he2 (by linarith)

/-- At `E* = lpaaPositiveState b μl μp μa c₁ c₂`, entry `(3, 3)` of `lpaaJacobian` equals
`1 - μa * (1 + c₂ * E* 3)`. -/
theorem lpaaJacobian_lpaaPositiveState_three_three {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    lpaaJacobian b μl μp μa c₁ c₂ est 3 3 = 1 - μa * (1 + c₂ * est 3) := by
  intro est
  have hbal := lpaaPositiveState_two_mul_exp hb hμl hμp hμa hc
  change -c₂ * est 2 * Real.exp (-c₂ * est 3) + (1 - μa) = 1 - μa * (1 + c₂ * est 3)
  linear_combination -c₂ * hbal

/-- Coordinate `0` of `lpaaJacobian ... E* *ᵥ E*` equals `(1 - c₁ * E* 3) * E* 0`. -/
theorem lpaaJacobian_lpaaPositiveState_mulVec_zero (b μl μp μa c₁ c₂ : ℝ) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    (lpaaJacobian b μl μp μa c₁ c₂ est *ᵥ est) 0 = (1 - c₁ * est 3) * est 0 := by
  intro est
  simp only [est, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    lpaaJacobian_zero_zero, lpaaJacobian_zero_one, lpaaJacobian_zero_two, lpaaJacobian_zero_three,
    lpaaPositiveState_zero, lpaaPositiveState_three, zero_mul, add_zero, zero_add]
  ring

/-- Coordinate `1` of `lpaaJacobian ... E* *ᵥ E*` equals `E* 1`. -/
theorem lpaaJacobian_lpaaPositiveState_mulVec_one (b μl μp μa c₁ c₂ : ℝ) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    (lpaaJacobian b μl μp μa c₁ c₂ est *ᵥ est) 1 = est 1 := by
  intro est
  simp [est, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Coordinate `2` of `lpaaJacobian ... E* *ᵥ E*` equals `E* 2`. -/
theorem lpaaJacobian_lpaaPositiveState_mulVec_two (b μl μp μa c₁ c₂ : ℝ) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    (lpaaJacobian b μl μp μa c₁ c₂ est *ᵥ est) 2 = est 2 := by
  intro est
  simp [est, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Coordinate `3` of `lpaaJacobian ... E* *ᵥ E*` equals `(1 - μa * c₂ * E* 3) * E* 3`. -/
theorem lpaaJacobian_lpaaPositiveState_mulVec_three {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    (lpaaJacobian b μl μp μa c₁ c₂ est *ᵥ est) 3 = (1 - μa * c₂ * est 3) * est 3 := by
  intro est
  have h33 := lpaaJacobian_lpaaPositiveState_three_three hb hμl hμp hμa hc
  have hbal := lpaaPositiveState_two_mul_exp hb hμl hμp hμa hc
  dsimp only at h33
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    lpaaJacobian_three_zero, lpaaJacobian_three_one, lpaaJacobian_three_two, zero_mul, zero_add]
  rw [show lpaaJacobian b μl μp μa c₁ c₂ est 3 3 = 1 - μa * (1 + c₂ * est 3) from h33]
  linear_combination hbal

/-- Upper reproductive-number threshold
$\min\{\exp(1 + c_2 / c_1),\, \exp(((1 - \mu_a) / \mu_a) (1 + c_1 / c_2))\}$ for local asymptotic
stability of the positive steady state of the LPAA model when $c_1, c_2 > 0$. -/
noncomputable def lpaaLocalStabilityBound (μa c₁ c₂ : ℝ) : ℝ :=
  min (Real.exp (1 + c₂ / c₁)) (Real.exp (((1 - μa) / μa) * (1 + c₁ / c₂)))

theorem lpaaLocalStabilityBound_def (μa c₁ c₂ : ℝ) :
    lpaaLocalStabilityBound μa c₁ c₂ =
      min (Real.exp (1 + c₂ / c₁)) (Real.exp (((1 - μa) / μa) * (1 + c₁ / c₂))) :=
  rfl

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `0 < c₁`, and `0 < c₁ + c₂`, the mature-adult
equilibrium coordinate satisfies `A₂* < 1 / c₁` if and only if `R₀ < exp(1 + c₂ / c₁)`. -/
theorem lpaaPositiveMature_lt_one_div_iff {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc : 0 < c₁ + c₂) :
    lpaaPositiveMature b μl μp μa c₁ c₂ < 1 / c₁ ↔
      lpaaReproductionNumber b μl μp μa < Real.exp (1 + c₂ / c₁) := by
  have hR₀ : 0 < lpaaReproductionNumber b μl μp μa :=
    lpaaReproductionNumber_pos hb hμl hμp hμa
  have hdiv : 1 / c₁ * (c₁ + c₂) = 1 + c₂ / c₁ := by
    have hc₁ne : c₁ ≠ 0 := hc₁.ne'
    field_simp
  rw [lpaaPositiveMature_def, div_lt_iff₀ hc, hdiv, Real.log_lt_iff_lt_exp hR₀]

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `0 < c₂`, and `0 < c₁ + c₂`, the mature-adult
equilibrium coordinate satisfies `A₂* < ((1 - μa) / μa) / c₂` if and only if
`R₀ < exp(((1 - μa) / μa) * (1 + c₁ / c₂))`. -/
theorem lpaaPositiveMature_lt_one_sub_div_iff {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₂ : 0 < c₂) (hc : 0 < c₁ + c₂) :
    lpaaPositiveMature b μl μp μa c₁ c₂ < ((1 - μa) / μa) / c₂ ↔
      lpaaReproductionNumber b μl μp μa <
        Real.exp (((1 - μa) / μa) * (1 + c₁ / c₂)) := by
  have hR₀ : 0 < lpaaReproductionNumber b μl μp μa :=
    lpaaReproductionNumber_pos hb hμl hμp hμa
  have hdiv : ((1 - μa) / μa) / c₂ * (c₁ + c₂) = ((1 - μa) / μa) * (1 + c₁ / c₂) := by
    have hc₂ne : c₂ ≠ 0 := hc₂.ne'
    have hμane : μa ≠ 0 := hμa.ne'
    field_simp
    ring
  rw [lpaaPositiveMature_def, div_lt_iff₀ hc, hdiv, Real.log_lt_iff_lt_exp hR₀]

/-- Equivalence between `R₀ < lpaaLocalStabilityBound μa c₁ c₂` and the joint mature-adult bounds
`A₂* < 1 / c₁` and `A₂* < ((1 - μa) / μa) / c₂` when `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`,
`0 < c₁`, and `0 < c₂`. -/
theorem lt_lpaaLocalStabilityBound_iff {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂ ↔
      lpaaPositiveMature b μl μp μa c₁ c₂ < 1 / c₁ ∧
        lpaaPositiveMature b μl μp μa c₁ c₂ < ((1 - μa) / μa) / c₂ := by
  have hc : 0 < c₁ + c₂ := by linarith
  rw [lpaaLocalStabilityBound_def, lt_min_iff,
    ← lpaaPositiveMature_lt_one_div_iff hb hμl hμp hμa hc₁ hc,
    ← lpaaPositiveMature_lt_one_sub_div_iff hb hμl hμp hμa hc₂ hc]

/-- Whenever `0 < μa`, `0 < c₁`, `0 < c₂`, and
`1 < R₀ < lpaaLocalStabilityBound μa c₁ c₂`, one necessarily has `μa < 1`. -/
theorem lt_one_of_lt_lpaaLocalStabilityBound {R₀ μa c₁ c₂ : ℝ}
    (hμa : 0 < μa) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgt : 1 < R₀) (hlt : R₀ < lpaaLocalStabilityBound μa c₁ c₂) :
    μa < 1 := by
  have hexp : 1 < Real.exp (((1 - μa) / μa) * (1 + c₁ / c₂)) :=
    hgt.trans (hlt.trans_le (min_le_right _ _))
  rw [Real.one_lt_exp_iff] at hexp
  have hpos_factor : 0 < 1 + c₁ / c₂ := by positivity
  have hdiv_pos : 0 < (1 - μa) / μa := pos_of_mul_pos_left hexp hpos_factor.le
  have hsub_pos : 0 < 1 - μa := (div_pos_iff_of_pos_right hμa).mp hdiv_pos
  linarith

private lemma lpaaJacobian_lpaaPositiveState_entry_pos {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbound : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    let J := lpaaJacobian b μl μp μa c₁ c₂ est
    (∀ i j, 0 ≤ J i j) ∧ 0 < J 0 3 ∧ 0 < J 1 0 ∧ 0 < J 2 1 ∧ 0 < J 3 2 ∧ 0 < J 3 3 := by
  intro est J
  obtain ⟨ha₂_c₁, ha₂_c₂⟩ :=
    (lt_lpaaLocalStabilityBound_iff hb hμl hμp hμa hc₁ hc₂).mp hbound
  have hc : 0 < c₁ + c₂ := by linarith
  have hc₁_mul : c₁ * est 3 < 1 := by
    simpa only [est, lpaaPositiveState_three] using (lt_div_iff₀' hc₁).mp ha₂_c₁
  have h03 : 0 < J 0 3 := by
    simp only [J, lpaaJacobian_zero_three]
    exact mul_pos (mul_pos hb (sub_pos.mpr hc₁_mul)) (Real.exp_pos _)
  have h10 : 0 < J 1 0 := by simpa [J] using sub_pos.mpr hμl
  have h21 : 0 < J 2 1 := by simpa [J] using sub_pos.mpr hμp
  have h32 : 0 < J 3 2 := by simp [J, Real.exp_pos]
  have h33 : 0 < J 3 3 := by
    have h33_eq := lpaaJacobian_lpaaPositiveState_three_three hb hμl hμp hμa hc.ne'
    dsimp only at h33_eq
    change 0 < lpaaJacobian b μl μp μa c₁ c₂ est 3 3
    rw [h33_eq]
    have hc₂_mul : c₂ * est 3 < (1 - μa) / μa := by
      simpa only [est, lpaaPositiveState_three] using (lt_div_iff₀' hc₂).mp ha₂_c₂
    have hμa_mul : μa * (c₂ * est 3) < 1 - μa := (lt_div_iff₀' hμa).mp hc₂_mul
    linarith
  have hnn : ∀ i j, 0 ≤ J i j := fun i j ↦
    forall_lpaaJacobian_entries (P := fun f ↦ 0 ≤ f est)
      le_rfl h03.le h10.le h21.le h32.le h33.le i j
  exact ⟨hnn, h03, h10, h21, h32, h33⟩

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `0 < c₁`, `0 < c₂`, and
`R₀ < lpaaLocalStabilityBound μa c₁ c₂`, every entry of the sixth power of
`lpaaJacobian ... (lpaaPositiveState ...)` is strictly positive. -/
theorem pow_six_lpaaJacobian_lpaaPositiveState_pos {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbound : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂)
    (i j : Fin 4) :
    0 < ((lpaaJacobian b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂)) ^ 6) i j := by
  obtain ⟨hnn, h03, h10, h21, h32, h33⟩ :=
    lpaaJacobian_lpaaPositiveState_entry_pos hb hμl hμp hμa hc₁ hc₂ hbound
  exact pow_six_pos_of_lpaaCycle hnn h03 h10 h21 h32 h33 i j

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `0 < c₁`, `0 < c₂`, and
`R₀ < lpaaLocalStabilityBound μa c₁ c₂`, the Jacobian at `lpaaPositiveState` is primitive. -/
theorem isPrimitive_lpaaJacobian_lpaaPositiveState {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbound : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂) :
    (lpaaJacobian b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂)).IsPrimitive := by
  obtain ⟨hnn, h03, h10, h21, h32, h33⟩ :=
    lpaaJacobian_lpaaPositiveState_entry_pos hb hμl hμp hμa hc₁ hc₂ hbound
  exact isPrimitive_of_lpaaCycle hnn h03 h10 h21 h32 h33

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `0 < c₁`, `0 < c₂`, and
`R₀ < lpaaLocalStabilityBound μa c₁ c₂`, the Jacobian at `lpaaPositiveState` is irreducible. -/
theorem isIrreducible_lpaaJacobian_lpaaPositiveState {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbound : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂) :
    (lpaaJacobian b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂)).IsIrreducible :=
  (isPrimitive_lpaaJacobian_lpaaPositiveState hb hμl hμp hμa hc₁ hc₂ hbound).isIrreducible

private lemma subinvariance_lpaaJacobian_lpaaPositiveState {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    let J := lpaaJacobian b μl μp μa c₁ c₂ est
    (∀ i, 0 ≤ est i) ∧ (∀ i, (J *ᵥ est) i ≤ est i) ∧ (J *ᵥ est) 0 < est 0 := by
  intro est J
  have hc : 0 < c₁ + c₂ := by linarith
  have hpos := lpaaPositiveState_pos hb hμl hμp hμa hc hR₀
  have hlt0 : (J *ᵥ est) 0 < est 0 := by
    have h0 := lpaaJacobian_lpaaPositiveState_mulVec_zero b μl μp μa c₁ c₂
    dsimp only at h0
    change (lpaaJacobian b μl μp μa c₁ c₂ est *ᵥ est) 0 < est 0
    rw [h0]
    have hpos_prod : 0 < c₁ * est 3 * est 0 := mul_pos (mul_pos hc₁ (hpos 3)) (hpos 0)
    linarith
  refine ⟨fun i ↦ (hpos i).le, fun i ↦ ?_, hlt0⟩
  fin_cases i
  · exact hlt0.le
  · exact (lpaaJacobian_lpaaPositiveState_mulVec_one b μl μp μa c₁ c₂).le
  · exact (lpaaJacobian_lpaaPositiveState_mulVec_two b μl μp μa c₁ c₂).le
  · simp only [Fin.reduceFinMk]
    have h3 := lpaaJacobian_lpaaPositiveState_mulVec_three hb hμl hμp hμa hc.ne'
    dsimp only at h3
    change (lpaaJacobian b μl μp μa c₁ c₂ est *ᵥ est) 3 ≤ est 3
    rw [h3]
    have hnn_prod : 0 ≤ μa * c₂ * est 3 * est 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg hμa.le hc₂) (hpos 3).le) (hpos 3).le
    linarith

/-- Strict Perron-root bound `Matrix.perronRoot (lpaaJacobian ... E*) < 1` at the positive steady
state whenever `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `0 < c₁`, `0 < c₂`, and
`1 < R₀ < lpaaLocalStabilityBound μa c₁ c₂`. -/
theorem perronRoot_lpaaJacobian_lpaaPositiveState_lt_one {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂) :
    Matrix.perronRoot
      (lpaaJacobian b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂)) < 1 := by
  obtain ⟨hv, hle, hlt0⟩ :=
    subinvariance_lpaaJacobian_lpaaPositiveState hb hμl hμp hμa hc₁ hc₂.le hR₀_gt
  exact Matrix.perronRoot_lt_one_of_isIrreducible_mulVec_le_of_lt
    (isIrreducible_lpaaJacobian_lpaaPositiveState hb hμl hμp hμa hc₁ hc₂ hR₀_lt)
    hv hle ⟨0, hlt0⟩

/-- Schur stability of `lpaaJacobian ... E*` whenever `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`,
`0 < c₁`, `0 < c₂`, and `1 < R₀ < lpaaLocalStabilityBound μa c₁ c₂`. -/
theorem isSchurStable_lpaaJacobian_lpaaPositiveState {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂) :
    (lpaaJacobian b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂)).IsSchurStable :=
  Matrix.isSchurStable_of_perronRoot_lt_one
    (perronRoot_lpaaJacobian_lpaaPositiveState_lt_one hb hμl hμp hμa hc₁ hc₂ hR₀_gt hR₀_lt)

/-- Local asymptotic stability of the positive steady state `lpaaPositiveState` when `0 < b`,
`μl < 1`, `μp < 1`, `0 < μa`, `0 < c₁`, `0 < c₂`, and
`1 < lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂`. -/
theorem isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂) :
    IsDiscreteLocallyAsymptoticallyStable (lpaaStep b μl μp μa c₁ c₂)
      (lpaaPositiveState b μl μp μa c₁ c₂) := by
  have hc : c₁ + c₂ ≠ 0 := by linarith
  exact isDiscreteLocallyAsymptoticallyStable_of_perronRoot_lt_one
    (isFixedPt_lpaaPositiveState hb hμl hμp hμa hc).eq
    (hasFDerivAt_lpaaStep b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂))
    (perronRoot_lpaaJacobian_lpaaPositiveState_lt_one hb hμl hμp hμa hc₁ hc₂ hR₀_gt hR₀_lt)

/-- Specialization of positive steady-state local asymptotic stability in the absence of adult-on-
callow cannibalism (`c₂ = 0`): when `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `μa ≤ 1`, `0 < c₁`, and
`1 < lpaaReproductionNumber b μl μp μa < Real.exp 1`, `lpaaPositiveState b μl μp μa c₁ 0` is
locally asymptotically stable under `lpaaStep b μl μp μa c₁ 0`. -/
theorem isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState_c₂_zero {b μl μp μa c₁ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < Real.exp 1) :
    IsDiscreteLocallyAsymptoticallyStable (lpaaStep b μl μp μa c₁ 0)
      (lpaaPositiveState b μl μp μa c₁ 0) := by
  let est := lpaaPositiveState b μl μp μa c₁ 0
  let J := lpaaJacobian b μl μp μa c₁ 0 est
  have hc : 0 < c₁ + 0 := by linarith
  have ha₂_c₁ : lpaaPositiveMature b μl μp μa c₁ 0 < 1 / c₁ :=
    (lpaaPositiveMature_lt_one_div_iff hb hμl hμp hμa₀ hc₁ hc).mpr (by simpa using hR₀_lt)
  have hc₁_mul : c₁ * est 3 < 1 := by
    simpa only [est, lpaaPositiveState_three] using (lt_div_iff₀' hc₁).mp ha₂_c₁
  have h03 : 0 < J 0 3 := by
    simp only [J, lpaaJacobian_zero_three]
    exact mul_pos (mul_pos hb (sub_pos.mpr hc₁_mul)) (Real.exp_pos _)
  have h10 : 0 < J 1 0 := by simpa [J] using sub_pos.mpr hμl
  have h21 : 0 < J 2 1 := by simpa [J] using sub_pos.mpr hμp
  have h32 : 0 < J 3 2 := by simp [J]
  have h33 : 0 ≤ J 3 3 := by simpa [J] using sub_nonneg.mpr hμa₁
  have hnn : ∀ i j, 0 ≤ J i j := fun i j ↦
    forall_lpaaJacobian_entries (P := fun f ↦ 0 ≤ f est)
      le_rfl h03.le h10.le h21.le h32.le h33 i j
  have hirr : J.IsIrreducible := isIrreducible_of_lpaaCycle hnn h03 h10 h21 h32
  obtain ⟨hv, hle, hlt0⟩ :=
    subinvariance_lpaaJacobian_lpaaPositiveState hb hμl hμp hμa₀ hc₁ le_rfl hR₀_gt
  exact isDiscreteLocallyAsymptoticallyStable_of_isIrreducible_mulVec_le_of_lt
    (isFixedPt_lpaaPositiveState hb hμl hμp hμa₀ hc.ne').eq
    (hasFDerivAt_lpaaStep b μl μp μa c₁ 0 est) hirr hv hle ⟨0, hlt0⟩

end PositiveSteadyState

/-! ### 5. Trajectory Jacobian Cocycle and Rescaled Finite-Time Lyapunov Exponents -/

section LyapunovCocycle

/-- The $n$-step trajectory Jacobian cocycle $J_{n-1} \cdots J_0$ along the forward orbit of `x`
under `lpaaStep b μl μp μa c₁ c₂`. -/
noncomputable def lpaaJacobianCocycle (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    ℕ → Matrix (Fin 4) (Fin 4) ℝ :=
  fun n ↦ Nat.rec 1
    (fun k acc ↦ lpaaJacobian b μl μp μa c₁ c₂ ((lpaaStep b μl μp μa c₁ c₂)^[k] x) * acc) n

theorem lpaaJacobianCocycle_def (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) (n : ℕ) :
    lpaaJacobianCocycle b μl μp μa c₁ c₂ x n = Nat.rec 1
      (fun k acc ↦ lpaaJacobian b μl μp μa c₁ c₂ ((lpaaStep b μl μp μa c₁ c₂)^[k] x) * acc) n := rfl

@[simp, grind =] theorem lpaaJacobianCocycle_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaJacobianCocycle b μl μp μa c₁ c₂ x 0 = 1 := rfl

@[simp, grind =] theorem lpaaJacobianCocycle_succ (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) (n : ℕ) :
    lpaaJacobianCocycle b μl μp μa c₁ c₂ x (n + 1) =
      lpaaJacobian b μl μp μa c₁ c₂ ((lpaaStep b μl μp μa c₁ c₂)^[n] x) *
        lpaaJacobianCocycle b μl μp μa c₁ c₂ x n := rfl

/-- At any fixed point `xstar` of `lpaaStep`, the $n$-step Jacobian cocycle equals the $n$-th matrix
power of `lpaaJacobian` at `xstar`. -/
theorem lpaaJacobianCocycle_of_isFixedPt {b μl μp μa c₁ c₂ : ℝ} {xstar : Fin 4 → ℝ}
    (hfix : Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) xstar) (n : ℕ) :
    lpaaJacobianCocycle b μl μp μa c₁ c₂ xstar n =
      lpaaJacobian b μl μp μa c₁ c₂ xstar ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [lpaaJacobianCocycle_succ, hfix.iterate n, ih, pow_succ']

/-- Chain-rule formula for the Fréchet derivative of the $n$-th iterate `(lpaaStep ...)^[n]` at any
state `x : Fin 4 → ℝ`, governed by `lpaaJacobianCocycle`. -/
theorem hasFDerivAt_iterate_lpaaStep (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) (n : ℕ) :
    HasFDerivAt ((lpaaStep b μl μp μa c₁ c₂)^[n])
      (Matrix.mulVecLin (lpaaJacobianCocycle b μl μp μa c₁ c₂ x n)).toContinuousLinearMap x := by
  induction n with
  | zero =>
    refine (hasFDerivAt_id x).congr_fderiv ?_
    ext v i; simp
  | succ n ih =>
    rw [Function.iterate_succ']
    refine ((hasFDerivAt_lpaaStep b μl μp μa c₁ c₂
      ((lpaaStep b μl μp μa c₁ c₂)^[n] x)).comp x ih).congr_fderiv ?_
    ext v i; simp [lpaaJacobianCocycle_succ, Matrix.mulVec_mulVec]

/-- Identification of `lpaaJacobianCocycle` with the right-to-left ordered list product
`J_{t-1} \cdots J_0` along the trajectory of `x`. -/
theorem prod_reverse_range_lpaaJacobian_eq_cocycle
    (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) (t : ℕ) :
    ((List.range t).reverse.map
      (fun k ↦ lpaaJacobian b μl μp μa c₁ c₂ ((lpaaStep b μl μp μa c₁ c₂)^[k] x))).prod =
      lpaaJacobianCocycle b μl μp μa c₁ c₂ x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ih, lpaaJacobianCocycle_succ]

/-- Sequentially normalized matrix product $U_t$ in Dennis et al.'s rescaled Lyapunov-exponent
algorithm under the Frobenius norm, initialized by $U_0 = I$ and updated via
$U_{k+1} = \|J_k U_k\|^{-1} (J_k U_k)$. -/
noncomputable def rescaledMatrixProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ :=
  fun t ↦ Nat.rec 1 (fun k U ↦ ‖J k * U‖⁻¹ • (J k * U)) t

theorem rescaledMatrixProduct_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    rescaledMatrixProduct J t = Nat.rec 1 (fun k U ↦ ‖J k * U‖⁻¹ • (J k * U)) t := rfl

/-- Scalar rescaling factor $s_k = \|J_k U_k\|$ at step `k` in Dennis et al.'s Frobenius-norm
Lyapunov-exponent algorithm (0-indexed so `rescaledNormFactor J 0 = ‖J 0‖` corresponds to
$s_1 = \|\mathbf{J}_1\|$). -/
noncomputable def rescaledNormFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  ‖J k * rescaledMatrixProduct J k‖

theorem rescaledNormFactor_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    rescaledNormFactor J k = ‖J k * rescaledMatrixProduct J k‖ := rfl

@[simp, grind =] theorem rescaledMatrixProduct_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) : rescaledMatrixProduct J 0 = 1 := rfl

@[simp, grind =] theorem rescaledMatrixProduct_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    rescaledMatrixProduct J (k + 1) =
      (rescaledNormFactor J k)⁻¹ • (J k * rescaledMatrixProduct J k) := rfl

@[simp, grind =] theorem rescaledNormFactor_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) : rescaledNormFactor J 0 = ‖J 0‖ := by
  simp [rescaledNormFactor_def]

theorem rescaledNormFactor_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (k : ℕ) : 0 ≤ rescaledNormFactor J k := norm_nonneg _

/-- The sequentially rescaled state `rescaledMatrixProduct J t` coincides with the right-to-left
product $S_{t-1} \cdots S_0$ of the individual stepwise rescaled matrices
$S_k = s_k^{-1} J_k$. -/
theorem prod_reverse_range_smul_inv_eq_rescaledMatrixProduct
    {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    ((List.range t).reverse.map (fun k ↦ (rescaledNormFactor J k)⁻¹ • J k)).prod =
      rescaledMatrixProduct J t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ih, Matrix.smul_mul, rescaledMatrixProduct_succ]

/-- Exact factorization of the unrescaled matrix product $J_{t-1} \cdots J_0$ as the scalar product
$\prod_{k < t} s_k$ times `rescaledMatrixProduct J t` for every `t : ℕ`. -/
theorem prod_reverse_range_eq_prod_smul_rescaledMatrixProduct
    {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    ((List.range t).reverse.map J).prod =
      (∏ k ∈ Finset.range t, rescaledNormFactor J k) • rescaledMatrixProduct J t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons, List.prod_cons, Finset.prod_range_succ,
      rescaledMatrixProduct_succ, ih, Matrix.mul_smul]
    by_cases hs : rescaledNormFactor J t = 0
    · have hzero : J t * rescaledMatrixProduct J t = 0 :=
        norm_eq_zero.mp (by rwa [← rescaledNormFactor_def])
      simp [hs, hzero]
    · rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- For every `t ≥ 1`, the product of the rescaling scalars `rescaledNormFactor J k` over `k < t`
equals the Frobenius norm `‖J_{t-1} \cdots J_0‖` of the unrescaled matrix product. -/
theorem prod_rescaledNormFactor_eq_norm_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) {t : ℕ} (ht : 0 < t) :
    ∏ k ∈ Finset.range t, rescaledNormFactor J k = ‖((List.range t).reverse.map J).prod‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [prod_reverse_range_eq_prod_smul_rescaledMatrixProduct, norm_smul]
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.range (m + 1), rescaledNormFactor J k :=
    Finset.prod_nonneg fun k _ ↦ rescaledNormFactor_nonneg J k
  rw [Real.norm_of_nonneg hprod_nn]
  by_cases hs : rescaledNormFactor J m = 0
  · have hp0 : ∏ k ∈ Finset.range (m + 1), rescaledNormFactor J k = 0 := by
      rw [Finset.prod_range_succ, hs, mul_zero]
    rw [hp0, zero_mul]
  · have hs_pos : 0 < rescaledNormFactor J m :=
      (rescaledNormFactor_nonneg J m).lt_of_ne' hs
    have hnorm1 : ‖rescaledMatrixProduct J (m + 1)‖ = 1 := by
      rw [rescaledMatrixProduct_succ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        ← rescaledNormFactor_def, inv_mul_cancel₀ hs]
    rw [hnorm1, mul_one]

/-- Logarithmic telescoping identity for Dennis et al.'s rescaling factors: whenever `0 < t` and
the unrescaled product $J_{t-1} \cdots J_0$ is nonzero, every rescaling scalar $s_k$ (`k < t`) is
strictly positive and $\sum_{k < t} \ln s_k = \ln \|J_{t-1} \cdots J_0\|$. -/
theorem sum_log_rescaledNormFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) {t : ℕ} (ht : 0 < t)
    (hprod : ((List.range t).reverse.map J).prod ≠ 0) :
    (∀ k ∈ Finset.range t, 0 < rescaledNormFactor J k) ∧
      ∑ k ∈ Finset.range t, Real.log (rescaledNormFactor J k) =
        Real.log ‖((List.range t).reverse.map J).prod‖ := by
  have heq := prod_rescaledNormFactor_eq_norm_prod J ht
  have hnorm_pos : 0 < ‖((List.range t).reverse.map J).prod‖ := norm_pos_iff.mpr hprod
  have hprod_ne : ∏ k ∈ Finset.range t, rescaledNormFactor J k ≠ 0 := by
    rw [heq]; exact hnorm_pos.ne'
  have hsk_ne : ∀ k ∈ Finset.range t, rescaledNormFactor J k ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod_ne
  have hsk_pos : ∀ k ∈ Finset.range t, 0 < rescaledNormFactor J k := fun k hk ↦
    (rescaledNormFactor_nonneg J k).lt_of_ne' (hsk_ne k hk)
  refine ⟨hsk_pos, ?_⟩
  rw [← heq, Real.log_prod hsk_ne]

/-- Dennis et al.'s finite-time Lyapunov exponent identity: for `0 < t` and nonzero matrix product
$J_{t-1} \cdots J_0$, the average log-rescaling sum $(1 / t) \sum_{k < t} \ln s_k$ equals
$(1 / t) \ln \|J_{t-1} \cdots J_0\|$. -/
theorem one_div_mul_sum_log_rescaledNormFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) {t : ℕ} (ht : 0 < t)
    (hprod : ((List.range t).reverse.map J).prod ≠ 0) :
    (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, Real.log (rescaledNormFactor J k) =
      (1 / (t : ℝ)) * Real.log ‖((List.range t).reverse.map J).prod‖ := by
  rw [(sum_log_rescaledNormFactor J ht hprod).2]

/-- Specialization of Dennis et al.'s rescaled finite-time Lyapunov exponent identity to any orbit
of `lpaaStep` with `0 < t` and `lpaaJacobianCocycle b μl μp μa c₁ c₂ x t ≠ 0`. -/
theorem one_div_mul_sum_log_rescaledNormFactor_lpaaStep
    {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ} {t : ℕ} (ht : 0 < t)
    (hcoc : lpaaJacobianCocycle b μl μp μa c₁ c₂ x t ≠ 0) :
    (1 / (t : ℝ)) * ∑ k ∈ Finset.range t,
      Real.log (rescaledNormFactor
        (fun i ↦ lpaaJacobian b μl μp μa c₁ c₂ ((lpaaStep b μl μp μa c₁ c₂)^[i] x)) k) =
      (1 / (t : ℝ)) * Real.log ‖lpaaJacobianCocycle b μl μp μa c₁ c₂ x t‖ := by
  rw [← prod_reverse_range_lpaaJacobian_eq_cocycle] at hcoc ⊢
  exact one_div_mul_sum_log_rescaledNormFactor _ ht hcoc

private lemma frobenius_norm_le_of_abs_le {M : Matrix (Fin 4) (Fin 4) ℝ} {B : ℝ}
    (hM : ∀ i j, |M i j| ≤ B) :
    ‖M‖ ≤ (∑ i : Fin 4, ∑ j : Fin 4, ‖Matrix.single i j (1 : ℝ)‖) * B := by
  have hdecomp : M = ∑ i : Fin 4, ∑ j : Fin 4, M i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [hxa]) (by simp),
      Finset.sum_eq_single b (fun y _ hyb ↦ by simp [hyb]) (by simp)]
    simp
  calc ‖M‖
      = ‖∑ i : Fin 4, ∑ j : Fin 4, M i j • Matrix.single i j (1 : ℝ)‖ := by rw [← hdecomp]
    _ ≤ ∑ i : Fin 4, ‖∑ j : Fin 4, M i j • Matrix.single i j (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖M i j • Matrix.single i j (1 : ℝ)‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = ∑ i : Fin 4, ∑ j : Fin 4, |M i j| * ‖Matrix.single i j (1 : ℝ)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, B * ‖Matrix.single i j (1 : ℝ)‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _)
    _ = (∑ i : Fin 4, ∑ j : Fin 4, ‖Matrix.single i j (1 : ℝ)‖) * B := by
        simp_rw [mul_comm B, ← Finset.sum_mul]

/-- At any Schur-stable fixed point `xstar` of `lpaaStep`, there exist a strictly negative bound
`lam < 0` and a time horizon `T ≥ 1` such that for every `t ≥ T`, either the Jacobian cocycle
vanishes (`lpaaJacobianCocycle ... xstar t = 0`) or the finite-time Lyapunov exponent satisfies
`(1 / t) * Real.log ‖lpaaJacobianCocycle ... xstar t‖ ≤ lam < 0`. -/
theorem exists_neg_lyapunov_bound_of_isFixedPt_of_isSchurStable
    {b μl μp μa c₁ c₂ : ℝ} {xstar : Fin 4 → ℝ}
    (hfix : Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) xstar)
    (hJ : (lpaaJacobian b μl μp μa c₁ c₂ xstar).IsSchurStable) :
    ∃ lam : ℝ, lam < 0 ∧ ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      lpaaJacobianCocycle b μl μp μa c₁ c₂ xstar t = 0 ∨
        (1 / (t : ℝ)) * Real.log ‖lpaaJacobianCocycle b μl μp μa c₁ c₂ xstar t‖ ≤ lam := by
  let J := lpaaJacobian b μl μp μa c₁ c₂ xstar
  have hρ_lt : Matrix.perronRoot J < 1 := Matrix.isSchurStable_iff_perronRoot_lt_one.mp hJ
  obtain ⟨C, hC_pos, ρ, hρ_mem, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ_lt
  let S₀ : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ‖Matrix.single i j (1 : ℝ)‖
  let M₀ : ℝ := max (S₀ * C) 1
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_mem.1 hρ_mem.2
  let δ : ℝ := -Real.log ρ / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log M₀ / δ)
  let T : ℕ := max N 1
  refine ⟨Real.log ρ / 2, by linarith, T, le_max_right N 1, fun t ht ↦ ?_⟩
  rw [or_iff_not_imp_left]
  intro hne
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have ht1 : 1 ≤ t := (le_max_right N 1).trans ht
    exact Nat.cast_pos.mpr (by omega)
  have hcoc_eq : lpaaJacobianCocycle b μl μp μa c₁ c₂ xstar t = J ^ t :=
    lpaaJacobianCocycle_of_isFixedPt hfix t
  rw [hcoc_eq] at hne ⊢
  have hnorm_le : ‖J ^ t‖ ≤ M₀ * ρ ^ t := by
    calc ‖J ^ t‖
        ≤ S₀ * (C * ρ ^ t) := frobenius_norm_le_of_abs_le (hbound t)
      _ = (S₀ * C) * ρ ^ t := by ring
      _ ≤ M₀ * ρ ^ t :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ_mem.1.le t)
  have hlog_le : Real.log ‖J ^ t‖ ≤ Real.log M₀ + (t : ℝ) * Real.log ρ := by
    calc Real.log ‖J ^ t‖
        ≤ Real.log (M₀ * ρ ^ t) := Real.log_le_log (norm_pos_iff.mpr hne) hnorm_le
      _ = Real.log M₀ + Real.log (ρ ^ t) :=
          Real.log_mul hM₀_pos.ne' (pow_pos hρ_mem.1 t).ne'
      _ = Real.log M₀ + (t : ℝ) * Real.log ρ := by rw [Real.log_pow]
  have hTN : (N : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ((le_max_left N 1).trans ht)
  have hdiv_M₀ : Real.log M₀ / (t : ℝ) ≤ δ := by
    have hlt_N : Real.log M₀ < δ * (N : ℝ) := by
      linarith [(div_lt_iff₀ hδ_pos).mp hN]
    have hle_t : Real.log M₀ ≤ δ * (t : ℝ) :=
      hlt_N.le.trans (mul_le_mul_of_nonneg_left hTN hδ_pos.le)
    exact (div_le_iff₀ ht_pos).mpr hle_t
  have hstep1 : (1 / (t : ℝ)) * Real.log ‖J ^ t‖ ≤ Real.log M₀ / (t : ℝ) + Real.log ρ := by
    calc (1 / (t : ℝ)) * Real.log ‖J ^ t‖
        ≤ (1 / (t : ℝ)) * (Real.log M₀ + (t : ℝ) * Real.log ρ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = Real.log M₀ / (t : ℝ) + Real.log ρ := by
          have htne : (t : ℝ) ≠ 0 := ht_pos.ne'
          field_simp
  dsimp only [δ] at hdiv_M₀
  linarith

/-- Under the hypotheses of local stability of `lpaaPositiveState` with `0 < c₁` and `0 < c₂`, the
Jacobian cocycle at `lpaaPositiveState` is nonzero for every horizon `t : ℕ` (since $J(E^*)$ is
irreducible). -/
theorem lpaaJacobianCocycle_lpaaPositiveState_ne_zero {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbound : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂)
    (t : ℕ) :
    lpaaJacobianCocycle b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂) t ≠ 0 := by
  have hc : c₁ + c₂ ≠ 0 := by linarith
  rw [lpaaJacobianCocycle_of_isFixedPt (isFixedPt_lpaaPositiveState hb hμl hμp hμa hc) t]
  have hirr := isIrreducible_lpaaJacobian_lpaaPositiveState hb hμl hμp hμa hc₁ hc₂ hbound
  obtain ⟨r, hr, u, hu, hJu⟩ := hirr.exists_mulVec_eq_smul
  intro hpow0
  have hvec : (lpaaJacobian b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂) ^ t) *ᵥ u =
      r ^ t • u := Matrix.pow_mulVec_eq_pow_smul hJu t
  rw [hpow0, Matrix.zero_mulVec] at hvec
  have h0 : 0 = r ^ t * u 0 := congr_fun hvec 0
  exact (mul_pos (pow_pos hr t) (hu 0)).ne h0

/-- At the locally asymptotically stable positive steady state `E*`, every rescaled finite-time
Lyapunov exponent `(1 / t) * ∑ k < t, ln s_k` is uniformly bounded above by a strictly negative
constant `lam < 0` for all sufficiently large `t ≥ T`. -/
theorem exists_neg_lyapunov_bound_lpaaPositiveState {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂) :
    let est := lpaaPositiveState b μl μp μa c₁ c₂
    ∃ lam : ℝ, lam < 0 ∧ ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (1 / (t : ℝ)) * ∑ k ∈ Finset.range t,
        Real.log (rescaledNormFactor
          (fun i ↦ lpaaJacobian b μl μp μa c₁ c₂ ((lpaaStep b μl μp μa c₁ c₂)^[i] est)) k) ≤
        lam := by
  intro est
  have hc : c₁ + c₂ ≠ 0 := by linarith
  obtain ⟨lam, hlam, T, hT, hbound⟩ :=
    exists_neg_lyapunov_bound_of_isFixedPt_of_isSchurStable
      (isFixedPt_lpaaPositiveState hb hμl hμp hμa hc)
      (isSchurStable_lpaaJacobian_lpaaPositiveState hb hμl hμp hμa hc₁ hc₂ hR₀_gt hR₀_lt)
  refine ⟨lam, hlam, T, hT, fun t ht ↦ ?_⟩
  have hne := lpaaJacobianCocycle_lpaaPositiveState_ne_zero hb hμl hμp hμa hc₁ hc₂ hR₀_lt t
  have ht_pos : 0 < t := by omega
  rw [one_div_mul_sum_log_rescaledNormFactor_lpaaStep ht_pos hne]
  exact (hbound t ht).resolve_left hne

end LyapunovCocycle

/-! ### 6. Concrete Parameter Witnesses on `Fin 4 → ℝ` -/

section Witnesses

/-- Concrete Perron–Frobenius witness for `lpaaInherentMatrix` at
`(b, μl, μp, μa) = (1/2, 1/2, 1/2, 1/2)`: every entry of `(lpaaInherentMatrix ...)^6` is strictly
positive, normalized strictly positive right and left Perron eigenvectors exist, and
`Matrix.perronRoot ... < 1`. -/
theorem witness_perronFrobenius_lpaaInherentMatrix :
    (∀ i j : Fin 4, 0 < ((lpaaInherentMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2)) ^ 6) i j) ∧
      (∃ u v : Fin 4 → ℝ,
        (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
          lpaaInherentMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2) *ᵥ u =
            Matrix.perronRoot (lpaaInherentMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2)) • u ∧
          (lpaaInherentMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2))ᵀ *ᵥ v =
            Matrix.perronRoot (lpaaInherentMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2)) • v ∧
          v ⬝ᵥ u = 1) ∧
      Matrix.perronRoot (lpaaInherentMatrix (1 / 2) (1 / 2) (1 / 2) (1 / 2)) < 1 := by
  have hR₀ : lpaaReproductionNumber (1 / 2) (1 / 2) (1 / 2) (1 / 2) < 1 := by
    rw [lpaaReproductionNumber_def]
    norm_num
  exact ⟨pow_six_lpaaInherentMatrix_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    exists_pos_right_left_eigenvectors_lpaaInherentMatrix
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    (perronRoot_lpaaInherentMatrix_lt_one_iff
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr hR₀⟩

/-- Concrete subcritical witness `(b, μl, μp, μa, c₁, c₂) = (1/2, 1/2, 1/2, 1/2, 1, 1)` on
`Fin 4 → ℝ`: `R₀ = 1 / 4 < 1`, and `lpaaExtinctionState` is both locally asymptotically stable on
`Fin 4 → ℝ` and globally asymptotically stable on `{x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem witness_subcritical_lpaaExtinctionState :
    lpaaReproductionNumber (1 / 2) (1 / 2) (1 / 2) (1 / 2) < 1 ∧
      IsDiscreteLocallyAsymptoticallyStable
        (lpaaStep (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1) lpaaExtinctionState ∧
      IsDiscreteGloballyAsymptoticallyStableIn
        (lpaaStep (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1)
        {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState := by
  have hR₀ : lpaaReproductionNumber (1 / 2) (1 / 2) (1 / 2) (1 / 2) < 1 := by
    rw [lpaaReproductionNumber_def]
    norm_num
  exact ⟨hR₀,
    isDiscreteLocallyAsymptoticallyStable_lpaaExtinctionState 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR₀,
    isDiscreteGloballyAsymptoticallyStableIn_lpaaExtinctionState
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR₀⟩

/-- Concrete supercritical locally-stable witness
`(b, μl, μp, μa, c₁, c₂) = (2, 1/2, 1/2, 1/4, 1, 1)` on `Fin 4 → ℝ`: `1 < R₀ = 2 < exp 2`,
`lpaaExtinctionState` is Lyapunov unstable, and `lpaaPositiveState` is strictly positive and
locally asymptotically stable. -/
theorem witness_supercritical_lpaaPositiveState :
    1 < lpaaReproductionNumber 2 (1 / 2) (1 / 2) (1 / 4) ∧
      lpaaReproductionNumber 2 (1 / 2) (1 / 2) (1 / 4) <
        lpaaLocalStabilityBound (1 / 4) 1 1 ∧
      ¬ IsDiscreteLyapunovStableIn
          (lpaaStep 2 (1 / 2) (1 / 2) (1 / 4) 1 1)
          {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState ∧
      IsDiscreteLocallyAsymptoticallyStable
        (lpaaStep 2 (1 / 2) (1 / 2) (1 / 4) 1 1)
        (lpaaPositiveState 2 (1 / 2) (1 / 2) (1 / 4) 1 1) := by
  have hR₀_eq : lpaaReproductionNumber 2 (1 / 2) (1 / 2) (1 / 4) = 2 := by
    rw [lpaaReproductionNumber_def]
    norm_num
  have hR₀_gt : 1 < lpaaReproductionNumber 2 (1 / 2) (1 / 2) (1 / 4) := by linarith
  have hexp2 : (2 : ℝ) < Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hexp6 : (2 : ℝ) < Real.exp 6 := by
    have := Real.add_one_le_exp (6 : ℝ)
    linarith
  have hR₀_lt : lpaaReproductionNumber 2 (1 / 2) (1 / 2) (1 / 4) <
      lpaaLocalStabilityBound (1 / 4) 1 1 := by
    rw [hR₀_eq, lpaaLocalStabilityBound_def, lt_min_iff]
    refine ⟨?_, ?_⟩
    · rw [show (1 : ℝ) + 1 / 1 = 2 by norm_num]
      exact hexp2
    · rw [show ((1 - (1 / 4 : ℝ)) / (1 / 4)) * (1 + 1 / 1) = 6 by norm_num]
      exact hexp6
  exact ⟨hR₀_gt, hR₀_lt,
    not_isDiscreteLyapunovStableIn_lpaaExtinctionState 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR₀_gt,
    isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR₀_gt hR₀_lt⟩

end Witnesses

end Papers.arxiv_2411_14603
