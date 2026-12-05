module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Near-Field
   Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks", arXiv:2408.01684
   (v1), https://arxiv.org/abs/2408.01684v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01684.AlgorithmConvergence
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compact Four-Block Feasibility and Smooth $C^1$ WMMSE Objective for Algorithm 1

This module sets up the four-block ambient product spaces, uniform Frobenius-norm and Loewner bounds
on the optimal WMMSE combining and weight matrices $(\mathbf{U}^{\mathrm{opt}},
\mathbf{Z}^{\mathrm{opt}})$, closed compact coordinate feasible sets `simBlockSet`, and the
globally $C^1$ negative WMMSE objective `smoothNegWmmseObj` agreeing with `-weightedWmmseObj` on a
neighborhood of the feasible set, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for `arXiv:2408.01684v1`.

## Main declarations

* `Papers.arxiv_2408_01684.SimBlockSpace`, `Papers.arxiv_2408_01684.simBlockVec`,
  `Papers.arxiv_2408_01684.simBlockVec_eta`: four-block ambient normed product spaces and block
  packing map for $(\mathbf{U}, \mathbf{Z}, \mathbf{P}, \mathbf{\Phi})$.
* `Papers.arxiv_2408_01684.optCombiningNormBound`,
  `Papers.arxiv_2408_01684.norm_userOptCombining_le`,
  `Papers.arxiv_2408_01684.optWeightNormBound`,
  `Papers.arxiv_2408_01684.posSemidef_userOptWeight_sub_one`,
  `Papers.arxiv_2408_01684.norm_userOptWeight_le`: uniform Frobenius-norm and Loewner bounds on
  optimal combining matrices $\mathbf{U}^{\mathrm{opt}}_k$ and WMMSE weights
  $\mathbf{Z}^{\mathrm{opt}}_k$.
* `Papers.arxiv_2408_01684.simBlockSet`, `Papers.arxiv_2408_01684.isClosed_simBlockSet`,
  `Papers.arxiv_2408_01684.isCompact_simBlockSet`,
  `Papers.arxiv_2408_01684.isCompact_pi_simBlockSet`: closed compact blockwise constraint sets.
* `Papers.arxiv_2408_01684.logExt`, `Papers.arxiv_2408_01684.contDiff_one_logExt`,
  `Papers.arxiv_2408_01684.smoothNegWmmseObj`,
  `Papers.arxiv_2408_01684.smoothNegWmmseObj_eq_neg_weightedWmmseObj`,
  `Papers.arxiv_2408_01684.contDiff_one_smoothNegWmmseObj`: globally $C^1$ negative WMMSE
  objective coinciding with `-weightedWmmseObj` on `simBlockSet`.

## Source correspondence

* Section IV.A.5, Algorithm 1, lines 326–340: ambient blocks, compact
  truncation bounds, and smooth reformulation of the WMMSE objective for stationary-point analysis.
-/

public section

namespace Papers.arxiv_2408_01684

open Matrix Filter Set Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### Four-Block Product Ambient Spaces and Coordinate Packing -/

/-- Ambient coordinate types for the four Algorithm 1 block variables
$(\mathbf{U}, \mathbf{Z}, \mathbf{P}, \mathbf{\Phi})$. -/
abbrev SimBlockSpace (K M N m : ℕ) : Fin 4 → Type := fun i ↦
  match i with
  | ⟨0, _⟩ => Fin K → Matrix (Fin M) (Fin M) ℂ
  | ⟨1, _⟩ => Fin K → Matrix (Fin M) (Fin M) ℂ
  | ⟨2, _⟩ => Fin K → Matrix (Fin M) (Fin M) ℂ
  | ⟨3, _⟩ => Fin (m + 1) → Fin N → ℂ

/-- Frobenius product normed additive commutative group structure on each Algorithm 1 block. -/
noncomputable scoped instance instNormedAddCommGroupSimBlockSpace
    (K M N m : ℕ) (i : Fin 4) :
    NormedAddCommGroup (SimBlockSpace K M N m i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance
  | ⟨3, _⟩ => inferInstance

/-- Real normed space structure on each Algorithm 1 block. -/
noncomputable scoped instance instNormedSpaceSimBlockSpace
    (K M N m : ℕ) (i : Fin 4) :
    NormedSpace ℝ (SimBlockSpace K M N m i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance
  | ⟨3, _⟩ => inferInstance

/-- Finite-dimensionality over $\mathbb{R}$ of each Algorithm 1 block. -/
scoped instance instFiniteDimensionalSimBlockSpace (K M N m : ℕ) (i : Fin 4) :
    FiniteDimensional ℝ (SimBlockSpace K M N m i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance
  | ⟨3, _⟩ => inferInstance

/-- Packs the four Algorithm 1 blocks $(\mathbf{U}, \mathbf{Z}, \mathbf{P}, \mathbf{\Phi})$ into
a dependent vector in `∀ i : Fin 4, SimBlockSpace K M N m i`. -/
def simBlockVec {K M N m : ℕ}
    (U Z P : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ) :
    ∀ i : Fin 4, SimBlockSpace K M N m i := fun i ↦
  match i with
  | ⟨0, _⟩ => U
  | ⟨1, _⟩ => Z
  | ⟨2, _⟩ => P
  | ⟨3, _⟩ => Φ

/-- Evaluation of `simBlockVec` at block `0` ($\mathbf{U}$). -/
@[simp, grind =]
theorem simBlockVec_zero {K M N m : ℕ}
    (U Z P : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ) :
    simBlockVec U Z P Φ 0 = U := by rfl

/-- Evaluation of `simBlockVec` at block `1` ($\mathbf{Z}$). -/
@[simp, grind =]
theorem simBlockVec_one {K M N m : ℕ}
    (U Z P : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ) :
    simBlockVec U Z P Φ 1 = Z := by rfl

/-- Evaluation of `simBlockVec` at block `2` ($\mathbf{P}$). -/
@[simp, grind =]
theorem simBlockVec_two {K M N m : ℕ}
    (U Z P : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ) :
    simBlockVec U Z P Φ 2 = P := by rfl

/-- Evaluation of `simBlockVec` at block `3` ($\mathbf{\Phi}$). -/
@[simp, grind =]
theorem simBlockVec_three {K M N m : ℕ}
    (U Z P : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ) :
    simBlockVec U Z P Φ 3 = Φ := by rfl

/-- Eta reconstruction identity for dependent four-block vectors. -/
theorem simBlockVec_eta {K M N m : ℕ} (z : ∀ i : Fin 4, SimBlockSpace K M N m i) :
    simBlockVec (z 0) (z 1) (z 2) (z 3) = z := by
  funext i
  fin_cases i <;> rfl

/-- Block-0 coordinate update expressed via `simBlockVec`. -/
@[simp]
theorem function_update_zero_eq_simBlockVec {K M N m : ℕ}
    (z : ∀ i : Fin 4, SimBlockSpace K M N m i) (y : SimBlockSpace K M N m 0) :
    Function.update z 0 y = simBlockVec y (z 1) (z 2) (z 3) := by
  ext i; fin_cases i <;> rfl

/-- Block-1 coordinate update expressed via `simBlockVec`. -/
@[simp]
theorem function_update_one_eq_simBlockVec {K M N m : ℕ}
    (z : ∀ i : Fin 4, SimBlockSpace K M N m i) (y : SimBlockSpace K M N m 1) :
    Function.update z 1 y = simBlockVec (z 0) y (z 2) (z 3) := by
  ext i; fin_cases i <;> rfl

/-- Block-2 coordinate update expressed via `simBlockVec`. -/
@[simp]
theorem function_update_two_eq_simBlockVec {K M N m : ℕ}
    (z : ∀ i : Fin 4, SimBlockSpace K M N m i) (y : SimBlockSpace K M N m 2) :
    Function.update z 2 y = simBlockVec (z 0) (z 1) y (z 3) := by
  ext i; fin_cases i <;> rfl

/-- Block-3 coordinate update expressed via `simBlockVec`. -/
@[simp]
theorem function_update_three_eq_simBlockVec {K M N m : ℕ}
    (z : ∀ i : Fin 4, SimBlockSpace K M N m i) (y : SimBlockSpace K M N m 3) :
    Function.update z 3 y = simBlockVec (z 0) (z 1) (z 2) y := by
  ext i; fin_cases i <;> rfl

/-! ### Uniform Norm Bounds, Loewner Positivity, and Compact Product Feasibility -/

/-- Uniform Frobenius-norm upper bound on `userOptCombining` across all feasible $(\mathbf{P},
\mathbf{\Phi})$. -/
noncomputable def optCombiningNormBound (K M N m : ℕ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) : ℝ :=
  ((M : ℝ) / σ ^ 2) * (Real.sqrt N * (∏ j : Fin m, ‖W j‖) * Real.sqrt P_max) *
    (∑ k : Fin K, ‖H k‖ * ‖W1 k‖)

/-- Non-negativity of `optCombiningNormBound`. -/
theorem optCombiningNormBound_nonneg (K M N m : ℕ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) :
    0 ≤ optCombiningNormBound K M N m H W W1 σ P_max := by
  unfold optCombiningNormBound
  positivity

/-- Uniform Frobenius-norm bound on `userOptCombining` when $\sigma > 0$, $\mathbf{\Phi}$ is
unit-modulus, and $\mathbf{P}$ satisfies the power constraint. -/
theorem norm_userOptCombining_le {K M N m : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) {σ P_max : ℝ} (hσ : 0 < σ)
    (hΦ : ∀ l, IsUnitModulus (Φ l)) (hP : SatisfiesPowerConstraint P P_max) (k : Fin K) :
    ‖userOptCombining H (simChain m Φ W) W1 P σ k‖ ≤
      optCombiningNormBound K M N m H W W1 σ P_max := by
  set G := simChain m Φ W
  set Q := interferenceNoiseCov (H k) G W1 P σ k
  set F := effectiveUserChannel (H k) G (W1 k) (P k)
  set S := ∑ i ∈ Finset.univ.erase k,
    effectiveUserChannel (H k) G (W1 i) (P i) * (effectiveUserChannel (H k) G (W1 i) (P i))ᴴ
  have hS : (S + F * Fᴴ).PosSemidef :=
    (posSemidef_interferenceSum (H k) G W1 P k).add (Matrix.posSemidef_self_mul_conjTranspose F)
  have hQ_eq : Q + F * Fᴴ =
      (S + F * Fᴴ) + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    dsimp only [Q, S]
    rw [interferenceNoiseCov_def]
    abel
  have hinv_le : ‖(Q + F * Fᴴ)⁻¹‖ ≤ (M : ℝ) / σ ^ 2 := by
    rw [hQ_eq]
    exact norm_inv_le_of_posSemidef_add_smul hS hσ
  have hG_le : ‖G‖ ≤ Real.sqrt N * ∏ j : Fin m, ‖W j‖ :=
    frobenius_norm_simChain_le m Φ W hΦ
  have hPk_sq : ‖P k‖ ^ 2 ≤ P_max :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖P j‖) (Finset.mem_univ k)).trans
      ((satisfiesPowerConstraint_iff P P_max).mp hP)
  have hPk_le : ‖P k‖ ≤ Real.sqrt P_max := Real.le_sqrt_of_sq_le hPk_sq
  have hF_le : ‖F‖ ≤
      (Real.sqrt N * (∏ j : Fin m, ‖W j‖) * Real.sqrt P_max) *
        (∑ j : Fin K, ‖H j‖ * ‖W1 j‖) := by
    have h1 : ‖F‖ ≤ ‖H k‖ * ‖G‖ * ‖W1 k‖ * ‖P k‖ := by
      rw [show F = H k * G * W1 k * P k from effectiveUserChannel_def _ _ _ _]
      calc ‖H k * G * W1 k * P k‖
          ≤ ‖H k * G * W1 k‖ * ‖P k‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖H k * G‖ * ‖W1 k‖) * ‖P k‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ ((‖H k‖ * ‖G‖) * ‖W1 k‖) * ‖P k‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
              (norm_nonneg _)
    have hHW : ‖H k‖ * ‖W1 k‖ ≤ ∑ j : Fin K, ‖H j‖ * ‖W1 j‖ :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ k)
    calc ‖F‖
        ≤ ‖H k‖ * ‖G‖ * ‖W1 k‖ * ‖P k‖ := h1
      _ = (‖G‖ * ‖P k‖) * (‖H k‖ * ‖W1 k‖) := by ring
      _ ≤ (Real.sqrt N * (∏ j : Fin m, ‖W j‖) * Real.sqrt P_max) *
            (∑ j : Fin K, ‖H j‖ * ‖W1 j‖) :=
          mul_le_mul (mul_le_mul hG_le hPk_le (norm_nonneg _) (by positivity)) hHW
            (by positivity) (by positivity)
  rw [userOptCombining_def, optCombiningFromCov_def]
  calc ‖(Q + F * Fᴴ)⁻¹ * F‖
      ≤ ‖(Q + F * Fᴴ)⁻¹‖ * ‖F‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ((M : ℝ) / σ ^ 2) *
          ((Real.sqrt N * (∏ j : Fin m, ‖W j‖) * Real.sqrt P_max) *
            (∑ j : Fin K, ‖H j‖ * ‖W1 j‖)) :=
        mul_le_mul hinv_le hF_le (norm_nonneg _) (by positivity)
    _ = optCombiningNormBound K M N m H W W1 σ P_max := by
        rw [optCombiningNormBound]; ring

/-- Uniform Frobenius-norm upper bound on `userOptWeight` across all feasible $(\mathbf{P},
\mathbf{\Phi})$. -/
noncomputable def optWeightNormBound (K M N m : ℕ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) : ℝ :=
  Real.sqrt M +
    ((M : ℝ) / σ ^ 2) * ((N : ℝ) * (∏ j : Fin m, ‖W j‖ ^ 2) * P_max) *
      (∑ k : Fin K, ‖H k‖ ^ 2 * ‖W1 k‖ ^ 2)

/-- For $P_{\max} \ge 0$, `Real.sqrt M` is bounded above by `optWeightNormBound`. -/
theorem sqrt_le_optWeightNormBound (K M N m : ℕ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ) {P_max : ℝ} (hP_max : 0 ≤ P_max) :
    Real.sqrt M ≤ optWeightNormBound K M N m H W W1 σ P_max := by
  rw [optWeightNormBound]
  exact le_add_of_nonneg_right (by positivity)

/-- Every optimal WMMSE weight matrix satisfies $\mathbf{Z}_k^{\mathrm{opt}} - \mathbf{I}_M
\succeq \mathbf{0}$ whenever $\sigma > 0$. -/
theorem posSemidef_userOptWeight_sub_one {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    (userOptWeight H G W1 P σ k - 1).PosSemidef := by
  rw [userOptWeight_def, optWeightFromCov_eq (posDef_interferenceNoiseCov (H k) G W1 P k hσ) _,
    add_sub_cancel_left]
  exact (posDef_interferenceNoiseCov (H k) G W1 P k hσ).inv.posSemidef.conjTranspose_mul_mul_same _

/-- Uniform Frobenius-norm bound on `userOptWeight` when $\sigma > 0$, $\mathbf{\Phi}$ is
unit-modulus, and $\mathbf{P}$ satisfies the power constraint. -/
theorem norm_userOptWeight_le {K M N m : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) {σ P_max : ℝ} (hσ : 0 < σ)
    (hΦ : ∀ l, IsUnitModulus (Φ l)) (hP : SatisfiesPowerConstraint P P_max) (k : Fin K) :
    ‖userOptWeight H (simChain m Φ W) W1 P σ k‖ ≤
      optWeightNormBound K M N m H W W1 σ P_max := by
  set G := simChain m Φ W
  set Q := interferenceNoiseCov (H k) G W1 P σ k
  set F := effectiveUserChannel (H k) G (W1 k) (P k)
  have hQ : Q.PosDef := posDef_interferenceNoiseCov (H k) G W1 P k hσ
  have hQ_inv : ‖Q⁻¹‖ ≤ (M : ℝ) / σ ^ 2 := by
    rw [show Q = (∑ i ∈ Finset.univ.erase k,
          effectiveUserChannel (H k) G (W1 i) (P i) *
            (effectiveUserChannel (H k) G (W1 i) (P i))ᴴ) +
        ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) from
      interferenceNoiseCov_def _ _ _ _ _ _]
    exact norm_inv_le_of_posSemidef_add_smul (posSemidef_interferenceSum (H k) G W1 P k) hσ
  have hnorm1 : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ = Real.sqrt M := by
    have h1 : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ^ 2 = (M : ℝ) := by
      simpa using norm_sq_diagonal_real (fun _ : Fin M ↦ (1 : ℝ))
    have h2 : Real.sqrt (‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ^ 2) = Real.sqrt M :=
      congrArg Real.sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _)] at h2
  have hG_sq : ‖G‖ ^ 2 ≤ (N : ℝ) * ∏ j : Fin m, ‖W j‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_simChain_le m Φ W hΦ) 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← Finset.prod_pow] at h1
  have hPk_sq : ‖P k‖ ^ 2 ≤ P_max :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖P j‖) (Finset.mem_univ k)).trans
      ((satisfiesPowerConstraint_iff P P_max).mp hP)
  have hF_sq : ‖F‖ ^ 2 ≤
      ((N : ℝ) * (∏ j : Fin m, ‖W j‖ ^ 2) * P_max) * (∑ j : Fin K, ‖H j‖ ^ 2 * ‖W1 j‖ ^ 2) := by
    have h1 : ‖F‖ ≤ ‖H k‖ * ‖G‖ * ‖W1 k‖ * ‖P k‖ := by
      rw [show F = H k * G * W1 k * P k from effectiveUserChannel_def _ _ _ _]
      calc ‖H k * G * W1 k * P k‖
          ≤ ‖H k * G * W1 k‖ * ‖P k‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖H k * G‖ * ‖W1 k‖) * ‖P k‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ ((‖H k‖ * ‖G‖) * ‖W1 k‖) * ‖P k‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
              (norm_nonneg _)
    have h2 : ‖F‖ ^ 2 ≤ ‖H k‖ ^ 2 * ‖G‖ ^ 2 * ‖W1 k‖ ^ 2 * ‖P k‖ ^ 2 := by
      calc ‖F‖ ^ 2
          ≤ (‖H k‖ * ‖G‖ * ‖W1 k‖ * ‖P k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖H k‖ ^ 2 * ‖G‖ ^ 2 * ‖W1 k‖ ^ 2 * ‖P k‖ ^ 2 := by ring
    have hHW : ‖H k‖ ^ 2 * ‖W1 k‖ ^ 2 ≤ ∑ j : Fin K, ‖H j‖ ^ 2 * ‖W1 j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin K ↦ ‖H j‖ ^ 2 * ‖W1 j‖ ^ 2)
        (fun j _ ↦ mul_nonneg (sq_nonneg ‖H j‖) (sq_nonneg ‖W1 j‖)) (Finset.mem_univ k)
    have hP_max : 0 ≤ P_max := (sq_nonneg ‖P k‖).trans hPk_sq
    calc ‖F‖ ^ 2
        ≤ (‖G‖ ^ 2 * ‖P k‖ ^ 2) * (‖H k‖ ^ 2 * ‖W1 k‖ ^ 2) := by linarith
      _ ≤ ((N : ℝ) * (∏ j : Fin m, ‖W j‖ ^ 2) * P_max) *
            (∑ j : Fin K, ‖H j‖ ^ 2 * ‖W1 j‖ ^ 2) :=
          mul_le_mul (mul_le_mul hG_sq hPk_sq (sq_nonneg _) (by positivity)) hHW
            (by positivity) (by positivity)
  have hFH_norm : ‖Fᴴ‖ = ‖F‖ := by
    have hsq : ‖Fᴴ‖ ^ 2 = ‖F‖ ^ 2 := by
      rw [norm_sq_eq_re_trace_mul_conjTranspose, Matrix.conjTranspose_conjTranspose,
        norm_sq_eq_re_trace_conjTranspose_mul]
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  have hquad : ‖Fᴴ * Q⁻¹ * F‖ ≤ ‖Q⁻¹‖ * ‖F‖ ^ 2 := by
    calc ‖Fᴴ * Q⁻¹ * F‖
        ≤ ‖Fᴴ * Q⁻¹‖ * ‖F‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖Fᴴ‖ * ‖Q⁻¹‖) * ‖F‖ := mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _)
          (norm_nonneg _)
      _ = ‖Q⁻¹‖ * ‖F‖ ^ 2 := by rw [hFH_norm]; ring
  rw [userOptWeight_def, optWeightFromCov_eq hQ F]
  calc ‖(1 : Matrix (Fin M) (Fin M) ℂ) + Fᴴ * Q⁻¹ * F‖
      ≤ ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ + ‖Fᴴ * Q⁻¹ * F‖ := norm_add_le _ _
    _ ≤ Real.sqrt M + ‖Q⁻¹‖ * ‖F‖ ^ 2 := add_le_add hnorm1.le hquad
    _ ≤ Real.sqrt M + ((M : ℝ) / σ ^ 2) *
          (((N : ℝ) * (∏ j : Fin m, ‖W j‖ ^ 2) * P_max) *
            (∑ j : Fin K, ‖H j‖ ^ 2 * ‖W1 j‖ ^ 2)) :=
        add_le_add le_rfl (mul_le_mul hQ_inv hF_sq (sq_nonneg _) (by positivity))
    _ = optWeightNormBound K M N m H W W1 σ P_max := by
        rw [optWeightNormBound]; ring

/-- Any matrix $\mathbf{Z}$ with $\mathbf{Z} - \mathbf{I}_M \succeq \mathbf{0}$ is strictly
positive definite. -/
theorem posDef_of_sub_one_posSemidef {M : ℕ} {Z : Matrix (Fin M) (Fin M) ℂ}
    (hZ : (Z - 1).PosSemidef) : Z.PosDef := by
  have h1 : Z = (Z - 1) + 1 := (sub_add_cancel Z 1).symm
  rw [h1]
  exact PosDef.posSemidef_add hZ Matrix.PosDef.one

/-- Any matrix $\mathbf{Z}$ with $\mathbf{Z} - \mathbf{I}_M \succeq \mathbf{0}$ satisfies
$\mathrm{Re}\det(\mathbf{Z}) \ge 1$. -/
theorem one_le_re_det_of_sub_one_posSemidef {M : ℕ} {Z : Matrix (Fin M) (Fin M) ℂ}
    (hZ : (Z - 1).PosSemidef) : (1 : ℝ) ≤ (Z.det).re := by
  classical
  have hZ_pd : Z.PosDef := posDef_of_sub_one_posSemidef hZ
  have hdet_eq : (Z.det).re = ∏ i : Fin M, hZ_pd.isHermitian.eigenvalues i := by
    have h : Z.det = (∏ i : Fin M, hZ_pd.isHermitian.eigenvalues i : ℝ) := by
      rw [hZ_pd.isHermitian.det_eq_prod_eigenvalues]
      simp
    rw [h, Complex.ofReal_re]
  rw [hdet_eq]
  refine Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ ↦ ?_
  let U : Matrix (Fin M) (Fin M) ℂ := hZ_pd.isHermitian.eigenvectorUnitary
  have hU : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hZ_pd.isHermitian.eigenvectorUnitary.prop
  let u : Fin M → ℂ := Pi.single i 1
  let v : Fin M → ℂ := U *ᵥ u
  have hv_norm : star v ⬝ᵥ v = 1 := by
    calc star (U *ᵥ u) ⬝ᵥ (U *ᵥ u)
        = star u ⬝ᵥ ((Uᴴ * U) *ᵥ u) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ u := by rw [← Matrix.star_eq_conjTranspose, hU, Matrix.one_mulVec]
      _ = 1 := by
            rw [dotProduct, Finset.sum_eq_single i]
            · simp [u]
            · intro b _ hb; simp [u, Pi.single_eq_of_ne hb]
            · intro hi; exact absurd (Finset.mem_univ i) hi
  have hspec : Z = U * Matrix.diagonal (fun j ↦ (hZ_pd.isHermitian.eigenvalues j : ℂ)) * star U :=
    hZ_pd.isHermitian.spectral_theorem
  have hv_eig : star v ⬝ᵥ (Z *ᵥ v) = (hZ_pd.isHermitian.eigenvalues i : ℂ) := by
    let D := Matrix.diagonal fun j : Fin M ↦ (hZ_pd.isHermitian.eigenvalues j : ℂ)
    calc star (U *ᵥ u) ⬝ᵥ (Z *ᵥ (U *ᵥ u))
        = star u ⬝ᵥ ((Uᴴ * (U * D * star U) * U) *ᵥ u) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, hspec]
      _ = star u ⬝ᵥ (D *ᵥ u) := by
            have hmat : Uᴴ * (U * D * star U) * U = D := by
              calc Uᴴ * (U * D * star U) * U
                  = (star U * U) * D * (star U * U) := by
                      rw [← Matrix.star_eq_conjTranspose]; simp only [Matrix.mul_assoc]
                _ = D := by rw [hU, Matrix.one_mul, Matrix.mul_one]
            rw [hmat]
      _ = (hZ_pd.isHermitian.eigenvalues i : ℂ) := by
            dsimp only [D]
            rw [dotProduct, Finset.sum_eq_single i]
            · simp [u, Matrix.mulVec_diagonal]
            · intro b _ hb; simp [u, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hb]
            · intro hi; exact absurd (Finset.mem_univ i) hi
  have hv_split : star v ⬝ᵥ (Z *ᵥ v) = star v ⬝ᵥ v + star v ⬝ᵥ ((Z - 1) *ᵥ v) := by
    calc star v ⬝ᵥ (Z *ᵥ v)
        = star v ⬝ᵥ ((1 + (Z - 1)) *ᵥ v) := by rw [add_sub_cancel]
      _ = star v ⬝ᵥ v + star v ⬝ᵥ ((Z - 1) *ᵥ v) := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have hB_nn : 0 ≤ (star v ⬝ᵥ ((Z - 1) *ᵥ v)).re :=
    (Complex.nonneg_iff.mp (hZ.dotProduct_mulVec_nonneg v)).1
  have hre := congrArg Complex.re (hv_eig.symm.trans hv_split)
  rw [Complex.ofReal_re, Complex.add_re, hv_norm, Complex.one_re] at hre
  linarith

/-- Closed compact blockwise feasible sets for the four-block Algorithm 1 sequence. -/
noncomputable def simBlockSet (K M N m : ℕ)
    (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ P_max : ℝ) : ∀ i : Fin 4, Set (SimBlockSpace K M N m i) := fun i ↦
  match i with
  | ⟨0, _⟩ => {U | ∀ k : Fin K, ‖U k‖ ≤ optCombiningNormBound K M N m H W W1 σ P_max + 1}
  | ⟨1, _⟩ => {Z | ∀ k : Fin K,
      (Z k - 1).PosSemidef ∧ ‖Z k‖ ≤ optWeightNormBound K M N m H W W1 σ P_max + 1}
  | ⟨2, _⟩ => S_P
  | ⟨3, _⟩ => Set.pi Set.univ (fun _ : Fin (m + 1) ↦ unitModulusTorus N)

/-- Evaluation of `simBlockSet` at block `0` ($\mathbf{U}$). -/
@[simp, grind =]
theorem simBlockSet_zero (K M N m : ℕ)
    (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) :
    simBlockSet K M N m S_P H W W1 σ P_max 0 =
      {U | ∀ k : Fin K, ‖U k‖ ≤ optCombiningNormBound K M N m H W W1 σ P_max + 1} := by rfl

/-- Evaluation of `simBlockSet` at block `1` ($\mathbf{Z}$). -/
@[simp, grind =]
theorem simBlockSet_one (K M N m : ℕ)
    (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) :
    simBlockSet K M N m S_P H W W1 σ P_max 1 =
      {Z | ∀ k : Fin K,
        (Z k - 1).PosSemidef ∧ ‖Z k‖ ≤ optWeightNormBound K M N m H W W1 σ P_max + 1} := by
  rfl

/-- Evaluation of `simBlockSet` at block `2` ($\mathbf{P}$). -/
@[simp, grind =]
theorem simBlockSet_two (K M N m : ℕ)
    (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) :
    simBlockSet K M N m S_P H W W1 σ P_max 2 = S_P := by rfl

/-- Evaluation of `simBlockSet` at block `3` ($\mathbf{\Phi}$). -/
@[simp, grind =]
theorem simBlockSet_three (K M N m : ℕ)
    (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) :
    simBlockSet K M N m S_P H W W1 σ P_max 3 =
      Set.pi Set.univ (fun _ : Fin (m + 1) ↦ unitModulusTorus N) := by rfl

/-- Closedness of the set of positive semidefinite complex $M \times M$ matrices. -/
private theorem isClosed_posSemidef (M : ℕ) :
    IsClosed {A : Matrix (Fin M) (Fin M) ℂ | A.PosSemidef} := by
  have heq : {A : Matrix (Fin M) (Fin M) ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ v : Fin M → ℂ,
        {A | 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re} ∩ {A | 0 = (star v ⬝ᵥ (A *ᵥ v)).im} := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hH, hv⟩
      exact ⟨hH.eq, fun v ↦ Complex.nonneg_iff.mp (hv v)⟩
    · rintro ⟨hH, hv⟩
      exact ⟨hH, fun v ↦ Complex.nonneg_iff.mpr (hv v)⟩
  rw [heq]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun v ↦ ?_)
  let quadCLM : Matrix (Fin M) (Fin M) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ star v ⬝ᵥ (A *ᵥ v)
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c A ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
  have hcont : Continuous (fun A : Matrix (Fin M) (Fin M) ℂ ↦ star v ⬝ᵥ (A *ᵥ v)) :=
    quadCLM.continuous
  exact (isClosed_Ici.preimage (Complex.continuous_re.comp hcont)).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp hcont))

/-- Closedness of every coordinate feasible set `simBlockSet`. -/
theorem isClosed_simBlockSet (K M N m : ℕ)
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} (hSP_closed : IsClosed S_P)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) (i : Fin 4) :
    IsClosed (simBlockSet K M N m S_P H W W1 σ P_max i) := by
  fin_cases i <;> dsimp only
  · change IsClosed (simBlockSet K M N m S_P H W W1 σ P_max 0)
    have heq : simBlockSet K M N m S_P H W W1 σ P_max 0 =
        ⋂ k : Fin K, {U | ‖U k‖ ≤ optCombiningNormBound K M N m H W W1 σ P_max + 1} := by
      ext U; simp [simBlockSet]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_Iic.preimage (continuous_norm.comp (continuous_apply k))
  · change IsClosed (simBlockSet K M N m S_P H W W1 σ P_max 1)
    have heq : simBlockSet K M N m S_P H W W1 σ P_max 1 =
        ⋂ k : Fin K, {Z | (Z k - 1).PosSemidef} ∩
          {Z | ‖Z k‖ ≤ optWeightNormBound K M N m H W W1 σ P_max + 1} := by
      ext Z; simp [simBlockSet]
    rw [heq]
    refine isClosed_iInter fun k ↦ ?_
    have happly : Continuous (fun Z : Fin K → Matrix (Fin M) (Fin M) ℂ ↦ Z k) :=
      continuous_apply k
    exact ((isClosed_posSemidef M).preimage (happly.sub continuous_const)).inter
      (isClosed_Iic.preimage (continuous_norm.comp happly))
  · exact hSP_closed
  · exact isClosed_set_pi fun _ _ ↦ (isCompact_unitModulusTorus N).isClosed

/-- Compactness of every coordinate feasible set `simBlockSet`. -/
theorem isCompact_simBlockSet (K M N m : ℕ)
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ} (hSP_closed : IsClosed S_P)
    (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ) (i : Fin 4) :
    IsCompact (simBlockSet K M N m S_P H W W1 σ P_max i) := by
  fin_cases i <;> dsimp only
  · set R := max (optCombiningNormBound K M N m H W W1 σ P_max + 1) 0
    refine (isCompact_closedBall (0 : Fin K → Matrix (Fin M) (Fin M) ℂ) R).of_isClosed_subset
      (isClosed_simBlockSet K M N m hSP_closed H W W1 σ P_max 0) fun U hU ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun k ↦ (hU k).trans (le_max_left _ _)
  · set R := max (optWeightNormBound K M N m H W W1 σ P_max + 1) 0
    refine (isCompact_closedBall (0 : Fin K → Matrix (Fin M) (Fin M) ℂ) R).of_isClosed_subset
      (isClosed_simBlockSet K M N m hSP_closed H W W1 σ P_max 1) fun Z hZ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun k ↦
      (hZ k).2.trans (le_max_left _ _)
  · exact (isCompact_powerFeasibleSet K M P_max).of_isClosed_subset hSP_closed hSP_sub
  · exact isCompact_univ_pi fun _ ↦ isCompact_unitModulusTorus N

/-- Compactness of the full four-block feasible product set. -/
theorem isCompact_pi_simBlockSet (K M N m : ℕ)
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ} (hSP_closed : IsClosed S_P)
    (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ) :
    IsCompact (Set.pi Set.univ (simBlockSet K M N m S_P H W W1 σ P_max)) :=
  isCompact_univ_pi fun i ↦ isCompact_simBlockSet K M N m hSP_closed hSP_sub H W W1 σ i

/-- Every matrix tuple in `simBlockSet ... 1` has $\mathrm{Re}\det(\mathbf{Z}_k) \ge 1 / 2$. -/
theorem simBlockSet_det_ge {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ} {W : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ} {σ P_max : ℝ}
    {Z : SimBlockSpace K M N m 1}
    (hZ : Z ∈ simBlockSet K M N m S_P H W W1 σ P_max 1) (k : Fin K) :
    (1 / 2 : ℝ) ≤ ((Z k).det).re :=
  le_trans (by norm_num) (one_le_re_det_of_sub_one_posSemidef (hZ k).1)

/-- Every matrix tuple in `simBlockSet ... 1` is coordinatewise strictly positive definite. -/
theorem simBlockSet_posDef {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ} {W : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ} {σ P_max : ℝ}
    {Z : SimBlockSpace K M N m 1}
    (hZ : Z ∈ simBlockSet K M N m S_P H W W1 σ P_max 1) (k : Fin K) :
    (Z k).PosDef :=
  posDef_of_sub_one_posSemidef (hZ k).1

/-! ### Global $C^1$ Logarithm Extension and Smooth WMMSE Objective -/

/-- Global $C^1$ extension of `Real.log` agreeing with `Real.log t` for all $t \ge 1 / 2$ via a
matching linear tangent spline below $1 / 2$. -/
noncomputable def logExt (t : ℝ) : ℝ :=
  if (1 / 2 : ℝ) ≤ t then Real.log t else Real.log (1 / 2) + 2 * (t - 1 / 2)

/-- Definitional expansion of `logExt`. -/
theorem logExt_def (t : ℝ) :
    logExt t = if (1 / 2 : ℝ) ≤ t then Real.log t else Real.log (1 / 2) + 2 * (t - 1 / 2) := by
  rfl

/-- `logExt` agrees identically with `Real.log` on $[1 / 2, \infty)$. -/
theorem logExt_eq_log {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : logExt t = Real.log t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Exact everywhere derivative `HasDerivAt logExt ((max t (1 / 2))⁻¹) t`. -/
theorem hasDerivAt_logExt (t : ℝ) : HasDerivAt logExt (max t (1 / 2))⁻¹ t := by
  rcases lt_trichotomy t (1 / 2) with hlt | heq | hgt
  · have hmax : (max t (1 / 2))⁻¹ = (2 : ℝ) := by rw [max_eq_right hlt.le]; norm_num
    rw [hmax]
    have hl : HasDerivAt (fun s : ℝ ↦ Real.log (1 / 2) + 2 * (s - 1 / 2)) 2 t := by
      simpa using (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul 2).const_add
        (Real.log (1 / 2))
    refine hl.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    rw [logExt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)]
  · subst heq
    have hmax : (max (1 / 2 : ℝ) (1 / 2))⁻¹ = 2 := by simp
    rw [hmax]
    have hR : HasDerivWithinAt logExt 2 (Ici (1 / 2 : ℝ)) (1 / 2) := by
      have hlog : HasDerivAt Real.log 2 (1 / 2) := by
        simpa [one_div] using Real.hasDerivAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)
      exact hlog.hasDerivWithinAt.congr (fun s hs ↦ logExt_eq_log hs) (logExt_eq_log le_rfl)
    have hL : HasDerivWithinAt logExt 2 (Iic (1 / 2 : ℝ)) (1 / 2) := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.log (1 / 2) + 2 * (s - 1 / 2)) 2 (1 / 2) := by
        simpa using (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul 2).const_add
          (Real.log (1 / 2))
      refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [logExt_def])
      by_cases hs' : (1 / 2 : ℝ) ≤ s
      · obtain rfl : s = 1 / 2 := le_antisymm hs hs'
        simp [logExt_def]
      · rw [logExt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs']
    have hU := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · have hmax : (max t (1 / 2))⁻¹ = t⁻¹ := by rw [max_eq_left hgt.le]
    rw [hmax]
    have hlog := Real.hasDerivAt_log (by linarith : t ≠ 0)
    refine hlog.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact logExt_eq_log hs.le

/-- `logExt` is continuously differentiable ($C^1$) on all of $\mathbb{R}$. -/
theorem contDiff_one_logExt : ContDiff ℝ 1 logExt := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_logExt t).differentiableAt, ?_⟩
  rw [show deriv logExt = fun t : ℝ ↦ (max t (1 / 2))⁻¹ from
    funext fun t ↦ (hasDerivAt_logExt t).deriv]
  exact (continuous_id.max continuous_const).inv₀ fun t ↦ by
    have := le_max_right (id t) (1 / 2 : ℝ)
    linarith

private lemma isBoundedBilinearMap_rectMul {a b c : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin a) (Fin b) ℂ × Matrix (Fin b) (Fin c) ℂ ↦ p.1 * p.2) where
  add_left := Matrix.add_mul
  smul_left c A B := Matrix.smul_mul c A B
  add_right := Matrix.mul_add
  smul_right c A B := Matrix.mul_smul A c B
  bound := ⟨1, zero_lt_one, fun A B ↦ by
    simpa only [one_mul] using Matrix.frobenius_norm_mul A B⟩

private noncomputable def matrixConjTransposeCLM {a b : ℕ} :
    Matrix (Fin a) (Fin b) ℂ →L[ℝ] Matrix (Fin b) (Fin a) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c A ↦ by ext i j; simp [Complex.real_smul] }

private noncomputable def reTraceCLM {a : ℕ} : Matrix (Fin a) (Fin a) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (A.trace).re
      map_add' := fun A B ↦ by simp
      map_smul' := fun c A ↦ by simp [Complex.real_smul] }

private noncomputable def matrixEntryCLM {a b : ℕ} (r : Fin a) (c : Fin b) :
    Matrix (Fin a) (Fin b) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def phaseShiftDiagCLM {N : ℕ} :
    (Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseShiftMatrix
      map_add' := fun x y ↦ by
        ext i j; by_cases hij : i = j <;> simp [phaseShiftMatrix_def, hij]
      map_smul' := fun c x ↦ by
        ext i j; by_cases hij : i = j <;> simp [phaseShiftMatrix_def, hij, Complex.real_smul] }

private lemma phaseShiftDiagCLM_apply {N : ℕ} (x : Fin N → ℂ) :
    phaseShiftDiagCLM x = phaseShiftMatrix x := rfl

private noncomputable def layerProjCLM {N : ℕ} (m : ℕ) (l : Fin (m + 1)) :
    (Fin (m + 1) → Fin N → ℂ) →L[ℝ] (Fin N → ℂ) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin N → ℂ) l

private noncomputable def userMatProjCLM (K M : ℕ) (k : Fin K) :
    (Fin K → Matrix (Fin M) (Fin M) ℂ) →L[ℝ] Matrix (Fin M) (Fin M) ℂ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix (Fin M) (Fin M) ℂ) k

private noncomputable def blockCoordCLM (K M N m : ℕ) (i : Fin 4) :
    (∀ j : Fin 4, SimBlockSpace K M N m j) →L[ℝ] SimBlockSpace K M N m i :=
  ContinuousLinearMap.proj (R := ℝ) i

private lemma contDiff_simChain_local {N : ℕ} (m : ℕ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun Φ : Fin (m + 1) → Fin N → ℂ ↦ simChain m Φ W) := by
  induction m with
  | zero =>
      rw [show (fun Φ : Fin 1 → Fin N → ℂ ↦ simChain 0 Φ W) =
          fun Φ ↦ phaseShiftDiagCLM (layerProjCLM 0 0 Φ) from
        funext fun Φ ↦ by rw [simChain_zero, phaseShiftDiagCLM_apply]; rfl]
      exact (phaseShiftDiagCLM.comp (layerProjCLM 0 0)).contDiff
  | succ m ih =>
      let projCast : (Fin (m + 2) → Fin N → ℂ) →L[ℝ] (Fin (m + 1) → Fin N → ℂ) :=
        LinearMap.toContinuousLinearMap
          { toFun := (· ∘ Fin.castSucc)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      have h1 : ContDiff ℝ n
          (fun Φ : Fin (m + 2) → Fin N → ℂ ↦ phaseShiftMatrix (Φ (Fin.last (m + 1)))) := by
        rw [show (fun Φ : Fin (m + 2) → Fin N → ℂ ↦ phaseShiftMatrix (Φ (Fin.last (m + 1)))) =
            fun Φ ↦ phaseShiftDiagCLM (layerProjCLM (m + 1) (Fin.last (m + 1)) Φ) from
          funext fun Φ ↦ by rw [phaseShiftDiagCLM_apply]; rfl]
        exact (phaseShiftDiagCLM.comp (layerProjCLM (m + 1) (Fin.last (m + 1)))).contDiff
      have h2 : ContDiff ℝ n
          (fun Φ : Fin (m + 2) → Fin N → ℂ ↦
            simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc)) :=
        (ih (W ∘ Fin.castSucc)).comp projCast.contDiff
      rw [show (fun Φ : Fin (m + 2) → Fin N → ℂ ↦ simChain (m + 1) Φ W) =
          fun Φ ↦ (phaseShiftMatrix (Φ (Fin.last (m + 1))) * W (Fin.last m)) *
            simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) from
        funext fun Φ ↦ simChain_succ m Φ W]
      exact isBoundedBilinearMap_rectMul.contDiff.comp
        ((isBoundedBilinearMap_rectMul.contDiff.comp (h1.prodMk contDiff_const)).prodMk h2)

private lemma contDiff_re_det {M : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun A : Matrix (Fin M) (Fin M) ℂ ↦ (A.det).re) := by
  have hdet : ContDiff ℝ n (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A.det) := by
    rw [show (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A.det) =
        fun A ↦ ∑ p : Equiv.Perm (Fin M), (Equiv.Perm.sign p : ℂ) * ∏ i : Fin M, A (p i) i from
      funext fun A ↦ Matrix.det_apply' A]
    refine ContDiff.sum fun p _ ↦ contDiff_const.mul ?_
    exact contDiff_prod fun i _ ↦ (matrixEntryCLM (p i) i).contDiff
  exact Complex.reCLM.contDiff.comp hdet

/-- Globally $C^1$ negative weighted WMMSE objective obtained by replacing `Real.log` with
`logExt`. -/
noncomputable def smoothNegWmmseObj {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ)
    (z : ∀ i : Fin 4, SimBlockSpace K M N m i) : ℝ :=
  -∑ k : Fin K, η k *
    (logExt (((z 1 k).det).re) -
      ((z 1 k * userMseMatrix H (simChain m (z 3) W) W1 (z 2) σ (z 0) k).trace).re +
      (M : ℝ))

/-- Definitional expansion of `smoothNegWmmseObj`. -/
theorem smoothNegWmmseObj_def {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ)
    (z : ∀ i : Fin 4, SimBlockSpace K M N m i) :
    smoothNegWmmseObj η H W W1 σ z =
      -∑ k : Fin K, η k *
        (logExt (((z 1 k).det).re) -
          ((z 1 k * userMseMatrix H (simChain m (z 3) W) W1 (z 2) σ (z 0) k).trace).re +
          (M : ℝ)) := by
  rfl

/-- Wherever $\mathrm{Re}\det(\mathbf{Z}_k) \ge 1 / 2$ for every user $k$ (in particular on
`simBlockSet ... 1`), `smoothNegWmmseObj` equals `-weightedWmmseObj`. -/
theorem smoothNegWmmseObj_eq_neg_weightedWmmseObj {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ)
    (z : ∀ i : Fin 4, SimBlockSpace K M N m i)
    (hdet : ∀ k : Fin K, (1 / 2 : ℝ) ≤ ((z 1 k).det).re) :
    smoothNegWmmseObj η H W W1 σ z =
      -weightedWmmseObj η H (simChain m (z 3) W) W1 (z 2) σ (z 1) (z 0) := by
  rw [smoothNegWmmseObj_def, weightedWmmseObj_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [userWmmseObj_def, wmmseUserObjFromCov_def, ← userMseMatrix_def, logExt_eq_log (hdet k)]

/-- `smoothNegWmmseObj` is globally $C^1$ (`ContDiff ℝ 1`) on the full four-block product
space. -/
theorem contDiff_one_smoothNegWmmseObj {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ) :
    ContDiff ℝ 1 (smoothNegWmmseObj η H W W1 σ) := by
  have hz3 : ContDiff ℝ 1 (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦ z 3) :=
    (blockCoordCLM K M N m 3).contDiff
  have hmul : ∀ {a b c : ℕ}
      {f : (∀ i : Fin 4, SimBlockSpace K M N m i) → Matrix (Fin a) (Fin b) ℂ}
      {g : (∀ i : Fin 4, SimBlockSpace K M N m i) → Matrix (Fin b) (Fin c) ℂ},
      ContDiff ℝ 1 f → ContDiff ℝ 1 g → ContDiff ℝ 1 (fun z ↦ f z * g z) :=
    fun hf hg ↦ isBoundedBilinearMap_rectMul.contDiff.comp (hf.prodMk hg)
  have hG : ContDiff ℝ 1
      (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦ simChain m (z 3) W) :=
    (contDiff_simChain_local m W).comp hz3
  have hU (k : Fin K) : ContDiff ℝ 1
      (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦ z 0 k) :=
    ((userMatProjCLM K M k).comp (blockCoordCLM K M N m 0)).contDiff
  have hZ (k : Fin K) : ContDiff ℝ 1
      (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦ z 1 k) :=
    ((userMatProjCLM K M k).comp (blockCoordCLM K M N m 1)).contDiff
  have hP (k : Fin K) : ContDiff ℝ 1
      (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦ z 2 k) :=
    ((userMatProjCLM K M k).comp (blockCoordCLM K M N m 2)).contDiff
  have hF (k i : Fin K) : ContDiff ℝ 1
      (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦
        effectiveUserChannel (H k) (simChain m (z 3) W) (W1 i) (z 2 i)) := by
    rw [show (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦
          effectiveUserChannel (H k) (simChain m (z 3) W) (W1 i) (z 2 i)) =
        fun z ↦ (H k * simChain m (z 3) W * W1 i) * z 2 i from
      funext fun z ↦ effectiveUserChannel_def _ _ _ _]
    exact hmul (hmul (hmul contDiff_const hG) contDiff_const) (hP i)
  have hE (k : Fin K) : ContDiff ℝ 1
      (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦
        userMseMatrix H (simChain m (z 3) W) W1 (z 2) σ (z 0) k) := by
    rw [show (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦
          userMseMatrix H (simChain m (z 3) W) W1 (z 2) σ (z 0) k) =
        fun z ↦
          ((z 0 k)ᴴ * effectiveUserChannel (H k) (simChain m (z 3) W) (W1 k) (z 2 k) - 1) *
            ((z 0 k)ᴴ *
              effectiveUserChannel (H k) (simChain m (z 3) W) (W1 k) (z 2 k) - 1)ᴴ +
          (z 0 k)ᴴ *
            ((∑ i ∈ Finset.univ.erase k,
              effectiveUserChannel (H k) (simChain m (z 3) W) (W1 i) (z 2 i) *
              (effectiveUserChannel (H k) (simChain m (z 3) W) (W1 i) (z 2 i))ᴴ) +
              ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * (z 0 k) from
      funext fun z ↦ by
        rw [userMseMatrix_def, mseMatrixFromCov_def, interferenceNoiseCov_def]]
    have hUkH := matrixConjTransposeCLM.contDiff.comp (hU k)
    have hQ : ContDiff ℝ 1 (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦
        (∑ i ∈ Finset.univ.erase k,
          effectiveUserChannel (H k) (simChain m (z 3) W) (W1 i) (z 2 i) *
          (effectiveUserChannel (H k) (simChain m (z 3) W) (W1 i) (z 2 i))ᴴ) +
          ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) :=
      (ContDiff.sum fun i _ ↦ hmul (hF k i) (matrixConjTransposeCLM.contDiff.comp (hF k i))).add
        contDiff_const
    have hD : ContDiff ℝ 1 (fun z : ∀ i : Fin 4, SimBlockSpace K M N m i ↦
        (z 0 k)ᴴ * effectiveUserChannel (H k) (simChain m (z 3) W) (W1 k) (z 2 k) - 1) :=
      (hmul hUkH (hF k k)).sub contDiff_const
    exact (hmul hD (matrixConjTransposeCLM.contDiff.comp hD)).add (hmul (hmul hUkH hQ) (hU k))
  rw [show smoothNegWmmseObj η H W W1 σ =
      fun z ↦ -∑ k : Fin K, η k *
        (logExt (((z 1 k).det).re) -
          ((z 1 k * userMseMatrix H (simChain m (z 3) W) W1 (z 2) σ (z 0) k).trace).re +
          (M : ℝ)) from
    funext fun z ↦ smoothNegWmmseObj_def η H W W1 σ z]
  refine (ContDiff.sum fun k _ ↦ contDiff_const.mul ?_).neg
  exact ((contDiff_one_logExt.comp (contDiff_re_det.comp (hZ k))).sub
    (reTraceCLM.contDiff.comp (hmul (hZ k) (hE k)))).add contDiff_const

/-- Continuity of `smoothNegWmmseObj` on the full four-block product space. -/
theorem continuous_smoothNegWmmseObj {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ) :
    Continuous (smoothNegWmmseObj η H W W1 σ) :=
  (contDiff_one_smoothNegWmmseObj η H W W1 σ).continuous

end Papers.arxiv_2408_01684
