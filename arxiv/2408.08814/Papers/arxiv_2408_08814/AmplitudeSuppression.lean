module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Rossini, Felix M. Weidner, Joachim
   Ankerhold, Hans A. Kestler, "A Novel Quantum Algorithm for Efficient Attractor Search in Gene
   Regulatory Networks", arXiv:2408.08814, https://arxiv.org/abs/2408.08814. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Quantum Amplitude Suppression

This module formalizes the exact Grover-inspired amplitude suppression subroutine of Rossini,
Weidner, Ankerhold, and Kestler (`arXiv:2408.08814`, Section "Algorithm description",
`main.tex:141-171`), adapted from Liu and Ouyang (2013), on an arbitrary finite Hilbert space
`EuclideanSpace ℂ ι` (`Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`,
`Cslib.Quantum.unitaryEquiv`, `Cslib.Quantum.searchAngle`).

## Main definitions

* `Papers.arxiv_2408_08814.uniformState`, `markedState`, `unmarkedState`: normalized uniform
  superpositions over `ι`, the marked set `B`, and its complement `Bᶜ`.
* `Papers.arxiv_2408_08814.phaseShiftNotMarked`, `phaseShiftMarked`: Step 1.2 phase shift
  `\hat{I}_c` and its global-phase equivalent marking `B` with `-φ` (`main.tex:151-153`).
* `Papers.arxiv_2408_08814.negPhaseShiftZero`, `phaseShiftZero`, `diffusionOp`: Step 1.4
  conditional zero phase shift `-\hat{I}_0` and Grover-type phase diffusion operator
  `-\hat{I} - (e^{iφ} - 1)|ψ⟩⟨ψ|` (`main.tex:157-159`).
* `Papers.arxiv_2408_08814.abstractSuppressionOp`: single suppression iteration `D_φ O_φ`.
* `Papers.arxiv_2408_08814.suppressionSteps`, `suppressionPhaseFor`, `suppressionPhase`:
  optimal iteration count `J` and matching phase angle `φ` parameterized by the mixing angle
  `θ = Cslib.Quantum.searchAngle N M = arcsin(√(M/N))`.

## Main results

* `Papers.arxiv_2408_08814.phaseShiftNotMarked_eq_globalPhase_marked` and
  `Papers.arxiv_2408_08814.negPhaseShiftZero_eq_neg_phaseShiftZero`: exact global-phase
  equivalences for Steps 1.2 and 1.4 (`main.tex:153, 159`).
* `Papers.arxiv_2408_08814.cos_mul_suppressionRec_fst`: closed-form Chebyshev/trigonometric
  amplitude formula for arbitrary iteration counts `k : ℕ` and angles `φ : ℝ`.
* `Papers.arxiv_2408_08814.abstractSuppressionOp_pow_exact`: after `J ≥ suppressionSteps M N`
  iterations at phase `suppressionPhaseFor M N J`, every marked state has amplitude `0` and the
  output is a uniform superposition over `Bᶜ` up to a unit global phase.
* `Papers.arxiv_2408_08814.suppressionSteps_eq_one_iff`: a single iteration suffices iff
  `4 * M ≤ 3 * N` (covering `M / N < 3 / 4` from `main.tex:163` and the sharp boundary `3 / 4`).
* `Papers.arxiv_2408_08814.measureProb_abstractSuppressionOp_pow_pos_of_lt`: strict optimality
  of `suppressionSteps M N` over all real phase angles `φ : ℝ`.
-/

public section

namespace Papers.arxiv_2408_08814

open Cslib.Quantum Finset Matrix

section PhaseHelpers

private lemma star_exp_I_mul (φ : ℝ) :
    star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ))
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma star_exp_I_mul_self (φ : ℝ) :
    star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
  rw [star_exp_I_mul, ← Complex.exp_add]
  have h0 : -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma star_exp_neg_I_mul_self (φ : ℝ) :
    star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
  have h : -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) := by push_cast; ring
  rw [h, star_exp_I_mul_self]

private lemma exp_I_mul_mul_exp_neg_I_mul (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h0 : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma exp_I_mul_add_exp_neg_I_mul (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ)) =
      2 * (Real.cos φ : ℂ) := by
  have h1 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
  have h2 : -Complex.I * (φ : ℂ) = (-(φ : ℂ)) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

private lemma norm_exp_I_mul (φ : ℝ) : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma cos_two_mul_eq_one_sub_two_sin_sq (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq x]

/-- Diagonal matrices with unit-modulus entries are unitary. -/
theorem diag_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hd : ∀ x, star (d x) * d x = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.diagonal_apply, Pi.star_apply] using hd i
  · simp [hij]

end PhaseHelpers

section BasisStates

variable {ι : Type*} [Fintype ι]

/-- The uniform superposition `|ψ⟩ = N^{-1/2} ∑_x |x⟩` over a finite basis `ι`. -/
noncomputable def uniformState : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun _ : ι ↦ (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ))

/-- Amplitude of `uniformState` at each basis state `x`. -/
theorem uniformState_apply (x : ι) :
    (uniformState : EuclideanSpace ℂ ι).ofLp x = (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
  simp [uniformState]

/-- `uniformState` has unit norm whenever `ι` is nonempty. -/
theorem norm_uniformState [Nonempty ι] : ‖(uniformState : EuclideanSpace ℂ ι)‖ = 1 := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖(uniformState : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformState_apply, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hN.le,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  nlinarith [norm_nonneg (uniformState : EuclideanSpace ℂ ι)]

/-- The rank-1 projector `|ψ⟩⟨ψ|` onto the uniform state `uniformState`. -/
noncomputable def uniformProjMatrix : Matrix ι ι ℂ :=
  Matrix.of fun _ _ ↦ ((Fintype.card ι : ℂ)⁻¹)

/-- Entry formula for `uniformProjMatrix`. -/
theorem uniformProjMatrix_apply (i j : ι) :
    (uniformProjMatrix : Matrix ι ι ℂ) i j = ((Fintype.card ι : ℂ)⁻¹) := by
  simp [uniformProjMatrix]

/-- `uniformProjMatrix` is Hermitian. -/
theorem uniformProjMatrix_conjTranspose :
    (uniformProjMatrix : Matrix ι ι ℂ)ᴴ = uniformProjMatrix := by
  ext i j
  simp [uniformProjMatrix]

/-- `uniformProjMatrix` is idempotent on nonempty finite bases. -/
theorem uniformProjMatrix_mul_self [Nonempty ι] :
    (uniformProjMatrix : Matrix ι ι ℂ) * uniformProjMatrix = uniformProjMatrix := by
  have hN : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [Matrix.mul_apply, uniformProjMatrix, Matrix.of_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hN]

end BasisStates

section MarkedStateBasic

variable {ι : Type*} [DecidableEq ι]

/-- Normalized uniform superposition `|B⟩ = |B|^{-1/2} ∑_{x ∈ B} |x⟩` over the marked set `B`. -/
noncomputable def markedState (B : Finset ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x : ι ↦ if x ∈ B then (((Real.sqrt B.card)⁻¹ : ℝ) : ℂ) else 0

/-- Amplitude of `markedState B` at basis state `x`. -/
theorem markedState_apply (B : Finset ι) (x : ι) :
    (markedState B).ofLp x = if x ∈ B then (((Real.sqrt B.card)⁻¹ : ℝ) : ℂ) else 0 := by
  simp [markedState]

end MarkedStateBasic

section MarkedStates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalized uniform superposition `|U⟩ = (N - |B|)^{-1/2} ∑_{x ∉ B} |x⟩` over the unmarked
complement `Bᶜ`. -/
noncomputable def unmarkedState (B : Finset ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x : ι ↦
    if x ∈ B then 0 else (((Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ : ℝ) : ℂ)

/-- Amplitude of `unmarkedState B` at basis state `x`. -/
theorem unmarkedState_apply (B : Finset ι) (x : ι) :
    (unmarkedState B).ofLp x =
      if x ∈ B then 0 else (((Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ : ℝ) : ℂ) := by
  simp [unmarkedState]

/-- `markedState B` is a unit vector whenever `B` is nonempty. -/
theorem norm_markedState {B : Finset ι} (hB : 0 < B.card) : ‖markedState B‖ = 1 := by
  have hM : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB
  have hsq : ‖markedState B‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        ∑ x : ι, ‖(markedState B).ofLp x‖ ^ 2 =
          ∑ _x ∈ B, (((Real.sqrt B.card)⁻¹ : ℝ) ^ 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [markedState_apply, hx, abs_of_nonneg (Real.sqrt_nonneg _)]
      · intro x _ hx
        simp [markedState_apply, hx]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt hM.le]
    exact mul_inv_cancel₀ hM.ne'
  nlinarith [norm_nonneg (markedState B)]

/-- `unmarkedState B` is a unit vector whenever `B.card < Fintype.card ι`. -/
theorem norm_unmarkedState {B : Finset ι} (hB : B.card < Fintype.card ι) :
    ‖unmarkedState B‖ = 1 := by
  have hdiff_nat : 0 < Fintype.card ι - B.card := Nat.sub_pos_of_lt hB
  have hU : (0 : ℝ) < (Fintype.card ι - B.card : ℕ) := Nat.cast_pos.mpr hdiff_nat
  have hcard : Bᶜ.card = Fintype.card ι - B.card := Finset.card_compl B
  have hsq : ‖unmarkedState B‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        ∑ x : ι, ‖(unmarkedState B).ofLp x‖ ^ 2 =
          ∑ _x ∈ Bᶜ, (((Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ : ℝ) ^ 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ Bᶜ)]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' : x ∉ B := Finset.mem_compl.mp hx
        simp [unmarkedState_apply, hx', abs_of_nonneg (Real.sqrt_nonneg _)]
      · intro x _ hx
        have hx' : x ∈ B := by simpa using hx
        simp [unmarkedState_apply, hx']
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, inv_pow, Real.sq_sqrt hU.le]
    exact mul_inv_cancel₀ hU.ne'
  nlinarith [norm_nonneg (unmarkedState B)]

/-- `markedState B` and `unmarkedState B` are orthogonal. -/
theorem inner_markedState_unmarkedState (B : Finset ι) :
    @inner ℂ _ _ (markedState B) (unmarkedState B) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x ∈ B <;> simp [markedState_apply, unmarkedState_apply, hx]

/-- Decomposition `|ψ⟩ = sin θ |B⟩ + cos θ |U⟩` with `θ = searchAngle N M = arcsin(√(M/N))`. -/
theorem uniformState_eq_sin_cos_decomp {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) :
    (uniformState : EuclideanSpace ℂ ι) =
      (Real.sin (searchAngle (Fintype.card ι) B.card) : ℂ) • markedState B +
      (Real.cos (searchAngle (Fintype.card ι) B.card) : ℂ) • unmarkedState B := by
  have hle : B.card ≤ Fintype.card ι := hlt.le
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (lt_trans hpos hlt)
  have hM : (0 : ℝ) < B.card := Nat.cast_pos.mpr hpos
  have hU : (0 : ℝ) < (Fintype.card ι - B.card : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hsin : Real.sin (searchAngle (Fintype.card ι) B.card) =
      Real.sqrt ((B.card : ℝ) / Fintype.card ι) :=
    sin_searchAngle hle
  have hcos : Real.cos (searchAngle (Fintype.card ι) B.card) =
      Real.sqrt (1 - (B.card : ℝ) / Fintype.card ι) :=
    cos_searchAngle B.card
  have hreal_B : (Real.sqrt (Fintype.card ι))⁻¹ =
      Real.sin (searchAngle (Fintype.card ι) B.card) * (Real.sqrt B.card)⁻¹ := by
    rw [hsin, Real.sqrt_div hM.le, div_eq_mul_inv, mul_comm (Real.sqrt _), mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hM).ne', mul_one]
  have hreal_U : (Real.sqrt (Fintype.card ι))⁻¹ =
      Real.cos (searchAngle (Fintype.card ι) B.card) *
        (Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ := by
    have hsub : 1 - (B.card : ℝ) / Fintype.card ι =
        ((Fintype.card ι - B.card : ℕ) : ℝ) / Fintype.card ι := by
      rw [Nat.cast_sub hle]
      field_simp [hN.ne']
    rw [hcos, hsub, Real.sqrt_div hU.le, div_eq_mul_inv, mul_comm (Real.sqrt _), mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hU).ne', mul_one]
  ext x
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    uniformState_apply, markedState_apply, unmarkedState_apply]
  by_cases hx : x ∈ B
  · simp only [hx, ↓reduceIte, mul_zero, add_zero]
    simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hreal_B
  · simp only [hx, ↓reduceIte, mul_zero, zero_add]
    simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hreal_U

/-- Measurement probability of a linear combination `a • |B⟩ + b • |U⟩` on `B` is `‖a‖²`. -/
theorem measureProb_lincomb_marked {B : Finset ι} (hpos : 0 < B.card) (a b : ℂ) :
    measureProb (a • markedState B + b • unmarkedState B) B = ‖a‖ ^ 2 := by
  have hM : (0 : ℝ) < B.card := Nat.cast_pos.mpr hpos
  unfold measureProb
  have hsum :
      ∑ y ∈ B, ‖(a • markedState B + b • unmarkedState B).ofLp y‖ ^ 2 =
        ∑ _y ∈ B, (‖a‖ ^ 2 * ((B.card : ℝ)⁻¹)) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      markedState_apply, unmarkedState_apply, hy, ↓reduceIte, mul_zero, add_zero, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      inv_pow, Real.sq_sqrt hM.le]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (B.card : ℝ), mul_assoc,
    mul_inv_cancel₀ hM.ne', mul_one]

/-- Step 1.2 phase shift operator `\hat{I}_c = I + (e^{iφ} - 1) ∑_{i ∉ B} |i⟩⟨i|`
(`main.tex:151`). -/
noncomputable def phaseShiftNotMarked (B : Finset ι) (φ : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun x ↦ if x ∈ B then 1 else Complex.exp (Complex.I * (φ : ℂ)),
    diag_mem_unitaryGroup _ fun x ↦ by
      by_cases hx : x ∈ B
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        exact star_exp_I_mul_self φ⟩

/-- Alternative Step 1.2 phase shift marking `B` directly with `-φ` (`main.tex:153`). -/
noncomputable def phaseShiftMarked (B : Finset ι) (φ : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun x ↦ if x ∈ B then Complex.exp (-Complex.I * (φ : ℂ)) else 1,
    diag_mem_unitaryGroup _ fun x ↦ by
      by_cases hx : x ∈ B
      · simp only [hx, ↓reduceIte]
        exact star_exp_neg_I_mul_self φ
      · simp [hx]⟩

/-- Matrix entry formula for `phaseShiftNotMarked B φ`. -/
theorem phaseShiftNotMarked_matrix_apply (B : Finset ι) (φ : ℝ) (i j : ι) :
    (phaseShiftNotMarked B φ : Matrix ι ι ℂ) i j =
      if i = j then (if i ∈ B then 1 else Complex.exp (Complex.I * (φ : ℂ))) else 0 := by
  change (Matrix.diagonal (fun x ↦ if x ∈ B then 1 else Complex.exp (Complex.I * (φ : ℂ)))) i j = _
  simp [Matrix.diagonal_apply]

/-- Action of `phaseShiftNotMarked B φ` on coordinates. -/
theorem phaseShiftNotMarked_apply (B : Finset ι) (φ : ℝ) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (unitaryEquiv (phaseShiftNotMarked B φ) ψ).ofLp x =
      (if x ∈ B then 1 else Complex.exp (Complex.I * (φ : ℂ))) * ψ.ofLp x := by
  rw [unitaryEquiv_apply]
  change (Matrix.diagonal (fun y ↦ if y ∈ B then 1 else Complex.exp (Complex.I * (φ : ℂ))) *ᵥ
    ψ.ofLp) x = _
  simp [Matrix.mulVec_diagonal]

/-- Action of `phaseShiftNotMarked B φ` on basis kets. -/
theorem phaseShiftNotMarked_ket (B : Finset ι) (φ : ℝ) (x : ι) :
    unitaryEquiv (phaseShiftNotMarked B φ) (ket x) =
      (if x ∈ B then 1 else Complex.exp (Complex.I * (φ : ℂ))) • ket x := by
  ext y
  rw [phaseShiftNotMarked_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

/-- **Step 1.2 literal matrix expansion** (`main.tex:151`):
`\hat{I}_c = I + (e^{iφ} - 1) ∑_{i ∉ B} |i⟩⟨i|`. -/
theorem phaseShiftNotMarked_eq_id_add (B : Finset ι) (φ : ℝ) :
    (phaseShiftNotMarked B φ : Matrix ι ι ℂ) =
      1 + (Complex.exp (Complex.I * (φ : ℂ)) - 1) •
        Matrix.diagonal (fun x : ι ↦ if x ∈ B then (0 : ℂ) else 1) := by
  ext i j
  change (Matrix.diagonal (fun x ↦ if x ∈ B then 1 else Complex.exp (Complex.I * (φ : ℂ)))) i j =
    _
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ B <;> simp [hi]
  · simp [hij]

/-- **Step 1.2 global-phase equivalence** (`main.tex:153`): applying `-φ` to marked states `B`
equals `\hat{I}_c` up to the global phase factor `e^{iφ}`. -/
theorem phaseShiftNotMarked_eq_globalPhase_marked (B : Finset ι) (φ : ℝ) :
    (phaseShiftNotMarked B φ : Matrix ι ι ℂ) =
      Complex.exp (Complex.I * (φ : ℂ)) • (phaseShiftMarked B φ : Matrix ι ι ℂ) := by
  ext i j
  change (Matrix.diagonal (fun x ↦ if x ∈ B then 1 else Complex.exp (Complex.I * (φ : ℂ)))) i j =
    Complex.exp (Complex.I * (φ : ℂ)) *
      (Matrix.diagonal (fun x ↦ if x ∈ B then Complex.exp (-Complex.I * (φ : ℂ)) else 1)) i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ B
    · simp only [Matrix.diagonal_apply_eq, hi, ↓reduceIte]
      exact (exp_I_mul_mul_exp_neg_I_mul φ).symm
    · simp [hi]
  · simp [hij]

/-- Step 1.4 conditional zero phase shift `-\hat{I}_0 = -\hat{I} - (e^{iφ} - 1)|x₀⟩⟨x₀|`
(`main.tex:157`). -/
noncomputable def negPhaseShiftZero (x₀ : ι) (φ : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun x ↦ if x = x₀ then -Complex.exp (Complex.I * (φ : ℂ)) else -1,
    diag_mem_unitaryGroup _ fun x ↦ by
      by_cases hx : x = x₀
      · simp only [hx, ↓reduceIte, star_neg, neg_mul_neg]
        exact star_exp_I_mul_self φ
      · simp [hx]⟩

/-- Positive-global-phase version `\hat{I}_0 = \hat{I} + (e^{iφ} - 1)|x₀⟩⟨x₀|` applying `e^{+iφ}`
to `|x₀⟩` and `1` to all other basis states (`main.tex:159`). -/
noncomputable def phaseShiftZero (x₀ : ι) (φ : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun x ↦ if x = x₀ then Complex.exp (Complex.I * (φ : ℂ)) else 1,
    diag_mem_unitaryGroup _ fun x ↦ by
      by_cases hx : x = x₀
      · simp only [hx, ↓reduceIte]
        exact star_exp_I_mul_self φ
      · simp [hx]⟩

/-- **Step 1.4 literal matrix expansion** (`main.tex:157`):
`-\hat{I}_0 = -I - (e^{iφ} - 1)|x₀⟩⟨x₀|`. -/
theorem negPhaseShiftZero_eq_neg_id_sub (x₀ : ι) (φ : ℝ) :
    (negPhaseShiftZero x₀ φ : Matrix ι ι ℂ) =
      -(1 : Matrix ι ι ℂ) -
        (Complex.exp (Complex.I * (φ : ℂ)) - 1) •
          Matrix.diagonal (fun x : ι ↦ if x = x₀ then (1 : ℂ) else 0) := by
  ext i j
  change (Matrix.diagonal (fun x ↦ if x = x₀ then -Complex.exp (Complex.I * (φ : ℂ)) else -1)) i j =
    _
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = x₀
    · simp only [Matrix.diagonal_apply_eq, hi, ↓reduceIte, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one]
      ring
    · simp [hi]
  · simp [hij]

/-- **Step 1.4 global-phase equivalence** (`main.tex:159`): `-\hat{I}_0` equals `\hat{I}_0` (which
applies `e^{+iφ}` only to `|x₀⟩`) up to global phase `-1`. -/
theorem negPhaseShiftZero_eq_neg_phaseShiftZero (x₀ : ι) (φ : ℝ) :
    (negPhaseShiftZero x₀ φ : Matrix ι ι ℂ) = -(phaseShiftZero x₀ φ : Matrix ι ι ℂ) := by
  ext i j
  change (Matrix.diagonal (fun x ↦ if x = x₀ then -Complex.exp (Complex.I * (φ : ℂ)) else -1)) i j =
    -(Matrix.diagonal (fun x ↦ if x = x₀ then Complex.exp (Complex.I * (φ : ℂ)) else 1)) i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = x₀ <;> simp [hi]
  · simp [hij]

/-- Diagonal entry of `negPhaseShiftZero x₀ φ` at `(x₀, x₀)`. -/
theorem negPhaseShiftZero_matrix_apply_self (x₀ : ι) (φ : ℝ) :
    (negPhaseShiftZero x₀ φ : Matrix ι ι ℂ) x₀ x₀ = -Complex.exp (Complex.I * (φ : ℂ)) := by
  change (Matrix.diagonal fun x ↦
    if x = x₀ then -Complex.exp (Complex.I * (φ : ℂ)) else -1) x₀ x₀ = _
  simp

/-- Action of `negPhaseShiftZero x₀ φ` on basis kets. -/
theorem negPhaseShiftZero_ket (x₀ : ι) (φ : ℝ) (x : ι) :
    unitaryEquiv (negPhaseShiftZero x₀ φ) (ket x) =
      (if x = x₀ then -Complex.exp (Complex.I * (φ : ℂ)) else -1) • ket x := by
  ext y
  rw [unitaryEquiv_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  change (Matrix.diagonal (fun z ↦ if z = x₀ then -Complex.exp (Complex.I * (φ : ℂ)) else -1) *ᵥ
    (ket x).ofLp) y = _
  simp only [Matrix.mulVec_diagonal, ket_apply]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

/-- Unitarity of rank-1 phase reflection `-I - (c - 1) |ψ⟩⟨ψ|` for unit-modulus `c`. -/
theorem rankOne_phase_mem_unitaryGroup [Nonempty ι] (c : ℂ) (hc : star c * c = 1) :
    (-(1 : Matrix ι ι ℂ) - (c - 1) • (uniformProjMatrix : Matrix ι ι ℂ)) ∈
      Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  set P : Matrix ι ι ℂ := uniformProjMatrix
  have hP : P * P = P := uniformProjMatrix_mul_self
  have hPs : Pᴴ = P := uniformProjMatrix_conjTranspose
  have hconj : (-(1 : Matrix ι ι ℂ) - (c - 1) • P)ᴴ = -(1 : Matrix ι ι ℂ) - (star c - 1) • P := by
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hPs]
  change (-(1 : Matrix ι ι ℂ) - (c - 1) • P)ᴴ * (-(1 : Matrix ι ι ℂ) - (c - 1) • P) = 1
  rw [hconj]
  have hzero : (c - 1) + (star c - 1) + (star c - 1) * (c - 1) = 0 := by
    linear_combination hc
  calc
    (-(1 : Matrix ι ι ℂ) - (star c - 1) • P) * (-(1 : Matrix ι ι ℂ) - (c - 1) • P)
        = (1 : Matrix ι ι ℂ) + ((c - 1) + (star c - 1) + (star c - 1) * (c - 1)) • P := by
            simp only [sub_mul, mul_sub, neg_mul, mul_neg, one_mul, mul_one,
              smul_mul_assoc, mul_smul_comm, hP]
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul]
            ring
    _ = 1 := by rw [hzero, zero_smul, add_zero]

/-- The phase-matched Grover diffusion operator `D_φ = -I - (e^{iφ} - 1)|ψ⟩⟨ψ|`
(representing `-H^{\otimes n} \hat{I}_0 H^{\otimes n}` from `main.tex:143, 157`). -/
noncomputable def diffusionOp [Nonempty ι] (φ : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨-(1 : Matrix ι ι ℂ) - (Complex.exp (Complex.I * (φ : ℂ)) - 1) • uniformProjMatrix,
    rankOne_phase_mem_unitaryGroup _ (star_exp_I_mul_self φ)⟩

/-- Matrix expansion of `diffusionOp φ` as `-I - (e^{iφ} - 1)|ψ⟩⟨ψ|`. -/
theorem diffusionOp_coe [Nonempty ι] (φ : ℝ) :
    ((diffusionOp (ι := ι) φ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
      -(1 : Matrix ι ι ℂ) - (Complex.exp (Complex.I * (φ : ℂ)) - 1) • uniformProjMatrix := by
  simp [diffusionOp]

/-- Coordinate formula for `diffusionOp φ` acting on `ψ`. -/
theorem diffusionOp_apply [Nonempty ι] (φ : ℝ) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (unitaryEquiv (diffusionOp φ) ψ).ofLp x =
      -ψ.ofLp x - (Complex.exp (Complex.I * (φ : ℂ)) - 1) *
        ((Fintype.card ι : ℂ)⁻¹ * ∑ y : ι, ψ.ofLp y) := by
  rw [unitaryEquiv_apply]
  change ((-(1 : Matrix ι ι ℂ) - (Complex.exp (Complex.I * (φ : ℂ)) - 1) • uniformProjMatrix) *ᵥ
    ψ.ofLp) x = _
  rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    uniformProjMatrix, Matrix.of_apply, Finset.mul_sum]

/-- The abstract single-iteration amplitude suppression operator `S_φ = D_φ O_φ`
(`main.tex:143`). -/
noncomputable def abstractSuppressionOp [Nonempty ι] (B : Finset ι) (φ : ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  diffusionOp φ * phaseShiftNotMarked B φ

/-- Product decomposition of `abstractSuppressionOp B φ`. -/
theorem abstractSuppressionOp_eq_mul [Nonempty ι] (B : Finset ι) (φ : ℝ) :
    abstractSuppressionOp B φ = diffusionOp φ * phaseShiftNotMarked B φ := by
  simp [abstractSuppressionOp]

end MarkedStates

section RecurrenceAndTrig

/-- Complex amplitude pair `(a_k, b_k)` of `(-e^{-iφ} S_φ)^k |ψ⟩` in the `(|B⟩, |U⟩)` basis. -/
noncomputable def suppressionRec (θ φ : ℝ) : ℕ → ℂ × ℂ
  | 0 => ((Real.sin θ : ℂ), (Real.cos θ : ℂ))
  | k + 1 =>
      let ab := suppressionRec θ φ k
      ((Complex.exp (-Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * ab.1 +
          (Complex.exp (Complex.I * (φ : ℂ)) - 1) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * ab.2,
       (1 - Complex.exp (-Complex.I * (φ : ℂ))) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * ab.1 +
          (Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * ab.2)

private lemma suppressionRec_zero (θ φ : ℝ) :
    suppressionRec θ φ 0 = ((Real.sin θ : ℂ), (Real.cos θ : ℂ)) :=
  rfl

/-- Explicit formula for the first-step marked-subspace amplitude `(suppressionRec θ φ 1).1`. -/
theorem suppressionRec_one_fst (θ φ : ℝ) :
    (suppressionRec θ φ 1).1 =
      (Real.sin θ : ℂ) *
        (2 * ((Real.cos φ : ℂ) * (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) - 1) := by
  simp only [suppressionRec]
  have hsum := exp_I_mul_add_exp_neg_I_mul φ
  have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination (Real.sin θ : ℂ) * (Real.cos θ : ℂ) ^ 2 * hsum - (Real.sin θ : ℂ) * hsc

private lemma suppressionRec_step2_fst (θ φ : ℝ) (k : ℕ) :
    (suppressionRec θ φ (k + 2)).1 =
      2 * ((Real.cos φ : ℂ) * (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) *
          (suppressionRec θ φ (k + 1)).1 -
        (suppressionRec θ φ k).1 := by
  set z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  set w : ℂ := Complex.exp (-Complex.I * (φ : ℂ))
  set s : ℂ := (Real.sin θ : ℂ)
  set c : ℂ := (Real.cos θ : ℂ)
  set r11 : ℂ := w * c ^ 2 + s ^ 2
  set r12 : ℂ := (z - 1) * s * c
  set r21 : ℂ := (1 - w) * s * c
  set r22 : ℂ := z * c ^ 2 + s ^ 2
  set a : ℂ := (suppressionRec θ φ k).1
  set b : ℂ := (suppressionRec θ φ k).2
  have hzw : z * w = 1 := exp_I_mul_mul_exp_neg_I_mul φ
  have hsum : z + w = 2 * (Real.cos φ : ℂ) := exp_I_mul_add_exp_neg_I_mul φ
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    dsimp [s, c]
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have htr : r11 + r22 = 2 * ((Real.cos φ : ℂ) * c ^ 2 + s ^ 2) := by
    change (w * c ^ 2 + s ^ 2) + (z * c ^ 2 + s ^ 2) = _
    linear_combination c ^ 2 * hsum
  have hdet : r11 * r22 - r12 * r21 = 1 := by
    change (w * c ^ 2 + s ^ 2) * (z * c ^ 2 + s ^ 2) - ((z - 1) * s * c) * ((1 - w) * s * c) = 1
    linear_combination (c ^ 4 + s ^ 2 * c ^ 2) * hzw + (s ^ 2 + c ^ 2 + 1) * hsc
  have hch : r11 * (r11 * a + r12 * b) + r12 * (r21 * a + r22 * b) =
      (r11 + r22) * (r11 * a + r12 * b) - (r11 * r22 - r12 * r21) * a := by
    ring
  change r11 * (r11 * a + r12 * b) + r12 * (r21 * a + r22 * b) =
    2 * ((Real.cos φ : ℂ) * c ^ 2 + s ^ 2) * (r11 * a + r12 * b) - a
  rw [hch, htr, hdet, one_mul]

private lemma cos_two_mul_of_sin_eq (θ φ δ : ℝ)
    (hδ : Real.sin δ = Real.cos θ * Real.sin (φ / 2)) :
    Real.cos φ * Real.cos θ ^ 2 + Real.sin θ ^ 2 = Real.cos (2 * δ) := by
  have hφ : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h2 : φ = 2 * (φ / 2) := by ring
    conv_lhs => rw [h2, cos_two_mul_eq_one_sub_two_sin_sq]
  have h2δ : Real.cos (2 * δ) = 1 - 2 * Real.sin δ ^ 2 := cos_two_mul_eq_one_sub_two_sin_sq δ
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [hφ, h2δ, hδ]
  linear_combination hsc

/-- **Closed-form Chebyshev amplitude formula**: for any `k : ℕ`, any `θ φ δ : ℝ` satisfying
`sin δ = cos θ * sin (φ / 2)`, the marked-subspace amplitude satisfies
`cos δ * a_k = sin θ * cos ((2k + 1) δ)`. -/
theorem cos_mul_suppressionRec_fst (θ φ δ : ℝ)
    (hδ : Real.sin δ = Real.cos θ * Real.sin (φ / 2)) (k : ℕ) :
    (Real.cos δ : ℂ) * (suppressionRec θ φ k).1 =
      ((Real.sin θ * Real.cos ((2 * k + 1 : ℕ) * δ) : ℝ) : ℂ) := by
  have htr : ((Real.cos φ : ℂ) * (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) =
      (Real.cos (2 * δ) : ℂ) := by
    exact_mod_cast cos_two_mul_of_sin_eq θ φ δ hδ
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [suppressionRec_zero]
      simp [mul_comm]
    | 1 =>
      rw [suppressionRec_one_fst, htr]
      have h3 : Real.cos (((2 * 1 + 1 : ℕ) : ℝ) * δ) =
          Real.cos δ * (2 * Real.cos (2 * δ) - 1) := by
        have harg : (((2 * 1 + 1 : ℕ) : ℝ) * δ) = 2 * δ + δ := by push_cast; ring
        rw [harg, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']
        have hsc : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
        linear_combination -(Real.cos δ) * hsc
      exact_mod_cast (by rw [h3]; ring :
        Real.cos δ * (Real.sin θ * (2 * Real.cos (2 * δ) - 1)) =
          Real.sin θ * Real.cos (((2 * 1 + 1 : ℕ) : ℝ) * δ))
    | k + 2 =>
      rw [suppressionRec_step2_fst, htr, mul_sub,
        show (Real.cos δ : ℂ) * (2 * (Real.cos (2 * δ) : ℂ) * (suppressionRec θ φ (k + 1)).1) =
            2 * (Real.cos (2 * δ) : ℂ) * ((Real.cos δ : ℂ) * (suppressionRec θ φ (k + 1)).1) by
          ring]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hcheb :
          2 * Real.cos (2 * δ) * Real.cos (((2 * (k + 1) + 1 : ℕ) : ℝ) * δ) -
            Real.cos (((2 * k + 1 : ℕ) : ℝ) * δ) =
          Real.cos (((2 * (k + 2) + 1 : ℕ) : ℝ) * δ) := by
        have hadd : (((2 * (k + 2) + 1 : ℕ) : ℝ) * δ) =
            (((2 * (k + 1) + 1 : ℕ) : ℝ) * δ) + 2 * δ := by push_cast; ring
        have hsub : (((2 * k + 1 : ℕ) : ℝ) * δ) =
            (((2 * (k + 1) + 1 : ℕ) : ℝ) * δ) - 2 * δ := by push_cast; ring
        rw [hadd, hsub, Real.cos_add, Real.cos_sub]
        ring
      have hcheb' :
          2 * (Real.cos (2 * δ) : ℂ) *
              ((Real.sin θ * Real.cos (((2 * (k + 1) + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) -
            ((Real.sin θ * Real.cos (((2 * k + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) =
          ((Real.sin θ * Real.cos (((2 * (k + 2) + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) := by
        exact_mod_cast (by rw [← hcheb]; ring :
          2 * Real.cos (2 * δ) * (Real.sin θ * Real.cos (((2 * (k + 1) + 1 : ℕ) : ℝ) * δ)) -
            Real.sin θ * Real.cos (((2 * k + 1 : ℕ) : ℝ) * δ) =
          Real.sin θ * Real.cos (((2 * (k + 2) + 1 : ℕ) : ℝ) * δ))
      exact hcheb'

end RecurrenceAndTrig

section ActionOnSubspace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma sum_markedState {B : Finset ι} (hpos : 0 < B.card) :
    ∑ x : ι, (markedState B).ofLp x = ((Real.sqrt B.card : ℝ) : ℂ) := by
  have hM : (0 : ℝ) < B.card := Nat.cast_pos.mpr hpos
  rw [← Finset.sum_subset (Finset.subset_univ B)]
  · have hcongr : ∑ x ∈ B, (markedState B).ofLp x =
        ∑ _x ∈ B, (((Real.sqrt B.card)⁻¹ : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [markedState_apply, hx]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hreal : (B.card : ℝ) * (Real.sqrt B.card)⁻¹ = Real.sqrt B.card := by
      calc
        (B.card : ℝ) * (Real.sqrt B.card)⁻¹
            = Real.sqrt B.card * Real.sqrt B.card * (Real.sqrt B.card)⁻¹ := by
                rw [Real.mul_self_sqrt hM.le]
        _ = Real.sqrt B.card := by
                rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hM).ne', mul_one]
    simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal hreal
  · intro x _ hx
    simp [markedState_apply, hx]

omit [Nonempty ι] in
private lemma sum_unmarkedState {B : Finset ι} (hlt : B.card < Fintype.card ι) :
    ∑ x : ι, (unmarkedState B).ofLp x =
      ((Real.sqrt (Fintype.card ι - B.card : ℕ) : ℝ) : ℂ) := by
  have hU : (0 : ℝ) < (Fintype.card ι - B.card : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hcard : Bᶜ.card = Fintype.card ι - B.card := Finset.card_compl B
  rw [← Finset.sum_subset (Finset.subset_univ Bᶜ)]
  · have hcongr : ∑ x ∈ Bᶜ, (unmarkedState B).ofLp x =
        ∑ _x ∈ Bᶜ, (((Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hx' : x ∉ B := Finset.mem_compl.mp hx
        simp [unmarkedState_apply, hx']
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    have hreal : ((Fintype.card ι - B.card : ℕ) : ℝ) *
        (Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ = Real.sqrt (Fintype.card ι - B.card : ℕ) := by
      calc
        ((Fintype.card ι - B.card : ℕ) : ℝ) * (Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹
            = Real.sqrt (Fintype.card ι - B.card : ℕ) * Real.sqrt (Fintype.card ι - B.card : ℕ) *
                (Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ := by
                  rw [Real.mul_self_sqrt hU.le]
        _ = Real.sqrt (Fintype.card ι - B.card : ℕ) := by
                  rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hU).ne', mul_one]
    simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal hreal
  · intro x _ hx
    have hx' : x ∈ B := by simpa using hx
    simp [unmarkedState_apply, hx']

private lemma abstractSuppressionOp_lincomb {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) (φ : ℝ) (a b : ℂ) :
    let θ := searchAngle (Fintype.card ι) B.card
    unitaryEquiv (abstractSuppressionOp B φ) (a • markedState B + b • unmarkedState B) =
      (-Complex.exp (Complex.I * (φ : ℂ))) •
        (((Complex.exp (-Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * a +
            (Complex.exp (Complex.I * (φ : ℂ)) - 1) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * b) •
              markedState B +
         ((1 - Complex.exp (-Complex.I * (φ : ℂ))) * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * a +
            (Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * b) •
              unmarkedState B) := by
  intro θ
  have hle : B.card ≤ Fintype.card ι := hlt.le
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (lt_trans hpos hlt)
  have hM : (0 : ℝ) < B.card := Nat.cast_pos.mpr hpos
  have hU : (0 : ℝ) < (Fintype.card ι - B.card : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  set z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  set w : ℂ := Complex.exp (-Complex.I * (φ : ℂ))
  have hzw : z * w = 1 := exp_I_mul_mul_exp_neg_I_mul φ
  have hsin : Real.sin θ = Real.sqrt ((B.card : ℝ) / Fintype.card ι) := sin_searchAngle hle
  have hcos : Real.cos θ = Real.sqrt (1 - (B.card : ℝ) / Fintype.card ι) := cos_searchAngle B.card
  have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hO : unitaryEquiv (phaseShiftNotMarked B φ) (a • markedState B + b • unmarkedState B) =
      a • markedState B + (z * b) • unmarkedState B := by
    ext x
    rw [phaseShiftNotMarked_apply]
    by_cases hx : x ∈ B <;> simp [markedState_apply, unmarkedState_apply, hx, mul_assoc, z]
  rw [abstractSuppressionOp, unitaryEquiv_mul, hO]
  have hsin_real : ((Fintype.card ι : ℝ)⁻¹) * Real.sqrt (B.card : ℝ) =
      Real.sin θ * (Real.sqrt (Fintype.card ι))⁻¹ := by
    rw [hsin, Real.sqrt_div hM.le]
    have hsN : Real.sqrt (Fintype.card ι) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    have hsqN : Real.sqrt (Fintype.card ι) ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hN.le
    field_simp [hN.ne', hsN]
    linarith [hsqN]
  have hcos_real : ((Fintype.card ι : ℝ)⁻¹) * Real.sqrt (Fintype.card ι - B.card : ℕ) =
      Real.cos θ * (Real.sqrt (Fintype.card ι))⁻¹ := by
    have hsub : 1 - (B.card : ℝ) / Fintype.card ι =
        ((Fintype.card ι - B.card : ℕ) : ℝ) / Fintype.card ι := by
      rw [Nat.cast_sub hle]
      field_simp [hN.ne']
    rw [hcos, hsub, Real.sqrt_div hU.le]
    have hsN : Real.sqrt (Fintype.card ι) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    have hsqN : Real.sqrt (Fintype.card ι) ^ 2 = (Fintype.card ι : ℝ) := Real.sq_sqrt hN.le
    field_simp [hN.ne', hsN]
    linarith [hsqN]
  have hsin_c : ((Fintype.card ι : ℂ)⁻¹) * (Real.sqrt (B.card : ℝ) : ℂ) =
      (Real.sin θ : ℂ) * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal hsin_real
  have hcos_c : ((Fintype.card ι : ℂ)⁻¹) * (Real.sqrt (Fintype.card ι - B.card : ℕ) : ℂ) =
      (Real.cos θ : ℂ) * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal hcos_real
  have hsum :
      (Fintype.card ι : ℂ)⁻¹ *
          ∑ y : ι, (a • markedState B + (z * b) • unmarkedState B).ofLp y =
        (a * (Real.sin θ : ℂ) + z * b * (Real.cos θ : ℂ)) *
          (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
    have hsplit :
        ∑ y : ι, (a • markedState B + (z * b) • unmarkedState B).ofLp y =
          a * ∑ y : ι, (markedState B).ofLp y + (z * b) * ∑ y : ι, (unmarkedState B).ofLp y := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit, sum_markedState hpos, sum_unmarkedState hlt]
    calc
      (Fintype.card ι : ℂ)⁻¹ *
          (a * (Real.sqrt (B.card : ℝ) : ℂ) +
            z * b * (Real.sqrt (Fintype.card ι - B.card : ℕ) : ℂ))
          = a * ((Fintype.card ι : ℂ)⁻¹ * (Real.sqrt (B.card : ℝ) : ℂ)) +
            z * b * ((Fintype.card ι : ℂ)⁻¹ *
              (Real.sqrt (Fintype.card ι - B.card : ℕ) : ℂ)) := by ring
      _ = (a * (Real.sin θ : ℂ) + z * b * (Real.cos θ : ℂ)) *
            (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
              rw [hsin_c, hcos_c]; ring
  have hunif_real : (Real.sqrt (Fintype.card ι))⁻¹ = Real.sin θ * (Real.sqrt B.card)⁻¹ := by
    rw [hsin, Real.sqrt_div hM.le, div_eq_mul_inv, mul_comm (Real.sqrt _), mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hM).ne', mul_one]
  have hunifU_real : (Real.sqrt (Fintype.card ι))⁻¹ =
      Real.cos θ * (Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ := by
    have hsub : 1 - (B.card : ℝ) / Fintype.card ι =
        ((Fintype.card ι - B.card : ℕ) : ℝ) / Fintype.card ι := by
      rw [Nat.cast_sub hle]
      field_simp [hN.ne']
    rw [hcos, hsub, Real.sqrt_div hU.le, div_eq_mul_inv, mul_comm (Real.sqrt _), mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hU).ne', mul_one]
  have hunif : (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) =
      (Real.sin θ : ℂ) * (((Real.sqrt B.card)⁻¹ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hunif_real
  have hunifU : (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) =
      (Real.cos θ : ℂ) * (((Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hunifU_real
  ext x
  rw [diffusionOp_apply, hsum]
  by_cases hx : x ∈ B
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      markedState_apply, unmarkedState_apply, hx, ↓reduceIte, mul_zero, add_zero]
    rw [hunif]
    linear_combination (a * (Real.cos θ : ℂ) ^ 2 * (((Real.sqrt B.card)⁻¹ : ℝ) : ℂ)) * hzw
      + (a * (((Real.sqrt B.card)⁻¹ : ℝ) : ℂ)) * hsc
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      markedState_apply, unmarkedState_apply, hx, ↓reduceIte, mul_zero, zero_add]
    rw [hunifU]
    linear_combination
      -(a * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
          (((Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ : ℝ) : ℂ)) * hzw
      + (z * b * (((Real.sqrt (Fintype.card ι - B.card : ℕ))⁻¹ : ℝ) : ℂ)) * hsc

/-- **Exact iterate expansion** of `S_φ^k |ψ⟩` in the 2D subspace spanned by `|B⟩` and `|U⟩`. -/
theorem abstractSuppressionOp_pow_uniformState {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) (φ : ℝ) (k : ℕ) :
    unitaryEquiv (abstractSuppressionOp B φ ^ k) uniformState =
      (-Complex.exp (Complex.I * (φ : ℂ))) ^ k •
        ((suppressionRec (searchAngle (Fintype.card ι) B.card) φ k).1 • markedState B +
         (suppressionRec (searchAngle (Fintype.card ι) B.card) φ k).2 • unmarkedState B) := by
  induction k with
  | zero =>
    rw [pow_zero, unitaryEquiv_one, pow_zero, one_smul]
    exact uniformState_eq_sin_cos_decomp hpos hlt
  | succ k ih =>
    rw [pow_succ', unitaryEquiv_mul, ih, map_smul, abstractSuppressionOp_lincomb hpos hlt φ,
      smul_smul, ← pow_succ]
    rfl

/-- Exact marked-set measurement probability after `k` suppression iterations at angle `φ`. -/
theorem measureProb_abstractSuppressionOp_pow_marked {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) (φ : ℝ) (k : ℕ) :
    measureProb (unitaryEquiv (abstractSuppressionOp B φ ^ k) uniformState) B =
      ‖(suppressionRec (searchAngle (Fintype.card ι) B.card) φ k).1‖ ^ 2 := by
  rw [abstractSuppressionOp_pow_uniformState hpos hlt φ k, measureProb_smul,
    measureProb_lincomb_marked hpos, norm_pow, norm_neg, norm_exp_I_mul, one_pow, one_pow, one_mul]

end ActionOnSubspace

section OptimalParameters

/-- Optimal number of suppression iterations `J = ⌈π / (2π - 4θ) - 1/2⌉` using the mixing angle
`θ = Cslib.Quantum.searchAngle N M = arcsin(√(M/N))` (repaired form of `main.tex:165`). -/
noncomputable def suppressionSteps (M N : ℕ) : ℕ :=
  Nat.ceil (Real.pi / (2 * Real.pi - 4 * searchAngle N M) - 1 / 2)

/-- Matching phase angle `φ = 2 arcsin(sin(π / (4J + 2)) / cos θ)` for `J` iterations
(repaired form of `main.tex:169`). -/
noncomputable def suppressionPhaseFor (M N J : ℕ) : ℝ :=
  2 * Real.arcsin (Real.sin (Real.pi / (4 * (J : ℝ) + 2)) / Real.cos (searchAngle N M))

/-- Optimal matching phase angle at `J = suppressionSteps M N`. -/
noncomputable def suppressionPhase (M N : ℕ) : ℝ :=
  suppressionPhaseFor M N (suppressionSteps M N)

/-- Bridge relating `suppressionPhase M N` to `suppressionPhaseFor M N (suppressionSteps M N)`. -/
theorem suppressionPhase_eq (M N : ℕ) :
    suppressionPhase M N = suppressionPhaseFor M N (suppressionSteps M N) := by
  simp [suppressionPhase]

private lemma searchAngle_pos_of_pos_lt {M N : ℕ} (hM : 0 < M) (hMN : M < N) :
    0 < searchAngle N M := by
  unfold searchAngle
  rw [Real.arcsin_pos]
  exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr (lt_trans hM hMN)))

private lemma searchAngle_lt_pi_div_two {M N : ℕ} (hMN : M < N) :
    searchAngle N M < Real.pi / 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le M) hMN)
  have hratio : (M : ℝ) / N < 1 := (div_lt_one hN).mpr (Nat.cast_lt.mpr hMN)
  have hsqrt : Real.sqrt ((M : ℝ) / N) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  unfold searchAngle
  rw [← Real.arcsin_one]
  exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg ((M : ℝ) / N)]) hsqrt le_rfl

private lemma cos_searchAngle_pos {M N : ℕ} (hMN : M < N) :
    0 < Real.cos (searchAngle N M) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le M) hMN)
  rw [cos_searchAngle]
  exact Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hN).mpr (Nat.cast_lt.mpr hMN)))

/-- For any nontrivial suppression target `0 < M < N`, at least `1` iteration is required. -/
theorem suppressionSteps_pos {M N : ℕ} (hM : 0 < M) (hMN : M < N) :
    1 ≤ suppressionSteps M N := by
  have hθ_pos : 0 < searchAngle N M := searchAngle_pos_of_pos_lt hM hMN
  have hθ_lt : searchAngle N M < Real.pi / 2 := searchAngle_lt_pi_div_two hMN
  have hden_pos : 0 < 2 * Real.pi - 4 * searchAngle N M := by linarith
  have hden_lt : 2 * Real.pi - 4 * searchAngle N M < 2 * Real.pi := by linarith
  have hfrac : (1 / 2 : ℝ) < Real.pi / (2 * Real.pi - 4 * searchAngle N M) := by
    rw [div_lt_div_iff₀ two_pos hden_pos]
    linarith
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'

/-- **Single-step suppression criterion** (`main.tex:163`, including sharp boundary `3 / 4`):
`suppressionSteps M N = 1 ↔ 4 * M ≤ 3 * N`. -/
theorem suppressionSteps_eq_one_iff {M N : ℕ} (hM : 0 < M) (hMN : M < N) :
    suppressionSteps M N = 1 ↔ 4 * M ≤ 3 * N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans hM hMN)
  have hθ_pos : 0 < searchAngle N M := searchAngle_pos_of_pos_lt hM hMN
  have hθ_lt : searchAngle N M < Real.pi / 2 := searchAngle_lt_pi_div_two hMN
  have hden_pos : 0 < 2 * Real.pi - 4 * searchAngle N M := by linarith
  have hge1 : 1 ≤ suppressionSteps M N := suppressionSteps_pos hM hMN
  constructor
  · intro h1
    have hle1 : Real.pi / (2 * Real.pi - 4 * searchAngle N M) - 1 / 2 ≤ 1 := by
      have hceil : Real.pi / (2 * Real.pi - 4 * searchAngle N M) - 1 / 2 ≤
          (suppressionSteps M N : ℝ) :=
        Nat.le_ceil _
      have hcast : (suppressionSteps M N : ℝ) = 1 := by exact_mod_cast h1
      linarith
    have hθ_le : searchAngle N M ≤ Real.pi / 3 := by
      have h3 : Real.pi ≤ (3 / 2 : ℝ) * (2 * Real.pi - 4 * searchAngle N M) :=
        (div_le_iff₀ hden_pos).mp (by linarith)
      linarith
    have hsin_le : Real.sin (searchAngle N M) ≤ Real.sin (Real.pi / 3) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hθ_le
    rw [sin_searchAngle hMN.le, Real.sin_pi_div_three] at hsin_le
    have hsq : (M : ℝ) / N ≤ 3 / 4 := by
      have h0 : 0 ≤ Real.sqrt ((M : ℝ) / N) := Real.sqrt_nonneg _
      have hsq' : Real.sqrt ((M : ℝ) / N) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by positivity)] at hsq'
      have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hmul : (4 : ℝ) * M ≤ 3 * N := by
      have := (div_le_iff₀ hN).mp hsq
      linarith
    exact_mod_cast hmul
  · intro h43
    have hle_ratio : (M : ℝ) / N ≤ 3 / 4 := by
      rw [div_le_iff₀ hN]
      have h43' : (4 : ℝ) * M ≤ 3 * N := by exact_mod_cast h43
      linarith
    have hsin_le : Real.sqrt ((M : ℝ) / N) ≤ Real.sqrt 3 / 2 := by
      have h34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [← h34]
      exact Real.sqrt_le_sqrt hle_ratio
    have hθ_le : searchAngle N M ≤ Real.pi / 3 := by
      unfold searchAngle
      rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 3)
        (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi / 2), Real.sin_pi_div_three]
      exact Real.arcsin_le_arcsin hsin_le
    have hceil_le : suppressionSteps M N ≤ 1 := by
      unfold suppressionSteps
      rw [Nat.ceil_le]
      have hfrac : Real.pi / (2 * Real.pi - 4 * searchAngle N M) ≤ 3 / 2 := by
        rw [div_le_iff₀ hden_pos]
        linarith
      norm_num
      linarith
    omega

/-- Strict `< 3 / 4` regime stated in `main.tex:163`. -/
theorem suppressionSteps_eq_one_of_lt_three_fourths {M N : ℕ} (hM : 0 < M) (h : 4 * M < 3 * N) :
    suppressionSteps M N = 1 :=
  (suppressionSteps_eq_one_iff hM (by omega)).mpr (le_of_lt h)

/-- Giacomantonio small-basin regime (`M = 4, N = 32`, `main.tex:111`): `J = 1`. -/
theorem suppressionSteps_four_thirtytwo : suppressionSteps 4 32 = 1 :=
  suppressionSteps_eq_one_of_lt_three_fourths (by norm_num) (by norm_num)

/-- Giacomantonio large-basin regime (`M = 28, N = 32`, `main.tex:111`): `J = 2`. -/
theorem suppressionSteps_twentyeight_thirtytwo : suppressionSteps 28 32 = 2 := by
  have hgt1 : 1 < suppressionSteps 28 32 := by
    have hge1 := suppressionSteps_pos (M := 28) (N := 32) (by norm_num) (by norm_num)
    have hne1 : suppressionSteps 28 32 ≠ 1 := by
      intro h1
      have h43 :=
        (suppressionSteps_eq_one_iff (M := 28) (N := 32) (by norm_num) (by norm_num)).mp h1
      norm_num at h43
    omega
  have hle2 : suppressionSteps 28 32 ≤ 2 := by
    unfold suppressionSteps
    rw [Nat.ceil_le]
    have hθ_lt : searchAngle 32 28 < Real.pi / 2 := searchAngle_lt_pi_div_two (by norm_num)
    have hden_pos : 0 < 2 * Real.pi - 4 * searchAngle 32 28 := by linarith
    have hcos_lb : (19 / 20 : ℝ) ≤ Real.cos (Real.pi / 10) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 10)
      have hsq : (Real.pi / 10) ^ 2 / 2 < 1 / 20 := by nlinarith [Real.pi_pos]
      linarith
    have hsin_eq : Real.sin (2 * Real.pi / 5) = Real.cos (Real.pi / 10) := by
      rw [← Real.sin_pi_div_two_sub]
      congr 1
      ring
    have hsqrt_le : Real.sqrt ((28 : ℝ) / 32) ≤ Real.sin (2 * Real.pi / 5) := by
      rw [hsin_eq]
      have h19 : Real.sqrt ((28 : ℝ) / 32) ≤ 19 / 20 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    have hθ_le : searchAngle 32 28 ≤ 2 * Real.pi / 5 := by
      unfold searchAngle
      rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 2 * Real.pi / 5)
        (by linarith [Real.pi_pos] : 2 * Real.pi / 5 ≤ Real.pi / 2)]
      exact Real.arcsin_le_arcsin hsqrt_le
    have hfrac : Real.pi / (2 * Real.pi - 4 * searchAngle 32 28) ≤ 5 / 2 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    norm_num
    linarith
  omega

/-- Exact sine identity for `suppressionPhaseFor M N J / 2` whenever `J ≥ suppressionSteps M N`. -/
theorem sin_half_suppressionPhaseFor {M N J : ℕ} (hMN : M < N)
    (hJ : suppressionSteps M N ≤ J) :
    Real.sin (suppressionPhaseFor M N J / 2) =
      Real.sin (Real.pi / (4 * (J : ℝ) + 2)) / Real.cos (searchAngle N M) := by
  have hθ_lt : searchAngle N M < Real.pi / 2 := searchAngle_lt_pi_div_two hMN
  have hcos_pos : 0 < Real.cos (searchAngle N M) := cos_searchAngle_pos hMN
  have hden_pos : 0 < 2 * Real.pi - 4 * searchAngle N M := by linarith
  have hJ_ge : Real.pi / (2 * Real.pi - 4 * searchAngle N M) - 1 / 2 ≤ (J : ℝ) := by
    have h1 := Nat.le_ceil (Real.pi / (2 * Real.pi - 4 * searchAngle N M) - 1 / 2)
    have h2 : (suppressionSteps M N : ℝ) ≤ J := Nat.cast_le.mpr hJ
    exact le_trans h1 h2
  have h4J_pos : (0 : ℝ) < 4 * (J : ℝ) + 2 := by positivity
  have harg_le : Real.pi / (4 * (J : ℝ) + 2) ≤ Real.pi / 2 - searchAngle N M := by
    have h1 : Real.pi ≤ ((J : ℝ) + 1 / 2) * (2 * Real.pi - 4 * searchAngle N M) :=
      (div_le_iff₀ hden_pos).mp (by linarith)
    rw [div_le_iff₀ h4J_pos]
    linarith
  have harg_pos : 0 < Real.pi / (4 * (J : ℝ) + 2) := div_pos Real.pi_pos h4J_pos
  have hsin_le : Real.sin (Real.pi / (4 * (J : ℝ) + 2)) ≤ Real.cos (searchAngle N M) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [searchAngle_nonneg N M]) harg_le
  have hsin_pos : 0 < Real.sin (Real.pi / (4 * (J : ℝ) + 2)) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [searchAngle_nonneg N M, Real.pi_pos])
  have hratio_le : Real.sin (Real.pi / (4 * (J : ℝ) + 2)) / Real.cos (searchAngle N M) ≤ 1 :=
    (div_le_one hcos_pos).mpr hsin_le
  have hratio_nonneg : 0 ≤ Real.sin (Real.pi / (4 * (J : ℝ) + 2)) / Real.cos (searchAngle N M) :=
    div_nonneg hsin_pos.le hcos_pos.le
  unfold suppressionPhaseFor
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.sin_arcsin (by linarith) hratio_le

end OptimalParameters

section MainSuppressionTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Main exact amplitude suppression theorem** (`main.tex:141-171`): for any nonempty proper
subset `B ⊂ ι` and any `J ≥ suppressionSteps B.card (Fintype.card ι)`, `J` iterations of
`abstractSuppressionOp B (suppressionPhaseFor B.card (Fintype.card ι) J)` transform the uniform
superposition into a unit-phase multiple of `unmarkedState B`. -/
theorem abstractSuppressionOp_pow_exact {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) {J : ℕ}
    (hJ : suppressionSteps B.card (Fintype.card ι) ≤ J) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      unitaryEquiv
        (abstractSuppressionOp B (suppressionPhaseFor B.card (Fintype.card ι) J) ^ J)
        uniformState = c • unmarkedState B := by
  set N := Fintype.card ι
  set M := B.card
  set θ := searchAngle N M
  set φ := suppressionPhaseFor M N J
  set δ := Real.pi / (4 * (J : ℝ) + 2)
  have hJ_pos : 1 ≤ J := le_trans (suppressionSteps_pos hpos hlt) hJ
  have hcosθ_pos : 0 < Real.cos θ := cos_searchAngle_pos hlt
  have hδ_eq : Real.sin δ = Real.cos θ * Real.sin (φ / 2) := by
    rw [sin_half_suppressionPhaseFor hlt hJ, mul_div_cancel₀ _ hcosθ_pos.ne']
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (by positivity)
  have hδ_lt : δ < Real.pi / 2 := by
    have h4J : (6 : ℝ) ≤ 4 * (J : ℝ) + 2 := by
      have : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ_pos
      linarith
    have hden : (0 : ℝ) < 4 * (J : ℝ) + 2 := by linarith
    rw [div_lt_div_iff₀ hden two_pos]
    nlinarith [Real.pi_pos]
  have hcosδ_ne : (Real.cos δ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt⟩).ne'
  have h2J1 : ((2 * J + 1 : ℕ) : ℝ) * δ = Real.pi / 2 := by
    have hden : (4 * (J : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    change (2 * (J : ℝ) + 1) * (Real.pi / (4 * (J : ℝ) + 2)) = Real.pi / 2
    field_simp [hden]
    ring
  have ha_zero : (suppressionRec θ φ J).1 = 0 := by
    have hrec := cos_mul_suppressionRec_fst θ φ δ hδ_eq J
    rw [h2J1, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left hcosδ_ne
  have hstate := abstractSuppressionOp_pow_uniformState (B := B) hpos hlt φ J
  rw [ha_zero, zero_smul, zero_add, smul_smul] at hstate
  refine ⟨(-Complex.exp (Complex.I * (φ : ℂ))) ^ J * (suppressionRec θ φ J).2, ?_, hstate⟩
  have hnorm1 : ‖unitaryEquiv (abstractSuppressionOp B φ ^ J) uniformState‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_uniformState]
  rw [hstate, norm_smul, norm_unmarkedState hlt, mul_one] at hnorm1
  exact hnorm1

/-- Exact suppression reduces the measurement probability of the marked set `B` to `0`. -/
theorem measureProb_abstractSuppressionOp_pow_marked_eq_zero {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) {J : ℕ}
    (hJ : suppressionSteps B.card (Fintype.card ι) ≤ J) :
    measureProb
      (unitaryEquiv
        (abstractSuppressionOp B (suppressionPhaseFor B.card (Fintype.card ι) J) ^ J)
        uniformState) B = 0 := by
  rcases abstractSuppressionOp_pow_exact hpos hlt hJ with ⟨c, -, hstate⟩
  rw [hstate, measureProb_smul]
  have h0 : measureProb (unmarkedState B) B = 0 := by
    unfold measureProb
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp [unmarkedState_apply, hx]
  rw [h0, mul_zero]

/-- Exact suppression concentrates probability `1` onto the unmarked complement `Bᶜ`. -/
theorem measureProb_abstractSuppressionOp_pow_unmarked_eq_one {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) {J : ℕ}
    (hJ : suppressionSteps B.card (Fintype.card ι) ≤ J) :
    measureProb
      (unitaryEquiv
        (abstractSuppressionOp B (suppressionPhaseFor B.card (Fintype.card ι) J) ^ J)
        uniformState) Bᶜ = 1 := by
  rw [measureProb_compl, LinearIsometryEquiv.norm_map, norm_uniformState, one_pow,
    measureProb_abstractSuppressionOp_pow_marked_eq_zero hpos hlt hJ, sub_zero]

/-- Every marked state `x ∈ B` has amplitude `0` after exact suppression. -/
theorem abstractSuppressionOp_pow_apply_of_mem {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) {J : ℕ}
    (hJ : suppressionSteps B.card (Fintype.card ι) ≤ J) {x : ι} (hx : x ∈ B) :
    (unitaryEquiv
      (abstractSuppressionOp B (suppressionPhaseFor B.card (Fintype.card ι) J) ^ J)
      uniformState).ofLp x = 0 := by
  rcases abstractSuppressionOp_pow_exact hpos hlt hJ with ⟨c, -, hstate⟩
  rw [hstate, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unmarkedState_apply]
  simp [hx]

/-- Every unmarked state `x ∉ B` has uniform squared amplitude `(N - M)⁻¹` after exact
suppression. -/
theorem norm_sq_abstractSuppressionOp_pow_of_notMem {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) {J : ℕ}
    (hJ : suppressionSteps B.card (Fintype.card ι) ≤ J) {x : ι} (hx : x ∉ B) :
    ‖(unitaryEquiv
      (abstractSuppressionOp B (suppressionPhaseFor B.card (Fintype.card ι) J) ^ J)
      uniformState).ofLp x‖ ^ 2 = ((Fintype.card ι - B.card : ℕ) : ℝ)⁻¹ := by
  have hU : (0 : ℝ) < (Fintype.card ι - B.card : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  rcases abstractSuppressionOp_pow_exact hpos hlt hJ with ⟨c, hc, hstate⟩
  rw [hstate, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unmarkedState_apply]
  simp only [hx, ↓reduceIte, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hU.le]

/-- **Single-step suppression theorem** (`main.tex:163`): when `0 < M` and `4 * M ≤ 3 * N`, a
single application of `abstractSuppressionOp B (suppressionPhase M N)` suppresses `B` completely. -/
theorem abstractSuppressionOp_one_exact {B : Finset ι} (hpos : 0 < B.card)
    (h43 : 4 * B.card ≤ 3 * Fintype.card ι) :
    measureProb
      (unitaryEquiv
        (abstractSuppressionOp B (suppressionPhase B.card (Fintype.card ι)))
        uniformState) B = 0 := by
  have hlt : B.card < Fintype.card ι := by omega
  have hJ1 : suppressionSteps B.card (Fintype.card ι) = 1 :=
    (suppressionSteps_eq_one_iff hpos hlt).mpr h43
  have h := measureProb_abstractSuppressionOp_pow_marked_eq_zero hpos hlt (le_of_eq hJ1)
  unfold suppressionPhase
  rw [hJ1]
  simpa [pow_one] using h

/-- **Strict optimality of `suppressionSteps`**: for any `k < suppressionSteps M N` and ANY real
phase angle `φ : ℝ`, exact suppression is impossible (the marked set retains strictly positive
measurement probability). -/
theorem measureProb_abstractSuppressionOp_pow_pos_of_lt {B : Finset ι} (hpos : 0 < B.card)
    (hlt : B.card < Fintype.card ι) {k : ℕ}
    (hk : k < suppressionSteps B.card (Fintype.card ι)) (φ : ℝ) :
    0 < measureProb (unitaryEquiv (abstractSuppressionOp B φ ^ k) uniformState) B := by
  set N := Fintype.card ι
  set M := B.card
  set θ := searchAngle N M
  set δ := Real.arcsin (Real.cos θ * Real.sin (φ / 2))
  have hθ_pos : 0 < θ := searchAngle_pos_of_pos_lt hpos hlt
  have hθ_lt : θ < Real.pi / 2 := searchAngle_lt_pi_div_two hlt
  have hcosθ_pos : 0 < Real.cos θ := cos_searchAngle_pos hlt
  have hcosθ_lt : Real.cos θ < 1 := by
    rw [cos_searchAngle]
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans hpos hlt)
    have hfrac_pos : 0 < (M : ℝ) / N := div_pos (Nat.cast_pos.mpr hpos) hN
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hprod_abs : |Real.cos θ * Real.sin (φ / 2)| ≤ Real.cos θ := by
    rw [abs_mul, abs_of_pos hcosθ_pos]
    exact mul_le_of_le_one_right hcosθ_pos.le (Real.abs_sin_le_one (φ / 2))
  have hsinδ : Real.sin δ = Real.cos θ * Real.sin (φ / 2) := by
    have hbounds := abs_le.mp (le_trans hprod_abs hcosθ_lt.le)
    exact Real.sin_arcsin hbounds.1 hbounds.2
  have hδ_abs : |δ| ≤ Real.pi / 2 - θ := by
    have harc_cos : Real.arcsin (Real.cos θ) = Real.pi / 2 - θ := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.arcsin_sin (by linarith) (by linarith)
    rw [abs_le]
    have hbounds := abs_le.mp hprod_abs
    constructor
    · rw [← harc_cos, ← Real.arcsin_neg]
      exact Real.arcsin_le_arcsin hbounds.1
    · rw [← harc_cos]
      exact Real.arcsin_le_arcsin hbounds.2
  have hden_pos : 0 < 2 * Real.pi - 4 * θ := by linarith
  have hk_lt : (k : ℝ) < Real.pi / (2 * Real.pi - 4 * θ) - 1 / 2 :=
    Nat.lt_ceil.mp hk
  have h2k1_lt : ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2 - θ) < Real.pi / 2 := by
    have h1 : ((k : ℝ) + 1 / 2) * (2 * Real.pi - 4 * θ) < Real.pi :=
      (lt_div_iff₀ hden_pos).mp (by linarith)
    push_cast
    linarith
  have h2k1_abs : |((2 * k + 1 : ℕ) : ℝ) * δ| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hδ_abs (Nat.cast_nonneg _)) h2k1_lt
  have hcos_pos : 0 < Real.cos (((2 * k + 1 : ℕ) : ℝ) * δ) := by
    have h := abs_lt.mp h2k1_abs
    exact Real.cos_pos_of_mem_Ioo ⟨h.1, h.2⟩
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  have hrec := cos_mul_suppressionRec_fst θ φ δ hsinδ k
  have ha_ne : (suppressionRec θ φ k).1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrec
    have hr : Real.sin θ * Real.cos (((2 * k + 1 : ℕ) : ℝ) * δ) = 0 :=
      Complex.ofReal_eq_zero.mp hrec.symm
    exact (mul_pos hsinθ_pos hcos_pos).ne' hr
  rw [measureProb_abstractSuppressionOp_pow_marked hpos hlt φ k]
  exact pow_pos (norm_pos_iff.mpr ha_ne) 2

end MainSuppressionTheorems

end Papers.arxiv_2408_08814
