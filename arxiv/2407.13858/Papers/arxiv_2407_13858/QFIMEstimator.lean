module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v2), https://arxiv.org/abs/2407.13858v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2407_13858.Defs

/-!
# One-Shot E-QFIM Estimator and Spectral Regularization

This module formalizes the one-shot ensemble quantum Fisher information matrix (E-QFIM) estimator
of Sohail, Heidari, and Pradhan, *Quantum Natural Stochastic Pairwise Coordinate Descent*
(`arXiv:2407.13858v2`), under standard Lean axioms:

1. **Sequential measurement for anticommutators (Lemma 2, `lem:seq_meas_anticommutator`)**:
   eigenprojectors `invProjPlus`/`invProjMinus`, Born probabilities `pPlus`/`pMinus`,
   post-measurement states `postStatePlus`/`postStateMinus`, and `seq_meas_anticommutator`.
2. **Algorithm 2 (`alg:qfimEst`) and `2 × 2` unbiasedness (Lemma 3, `lem:2x2estimateQFIM`)**:
   `singleMeasProb`, `seqMeasProb`, the 4-sample joint distribution `qfimSampleProb`, classical
   estimator `zSubmatEst`, and `unbiased_zSubmatEst`.
3. **Full sparse matrix estimator and unbiasedness (Theorem 2, `thm:unbiasedQFIM`)**:
   `orderedPair`, `zTildeSubmat`, `zTildeMat`, `zBarMat`, conditional expectation
   `expected_zTildeMat_eq`, and full unbiasedness `unbiased_zBarMat`.
4. **Regularization threshold and spectral bounds (Remark 2, `rem:beta` & Supp Note 14)**:
   `shiftedZSubmat`, `shiftedZSubmat_posDef_iff`, `shiftedZSubmat_minEigenvalue_ge`, inverse
   spectral and quadratic-form bounds, and verification of the five numerical thresholds in
   Supplementary Note 14.

## Main declarations

- `invProjPlus`, `invProjMinus`, `pPlus`, `pMinus`, `postStatePlus`, `postStateMinus`,
  `seqMeasExpectation`, `seq_meas_anticommutator`
- `Coord`, `spinVal`, `QFIMOutcome`, `singleMeasProb`, `seqMeasProb`, `qfimSampleProb`,
  `z11Est`, `z22Est`, `z12Est`, `zSubmatEst`, `unbiased_zSubmatEst`
- `orderedPair`, `zTildeSubmat`, `embedSubmat`, `zTildeMat`, `zBarMat`,
  `expected_zTildeMat_eq`, `unbiased_zBarMat`
- `shiftedZSubmat`, `shiftedZSubmat_posDef_iff`, `shiftedZSubmat_minEigenvalue_ge`,
  `l2_opNorm_inv_shiftedZSubmat_le`, `dotProduct_transpose_inv_mul_inv_shiftedZSubmat_le`,
  `suppNote14_beta_thresholds_posDef`

## Source correspondence

- `ArticleFile_npj.tex` lines 4145–4190, 4476–4519, 4595–4600
- `SupplementMaterial_npj.tex` lines 576–694 (Notes 7–9) and line 928 (Note 14)

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix BigOperators ComplexOrder

namespace Papers.arxiv_2407_13858

/-! ### Section 1: Sequential measurement for anticommutator (Lemma 2) -/

section SeqMeasAnticommutator

variable {ι : Type*}

/-- Positive (`+1`) eigenprojector `A₊ = (1/2) (I + A)` of an involution `A`. -/
@[expose]
def invProjPlus [DecidableEq ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (1 + A)

/-- Negative (`-1`) eigenprojector `A₋ = (1/2) (I - A)` of an involution `A`. -/
@[expose]
def invProjMinus [DecidableEq ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (1 - A)

/-- Eigenprojector indexed by `b : Bool` (`true ↦ A₊`, `false ↦ A₋`). -/
@[expose]
def invProj [DecidableEq ι] (A : Matrix ι ι ℂ) (b : Bool) : Matrix ι ι ℂ :=
  if b then invProjPlus A else invProjMinus A

@[simp] lemma invProj_true [DecidableEq ι] (A : Matrix ι ι ℂ) :
    invProj A true = invProjPlus A := by rfl

@[simp] lemma invProj_false [DecidableEq ι] (A : Matrix ι ι ℂ) :
    invProj A false = invProjMinus A := by rfl

lemma invProjPlus_add_invProjMinus [DecidableEq ι] (A : Matrix ι ι ℂ) :
    invProjPlus A + invProjMinus A = 1 := by
  ext i j; simp only [invProjPlus, invProjMinus, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]; ring

lemma invProjPlus_sub_invProjMinus [DecidableEq ι] (A : Matrix ι ι ℂ) :
    invProjPlus A - invProjMinus A = A := by
  ext i j; simp only [invProjPlus, invProjMinus, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]; ring

lemma invProjPlus_mul_self [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA2 : A * A = 1) :
    invProjPlus A * invProjPlus A = invProjPlus A := by
  simp only [invProjPlus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
    hA2]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma invProjMinus_mul_self [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA2 : A * A = 1) :
    invProjMinus A * invProjMinus A = invProjMinus A := by
  simp only [invProjMinus, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one,
    hA2]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma invProjPlus_mul_invProjMinus [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA2 : A * A = 1) : invProjPlus A * invProjMinus A = 0 := by
  simp only [invProjPlus, invProjMinus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub,
    one_mul, mul_one, hA2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

lemma invProjMinus_mul_invProjPlus [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA2 : A * A = 1) : invProjMinus A * invProjPlus A = 0 := by
  simp only [invProjPlus, invProjMinus, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add,
    one_mul, mul_one, hA2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

lemma invProjPlus_isHermitian [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (invProjPlus A).IsHermitian := by
  rw [Matrix.IsHermitian, invProjPlus, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, hA.eq]; simp

lemma invProjMinus_isHermitian [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (invProjMinus A).IsHermitian := by
  rw [Matrix.IsHermitian, invProjMinus, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hA.eq]; simp

lemma invProj_mul_self [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA2 : A * A = 1)
    (b : Bool) : invProj A b * invProj A b = invProj A b := by
  cases b <;> [exact invProjMinus_mul_self hA2; exact invProjPlus_mul_self hA2]

lemma invProj_isHermitian [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (b : Bool) :
    (invProj A b).IsHermitian := by
  cases b <;> [exact invProjMinus_isHermitian hA; exact invProjPlus_isHermitian hA]

lemma invProj_posSemidef [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) (b : Bool) : (invProj A b).PosSemidef := by
  have heq : invProj A b = (invProj A b)ᴴ * invProj A b := by
    rw [(invProj_isHermitian hA b).eq, invProj_mul_self hA2 b]
  rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma invProjPlus_posSemidef [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) : (invProjPlus A).PosSemidef :=
  invProj_posSemidef hA hA2 true

lemma invProjMinus_posSemidef [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) : (invProjMinus A).PosSemidef :=
  invProj_posSemidef hA hA2 false

/-- Born probability `P(A = +1) = Re Tr(A₊ ρ)`. -/
@[expose]
def pPlus [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ) : ℝ := (invProjPlus A * ρ).trace.re

/-- Born probability `P(A = -1) = Re Tr(A₋ ρ)`. -/
@[expose]
def pMinus [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ) : ℝ := (invProjMinus A * ρ).trace.re

/-- Born probability `P(A = ±1)` indexed by `b : Bool`. -/
@[expose]
def invProb [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (b : Bool) (ρ : Matrix ι ι ℂ) : ℝ :=
  (invProj A b * ρ).trace.re

@[simp] lemma invProb_true [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ) :
    invProb A true ρ = pPlus A ρ := by rfl

@[simp] lemma invProb_false [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ) :
    invProb A false ρ = pMinus A ρ := by rfl

private lemma trace_proj_mul_rho_mul_proj [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hA2 : A * A = 1) (b : Bool) :
    (invProj A b * ρ * invProj A b).trace = (invProj A b * ρ).trace := by
  rw [Matrix.trace_mul_cycle, invProj_mul_self hA2 b]

private lemma proj_mul_rho_mul_proj_posSemidef [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hρ : ρ.PosSemidef) (b : Bool) :
    (invProj A b * ρ * invProj A b).PosSemidef := by
  have h := hρ.mul_mul_conjTranspose_same (invProj A b)
  rwa [(invProj_isHermitian hA b).eq] at h

lemma pPlus_add_pMinus [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) : pPlus A ρ + pMinus A ρ = 1 := by
  unfold pPlus pMinus
  rw [← Complex.add_re, ← Matrix.trace_add, ← add_mul, invProjPlus_add_invProjMinus, one_mul,
    hρ.trace, Complex.one_re]

lemma invProb_nonneg [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hρ : ρ.PosSemidef) (b : Bool) :
    0 ≤ invProb A b ρ := by
  unfold invProb
  rw [← trace_proj_mul_rho_mul_proj hA2 b]
  have hM := proj_mul_rho_mul_proj_posSemidef hA hρ b
  rcases eq_or_ne (invProj A b * ρ * invProj A b) 0 with h0 | hne
  · simp [h0]
  · exact (hM.re_trace_pos_of_ne_zero hne).le

lemma pPlus_nonneg [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hρ : ρ.IsDensityMatrix) : 0 ≤ pPlus A ρ :=
  invProb_nonneg hA hA2 hρ.posSemidef true

lemma pMinus_nonneg [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hρ : ρ.IsDensityMatrix) : 0 ≤ pMinus A ρ :=
  invProb_nonneg hA hA2 hρ.posSemidef false

/-- Post-measurement collapsed state `ρ(A₊) = P(A = +1)⁻¹ A₊ ρ A₊` (`0` when `pPlus A ρ = 0`). -/
@[expose]
def postStatePlus [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((pPlus A ρ : ℂ)⁻¹) • (invProjPlus A * ρ * invProjPlus A)

/-- Post-measurement collapsed state `ρ(A₋) = P(A = -1)⁻¹ A₋ ρ A₋` (`0` when `pMinus A ρ = 0`). -/
@[expose]
def postStateMinus [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((pMinus A ρ : ℂ)⁻¹) • (invProjMinus A * ρ * invProjMinus A)

/-- Post-measurement collapsed state indexed by `b : Bool`. -/
@[expose]
def invPostState [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (b : Bool) (ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ((invProb A b ρ : ℂ)⁻¹) • (invProj A b * ρ * invProj A b)

@[simp] lemma invPostState_true [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ) :
    invPostState A true ρ = postStatePlus A ρ := by rfl

@[simp] lemma invPostState_false [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ) :
    invPostState A false ρ = postStateMinus A ρ := by rfl

lemma postStatePlus_eq_zero_of_pPlus_eq_zero [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hp : pPlus A ρ = 0) : postStatePlus A ρ = 0 := by simp [postStatePlus, hp]

lemma postStateMinus_eq_zero_of_pMinus_eq_zero [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hp : pMinus A ρ = 0) : postStateMinus A ρ = 0 := by simp [postStateMinus, hp]

/-- Multiplying the collapsed state by its Born probability recovers `P_b ρ P_b`, including when
`invProb A b ρ = 0` (via `Matrix.PosSemidef.re_trace_eq_zero_iff`). -/
lemma smul_invPostState [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hρ : ρ.PosSemidef) (b : Bool) :
    (invProb A b ρ : ℂ) • invPostState A b ρ = invProj A b * ρ * invProj A b := by
  by_cases hp : invProb A b ρ = 0
  · rw [hp, Complex.ofReal_zero, zero_smul]
    have hpsd := proj_mul_rho_mul_proj_posSemidef hA hρ b
    have htr : RCLike.re (invProj A b * ρ * invProj A b).trace = 0 := by
      change (invProj A b * ρ * invProj A b).trace.re = 0
      rw [trace_proj_mul_rho_mul_proj hA2 b]; exact hp
    exact (hpsd.re_trace_eq_zero_iff.mp htr).symm
  · unfold invPostState
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp), one_smul]

lemma smul_postStatePlus [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hρ : ρ.PosSemidef) :
    (pPlus A ρ : ℂ) • postStatePlus A ρ = invProjPlus A * ρ * invProjPlus A :=
  smul_invPostState hA hA2 hρ true

lemma smul_postStateMinus [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hρ : ρ.PosSemidef) :
    (pMinus A ρ : ℂ) • postStateMinus A ρ = invProjMinus A * ρ * invProjMinus A :=
  smul_invPostState hA hA2 hρ false

lemma invPostState_isDensityMatrix [Fintype ι] [DecidableEq ι] {A ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hρ : ρ.PosSemidef) {b : Bool}
    (hp : invProb A b ρ ≠ 0) : (invPostState A b ρ).IsDensityMatrix := by
  have hpsd := proj_mul_rho_mul_proj_posSemidef hA hρ b
  have hpos : 0 < invProb A b ρ := lt_of_le_of_ne (invProb_nonneg hA hA2 hρ b) (Ne.symm hp)
  have htr_real : (invProj A b * ρ * invProj A b).trace = (invProb A b ρ : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, trace_proj_mul_rho_mul_proj hA2 b]; rfl
    · rw [Complex.ofReal_im]
      simpa using trace_mul_im_eq_zero_of_isHermitian hpsd.isHermitian Matrix.isHermitian_one
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · have hreal : invPostState A b ρ = (invProb A b ρ)⁻¹ • (invProj A b * ρ * invProj A b) := by
      ext i j; simp [invPostState, Complex.real_smul]
    rw [hreal]; exact hpsd.smul (inv_nonneg.mpr hpos.le)
  · rw [invPostState, Matrix.trace_smul, smul_eq_mul, htr_real,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp)]

/-- Expected product `𝔼[AB]` under the sequential measurement of Lemma 2. -/
def seqMeasExpectation [Fintype ι] [DecidableEq ι] (A B ρ : Matrix ι ι ℂ) : ℝ :=
  pPlus A ρ * (1 * (B * postStatePlus A ρ).trace.re) +
    pMinus A ρ * ((-1) * (B * postStateMinus A ρ).trace.re)

private lemma anticommutator_eq_two_smul_proj_sub [Fintype ι] [DecidableEq ι]
    (A ρ : Matrix ι ι ℂ) :
    anticommutator A ρ =
      (2 : ℂ) • (invProjPlus A * ρ * invProjPlus A - invProjMinus A * ρ * invProjMinus A) := by
  rw [anticommutator_def]
  simp only [invProjPlus, invProjMinus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    sub_mul, mul_sub, one_mul, mul_one]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma trace_anticommutator_mul_eq [Fintype ι] (A B ρ : Matrix ι ι ℂ) :
    (anticommutator A B * ρ).trace = (B * anticommutator A ρ).trace := by
  rw [anticommutator_def, anticommutator_def, add_mul, mul_add, Matrix.trace_add, Matrix.trace_add]
  have h1 : (A * B * ρ).trace = (B * (ρ * A)).trace := by
    rw [Matrix.mul_assoc A B ρ, Matrix.trace_mul_comm A (B * ρ), Matrix.mul_assoc]
  rw [h1, Matrix.mul_assoc B A ρ, add_comm]

/-- **Lemma 2 (`lem:seq_meas_anticommutator`, Supplementary Note 7)**: for Hermitian `A` with
`A * A = 1`, any observable `B`, and any density matrix `ρ`, the sequential measurement expectation
equals `(1 / 2) Re Tr({A, B} ρ)`. -/
theorem seq_meas_anticommutator [Fintype ι] [DecidableEq ι] {A B ρ : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hρ : ρ.IsDensityMatrix) :
    seqMeasExpectation A B ρ = (1 / 2 : ℝ) * (anticommutator A B * ρ).trace.re := by
  have htr : (anticommutator A B * ρ).trace =
      (2 : ℂ) * ((pPlus A ρ : ℂ) * (B * postStatePlus A ρ).trace -
        (pMinus A ρ : ℂ) * (B * postStateMinus A ρ).trace) := by
    rw [trace_anticommutator_mul_eq, anticommutator_eq_two_smul_proj_sub,
      ← smul_postStatePlus hA hA2 hρ.posSemidef, ← smul_postStateMinus hA hA2 hρ.posSemidef,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  have hre := congrArg Complex.re htr
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
  unfold seqMeasExpectation; linarith

end SeqMeasAnticommutator

/-! ### Section 2: Algorithm 2 and unbiased `2 × 2` estimator (Lemma 3) -/

section Algorithm2AndLemma3

/-- Parameter coordinate `(a, p)` indexing layer `a : Fin L` and qubit `p : Fin d`. -/
abbrev Coord (d L : ℕ) : Type := Fin L × Fin d

/-- Spin value `±1` associated with a binary measurement outcome `b : Bool`. -/
@[expose]
def spinVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma spinVal_true : spinVal true = 1 := by rfl
@[simp] lemma spinVal_false : spinVal false = -1 := by rfl

lemma abs_spinVal (b : Bool) : |spinVal b| = 1 := by cases b <;> norm_num [spinVal]

/-- Six binary measurement outcomes `(v₁, v₂, u₁, w₁, u₂, w₂)` produced by Algorithm 2. -/
abbrev QFIMOutcome : Type := Bool × Bool × Bool × Bool × Bool × Bool

private lemma generator_eq {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ) (k : Coord d L) :
    C.generator θ k =
      (C.layerProd θ 0 k.1.1)ᴴ * ((1 / 2 : ℂ) • C.sigmaOp k.1 k.2) *
        C.layerProd θ 0 k.1.1 := rfl

private lemma layerProd_conjTranspose_mul_self {d L : ℕ} (C : LayeredPQC d L)
    (θ : Coord d L → ℝ) (lo hi : ℕ) :
    (C.layerProd θ lo hi)ᴴ * C.layerProd θ lo hi = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff').1 (C.layerProd_mem_unitaryGroup θ lo hi)

private lemma layerProd_mul_conjTranspose_self {d L : ℕ} (C : LayeredPQC d L)
    (θ : Coord d L → ℝ) (lo hi : ℕ) :
    C.layerProd θ lo hi * (C.layerProd θ lo hi)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff).1 (C.layerProd_mem_unitaryGroup θ lo hi)

/-- Single-measurement Born probability of outcome `s : Bool` after layers `0 .. k.1` along
`C.sigmaOp k.1 k.2`. -/
@[expose]
def singleMeasProb {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (k : Coord d L) (φ : QubitIdx d → ℂ) (s : Bool) : ℝ :=
  invProb (C.sigmaOp k.1 k.2) s
    (C.layerProd θ 0 k.1.1 * pureDensity φ * (C.layerProd θ 0 k.1.1)ᴴ)

lemma singleMeasProb_nonneg {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (k : Coord d L) (φ : QubitIdx d → ℂ) (s : Bool) :
    0 ≤ singleMeasProb C θ k φ s :=
  invProb_nonneg (C.sigmaOp_isHermitian k.1 k.2) (C.sigmaOp_mul_self k.1 k.2)
    ((pureDensity_posSemidef φ).mul_mul_conjTranspose_same _) s

lemma sum_singleMeasProb {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (k : Coord d L) {φ : QubitIdx d → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ∑ s : Bool, singleMeasProb C θ k φ s = 1 := by
  have hρ := (pureDensity_isDensityMatrix hφ).conj_of_conjTranspose_mul_self
    (layerProd_conjTranspose_mul_self C θ 0 k.1.1)
  simpa [singleMeasProb, Fintype.sum_bool] using pPlus_add_pMinus (C.sigmaOp k.1 k.2) hρ

/-- Expected single-measurement spin equals `2 Re Tr(Υ_k |φ⟩⟨φ|)`. -/
lemma sum_spinVal_mul_singleMeasProb {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (k : Coord d L) (φ : QubitIdx d → ℂ) :
    ∑ s : Bool, spinVal s * singleMeasProb C θ k φ s =
      2 * (C.generator θ k * pureDensity φ).trace.re := by
  set W := C.layerProd θ 0 k.1.1
  have hsum : ∑ s : Bool, spinVal s * singleMeasProb C θ k φ s =
      (C.sigmaOp k.1 k.2 * (W * pureDensity φ * Wᴴ)).trace.re := by
    simp only [Fintype.sum_bool, spinVal_true, spinVal_false, one_mul, neg_one_mul,
      singleMeasProb, invProb_true, invProb_false, pPlus, pMinus]
    rw [← sub_eq_add_neg, ← Complex.sub_re, ← Matrix.trace_sub, ← sub_mul,
      invProjPlus_sub_invProjMinus]
  rw [hsum]
  have htr : (C.sigmaOp k.1 k.2 * (W * pureDensity φ * Wᴴ)).trace =
      (2 : ℂ) * (C.generator θ k * pureDensity φ).trace := by
    rw [generator_eq]
    calc
      (C.sigmaOp k.1 k.2 * (W * pureDensity φ * Wᴴ)).trace
          = (Wᴴ * C.sigmaOp k.1 k.2 * W * pureDensity φ).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc,
                Matrix.mul_assoc]
      _ = (2 : ℂ) * (Wᴴ * ((1 / 2 : ℂ) • C.sigmaOp k.1 k.2) * W * pureDensity φ).trace := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
  simpa [Complex.mul_re] using congrArg Complex.re htr

/-- Sequential-measurement joint probability of outcomes `(u, w)` on pure state `|φ⟩`: measure
`Σ_{k₁}` after `k₁.1` layers, evolve through layers `k₁.1 .. k₂.1`, and measure `Σ_{k₂}`. -/
@[expose]
def seqMeasProb {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (k₁ k₂ : Coord d L) (φ : QubitIdx d → ℂ) (p : Bool × Bool) : ℝ :=
  invProb (C.sigmaOp k₁.1 k₁.2) p.1
      (C.layerProd θ 0 k₁.1.1 * pureDensity φ * (C.layerProd θ 0 k₁.1.1)ᴴ) *
    invProb (C.sigmaOp k₂.1 k₂.2) p.2
      (C.layerProd θ k₁.1.1 k₂.1.1 *
        invPostState (C.sigmaOp k₁.1 k₁.2) p.1
          (C.layerProd θ 0 k₁.1.1 * pureDensity φ * (C.layerProd θ 0 k₁.1.1)ᴴ) *
        (C.layerProd θ k₁.1.1 k₂.1.1)ᴴ)

lemma seqMeasProb_nonneg {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (k₁ k₂ : Coord d L) (φ : QubitIdx d → ℂ) (p : Bool × Bool) :
    0 ≤ seqMeasProb C θ k₁ k₂ φ p := by
  unfold seqMeasProb
  set ρa := C.layerProd θ 0 k₁.1.1 * pureDensity φ * (C.layerProd θ 0 k₁.1.1)ᴴ
  have hρa : ρa.PosSemidef := (pureDensity_posSemidef φ).mul_mul_conjTranspose_same _
  by_cases hp : invProb (C.sigmaOp k₁.1 k₁.2) p.1 ρa = 0
  · rw [hp, zero_mul]
  · have hσ := invPostState_isDensityMatrix (C.sigmaOp_isHermitian k₁.1 k₁.2)
      (C.sigmaOp_mul_self k₁.1 k₁.2) hρa hp
    exact mul_nonneg
      (invProb_nonneg (C.sigmaOp_isHermitian k₁.1 k₁.2) (C.sigmaOp_mul_self k₁.1 k₁.2) hρa p.1)
      (invProb_nonneg (C.sigmaOp_isHermitian k₂.1 k₂.2) (C.sigmaOp_mul_self k₂.1 k₂.2)
        (hσ.posSemidef.mul_mul_conjTranspose_same _) p.2)

/-- Marginalizing `seqMeasProb` over the second outcome `w` recovers `singleMeasProb` at `k₁`. -/
lemma sum_seqMeasProb_snd {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (k₁ k₂ : Coord d L) (φ : QubitIdx d → ℂ) (u : Bool) :
    ∑ w : Bool, seqMeasProb C θ k₁ k₂ φ (u, w) = singleMeasProb C θ k₁ φ u := by
  unfold seqMeasProb singleMeasProb
  dsimp only
  set ρa := C.layerProd θ 0 k₁.1.1 * pureDensity φ * (C.layerProd θ 0 k₁.1.1)ᴴ
  rw [← Finset.mul_sum]
  by_cases hp : invProb (C.sigmaOp k₁.1 k₁.2) u ρa = 0
  · rw [hp, zero_mul]
  · have hρa : ρa.PosSemidef := (pureDensity_posSemidef φ).mul_mul_conjTranspose_same _
    have hσ := invPostState_isDensityMatrix (C.sigmaOp_isHermitian k₁.1 k₁.2)
      (C.sigmaOp_mul_self k₁.1 k₁.2) hρa hp
    have hσ' := hσ.conj_of_conjTranspose_mul_self
      (layerProd_conjTranspose_mul_self C θ k₁.1.1 k₂.1.1)
    have hsum : ∑ w : Bool, invProb (C.sigmaOp k₂.1 k₂.2) w
        (C.layerProd θ k₁.1.1 k₂.1.1 * invPostState (C.sigmaOp k₁.1 k₁.2) u ρa *
          (C.layerProd θ k₁.1.1 k₂.1.1)ᴴ) = 1 := by
      simpa [Fintype.sum_bool] using pPlus_add_pMinus (C.sigmaOp k₂.1 k₂.2) hσ'
    rw [hsum, mul_one]

lemma sum_seqMeasProb {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (k₁ k₂ : Coord d L) {φ : QubitIdx d → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ∑ p : Bool × Bool, seqMeasProb C θ k₁ k₂ φ p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_seqMeasProb_snd]
  exact sum_singleMeasProb C θ k₁ hφ

lemma sum_spinVal_fst_mul_seqMeasProb {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (k₁ k₂ : Coord d L) (φ : QubitIdx d → ℂ) :
    ∑ p : Bool × Bool, spinVal p.1 * seqMeasProb C θ k₁ k₂ φ p =
      2 * (C.generator θ k₁ * pureDensity φ).trace.re := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_seqMeasProb_snd]
  exact sum_spinVal_mul_singleMeasProb C θ k₁ φ

private lemma trace_anticommutator_layer_reduction {d L : ℕ} (C : LayeredPQC d L)
    (θ : Coord d L → ℝ) {k₁ k₂ : Coord d L} (hle : k₁.1.1 ≤ k₂.1.1)
    (ρ : Matrix (QubitIdx d) (QubitIdx d) ℂ) :
    (anticommutator (C.sigmaOp k₁.1 k₁.2)
        ((C.layerProd θ k₁.1.1 k₂.1.1)ᴴ * C.sigmaOp k₂.1 k₂.2 * C.layerProd θ k₁.1.1 k₂.1.1) *
        (C.layerProd θ 0 k₁.1.1 * ρ * (C.layerProd θ 0 k₁.1.1)ᴴ)).trace =
      (4 : ℂ) * (anticommutator (C.generator θ k₁) (C.generator θ k₂) * ρ).trace := by
  set Wa := C.layerProd θ 0 k₁.1.1
  set Wb := C.layerProd θ 0 k₂.1.1
  set Wab := C.layerProd θ k₁.1.1 k₂.1.1
  set S₁ := C.sigmaOp k₁.1 k₁.2
  set S₂ := C.sigmaOp k₂.1 k₂.2
  have hsplit : Wab * Wa = Wb := C.layerProd_mul_layerProd θ (Nat.zero_le k₁.1.1) hle
  have hsplitH : Waᴴ * Wabᴴ = Wbᴴ := by rw [← Matrix.conjTranspose_mul, hsplit]
  have hWa_mul : Wa * Wbᴴ = Wabᴴ := by
    rw [← hsplitH, ← Matrix.mul_assoc, layerProd_mul_conjTranspose_self C θ 0 k₁.1.1, one_mul]
  have hWb_mul : Wb * Waᴴ = Wab := by
    rw [← hsplit, Matrix.mul_assoc, layerProd_mul_conjTranspose_self C θ 0 k₁.1.1, mul_one]
  have h1 : (S₁ * (Wabᴴ * S₂ * Wab) * (Wa * ρ * Waᴴ)).trace =
      (4 : ℂ) * (C.generator θ k₁ * C.generator θ k₂ * ρ).trace := by
    have hgen : C.generator θ k₁ * C.generator θ k₂ =
        (1 / 4 : ℂ) • (Waᴴ * S₁ * Wabᴴ * S₂ * Wb) := by
      rw [generator_eq, generator_eq]
      change Waᴴ * ((1 / 2 : ℂ) • S₁) * Wa * (Wbᴴ * ((1 / 2 : ℂ) • S₂) * Wb) = _
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wa Wbᴴ, hWa_mul]; norm_num
    rw [hgen, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have htr : (S₁ * (Wabᴴ * S₂ * Wab) * (Wa * ρ * Waᴴ)).trace =
        (Waᴴ * S₁ * Wabᴴ * S₂ * Wb * ρ).trace := by
      rw [← Matrix.mul_assoc (S₁ * (Wabᴴ * S₂ * Wab)), Matrix.trace_mul_cycle]
      congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wab Wa, hsplit]
    rw [htr]; ring
  have h2 : ((Wabᴴ * S₂ * Wab) * S₁ * (Wa * ρ * Waᴴ)).trace =
      (4 : ℂ) * (C.generator θ k₂ * C.generator θ k₁ * ρ).trace := by
    have hgen : C.generator θ k₂ * C.generator θ k₁ =
        (1 / 4 : ℂ) • (Wbᴴ * S₂ * Wab * S₁ * Wa) := by
      rw [generator_eq, generator_eq]
      change Wbᴴ * ((1 / 2 : ℂ) • S₂) * Wb * (Waᴴ * ((1 / 2 : ℂ) • S₁) * Wa) = _
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wb Waᴴ, hWb_mul]; norm_num
    rw [hgen, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have htr : ((Wabᴴ * S₂ * Wab) * S₁ * (Wa * ρ * Waᴴ)).trace =
        (Wbᴴ * S₂ * Wab * S₁ * Wa * ρ).trace := by
      rw [← Matrix.mul_assoc ((Wabᴴ * S₂ * Wab) * S₁), Matrix.trace_mul_cycle]
      congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Waᴴ Wabᴴ, hsplitH]
    rw [htr]; ring
  rw [anticommutator_def, anticommutator_def, add_mul, add_mul, Matrix.trace_add,
    Matrix.trace_add, h1, h2]; ring

/-- Expected product `𝔼[u w | |φ⟩]` of sequential measurement outcomes equals
`2 Re Tr({Υ_{k₁}, Υ_{k₂}} |φ⟩⟨φ|)` (Equation `eqn:u1w1`, Supplementary Note 8). -/
lemma sum_spinVal_mul_seqMeasProb {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    {k₁ k₂ : Coord d L} (hle : k₁.1.1 ≤ k₂.1.1) {φ : QubitIdx d → ℂ}
    (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ∑ p : Bool × Bool, spinVal p.1 * spinVal p.2 * seqMeasProb C θ k₁ k₂ φ p =
      2 * (anticommutator (C.generator θ k₁) (C.generator θ k₂) * pureDensity φ).trace.re := by
  set Wa := C.layerProd θ 0 k₁.1.1
  set Wab := C.layerProd θ k₁.1.1 k₂.1.1
  set ρa := Wa * pureDensity φ * Waᴴ
  set B := Wabᴴ * C.sigmaOp k₂.1 k₂.2 * Wab
  have hρa : ρa.IsDensityMatrix :=
    (pureDensity_isDensityMatrix hφ).conj_of_conjTranspose_mul_self
      (layerProd_conjTranspose_mul_self C θ 0 k₁.1.1)
  have hinner : ∀ u : Bool,
      ∑ w : Bool, spinVal w *
          invProb (C.sigmaOp k₂.1 k₂.2) w
            (Wab * invPostState (C.sigmaOp k₁.1 k₁.2) u ρa * Wabᴴ) =
        (B * invPostState (C.sigmaOp k₁.1 k₁.2) u ρa).trace.re := by
    intro u
    set σ := invPostState (C.sigmaOp k₁.1 k₁.2) u ρa
    simp only [Fintype.sum_bool, spinVal_true, spinVal_false, one_mul, neg_one_mul,
      invProb_true, invProb_false, pPlus, pMinus]
    rw [← sub_eq_add_neg, ← Complex.sub_re, ← Matrix.trace_sub, ← sub_mul,
      invProjPlus_sub_invProjMinus]
    have hcyc : (C.sigmaOp k₂.1 k₂.2 * (Wab * σ * Wabᴴ)).trace = (B * σ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]; simp only [B, Matrix.mul_assoc]
    rw [hcyc]
  have hseq : ∑ p : Bool × Bool, spinVal p.1 * spinVal p.2 * seqMeasProb C θ k₁ k₂ φ p =
      seqMeasExpectation (C.sigmaOp k₁.1 k₁.2) B ρa := by
    rw [Fintype.sum_prod_type]
    have hrew : ∀ u : Bool,
        ∑ w : Bool, spinVal u * spinVal w * seqMeasProb C θ k₁ k₂ φ (u, w) =
          invProb (C.sigmaOp k₁.1 k₁.2) u ρa *
            (spinVal u * (B * invPostState (C.sigmaOp k₁.1 k₁.2) u ρa).trace.re) := by
      intro u
      rw [← hinner u, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      unfold seqMeasProb; ring
    simp_rw [hrew]; simp [seqMeasExpectation]
  rw [hseq, seq_meas_anticommutator (C.sigmaOp_isHermitian k₁.1 k₁.2)
    (C.sigmaOp_mul_self k₁.1 k₁.2) hρa]
  have hred := congrArg Complex.re
    (trace_anticommutator_layer_reduction C θ hle (pureDensity φ))
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hred
  rw [hred]; ring

/-- Joint probability distribution of the 4 i.i.d. input states and 6 measurement outcomes of
Algorithm 2. -/
@[expose]
def qfimSampleProb {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) (k₁ k₂ : Coord d L)
    (xs : χ × χ × χ × χ) (ω : QFIMOutcome) : ℝ :=
  let (x₁, x₂, x₃, x₄) := xs
  let (v₁, v₂, u₁, w₁, u₂, w₂) := ω
  (E.prob x₁ * singleMeasProb C θ k₂ (E.state x₁) v₁) *
    (E.prob x₂ * singleMeasProb C θ k₂ (E.state x₂) v₂) *
    (E.prob x₃ * seqMeasProb C θ k₁ k₂ (E.state x₃) (u₁, w₁)) *
    (E.prob x₄ * seqMeasProb C θ k₁ k₂ (E.state x₄) (u₂, w₂))

lemma qfimSampleProb_nonneg {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) (k₁ k₂ : Coord d L)
    (xs : χ × χ × χ × χ) (ω : QFIMOutcome) :
    0 ≤ qfimSampleProb C θ E k₁ k₂ xs ω := by
  rcases xs with ⟨x₁, x₂, x₃, x₄⟩; rcases ω with ⟨v₁, v₂, u₁, w₁, u₂, w₂⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (E.prob_nonneg x₁) (singleMeasProb_nonneg C θ k₂ _ v₁))
    (mul_nonneg (E.prob_nonneg x₂) (singleMeasProb_nonneg C θ k₂ _ v₂)))
    (mul_nonneg (E.prob_nonneg x₃) (seqMeasProb_nonneg C θ k₁ k₂ _ (u₁, w₁))))
    (mul_nonneg (E.prob_nonneg x₄) (seqMeasProb_nonneg C θ k₁ k₂ _ (u₂, w₂)))

private lemma prod_four_sums {α₁ α₂ α₃ α₄ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype α₄] (a : α₁ → ℝ) (b : α₂ → ℝ) (c : α₃ → ℝ) (d : α₄ → ℝ) :
    (∑ x₁, a x₁) * (∑ x₂, b x₂) * (∑ x₃, c x₃) * (∑ x₄, d x₄) =
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, a x₁ * b x₂ * c x₃ * d x₄ := by
  calc
    (∑ x₁, a x₁) * (∑ x₂, b x₂) * (∑ x₃, c x₃) * (∑ x₄, d x₄)
        = ∑ x₁, a x₁ * ((∑ x₂, b x₂) * (∑ x₃, c x₃) * (∑ x₄, d x₄)) := by
            rw [mul_assoc (∑ x₁, a x₁), mul_assoc (∑ x₁, a x₁), Finset.sum_mul]
    _ = ∑ x₁, ∑ x₂, a x₁ * b x₂ * ((∑ x₃, c x₃) * (∑ x₄, d x₄)) := by
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [mul_assoc (∑ x₂, b x₂), Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂ _ ↦ by ring
    _ = ∑ x₁, ∑ x₂, ∑ x₃, a x₁ * b x₂ * c x₃ * (∑ x₄, d x₄) := by
            refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₃ _ ↦ by ring
    _ = _ := by
            refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
              Finset.sum_congr rfl fun x₃ _ ↦ Finset.mul_sum ..

private lemma sum_qfimSampleProb_factor {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) (k₁ k₂ : Coord d L)
    (f₁ f₂ : Bool → ℝ) (g₁ g₂ : Bool × Bool → ℝ) :
    ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
        qfimSampleProb C θ E k₁ k₂ xs ω *
          (f₁ ω.1 * f₂ ω.2.1 * g₁ (ω.2.2.1, ω.2.2.2.1) * g₂ (ω.2.2.2.2.1, ω.2.2.2.2.2)) =
      (∑ x₁ : χ, E.prob x₁ * ∑ v₁ : Bool, singleMeasProb C θ k₂ (E.state x₁) v₁ * f₁ v₁) *
      (∑ x₂ : χ, E.prob x₂ * ∑ v₂ : Bool, singleMeasProb C θ k₂ (E.state x₂) v₂ * f₂ v₂) *
      (∑ x₃ : χ, E.prob x₃ * ∑ p₁ : Bool × Bool, seqMeasProb C θ k₁ k₂ (E.state x₃) p₁ * g₁ p₁) *
      (∑ x₄ : χ, E.prob x₄ *
        ∑ p₂ : Bool × Bool, seqMeasProb C θ k₁ k₂ (E.state x₄) p₂ * g₂ p₂) := by
  rw [prod_four_sums, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun x₄ _ ↦ ?_
  have hfactor :
      (E.prob x₁ * ∑ v₁ : Bool, singleMeasProb C θ k₂ (E.state x₁) v₁ * f₁ v₁) *
      (E.prob x₂ * ∑ v₂ : Bool, singleMeasProb C θ k₂ (E.state x₂) v₂ * f₂ v₂) *
      (E.prob x₃ * ∑ p₁ : Bool × Bool, seqMeasProb C θ k₁ k₂ (E.state x₃) p₁ * g₁ p₁) *
      (E.prob x₄ * ∑ p₂ : Bool × Bool, seqMeasProb C θ k₁ k₂ (E.state x₄) p₂ * g₂ p₂) =
      (∑ v₁ : Bool, E.prob x₁ * (singleMeasProb C θ k₂ (E.state x₁) v₁ * f₁ v₁)) *
      (∑ v₂ : Bool, E.prob x₂ * (singleMeasProb C θ k₂ (E.state x₂) v₂ * f₂ v₂)) *
      (∑ p₁ : Bool × Bool, E.prob x₃ * (seqMeasProb C θ k₁ k₂ (E.state x₃) p₁ * g₁ p₁)) *
      (∑ p₂ : Bool × Bool, E.prob x₄ * (seqMeasProb C θ k₁ k₂ (E.state x₄) p₂ * g₂ p₂)) := by
    simp only [Finset.mul_sum]
  rw [hfactor, prod_four_sums]
  simp only [Fintype.sum_prod_type, qfimSampleProb]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦
    Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun w₁ _ ↦
    Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ by ring

private lemma sum_prob_mul_re_trace_pureDensity {χ ι : Type*} [Fintype χ] [Fintype ι]
    (E : PureEnsemble χ ι) (M : Matrix ι ι ℂ) :
    ∑ x : χ, E.prob x * (M * pureDensity (E.state x)).trace.re = (M * E.density).trace.re := by
  rw [PureEnsemble.density_def, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma sum_ensemble_singleMeas_one {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ) (E : PureEnsemble χ (QubitIdx d))
    (k : Coord d L) :
    ∑ x : χ, E.prob x * ∑ s : Bool, singleMeasProb C θ k (E.state x) s = 1 := by
  simp_rw [fun x ↦ sum_singleMeasProb C θ k (E.state_norm x), mul_one]; exact E.sum_prob

private lemma sum_ensemble_singleMeas_spin {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ) (E : PureEnsemble χ (QubitIdx d))
    (k : Coord d L) :
    ∑ x : χ, E.prob x * ∑ s : Bool, singleMeasProb C θ k (E.state x) s * spinVal s =
      2 * (C.generator θ k * E.density).trace.re := by
  have h (x : χ) : ∑ s : Bool, singleMeasProb C θ k (E.state x) s * spinVal s =
      2 * (C.generator θ k * pureDensity (E.state x)).trace.re := by
    simpa [mul_comm] using sum_spinVal_mul_singleMeasProb C θ k (E.state x)
  simp_rw [h, ← mul_assoc, mul_comm (E.prob _) 2, mul_assoc, ← Finset.mul_sum,
    sum_prob_mul_re_trace_pureDensity]

private lemma sum_ensemble_seqMeas_one {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ) (E : PureEnsemble χ (QubitIdx d))
    (k₁ k₂ : Coord d L) :
    ∑ x : χ, E.prob x * ∑ p : Bool × Bool, seqMeasProb C θ k₁ k₂ (E.state x) p = 1 := by
  simp_rw [fun x ↦ sum_seqMeasProb C θ k₁ k₂ (E.state_norm x), mul_one]; exact E.sum_prob

private lemma sum_ensemble_seqMeas_fst {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ) (E : PureEnsemble χ (QubitIdx d))
    (k₁ k₂ : Coord d L) :
    ∑ x : χ, E.prob x * ∑ p : Bool × Bool, seqMeasProb C θ k₁ k₂ (E.state x) p * spinVal p.1 =
      2 * (C.generator θ k₁ * E.density).trace.re := by
  have h (x : χ) : ∑ p : Bool × Bool, seqMeasProb C θ k₁ k₂ (E.state x) p * spinVal p.1 =
      2 * (C.generator θ k₁ * pureDensity (E.state x)).trace.re := by
    simpa [mul_comm] using sum_spinVal_fst_mul_seqMeasProb C θ k₁ k₂ (E.state x)
  simp_rw [h, ← mul_assoc, mul_comm (E.prob _) 2, mul_assoc, ← Finset.mul_sum,
    sum_prob_mul_re_trace_pureDensity]

private lemma sum_ensemble_seqMeas_prod {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ) (E : PureEnsemble χ (QubitIdx d))
    {k₁ k₂ : Coord d L} (hle : k₁.1.1 ≤ k₂.1.1) :
    ∑ x : χ, E.prob x *
        ∑ p : Bool × Bool, seqMeasProb C θ k₁ k₂ (E.state x) p * (spinVal p.1 * spinVal p.2) =
      2 * (anticommutator (C.generator θ k₁) (C.generator θ k₂) * E.density).trace.re := by
  have h (x : χ) :
      ∑ p : Bool × Bool, seqMeasProb C θ k₁ k₂ (E.state x) p * (spinVal p.1 * spinVal p.2) =
        2 * (anticommutator (C.generator θ k₁) (C.generator θ k₂) *
          pureDensity (E.state x)).trace.re := by
    simpa [mul_comm] using sum_spinVal_mul_seqMeasProb C θ hle (E.state_norm x)
  simp_rw [h, ← mul_assoc, mul_comm (E.prob _) 2, mul_assoc, ← Finset.mul_sum,
    sum_prob_mul_re_trace_pureDensity]

/-- Total probability of `qfimSampleProb` equals `1`. -/
lemma sum_qfimSampleProb {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) (k₁ k₂ : Coord d L) :
    ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome, qfimSampleProb C θ E k₁ k₂ xs ω = 1 := by
  have h := sum_qfimSampleProb_factor C θ E k₁ k₂ (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [mul_one, sum_ensemble_singleMeas_one, sum_ensemble_seqMeas_one] at h
  exact h

/-- Diagonal estimator `z₁₁ = (1 - u₁ u₂) / 4` of Algorithm 2. -/
@[expose]
def z11Est (ω : QFIMOutcome) : ℝ :=
  let (_, _, u₁, _, u₂, _) := ω
  (1 - spinVal u₁ * spinVal u₂) / 4

/-- Diagonal estimator `z₂₂ = (1 - v₁ v₂) / 4` of Algorithm 2. -/
@[expose]
def z22Est (ω : QFIMOutcome) : ℝ :=
  let (v₁, v₂, _, _, _, _) := ω
  (1 - spinVal v₁ * spinVal v₂) / 4

/-- Off-diagonal estimator `z₁₂ = (u₁ w₁ + u₂ w₂) / 8 - (u₁ + u₂)(v₁ + v₂) / 16`
of Algorithm 2. -/
@[expose]
def z12Est (ω : QFIMOutcome) : ℝ :=
  let (v₁, v₂, u₁, w₁, u₂, w₂) := ω
  (spinVal u₁ * spinVal w₁ + spinVal u₂ * spinVal w₂) / 8 -
    (spinVal u₁ + spinVal u₂) * (spinVal v₁ + spinVal v₂) / 16

/-- Classical `2 × 2` estimator `Z_{[k₁, k₂]}` of the E-QFIM submatrix (Algorithm 2). -/
def zSubmatEst (ω : QFIMOutcome) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![z11Est ω, z12Est ω], ![z12Est ω, z22Est ω]]

/-- Unbiasedness of the diagonal estimator `z₁₁` (Supplementary Note 8). -/
lemma expected_z11Est {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) (k₁ k₂ : Coord d L) :
    ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome, qfimSampleProb C θ E k₁ k₂ xs ω * z11Est ω =
      observableCov (C.generator θ k₁) (C.generator θ k₁) E.density := by
  have hu := sum_qfimSampleProb_factor C θ E k₁ k₂ (fun _ ↦ 1) (fun _ ↦ 1)
    (fun p ↦ spinVal p.1) (fun p ↦ spinVal p.1)
  simp only [one_mul, mul_one, sum_ensemble_singleMeas_one, sum_ensemble_seqMeas_fst] at hu
  have hsplit : ∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω * z11Est ω =
      (1 / 4 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω) -
        (1 / 4 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω *
          (spinVal ω.2.2.1 * spinVal ω.2.2.2.2.1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
    rcases ω with ⟨_, _, _, _, _, _⟩; simp only [z11Est]; ring
  rw [hsplit, sum_qfimSampleProb, hu,
    observableCov_self_of_sq_eq_quarter (C.generator_isHermitian θ k₁)
      (C.generator_mul_self θ k₁) E.density_isDensityMatrix]; ring

/-- Unbiasedness of the diagonal estimator `z₂₂` (Supplementary Note 8). -/
lemma expected_z22Est {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) (k₁ k₂ : Coord d L) :
    ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome, qfimSampleProb C θ E k₁ k₂ xs ω * z22Est ω =
      observableCov (C.generator θ k₂) (C.generator θ k₂) E.density := by
  have hv := sum_qfimSampleProb_factor C θ E k₁ k₂ spinVal spinVal (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [mul_one, sum_ensemble_singleMeas_spin, sum_ensemble_seqMeas_one] at hv
  have hsplit : ∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω * z22Est ω =
      (1 / 4 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω) -
        (1 / 4 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω *
          (spinVal ω.1 * spinVal ω.2.1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
    rcases ω with ⟨_, _, _, _, _, _⟩; simp only [z22Est]; ring
  rw [hsplit, sum_qfimSampleProb, hv,
    observableCov_self_of_sq_eq_quarter (C.generator_isHermitian θ k₂)
      (C.generator_mul_self θ k₂) E.density_isDensityMatrix]; ring

/-- Unbiasedness of the off-diagonal estimator `z₁₂` for `k₁.1.1 ≤ k₂.1.1`
(Supplementary Note 8). -/
lemma expected_z12Est {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) {k₁ k₂ : Coord d L} (hle : k₁.1.1 ≤ k₂.1.1) :
    ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome, qfimSampleProb C θ E k₁ k₂ xs ω * z12Est ω =
      observableCov (C.generator θ k₁) (C.generator θ k₂) E.density := by
  have huw₁ := sum_qfimSampleProb_factor C θ E k₁ k₂ (fun _ ↦ 1) (fun _ ↦ 1)
    (fun p ↦ spinVal p.1 * spinVal p.2) (fun _ ↦ 1)
  have huw₂ := sum_qfimSampleProb_factor C θ E k₁ k₂ (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ 1) (fun p ↦ spinVal p.1 * spinVal p.2)
  have huv11 := sum_qfimSampleProb_factor C θ E k₁ k₂ spinVal (fun _ ↦ 1)
    (fun p ↦ spinVal p.1) (fun _ ↦ 1)
  have huv21 := sum_qfimSampleProb_factor C θ E k₁ k₂ (fun _ ↦ 1) spinVal
    (fun p ↦ spinVal p.1) (fun _ ↦ 1)
  have huv12 := sum_qfimSampleProb_factor C θ E k₁ k₂ spinVal (fun _ ↦ 1)
    (fun _ ↦ 1) (fun p ↦ spinVal p.1)
  have huv22 := sum_qfimSampleProb_factor C θ E k₁ k₂ (fun _ ↦ 1) spinVal
    (fun _ ↦ 1) (fun p ↦ spinVal p.1)
  simp only [one_mul, mul_one, sum_ensemble_singleMeas_one, sum_ensemble_singleMeas_spin,
    sum_ensemble_seqMeas_one, sum_ensemble_seqMeas_fst,
    sum_ensemble_seqMeas_prod C θ E hle] at huw₁ huw₂ huv11 huv21 huv12 huv22
  have hsplit : ∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω * z12Est ω =
      (1 / 8 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω *
          (spinVal ω.2.2.1 * spinVal ω.2.2.2.1)) +
      (1 / 8 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω *
          (spinVal ω.2.2.2.2.1 * spinVal ω.2.2.2.2.2)) -
      (1 / 16 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω *
          (spinVal ω.1 * spinVal ω.2.2.1)) -
      (1 / 16 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω *
          (spinVal ω.2.1 * spinVal ω.2.2.1)) -
      (1 / 16 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω *
          (spinVal ω.1 * spinVal ω.2.2.2.2.1)) -
      (1 / 16 : ℝ) * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω *
          (spinVal ω.2.1 * spinVal ω.2.2.2.2.1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
    rcases ω with ⟨_, _, _, _, _, _⟩; simp only [z12Est]; ring
  have hhalf := congrArg Complex.re
    (half_trace_anticommutator_mul_of_isHermitian (C.generator_isHermitian θ k₁)
      (C.generator_isHermitian θ k₂) E.density_isDensityMatrix.isHermitian)
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
    Complex.one_im, zero_div, zero_mul, sub_zero, Complex.ofReal_re] at hhalf
  rw [hsplit, huw₁, huw₂, huv11, huv21, huv12, huv22,
    observableCov_eq_re_mul_re_of_isHermitian (C.generator_isHermitian θ k₁)
      (C.generator_isHermitian θ k₂) E.density_isDensityMatrix.isHermitian, ← hhalf]
  ring

/-- **Lemma 3 (`lem:2x2estimateQFIM`, Supplementary Note 8)**: the `2 × 2` estimator `zSubmatEst`
generated by Algorithm 2 is unbiased for `F_{[k₁, k₂]}` whenever `k₁.1.1 ≤ k₂.1.1`. -/
theorem unbiased_zSubmatEst {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) {k₁ k₂ : Coord d L} (hle : k₁.1.1 ≤ k₂.1.1) :
    ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
        qfimSampleProb C θ E k₁ k₂ xs ω • zSubmatEst ω =
      Matrix.of
        ![![observableCov (C.generator θ k₁) (C.generator θ k₁) E.density,
            observableCov (C.generator θ k₁) (C.generator θ k₂) E.density],
          ![observableCov (C.generator θ k₂) (C.generator θ k₁) E.density,
            observableCov (C.generator θ k₂) (C.generator θ k₂) E.density]] := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases r <;> fin_cases s <;> simp only [zSubmatEst, Matrix.of_apply, Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact expected_z11Est C θ E k₁ k₂
  · exact expected_z12Est C θ E hle
  · rw [observableCov_comm]; exact expected_z12Est C θ E hle
  · exact expected_z22Est C θ E k₁ k₂

end Algorithm2AndLemma3

/-! ### Section 3: Full sparse estimator and unbiasedness (Theorem 2) -/

section FullEstimatorAndTheorem2

/-- Canonical layer-ordered pair `(k₁, k₂)` with `k₁.1.1 ≤ k₂.1.1`. -/
@[expose]
def orderedPair {d L : ℕ} (i j : Coord d L) : Coord d L × Coord d L :=
  if i.1.1 ≤ j.1.1 then (i, j) else (j, i)

lemma orderedPair_def {d L : ℕ} (i j : Coord d L) :
    orderedPair i j = if i.1.1 ≤ j.1.1 then (i, j) else (j, i) := by
  unfold orderedPair; rfl

lemma orderedPair_fst_le_snd {d L : ℕ} (i j : Coord d L) :
    (orderedPair i j).1.1.1 ≤ (orderedPair i j).2.1.1 := by
  unfold orderedPair; split_ifs with h
  · exact h
  · dsimp only; omega

lemma orderedPair_fst_ne_snd {d L : ℕ} {i j : Coord d L} (hij : i ≠ j) :
    (orderedPair i j).1 ≠ (orderedPair i j).2 := by
  unfold orderedPair; split_ifs <;> [exact hij; exact hij.symm]

/-- Regularized `2 × 2` submatrix `Z̃_{[k₁, k₂]}` of Algorithm 2. -/
@[expose]
def zTildeSubmat (c : ℕ) (β : ℝ) (ω : QFIMOutcome) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![z11Est ω / ((c : ℝ) - 1) + β, z12Est ω],
      ![z12Est ω, z22Est ω / ((c : ℝ) - 1) + β]]

/-- Sparse embedding of a `2 × 2` matrix `M` onto `{i, j} × {i, j}` (`0` elsewhere). -/
@[expose]
def embedSubmat {κ : Type*} [DecidableEq κ] (i j : κ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun r s ↦
    if r = i ∧ s = i then M 0 0
    else if r = i ∧ s = j then M 0 1
    else if r = j ∧ s = i then M 1 0
    else if r = j ∧ s = j then M 1 1
    else 0

lemma embedSubmat_apply {κ : Type*} [DecidableEq κ] (i j : κ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (r s : κ) :
    embedSubmat i j M r s =
      if r = i ∧ s = i then M 0 0
      else if r = i ∧ s = j then M 0 1
      else if r = j ∧ s = i then M 1 0
      else if r = j ∧ s = j then M 1 1
      else 0 := by
  unfold embedSubmat; rfl

lemma embedSubmat_apply_fst_fst {κ : Type*} [DecidableEq κ] (i j : κ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : embedSubmat i j M i i = M 0 0 := by simp [embedSubmat]

lemma embedSubmat_apply_fst_snd {κ : Type*} [DecidableEq κ] {i j : κ} (hij : i ≠ j)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : embedSubmat i j M i j = M 0 1 := by
  simp [embedSubmat, hij.symm]

lemma embedSubmat_apply_snd_fst {κ : Type*} [DecidableEq κ] {i j : κ} (hij : i ≠ j)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : embedSubmat i j M j i = M 1 0 := by
  simp [embedSubmat, hij, hij.symm]

lemma embedSubmat_apply_snd_snd {κ : Type*} [DecidableEq κ] {i j : κ} (hij : i ≠ j)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : embedSubmat i j M j j = M 1 1 := by
  simp [embedSubmat, hij.symm]

private lemma embedSubmat_swap_symm {κ : Type*} [DecidableEq κ] {i j : κ} (hij : i ≠ j)
    (a b d : ℝ) :
    embedSubmat j i (Matrix.of ![![d, b], ![b, a]]) =
      embedSubmat i j (Matrix.of ![![a, b], ![b, d]]) := by
  ext r s
  simp only [embedSubmat, Matrix.of_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j
  · exact (hij (hri.symm.trans hrj)).elim
  · by_cases hsi : s = i <;> by_cases hsj : s = j
    · exact (hij (hsi.symm.trans hsj)).elim
    · simp [hri, hsi, hij]
    · simp [hri, hsj, hij, hij.symm]
    · simp [hri, hsi, hsj]
  · by_cases hsi : s = i <;> by_cases hsj : s = j
    · exact (hij (hsi.symm.trans hsj)).elim
    · simp [hrj, hsi, hij, hij.symm]
    · simp [hrj, hsj, hij.symm]
    · simp [hrj, hsi, hsj]
  · simp [hri, hrj]

private lemma sum_smul_embedSubmat {α κ : Type*} [DecidableEq κ] (s : Finset α)
    (i j : κ) (p : α → ℝ) (M : α → Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ a ∈ s, p a • embedSubmat i j (M a) = embedSubmat i j (∑ a ∈ s, p a • M a) := by
  ext r t
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, embedSubmat, Matrix.of_apply]
  split_ifs <;> simp

/-- Sparse `c × c` matrix `Z̃(i, j)` embedding `zTildeSubmat c β ω` at `orderedPair i j`. -/
@[expose]
def zTildeMat {d L : ℕ} (c : ℕ) (β : ℝ) (i j : Coord d L) (ω : QFIMOutcome) :
    Matrix (Coord d L) (Coord d L) ℝ :=
  embedSubmat (orderedPair i j).1 (orderedPair i j).2 (zTildeSubmat c β ω)

lemma zTildeMat_def {d L : ℕ} (c : ℕ) (β : ℝ) (i j : Coord d L) (ω : QFIMOutcome) :
    zTildeMat c β i j ω =
      embedSubmat (orderedPair i j).1 (orderedPair i j).2 (zTildeSubmat c β ω) := by
  unfold zTildeMat; rfl

/-- Full unbiased E-QFIM estimator `Z̄(i, j) = (c (c - 1) / 2) (Z̃(i, j) - (2 β / c) I)`
(Equation `eqn:QFIMestimatorZbar`, Algorithm 2). -/
def zBarMat {d L : ℕ} (c : ℕ) (β : ℝ) (i j : Coord d L) (ω : QFIMOutcome) :
    Matrix (Coord d L) (Coord d L) ℝ :=
  (((c : ℝ) * ((c : ℝ) - 1)) / 2) •
    (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • (1 : Matrix (Coord d L) (Coord d L) ℝ))

lemma zBarMat_def {d L : ℕ} (c : ℕ) (β : ℝ) (i j : Coord d L) (ω : QFIMOutcome) :
    zBarMat c β i j ω =
      (((c : ℝ) * ((c : ℝ) - 1)) / 2) •
        (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • (1 : Matrix (Coord d L) (Coord d L) ℝ)) := by
  unfold zBarMat; rfl

private lemma expected_embedSubmat_zTildeSubmat {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ) (E : PureEnsemble χ (QubitIdx d))
    (c : ℕ) (β : ℝ) {k₁ k₂ : Coord d L} (hle : k₁.1.1 ≤ k₂.1.1) :
    ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
        qfimSampleProb C θ E k₁ k₂ xs ω • embedSubmat k₁ k₂ (zTildeSubmat c β ω) =
      embedSubmat k₁ k₂ (Matrix.of
        ![![observableCov (C.generator θ k₁) (C.generator θ k₁) E.density / ((c : ℝ) - 1) + β,
            observableCov (C.generator θ k₁) (C.generator θ k₂) E.density],
          ![observableCov (C.generator θ k₂) (C.generator θ k₁) E.density,
            observableCov (C.generator θ k₂) (C.generator θ k₂) E.density / ((c : ℝ) - 1) + β]]) :=
  by
  simp_rw [sum_smul_embedSubmat]
  have houter : ∑ xs : χ × χ × χ × χ,
      embedSubmat k₁ k₂
        (∑ ω : QFIMOutcome, qfimSampleProb C θ E k₁ k₂ xs ω • zTildeSubmat c β ω) =
      embedSubmat k₁ k₂
        (∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
          qfimSampleProb C θ E k₁ k₂ xs ω • zTildeSubmat c β ω) := by
    simpa only [one_smul] using sum_smul_embedSubmat Finset.univ k₁ k₂ (fun _ ↦ (1 : ℝ))
      (fun xs ↦ ∑ ω : QFIMOutcome, qfimSampleProb C θ E k₁ k₂ xs ω • zTildeSubmat c β ω)
  rw [houter]
  congr 1
  have hlin (f : QFIMOutcome → ℝ) (v : ℝ)
      (hf : ∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω * f ω = v) :
      ∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω * (f ω / ((c : ℝ) - 1) + β) =
        v / ((c : ℝ) - 1) + β := by
    have hs : ∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω * (f ω / ((c : ℝ) - 1) + β) =
        (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω * f ω) / ((c : ℝ) - 1) +
          β * (∑ xs, ∑ ω, qfimSampleProb C θ E k₁ k₂ xs ω) := by
      simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs, hf, sum_qfimSampleProb, mul_one]
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases r <;> fin_cases s <;> simp only [zTildeSubmat, Matrix.of_apply, Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact hlin z11Est _ (expected_z11Est C θ E k₁ k₂)
  · exact expected_z12Est C θ E hle
  · rw [observableCov_comm]; exact expected_z12Est C θ E hle
  · exact hlin z22Est _ (expected_z22Est C θ E k₁ k₂)

/-- Conditional expectation of `zTildeMat c β i j` given any distinct pair `(i, j)` (`i ≠ j`). -/
theorem expected_zTildeMat_eq {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) (c : ℕ) (β : ℝ)
    {i j : Coord d L} (hij : i ≠ j) :
    ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
        qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2 xs ω •
          zTildeMat c β i j ω =
      embedSubmat i j (Matrix.of
        ![![observableCov (C.generator θ i) (C.generator θ i) E.density / ((c : ℝ) - 1) + β,
            observableCov (C.generator θ i) (C.generator θ j) E.density],
          ![observableCov (C.generator θ j) (C.generator θ i) E.density,
            observableCov (C.generator θ j) (C.generator θ j) E.density / ((c : ℝ) - 1) + β]]) := by
  unfold zTildeMat orderedPair
  split_ifs with h
  · exact expected_embedSubmat_zTildeSubmat C θ E c β h
  · have hle : j.1.1 ≤ i.1.1 := by omega
    rw [expected_embedSubmat_zTildeSubmat C θ E c β hle]
    have hcomm := observableCov_comm (C.generator θ j) (C.generator θ i) E.density
    rw [hcomm]
    exact embedSubmat_swap_symm hij _ _ _

private lemma card_filter_offDiag_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (r : κ) :
    ((Finset.univ : Finset κ).offDiag.filter fun ij ↦ ij.1 = r).card = Fintype.card κ - 1 ∧
      ((Finset.univ : Finset κ).offDiag.filter fun ij ↦ ij.2 = r).card = Fintype.card κ - 1 := by
  have hcard : ((Finset.univ : Finset κ).erase r).card = Fintype.card κ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  constructor
  · have hf : ((Finset.univ : Finset κ).offDiag.filter fun ij ↦ ij.1 = r) =
        ((Finset.univ : Finset κ).erase r).image (fun j ↦ (r, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      exact ⟨fun ⟨hij, hi⟩ ↦ ⟨j, ⟨hi ▸ hij.symm, trivial⟩, hi.symm, rfl⟩,
        fun ⟨_, ⟨hj, _⟩, hi, hj'⟩ ↦ ⟨hi ▸ hj' ▸ hj.symm, hi.symm⟩⟩
    rw [hf, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hcard]
  · have hf : ((Finset.univ : Finset κ).offDiag.filter fun ij ↦ ij.2 = r) =
        ((Finset.univ : Finset κ).erase r).image (fun i ↦ (i, r)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      exact ⟨fun ⟨hij, hj⟩ ↦ ⟨i, ⟨hj ▸ hij, trivial⟩, rfl, hj.symm⟩,
        fun ⟨_, ⟨hi, _⟩, hi', hj⟩ ↦ ⟨hi' ▸ hj ▸ hi, hj.symm⟩⟩
    rw [hf, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), hcard]

private lemma sum_offDiag_embedSubmat_diag {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : κ → κ → ℝ) (c : ℕ) (β : ℝ) (r : κ) :
    ∑ ij ∈ (Finset.univ : Finset κ).offDiag,
        embedSubmat ij.1 ij.2
          (Matrix.of ![![F ij.1 ij.1 / ((c : ℝ) - 1) + β, F ij.1 ij.2],
            ![F ij.2 ij.1, F ij.2 ij.2 / ((c : ℝ) - 1) + β]]) r r =
      2 * ((Fintype.card κ : ℝ) - 1) * (F r r / ((c : ℝ) - 1) + β) := by
  have hterm : ∀ ij ∈ (Finset.univ : Finset κ).offDiag,
      embedSubmat ij.1 ij.2
          (Matrix.of ![![F ij.1 ij.1 / ((c : ℝ) - 1) + β, F ij.1 ij.2],
            ![F ij.2 ij.1, F ij.2 ij.2 / ((c : ℝ) - 1) + β]]) r r =
        (if ij.1 = r then F r r / ((c : ℝ) - 1) + β else 0) +
          (if ij.2 = r then F r r / ((c : ℝ) - 1) + β else 0) := by
    intro ij hij
    have hne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.1 hij).2.2
    simp only [embedSubmat, Matrix.of_apply]
    by_cases h1 : ij.1 = r
    · have h2 : ij.2 ≠ r := by rw [← h1]; exact hne.symm
      simp [h1, h2]
    · by_cases h2 : ij.2 = r
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    (card_filter_offDiag_eq r).1, (card_filter_offDiag_eq r).2]
  have hpos : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.2 ⟨r⟩
  rw [Nat.cast_sub hpos, Nat.cast_one]; ring

private lemma sum_offDiag_embedSubmat_offDiag {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : κ → κ → ℝ) (c : ℕ) (β : ℝ) {r s : κ} (hrs : r ≠ s) :
    ∑ ij ∈ (Finset.univ : Finset κ).offDiag,
        embedSubmat ij.1 ij.2
          (Matrix.of ![![F ij.1 ij.1 / ((c : ℝ) - 1) + β, F ij.1 ij.2],
            ![F ij.2 ij.1, F ij.2 ij.2 / ((c : ℝ) - 1) + β]]) r s =
      2 * F r s := by
  have hterm : ∀ ij ∈ (Finset.univ : Finset κ).offDiag,
      embedSubmat ij.1 ij.2
          (Matrix.of ![![F ij.1 ij.1 / ((c : ℝ) - 1) + β, F ij.1 ij.2],
            ![F ij.2 ij.1, F ij.2 ij.2 / ((c : ℝ) - 1) + β]]) r s =
        (if ij = (r, s) then F r s else 0) + (if ij = (s, r) then F r s else 0) := by
    intro ⟨i, j⟩ _
    simp only [embedSubmat, Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : i = r ∧ j = s
    · rcases h1 with ⟨rfl, rfl⟩; simp [hrs, hrs.symm]
    · by_cases h2 : i = s ∧ j = r
      · rcases h2 with ⟨rfl, rfl⟩; simp [hrs, hrs.symm]
      · have hri : ¬ (r = i ∧ s = i) := fun ⟨a, b⟩ ↦ hrs (a.trans b.symm)
        have hrj : ¬ (r = j ∧ s = j) := fun ⟨a, b⟩ ↦ hrs (a.trans b.symm)
        have h1' : ¬ (r = i ∧ s = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
        have h2' : ¬ (r = j ∧ s = i) := fun ⟨a, b⟩ ↦ h2 ⟨b.symm, a.symm⟩
        simp [hri, hrj, h1', h2', h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hm1 : (r, s) ∈ (Finset.univ : Finset κ).offDiag := by simp [hrs]
  have hm2 : (s, r) ∈ (Finset.univ : Finset κ).offDiag := by simp [hrs.symm]
  simp [Finset.sum_ite_eq', hm1, hm2]; ring

/-- **Theorem 2 (`thm:unbiasedQFIM`, Supplementary Note 9)**: for `2 ≤ Fintype.card (Coord d L)`,
the expectation of `zBarMat` over uniformly random distinct coordinate pairs `(i, j)` in
`Finset.univ.offDiag`, four i.i.d. ensemble states, and Algorithm 2's measurement outcomes equals
the E-QFIM matrix `(Cov(Υ_k, Υ_l)_ρ)_{k, l}`. -/
theorem unbiased_zBarMat {χ : Type*} [Fintype χ] {d L : ℕ}
    (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (E : PureEnsemble χ (QubitIdx d)) (β : ℝ)
    (hc : 2 ≤ Fintype.card (Coord d L)) :
    let c := Fintype.card (Coord d L)
    (((c : ℝ) * ((c : ℝ) - 1))⁻¹) •
      ∑ ij ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
          qfimSampleProb C θ E (orderedPair ij.1 ij.2).1 (orderedPair ij.1 ij.2).2 xs ω •
            zBarMat c β ij.1 ij.2 ω =
      Matrix.of fun k l : Coord d L ↦
        observableCov (C.generator θ k) (C.generator θ l) E.density := by
  dsimp only
  set c := Fintype.card (Coord d L)
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : (c : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hcard : ((Finset.univ : Finset (Coord d L)).offDiag.card : ℝ) =
      (c : ℝ) * ((c : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ,
      show c * c - c = c * (c - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  set F : Coord d L → Coord d L → ℝ :=
    fun k l ↦ observableCov (C.generator θ k) (C.generator θ l) E.density
  have hinner : ∀ ij ∈ (Finset.univ : Finset (Coord d L)).offDiag,
      ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
          qfimSampleProb C θ E (orderedPair ij.1 ij.2).1 (orderedPair ij.1 ij.2).2 xs ω •
            zBarMat c β ij.1 ij.2 ω =
        (((c : ℝ) * ((c : ℝ) - 1)) / 2) •
          (embedSubmat ij.1 ij.2
            (Matrix.of ![![F ij.1 ij.1 / ((c : ℝ) - 1) + β, F ij.1 ij.2],
              ![F ij.2 ij.1, F ij.2 ij.2 / ((c : ℝ) - 1) + β]]) -
            (2 * β / (c : ℝ)) • (1 : Matrix (Coord d L) (Coord d L) ℝ)) := by
    intro ij hij
    have hne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.1 hij).2.2
    have h1 := sum_qfimSampleProb C θ E (orderedPair ij.1 ij.2).1 (orderedPair ij.1 ij.2).2
    have hzt := expected_zTildeMat_eq C θ E c β hne
    simp only [zBarMat]
    simp_rw [smul_comm _ (((c : ℝ) * ((c : ℝ) - 1)) / 2), ← Finset.smul_sum]
    congr 1
    simp only [smul_sub, Finset.sum_sub_distrib, hzt]
    congr 1
    simp_rw [← Finset.sum_smul, h1, one_smul]
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, smul_smul]
  have hcoef : ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * ((c : ℝ) * ((c : ℝ) - 1) / 2) = (1 / 2 : ℝ) := by
    field_simp [hc0, hc1]
  rw [hcoef, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    hcard]
  ext r s
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs
    rw [sum_offDiag_embedSubmat_diag F c β r, Matrix.one_apply_eq]
    field_simp [hc0, hc1]; ring
  · rw [sum_offDiag_embedSubmat_offDiag F c β hrs, Matrix.one_apply_ne hrs]; ring

end FullEstimatorAndTheorem2

/-! ### Section 4: Positive definiteness and spectral bounds (Remark 2 & Supp Note 14) -/

section Remark2PosDef

open scoped Matrix.Norms.L2Operator

/-- Shifted `2 × 2` block `Z̃_{[k₁, k₂]} - (2 β / c) I₂` appearing in the 2-QNSCD update rule
(Remark 2, `rem:beta`, Equation `eqn:2QNSCDfinalequivalent`). -/
@[expose]
def shiftedZSubmat (c : ℕ) (β : ℝ) (ω : QFIMOutcome) : Matrix (Fin 2) (Fin 2) ℝ :=
  zTildeSubmat c β ω - (2 * β / (c : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

lemma shiftedZSubmat_def (c : ℕ) (β : ℝ) (ω : QFIMOutcome) :
    shiftedZSubmat c β ω =
      zTildeSubmat c β ω - (2 * β / (c : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold shiftedZSubmat; rfl

/-- Restricting `zBarMat` to the ordered pair `(k₁, k₂)` yields the scaled `shiftedZSubmat`. -/
lemma zBarMat_submatrix_orderedPair {d L : ℕ} (c : ℕ) (β : ℝ)
    {i j : Coord d L} (hij : i ≠ j) (ω : QFIMOutcome) :
    (zBarMat c β i j ω).submatrix
        ![(orderedPair i j).1, (orderedPair i j).2]
        ![(orderedPair i j).1, (orderedPair i j).2] =
      (((c : ℝ) * ((c : ℝ) - 1)) / 2) • shiftedZSubmat c β ω := by
  have hne := orderedPair_fst_ne_snd hij
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [zBarMat, zTildeMat, shiftedZSubmat, embedSubmat, zTildeSubmat, hne, hne.symm]

lemma shiftedZSubmat_isSymm (c : ℕ) (β : ℝ) (ω : QFIMOutcome) :
    (shiftedZSubmat c β ω).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shiftedZSubmat, zTildeSubmat]

lemma shiftedZSubmat_isHermitian (c : ℕ) (β : ℝ) (ω : QFIMOutcome) :
    (shiftedZSubmat c β ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (shiftedZSubmat_isSymm c β ω)

lemma z11Est_nonneg (ω : QFIMOutcome) : 0 ≤ z11Est ω := by
  rcases ω with ⟨_, _, u₁, _, u₂, _⟩; cases u₁ <;> cases u₂ <;> norm_num [z11Est, spinVal]

lemma z22Est_nonneg (ω : QFIMOutcome) : 0 ≤ z22Est ω := by
  rcases ω with ⟨v₁, v₂, _, _, _, _⟩; cases v₁ <;> cases v₂ <;> norm_num [z22Est, spinVal]

lemma abs_z12Est_le_half (ω : QFIMOutcome) : |z12Est ω| ≤ 1 / 2 := by
  rcases ω with ⟨v₁, v₂, u₁, w₁, u₂, w₂⟩
  have h1 : |spinVal u₁ * spinVal w₁ + spinVal u₂ * spinVal w₂| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_spinVal, abs_spinVal, abs_spinVal, abs_spinVal]; norm_num
  have hu : |spinVal u₁ + spinVal u₂| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_spinVal, abs_spinVal]; norm_num)
  have hv : |spinVal v₁ + spinVal v₂| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_spinVal, abs_spinVal]; norm_num)
  have h2 : |spinVal u₁ + spinVal u₂| * |spinVal v₁ + spinVal v₂| ≤ 4 := by
    nlinarith [abs_nonneg (spinVal u₁ + spinVal u₂), abs_nonneg (spinVal v₁ + spinVal v₂)]
  unfold z12Est
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_mul]; norm_num; linarith

/-- Uniform Loewner lower bound: for `2 < c`, every realization satisfies
`shiftedZSubmat c β ω - (((c - 2) / c) * β - 1/2) • I ≥ 0`. -/
theorem shiftedZSubmat_sub_posSemidef {c : ℕ} (hc : 2 < c) (β : ℝ) (ω : QFIMOutcome) :
    (shiftedZSubmat c β ω -
      ((((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(shiftedZSubmat_isHermitian c β ω).sub
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), fun x ↦ ?_⟩
  have hb2 : z12Est ω ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_z12Est_le_half ω, sq_abs (z12Est ω), abs_nonneg (z12Est ω)]
  have hquad : star x ⬝ᵥ
      (shiftedZSubmat c β ω -
        ((((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x =
      (z11Est ω / ((c : ℝ) - 1)) * x 0 ^ 2 + (z22Est ω / ((c : ℝ) - 1)) * x 1 ^ 2 +
        (1 / 2 : ℝ) * (x 0 + 2 * z12Est ω * x 1) ^ 2 +
        (1 / 2 - 2 * z12Est ω ^ 2) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, shiftedZSubmat, zTildeSubmat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hc0' : (c : ℝ) ≠ 0 := hc0.ne'
    field_simp [hc0']; ring
  rw [hquad]
  have ht1 := mul_nonneg (div_nonneg (z11Est_nonneg ω) hc1.le) (sq_nonneg (x 0))
  have ht2 := mul_nonneg (div_nonneg (z22Est_nonneg ω) hc1.le) (sq_nonneg (x 1))
  have ht3 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (x 0 + 2 * z12Est ω * x 1))
  have ht4 := mul_nonneg (by linarith : 0 ≤ 1 / 2 - 2 * z12Est ω ^ 2) (sq_nonneg (x 1))
  linarith

private lemma minEigenvalue_smul_one_fin_two (r : ℝ) :
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all r) :
      (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian).minEigenvalue = r := by
  have hM : (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_one.smul (IsSelfAdjoint.all r))
  have heq := Matrix.minEigenvalue_fin_two_of_isSymm hM
  have htr : (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 * r := by simp; ring
  have hdet : (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = r ^ 2 := by simp
  rw [htr, hdet, show (2 * r) ^ 2 - 4 * r ^ 2 = 0 by ring, Real.sqrt_zero] at heq
  have hcongr :
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all r) :
        (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian).minEigenvalue =
        (Matrix.isHermitian_iff_isSymm.mpr hM).minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr rfl _ _
  linarith

lemma shiftedZSubmat_margin_pos {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) :
    0 < (((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2 := by
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  rw [div_lt_iff₀ (by linarith)] at hβ
  have hdiv : (1 / 2 : ℝ) < (((c : ℝ) - 2) / (c : ℝ)) * β := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hc0]; linarith
  linarith

lemma le_minEigenvalue_shiftedZSubmat {c : ℕ} (hc : 2 < c) (β : ℝ) (ω : QFIMOutcome) :
    (((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2 ≤
      (shiftedZSubmat_isHermitian c β ω).minEigenvalue := by
  set r : ℝ := (((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2
  have hsub := shiftedZSubmat_sub_posSemidef hc β ω
  have hnn := hsub.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hsub
  have hr : (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all r)
  have hadd := hsub.isHermitian.le_minEigenvalue_add hr
  rw [minEigenvalue_smul_one_fin_two r] at hadd
  have hcongr : (hsub.isHermitian.add hr).minEigenvalue =
      (shiftedZSubmat_isHermitian c β ω).minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (sub_add_cancel _ _) _ _
  linarith

/-- **Remark 2 (`rem:beta`)**: for `2 < c`, `shiftedZSubmat c β ω` is positive definite for every
measurement outcome `ω` if and only if `c / (2 * (c - 2)) < β`. -/
theorem shiftedZSubmat_posDef_iff {c : ℕ} {β : ℝ} (hc : 2 < c) :
    (∀ ω : QFIMOutcome, (shiftedZSubmat c β ω).PosDef) ↔
      (c : ℝ) / (2 * ((c : ℝ) - 2)) < β := by
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  constructor
  · intro hall
    let ω₀ : QFIMOutcome := (false, false, true, true, true, true)
    have hx : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0; norm_num at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (hall ω₀)).2 hx
    have hval : star ![(1 : ℝ), -1] ⬝ᵥ (shiftedZSubmat c β ω₀) *ᵥ ![(1 : ℝ), -1] =
        2 * ((((c : ℝ) - 2) / (c : ℝ)) * β) - 1 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        shiftedZSubmat, zTildeSubmat, z11Est, z22Est, z12Est, ω₀, spinVal_true, spinVal_false,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      have hc0' : (c : ℝ) ≠ 0 := hc0.ne'
      field_simp [hc0']; ring
    rw [hval] at hpos
    rw [div_lt_iff₀ (by linarith)]
    have h1 : (1 / 2 : ℝ) < (((c : ℝ) - 2) * β) / (c : ℝ) := by
      rw [← div_mul_eq_mul_div]; linarith
    rw [lt_div_iff₀ hc0] at h1; linarith
  · intro hβ ω
    rw [(shiftedZSubmat_isHermitian c β ω).posDef_iff_minEigenvalue_pos]
    exact lt_of_lt_of_le (shiftedZSubmat_margin_pos hc hβ)
      (le_minEigenvalue_shiftedZSubmat hc β ω)

theorem shiftedZSubmat_posDef {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) (ω : QFIMOutcome) :
    (shiftedZSubmat c β ω).PosDef :=
  (shiftedZSubmat_posDef_iff hc).mpr hβ ω

/-- **Minimum eigenvalue lower bound (Remark 2)**: for `2 < c` and `c / (2 * (c - 2)) < β`, every
`shiftedZSubmat c β ω` has strictly positive minimum eigenvalue `≥ ((c - 2) / c) * β - 1/2`. -/
theorem shiftedZSubmat_minEigenvalue_ge {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) (ω : QFIMOutcome) :
    0 < (((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2 ∧
      (((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2 ≤
        (shiftedZSubmat_posDef hc hβ ω).isHermitian.minEigenvalue :=
  ⟨shiftedZSubmat_margin_pos hc hβ, le_minEigenvalue_shiftedZSubmat hc β ω⟩

/-- Inverse spectral norm bound `‖(shiftedZSubmat c β ω)⁻¹‖ ≤ (((c - 2) / c) * β - 1/2)⁻¹`. -/
theorem l2_opNorm_inv_shiftedZSubmat_le {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) (ω : QFIMOutcome) :
    ‖(shiftedZSubmat c β ω)⁻¹‖ ≤ ((((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2)⁻¹ := by
  have hpd := shiftedZSubmat_posDef hc hβ ω
  obtain ⟨hpos, hge⟩ := shiftedZSubmat_minEigenvalue_ge hc hβ ω
  rw [hpd.l2_opNorm_inv_eq_inv_minEigenvalue]; exact inv_anti₀ hpos hge

/-- Euclidean operator-action bound `‖M⁻¹ v‖ ≤ (((c - 2) / c) * β - 1/2)⁻¹ * ‖v‖`. -/
theorem norm_toEuclideanLin_inv_shiftedZSubmat_le {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) (ω : QFIMOutcome)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(shiftedZSubmat c β ω)⁻¹.toEuclideanLin v‖ ≤
      ((((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2)⁻¹ * ‖v‖ := by
  have hpd := shiftedZSubmat_posDef hc hβ ω
  obtain ⟨hpos, hge⟩ := shiftedZSubmat_minEigenvalue_ge hc hβ ω
  exact (hpd.norm_toEuclideanLin_inv_le v).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hge) (norm_nonneg v))

/-- Squared Euclidean norm bound `(M⁻¹ v) ⬝ᵥ (M⁻¹ v) ≤ (((c - 2) / c) * β - 1/2)⁻¹ ^ 2 * (v ⬝ᵥ v)`.
-/
theorem dotProduct_inv_mulVec_shiftedZSubmat_le {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) (ω : QFIMOutcome) (v : Fin 2 → ℝ) :
    ((shiftedZSubmat c β ω)⁻¹ *ᵥ v) ⬝ᵥ ((shiftedZSubmat c β ω)⁻¹ *ᵥ v) ≤
      ((((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2)⁻¹ ^ 2 * (v ⬝ᵥ v) := by
  have hnorm := norm_toEuclideanLin_inv_shiftedZSubmat_le hc hβ ω (WithLp.toLp 2 v)
  have hsq : ‖(shiftedZSubmat c β ω)⁻¹.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 ≤
      (((((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2)⁻¹ * ‖WithLp.toLp 2 v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hlhs : ‖(shiftedZSubmat c β ω)⁻¹.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 =
      ((shiftedZSubmat c β ω)⁻¹ *ᵥ v) ⬝ᵥ ((shiftedZSubmat c β ω)⁻¹ *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hrhs : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hlhs, mul_pow, hrhs] at hsq; exact hsq

/-- Quadratic form bound `v ⬝ᵥ ((M⁻¹)ᵀ * M⁻¹) v ≤ (((c - 2) / c) * β - 1/2)⁻¹ ^ 2 * (v ⬝ᵥ v)`. -/
theorem dotProduct_transpose_inv_mul_inv_shiftedZSubmat_le {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) (ω : QFIMOutcome) (v : Fin 2 → ℝ) :
    v ⬝ᵥ ((shiftedZSubmat c β ω)⁻¹ᵀ * (shiftedZSubmat c β ω)⁻¹) *ᵥ v ≤
      ((((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2)⁻¹ ^ 2 * (v ⬝ᵥ v) := by
  have heq : v ⬝ᵥ ((shiftedZSubmat c β ω)⁻¹ᵀ * (shiftedZSubmat c β ω)⁻¹) *ᵥ v =
      ((shiftedZSubmat c β ω)⁻¹ *ᵥ v) ⬝ᵥ ((shiftedZSubmat c β ω)⁻¹ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [heq]; exact dotProduct_inv_mulVec_shiftedZSubmat_le hc hβ ω v

/-- Linear quadratic-form bound `v ⬝ᵥ M⁻¹ v ≤ (((c - 2) / c) * β - 1/2)⁻¹ * (v ⬝ᵥ v)`. -/
theorem dotProduct_inv_shiftedZSubmat_le {c : ℕ} {β : ℝ} (hc : 2 < c)
    (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β) (ω : QFIMOutcome) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (shiftedZSubmat c β ω)⁻¹ *ᵥ v ≤
      ((((c : ℝ) - 2) / (c : ℝ)) * β - 1 / 2)⁻¹ * (v ⬝ᵥ v) := by
  have hpd := shiftedZSubmat_posDef hc hβ ω
  obtain ⟨hpos, hge⟩ := shiftedZSubmat_minEigenvalue_ge hc hβ ω
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  exact (hpd.inv_dotProduct_bounds v).2.trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hge) hv)

/-- **Supplementary Note 14 numerical thresholds**: all five empirical `β` thresholds (`c = 9`,
`0.643`; `c = 16`, `0.572`; `c = 30`, `0.536`; `c = 36`, `0.5295`; `c = 48`, `0.5218`) strictly
exceed `c / (2 * (c - 2))`, guaranteeing positive definiteness for all outcomes `ω`. -/
theorem suppNote14_beta_thresholds_posDef :
    (∀ β ≥ (0.643 : ℝ), ∀ ω : QFIMOutcome, (shiftedZSubmat 9 β ω).PosDef) ∧
    (∀ β ≥ (0.572 : ℝ), ∀ ω : QFIMOutcome, (shiftedZSubmat 16 β ω).PosDef) ∧
    (∀ β ≥ (0.536 : ℝ), ∀ ω : QFIMOutcome, (shiftedZSubmat 30 β ω).PosDef) ∧
    (∀ β ≥ (0.5295 : ℝ), ∀ ω : QFIMOutcome, (shiftedZSubmat 36 β ω).PosDef) ∧
    (∀ β ≥ (0.5218 : ℝ), ∀ ω : QFIMOutcome, (shiftedZSubmat 48 β ω).PosDef) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro β hβ <;>
    exact (shiftedZSubmat_posDef_iff (by omega)).mpr (by norm_num at hβ ⊢; linarith)

end Remark2PosDef

end Papers.arxiv_2407_13858
