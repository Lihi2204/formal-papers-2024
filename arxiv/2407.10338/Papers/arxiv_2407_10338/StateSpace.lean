module

/- Source paper provenance (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiazhong Mei and J. Nathan Kutz,
   "Long Sequence Decoder Network for Mobile Sensing", arXiv:2407.10338 (v1),
   https://arxiv.org/abs/2407.10338v1. Dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   definitions, statements, and proofs formalized in Lean 4; no endorsement by the original
   authors is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Continuous-Time State Space Models, HiPPO-LegS, and Diagonal S4D (`arXiv:2407.10338`)

Formalization of continuous-time LTI state space models, HiPPO-LegS initialization and its NPLR /
DPLR structure, multi-channel S4 parameter counts, and diagonal state space models (S4D) with
Vandermonde kernels and S4D-Inv / S4D-Lin initializations, from Jiazhong Mei and J. Nathan Kutz,
*Long Sequence Decoder Network for Mobile Sensing* (`arXiv:2407.10338v1`,
`https://arxiv.org/abs/2407.10338v1`, CC0 1.0 `https://creativecommons.org/publicdomain/zero/1.0/`).

## Main declarations

- **Continuous-time LTI SSMs**: `MobileSensing.IsSSMSolution`, `MobileSensing.ssmKernel`,
  `MobileSensing.ssmState`, `MobileSensing.ssmOutput`, `MobileSensing.continuous_ssmKernel`,
  `MobileSensing.ssmKernel_diagonal`, `MobileSensing.ssmOutput_eq_dotProduct_ssmState`,
  `MobileSensing.IsSSMSolution.unique_of_init`,
  `MobileSensing.IsSSMSolution.eq_variationOfConstants`,
  `MobileSensing.IsSSMSolution.eq_ssmState_of_zero`,
  `MobileSensing.IsSSMSolution.eq_ssmOutput_of_zero`,
  `MobileSensing.isSSMSolution_ssmState_ssmOutput`,
  `MobileSensing.isSSMSolution_and_zero_iff_eq_ssmState_ssmOutput`.
- **HiPPO-LegS & NPLR**: `MobileSensing.hippoLegSMatrix`,
  `MobileSensing.isLowerTriangular_hippoLegSMatrix`, `MobileSensing.trace_hippoLegSMatrix`,
  `MobileSensing.hippoRankOneVec`, `MobileSensing.hippoSkewPart`,
  `MobileSensing.hippoSkewPart_transpose`, `MobileSensing.hippoLegSMatrix_add_vecMulVec_eq`,
  `MobileSensing.hippoLegSMatrix_eq_nplr`, `MobileSensing.hippoNormalPart_isNormal`,
  `MobileSensing.det_smul_one_sub_hippoLegSMatrix`, `MobileSensing.charpoly_hippoLegSMatrix`,
  `MobileSensing.isRoot_charpoly_hippoLegSMatrix_iff`,
  `MobileSensing.hippoLegSMatrix_eigenvalues_neg`,
  `MobileSensing.hippoLegSMatrix_charpoly_complex_re_neg`.
- **DPLR & S4 parameters**: `MobileSensing.dplrMatrix`, `MobileSensing.dplrMatrixReal`,
  `MobileSensing.hippoLegSMatrix_one_eq_dplrMatrixReal`, `MobileSensing.s4ParamCount`,
  `MobileSensing.s4ParamCount_le_bigO`.
- **S4D, Vandermonde, initializations, and witnesses**: `MobileSensing.s4dDiscreteKernel`,
  `MobileSensing.s4dMultiChannelKernel`, `MobileSensing.s4dVandermonde`,
  `MobileSensing.s4dVandermonde_mulVec_eq_s4dDiscreteKernel`,
  `MobileSensing.s4dDiscreteKernel_eq_one_left`, `MobileSensing.s4dDiscreteKernel_congr`,
  `MobileSensing.hadamard_eq_of_s4dDiscreteKernel_eq`, `MobileSensing.s4dInvDiag`,
  `MobileSensing.s4dInvDiag_injective`, `MobileSensing.s4dLinDiag`,
  `MobileSensing.s4dLinDiag_injective`, `MobileSensing.s4dLinDiag_im_step`,
  `MobileSensing.hippoLegSMatrix_two_witness`, `MobileSensing.exists_hippoLegS_two_ssm_witness`,
  `MobileSensing.s4d_two_witness`.

## Source correspondence

- `2-method.tex`:
  - Section 2.1, eqs. (1)–(2): `IsSSMSolution`, `ssmKernel`, `ssmState`, `ssmOutput`,
    `IsSSMSolution.unique_of_init`, `IsSSMSolution.eq_variationOfConstants`,
    `isSSMSolution_ssmState_ssmOutput`, `isSSMSolution_and_zero_iff_eq_ssmState_ssmOutput`.
  - Section 2.1, eq. (3) and NPLR: `hippoLegSMatrix`, `hippoRankOneVec`, `hippoSkewPart`,
    `hippoLegSMatrix_add_vecMulVec_eq`, `hippoLegSMatrix_eq_nplr`, `hippoNormalPart_isNormal`,
    `det_smul_one_sub_hippoLegSMatrix`, `charpoly_hippoLegSMatrix`.
  - Section 2.1, DPLR and S4 count: `dplrMatrix`, `dplrMatrixReal`, `s4ParamCount`,
    `s4ParamCount_le_bigO`.
  - Section 2.2, Vandermonde, Hadamard invariance, and eqs. (4)–(5): `s4dDiscreteKernel`,
    `s4dMultiChannelKernel`, `s4dVandermonde`, `s4dVandermonde_mulVec_eq_s4dDiscreteKernel`,
    `s4dDiscreteKernel_eq_one_left`, `s4dDiscreteKernel_congr`,
    `hadamard_eq_of_s4dDiscreteKernel_eq`, `s4dInvDiag`, `s4dLinDiag`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MobileSensing

open MeasureTheory
open scoped Matrix

/-! ### 1. Continuous-Time 1D LTI State-Space Models and Convolution Representation -/

section StateSpaceModel

/-- A trajectory pair `(x, y)` solves the continuous-time 1D LTI state-space model `(A, B, C)`
with input `u` if `HasDerivAt x (A *ᵥ x t + u t • B) t` and `y t = C ⬝ᵥ x t` for all `t : ℝ`. -/
def IsSSMSolution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ)
    (u : ℝ → ℝ) (x : ℝ → Fin N → ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (A.mulVec (x t) + u t • B) t ∧ y t = dotProduct C (x t)
/-- Definitional unfolding of `MobileSensing.IsSSMSolution`. -/
theorem isSSMSolution_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ)
    (u : ℝ → ℝ) (x : ℝ → Fin N → ℝ) (y : ℝ → ℝ) :
    IsSSMSolution A B C u x y =
      (∀ t : ℝ, HasDerivAt x (A.mulVec (x t) + u t • B) t ∧ y t = dotProduct C (x t)) := rfl
/-- Characterization of `MobileSensing.IsSSMSolution`. -/
@[simp, grind =]
theorem isSSMSolution_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
    {u : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {y : ℝ → ℝ} :
    IsSSMSolution A B C u x y ↔
      ∀ t : ℝ, HasDerivAt x (A.mulVec (x t) + u t • B) t ∧ y t = dotProduct C (x t) := Iff.rfl

section SolutionAccessors
variable {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
variable {u u₁ u₂ : ℝ → ℝ} {x x₁ x₂ : ℝ → Fin N → ℝ} {y y₁ y₂ : ℝ → ℝ}
/-- State derivative law of an `IsSSMSolution` at any time `t : ℝ`. -/
theorem IsSSMSolution.hasDerivAt (h : IsSSMSolution A B C u x y) (t : ℝ) :
    HasDerivAt x (A.mulVec (x t) + u t • B) t := (h t).1
/-- Output equation of an `IsSSMSolution` at any time `t : ℝ`. -/
theorem IsSSMSolution.output_eq (h : IsSSMSolution A B C u x y) (t : ℝ) :
    y t = dotProduct C (x t) := (h t).2
/-- Global continuity of the state trajectory of an `IsSSMSolution`. -/
theorem IsSSMSolution.continuous (h : IsSSMSolution A B C u x y) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (h.hasDerivAt t).continuousAt
/-- Global continuity of the output trajectory of an `IsSSMSolution`. -/
theorem IsSSMSolution.continuous_output (h : IsSSMSolution A B C u x y) : Continuous y := by
  rw [show y = fun t ↦ dotProduct C (x t) from funext h.output_eq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp h.continuous)
/-- The zero trajectory solves the homogeneous state-space system with zero input. -/
theorem isSSMSolution_zero (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ) :
    IsSSMSolution A B C 0 0 0 := fun _ ↦ by refine ⟨?_, ?_⟩ <;> simp
/-- Superposition of two state-space solutions sharing `(A, B, C)`. -/
theorem IsSSMSolution.add (h₁ : IsSSMSolution A B C u₁ x₁ y₁)
    (h₂ : IsSSMSolution A B C u₂ x₂ y₂) :
    IsSSMSolution A B C (u₁ + u₂) (x₁ + x₂) (y₁ + y₂) := fun t ↦ by
  refine ⟨((h₁.hasDerivAt t).add (h₂.hasDerivAt t)).congr_deriv ?_, ?_⟩
  · simp only [Pi.add_apply, Matrix.mulVec_add, add_smul]; abel
  · simp [h₁.output_eq t, h₂.output_eq t, dotProduct_add]
/-- Scaling of a state-space solution by a real scalar. -/
theorem IsSSMSolution.smul (c : ℝ) (h : IsSSMSolution A B C u x y) :
    IsSSMSolution A B C (c • u) (c • x) (c • y) := fun t ↦ by
  refine ⟨((h.hasDerivAt t).const_smul c).congr_deriv ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, Matrix.mulVec_smul]
  · simp [h.output_eq t, dotProduct_smul, smul_eq_mul]
end SolutionAccessors

/-- Continuous-time impulse response `K(t) = C ⬝ᵥ (exp (t • A) *ᵥ B)` for `(A, B, C)`. -/
noncomputable def ssmKernel {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ)
    (t : ℝ) : ℝ := dotProduct C ((NormedSpace.exp (t • A)).mulVec B)
/-- Function-level unfolding of `MobileSensing.ssmKernel`. -/
theorem ssmKernel_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ) :
    ssmKernel A B C = fun t ↦ dotProduct C ((NormedSpace.exp (t • A)).mulVec B) := rfl
/-- Pointwise evaluation of `MobileSensing.ssmKernel`. -/
@[simp, grind =]
theorem ssmKernel_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ) (t : ℝ) :
    ssmKernel A B C t = dotProduct C ((NormedSpace.exp (t • A)).mulVec B) := rfl
/-- At `t = 0`, the impulse response evaluates to `C ⬝ᵥ B`. -/
theorem ssmKernel_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ) :
    ssmKernel A B C 0 = dotProduct C B := by simp [ssmKernel_apply]

private lemma continuous_exp_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- Global continuity of `MobileSensing.ssmKernel A B C`. -/
theorem continuous_ssmKernel {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ) :
    Continuous (ssmKernel A B C) := by
  rw [ssmKernel_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul <|
    continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_exp_smul A).matrix_elem i j).mul continuous_const

/-- For a diagonal matrix `Matrix.diagonal d`, `ssmKernel` is `∑ n, C n * B n * exp (t * d n)`. -/
theorem ssmKernel_diagonal {N : ℕ} (d B C : Fin N → ℝ) (t : ℝ) :
    ssmKernel (Matrix.diagonal d) B C t = ∑ n : Fin N, C n * B n * Real.exp (t * d n) := by
  rw [ssmKernel_apply, ← Matrix.diagonal_smul, Matrix.exp_diagonal, dotProduct]
  simp only [Matrix.mulVec_diagonal, Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Zero-initial-state convolution state `t ↦ ∫ τ in 0..t, exp ((t - τ) • A) *ᵥ (u τ • B)`. -/
noncomputable def ssmState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ)
    (u : ℝ → ℝ) (t : ℝ) : Fin N → ℝ :=
  ∫ τ in (0 : ℝ)..t, (NormedSpace.exp ((t - τ) • A)).mulVec (u τ • B)
/-- Function-level unfolding of `MobileSensing.ssmState`. -/
theorem ssmState_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) (u : ℝ → ℝ) :
    ssmState A B u = fun t ↦ ∫ τ in (0 : ℝ)..t, (NormedSpace.exp ((t - τ) • A)).mulVec (u τ • B) :=
  rfl
/-- Pointwise evaluation of `MobileSensing.ssmState`. -/
@[simp, grind =]
theorem ssmState_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ)
    (u : ℝ → ℝ) (t : ℝ) :
    ssmState A B u t = ∫ τ in (0 : ℝ)..t, (NormedSpace.exp ((t - τ) • A)).mulVec (u τ • B) := rfl
/-- At `t = 0`, the convolution state vanishes. -/
theorem ssmState_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) (u : ℝ → ℝ) :
    ssmState A B u 0 = 0 := by simp [ssmState_apply]

/-- Convolution output `t ↦ ∫ τ in 0..t, ssmKernel A B C (t - τ) * u τ`. -/
noncomputable def ssmOutput {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, ssmKernel A B C (t - τ) * u τ
/-- Function-level unfolding of `MobileSensing.ssmOutput`. -/
theorem ssmOutput_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ) (u : ℝ → ℝ) :
    ssmOutput A B C u = fun t ↦ ∫ τ in (0 : ℝ)..t, ssmKernel A B C (t - τ) * u τ := rfl
/-- Pointwise evaluation of `MobileSensing.ssmOutput`. -/
@[simp, grind =]
theorem ssmOutput_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ)
    (u : ℝ → ℝ) (t : ℝ) :
    ssmOutput A B C u t = ∫ τ in (0 : ℝ)..t, ssmKernel A B C (t - τ) * u τ := rfl
/-- At `t = 0`, the convolution output vanishes. -/
theorem ssmOutput_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B C : Fin N → ℝ)
    (u : ℝ → ℝ) : ssmOutput A B C u 0 = 0 := by simp [ssmOutput_apply]

private lemma continuous_exp_smul_mulVec {N : ℕ} (M : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hM : Continuous M) {v : ℝ → Fin N → ℝ} (hv : Continuous v) :
    Continuous (fun τ : ℝ ↦ (M τ).mulVec (v τ)) :=
  continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (hM.matrix_elem i j).mul ((continuous_apply j).comp hv)

private noncomputable def mulVecCLM {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := (Matrix.toLin' M).toContinuousLinearMap

private noncomputable def dotProductCLM {N : ℕ} (C : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ℝ where
  toFun v := dotProduct C v
  map_add' := dotProduct_add C
  map_smul' r x := dotProduct_smul r C x
  cont := continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma exp_add_smul_matrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  open scoped Matrix.Norms.Operator in
  rw [add_smul]; exact Matrix.exp_add_of_commute (s • A) (t • A)
    (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_mulVec_exp_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ)
    (v : Fin N → ℝ) :
    (NormedSpace.exp (s • A)).mulVec ((NormedSpace.exp (t • A)).mulVec v) =
      (NormedSpace.exp ((s + t) • A)).mulVec v := by
  rw [Matrix.mulVec_mulVec, ← exp_add_smul_matrix]

private lemma hasDerivAt_exp_smul_entry {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  open scoped Matrix.Norms.Operator in
  let e : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_id.matrix_elem i j }
  exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

private lemma hasDerivAt_exp_smul_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {v : ℝ → Fin N → ℝ} {v' : Fin N → ℝ} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)).mulVec (v s))
      ((NormedSpace.exp (t • A) * A).mulVec (v t) + (NormedSpace.exp (t • A)).mulVec v') t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_exp_smul_entry A t i j).mul ((hasDerivAt_pi.mp hv) j)
  simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_exp_neg_smul_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {x f : ℝ → Fin N → ℝ} {t : ℝ} (hx : HasDerivAt x (A.mulVec (x t) + f t) t) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((-s) • A)).mulVec (x s))
      ((NormedSpace.exp ((-t) • A)).mulVec (f t)) t := by
  have h_entry : ∀ i j : Fin N, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) i j)
      (-((NormedSpace.exp ((-t) • A) * A) i j)) t := fun i j ↦ by
    simpa [Function.comp_def, mul_neg, mul_one] using
      (hasDerivAt_exp_smul_entry A (-t) i j).comp t (hasDerivAt_neg t)
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (h_entry i j).mul ((hasDerivAt_pi.mp hx) j)).congr_deriv ?_
  have hcoord : (∑ j : Fin N, (-((NormedSpace.exp ((-t) • A) * A) i j) * x t j +
      NormedSpace.exp ((-t) • A) i j * (A.mulVec (x t) + f t) j)) =
      ((-(NormedSpace.exp ((-t) • A) * A)).mulVec (x t) +
        (NormedSpace.exp ((-t) • A)).mulVec (A.mulVec (x t) + f t)) i := by
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  rw [hcoord, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]; simp

/-- For continuous `u`, `ssmOutput A B C u t = C ⬝ᵥ ssmState A B u t`. -/
theorem ssmOutput_eq_dotProduct_ssmState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B C : Fin N → ℝ) {u : ℝ → ℝ} (hu : Continuous u) (t : ℝ) :
    ssmOutput A B C u t = dotProduct C (ssmState A B u t) := by
  have hcont : Continuous fun τ : ℝ ↦ (NormedSpace.exp ((t - τ) • A)).mulVec (u τ • B) :=
    continuous_exp_smul_mulVec (fun τ ↦ NormedSpace.exp ((t - τ) • A))
      ((continuous_exp_smul A).comp (continuous_const.sub continuous_id)) (hu.smul continuous_const)
  have hcomm := (dotProductCLM C).intervalIntegral_comp_comm (μ := volume)
    (hcont.intervalIntegrable 0 t)
  change (∫ τ in (0 : ℝ)..t, dotProduct C ((NormedSpace.exp ((t - τ) • A)).mulVec (u τ • B))) =
    dotProduct C (∫ τ in (0 : ℝ)..t, (NormedSpace.exp ((t - τ) • A)).mulVec (u τ • B)) at hcomm
  rw [ssmState_apply, ← hcomm, ssmOutput_apply]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ssmKernel_apply, mul_comm]

/-- **Uniqueness of SSM solutions**: two solutions of `IsSSMSolution A B C u` agreeing at `0`
agree everywhere on `ℝ`. -/
theorem IsSSMSolution.unique_of_init {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
    {u : ℝ → ℝ} {x₁ x₂ : ℝ → Fin N → ℝ} {y₁ y₂ : ℝ → ℝ}
    (h₁ : IsSSMSolution A B C u x₁ y₁) (h₂ : IsSSMSolution A B C u x₂ y₂)
    (hinit : x₁ 0 = x₂ 0) : (∀ t : ℝ, x₁ t = x₂ t) ∧ (∀ t : ℝ, y₁ t = y₂ t) := by
  let e : ℝ → Fin N → ℝ := x₁ - x₂
  have he_deriv : ∀ t : ℝ, HasDerivAt e (A.mulVec (e t) + (0 : ℝ → Fin N → ℝ) t) t := fun t ↦ by
    refine ((h₁.hasDerivAt t).sub (h₂.hasDerivAt t)).congr_deriv ?_
    simp only [e, Pi.sub_apply, Matrix.mulVec_sub, Pi.zero_apply, add_zero]; abel
  let z : ℝ → Fin N → ℝ := fun s ↦ (NormedSpace.exp ((-s) • A)).mulVec (e s)
  have hz_deriv : ∀ s : ℝ, HasDerivAt z 0 s := fun s ↦ by
    simpa [z] using hasDerivAt_exp_neg_smul_mulVec A (he_deriv s)
  have hz_const : ∀ t : ℝ, z t = z 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hz_deriv s).differentiableAt)
      (fun s ↦ (hz_deriv s).deriv) t 0
  have hx : ∀ t : ℝ, x₁ t = x₂ t := fun t ↦ by
    have hz0 : z 0 = 0 := by simp [z, e, hinit]
    have hmul := congrArg (fun v ↦ (NormedSpace.exp (t • A)).mulVec v) ((hz_const t).trans hz0)
    rw [exp_smul_mulVec_exp_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact sub_eq_zero.mp hmul
  exact ⟨hx, fun t ↦ by rw [h₁.output_eq t, h₂.output_eq t, hx t]⟩

/-- **General variation-of-constants formula**: for continuous `u`, every `IsSSMSolution` satisfies
`x t = (exp (t • A)).mulVec (x 0) + ssmState A B u t` for all `t : ℝ`. -/
theorem IsSSMSolution.eq_variationOfConstants {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B C : Fin N → ℝ} {u : ℝ → ℝ} (hu : Continuous u) {x : ℝ → Fin N → ℝ} {y : ℝ → ℝ}
    (hx : IsSSMSolution A B C u x y) (t : ℝ) :
    x t = (NormedSpace.exp (t • A)).mulVec (x 0) + ssmState A B u t := by
  let z : ℝ → Fin N → ℝ := fun s ↦ (NormedSpace.exp ((-s) • A)).mulVec (x s)
  let g : ℝ → Fin N → ℝ := fun s ↦ (NormedSpace.exp ((-s) • A)).mulVec (u s • B)
  have hg_cont : Continuous g :=
    continuous_exp_smul_mulVec (fun s ↦ NormedSpace.exp ((-s) • A))
      ((continuous_exp_smul A).comp continuous_neg) (hu.smul continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_neg_smul_mulVec A (f := fun r ↦ u r • B) (hx.hasDerivAt s))
    (hg_cont.intervalIntegrable 0 t)
  have hzt : z t = x 0 + ∫ τ in (0 : ℝ)..t, g τ := by
    rw [← show z 0 = x 0 by simp [z], hftc]; abel
  have hmul := congrArg (mulVecCLM (NormedSpace.exp (t • A))) hzt
  have hlhs : mulVecCLM (NormedSpace.exp (t • A)) (z t) = x t := by
    change (NormedSpace.exp (t • A)).mulVec ((NormedSpace.exp ((-t) • A)).mulVec (x t)) = x t
    rw [exp_smul_mulVec_exp_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mulVec]
  have hcomm := (mulVecCLM (NormedSpace.exp (t • A))).intervalIntegral_comp_comm (μ := volume)
    (hg_cont.intervalIntegrable 0 t)
  change (∫ τ in (0 : ℝ)..t, (NormedSpace.exp (t • A)).mulVec (g τ)) =
    mulVecCLM (NormedSpace.exp (t • A)) (∫ τ in (0 : ℝ)..t, g τ) at hcomm
  rw [hlhs, map_add, show mulVecCLM (NormedSpace.exp (t • A)) (x 0) =
    (NormedSpace.exp (t • A)).mulVec (x 0) from rfl, ← hcomm] at hmul
  rw [hmul, ssmState_apply]; congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change (NormedSpace.exp (t • A)).mulVec ((NormedSpace.exp ((-τ) • A)).mulVec (u τ • B)) = _
  rw [exp_smul_mulVec_exp_smul, ← sub_eq_add_neg]

/-- **Convolution state formula (zero initial state)**: if `u` is continuous and `x 0 = 0`, then
`x t = ∫ τ in 0..t, exp ((t - τ) • A) *ᵥ (u τ • B)` for all `t : ℝ`. -/
theorem IsSSMSolution.eq_ssmState_of_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B C : Fin N → ℝ} {u : ℝ → ℝ} (hu : Continuous u) {x : ℝ → Fin N → ℝ} {y : ℝ → ℝ}
    (hx : IsSSMSolution A B C u x y) (hx0 : x 0 = 0) (t : ℝ) :
    x t = ∫ τ in (0 : ℝ)..t, (NormedSpace.exp ((t - τ) • A)).mulVec (u τ • B) := by
  rw [hx.eq_variationOfConstants hu t, hx0, Matrix.mulVec_zero, zero_add, ssmState_apply]

/-- **Convolution output formula (zero initial state)**: if `u` is continuous and `x 0 = 0`, then
`y t = ∫ τ in 0..t, ssmKernel A B C (t - τ) * u τ` for all `t : ℝ`. -/
theorem IsSSMSolution.eq_ssmOutput_of_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {B C : Fin N → ℝ} {u : ℝ → ℝ} (hu : Continuous u) {x : ℝ → Fin N → ℝ} {y : ℝ → ℝ}
    (hx : IsSSMSolution A B C u x y) (hx0 : x 0 = 0) (t : ℝ) :
    y t = ∫ τ in (0 : ℝ)..t, ssmKernel A B C (t - τ) * u τ := by
  rw [hx.output_eq t, ← ssmOutput_apply, ssmOutput_eq_dotProduct_ssmState A B C hu t,
    ssmState_apply, ← hx.eq_ssmState_of_zero hu hx0 t]

/-- **Converse SSM synthesis**: for continuous `u`, `(ssmState A B u, ssmOutput A B C u)`
satisfies `IsSSMSolution A B C u` with zero initial state. -/
theorem isSSMSolution_ssmState_ssmOutput {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B C : Fin N → ℝ) {u : ℝ → ℝ} (hu : Continuous u) :
    IsSSMSolution A B C u (ssmState A B u) (ssmOutput A B C u) ∧ ssmState A B u 0 = 0 := by
  refine ⟨fun t ↦ ⟨?_, ssmOutput_eq_dotProduct_ssmState A B C hu t⟩, ssmState_zero A B u⟩
  let g : ℝ → Fin N → ℝ := fun τ ↦ (NormedSpace.exp ((-τ) • A)).mulVec (u τ • B)
  let w : ℝ → Fin N → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
  have hg_cont : Continuous g :=
    continuous_exp_smul_mulVec (fun τ ↦ NormedSpace.exp ((-τ) • A))
      ((continuous_exp_smul A).comp continuous_neg) (hu.smul continuous_const)
  have hw_deriv : HasDerivAt w (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hfactor : ∀ s : ℝ, ssmState A B u s = (NormedSpace.exp (s • A)).mulVec (w s) := fun s ↦ by
    have hcomm := (mulVecCLM (NormedSpace.exp (s • A))).intervalIntegral_comp_comm (μ := volume)
      (hg_cont.intervalIntegrable 0 s)
    change (∫ τ in (0 : ℝ)..s, (NormedSpace.exp (s • A)).mulVec (g τ)) =
      (NormedSpace.exp (s • A)).mulVec (w s) at hcomm
    rw [ssmState_apply, ← hcomm]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change _ = (NormedSpace.exp (s • A)).mulVec ((NormedSpace.exp ((-τ) • A)).mulVec (u τ • B))
    rw [exp_smul_mulVec_exp_smul, ← sub_eq_add_neg]
  refine (hasDerivAt_exp_smul_mulVec A hw_deriv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hfactor) |>.congr_deriv ?_
  have hcomm : NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) := by
    open scoped Matrix.Norms.Operator in exact (Commute.refl A).smul_left t |>.exp_left.eq
  rw [hcomm, ← Matrix.mulVec_mulVec, ← hfactor t]
  change A.mulVec (ssmState A B u t) +
    (NormedSpace.exp (t • A)).mulVec ((NormedSpace.exp ((-t) • A)).mulVec (u t • B)) = _
  rw [exp_smul_mulVec_exp_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- **Equivalence between the ODE and convolution forms** of the continuous-time 1D LTI SSM
with zero initial state for any continuous input `u`. -/
theorem isSSMSolution_and_zero_iff_eq_ssmState_ssmOutput {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B C : Fin N → ℝ) {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ → Fin N → ℝ) (y : ℝ → ℝ) :
    (IsSSMSolution A B C u x y ∧ x 0 = 0) ↔ (x = ssmState A B u ∧ y = ssmOutput A B C u) := by
  constructor
  · rintro ⟨hsol, hx0⟩
    exact ⟨funext fun t ↦ (hsol.eq_ssmState_of_zero hu hx0 t).trans (ssmState_apply A B u t).symm,
      funext fun t ↦ (hsol.eq_ssmOutput_of_zero hu hx0 t).trans (ssmOutput_apply A B C u t).symm⟩
  · rintro ⟨rfl, rfl⟩; exact isSSMSolution_ssmState_ssmOutput A B C hu

end StateSpaceModel

/-! ### 2. HiPPO-LegS Transition Matrix, NPLR Decomposition, and Spectrum -/

section HiPPOLegS

/-- The `N × N` HiPPO-LegS state transition matrix with entries `-(√(2n + 1) * √(2k + 1))` for
`k < n`, `-(n + 1)` for `n = k`, and `0` for `n < k`. -/
noncomputable def hippoLegSMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n k ↦ -(if k < n then Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)
    else if n = k then (n : ℝ) + 1 else 0)
/-- Definitional unfolding of `MobileSensing.hippoLegSMatrix`. -/
theorem hippoLegSMatrix_def (N : ℕ) :
    hippoLegSMatrix N = Matrix.of fun (n k : Fin N) ↦
      -(if k < n then Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)
        else if n = k then (n : ℝ) + 1 else 0) := rfl
/-- Entrywise formula for `MobileSensing.hippoLegSMatrix`. -/
@[simp, grind =]
theorem hippoLegSMatrix_apply (N : ℕ) (n k : Fin N) :
    hippoLegSMatrix N n k =
      -(if k < n then Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)
        else if n = k then (n : ℝ) + 1 else 0) := rfl
/-- Strict upper-triangular entries of `MobileSensing.hippoLegSMatrix` vanish. -/
theorem hippoLegSMatrix_strictUpper_eq_zero {N : ℕ} {n k : Fin N} (h : n < k) :
    hippoLegSMatrix N n k = 0 := by simp [hippoLegSMatrix_apply, lt_asymm h, h.ne]
/-- Diagonal entries of `MobileSensing.hippoLegSMatrix` equal `-(n + 1)`. -/
theorem hippoLegSMatrix_diag (N : ℕ) (n : Fin N) :
    hippoLegSMatrix N n n = -((n : ℝ) + 1) := by simp [hippoLegSMatrix_apply]
/-- Strict lower-triangular entries of `MobileSensing.hippoLegSMatrix`. -/
theorem hippoLegSMatrix_strictLower {N : ℕ} {n k : Fin N} (h : k < n) :
    hippoLegSMatrix N n k = -(Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) := by
  simp [hippoLegSMatrix_apply, h]
/-- `MobileSensing.hippoLegSMatrix N` is lower triangular. -/
theorem isLowerTriangular_hippoLegSMatrix (N : ℕ) :
    (hippoLegSMatrix N).IsLowerTriangular := fun _ _ h ↦
  hippoLegSMatrix_strictUpper_eq_zero (OrderDual.toDual_lt_toDual.mp h)

private lemma two_mul_sum_fin_succ (N : ℕ) : 2 * ∑ n : Fin N, ((n : ℕ) + 1) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [mul_add, ih]; ring

/-- Trace formula for `MobileSensing.hippoLegSMatrix`: `trace = -N(N + 1)/2`. -/
theorem trace_hippoLegSMatrix (N : ℕ) :
    (hippoLegSMatrix N).trace = -((N * (N + 1) : ℕ) : ℝ) / 2 := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, hippoLegSMatrix_diag, Finset.sum_neg_distrib]
  have hcast : (∑ n : Fin N, ((n : ℝ) + 1)) = ((∑ n : Fin N, ((n : ℕ) + 1) : ℕ) : ℝ) := by
    push_cast; rfl
  have h2 : (2 : ℝ) * ((∑ n : Fin N, ((n : ℕ) + 1) : ℕ) : ℝ) = ((N * (N + 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_sum_fin_succ N
  rw [hcast]; linarith

/-- Rank-one vector `P ∈ ℝ^N` with `P_n = √((2n + 1) / 2)` for the NPLR decomposition. -/
noncomputable def hippoRankOneVec (N : ℕ) (n : Fin N) : ℝ := Real.sqrt ((2 * (n : ℝ) + 1) / 2)
/-- Function-level unfolding of `MobileSensing.hippoRankOneVec`. -/
theorem hippoRankOneVec_def (N : ℕ) :
    hippoRankOneVec N = fun n : Fin N ↦ Real.sqrt ((2 * (n : ℝ) + 1) / 2) := rfl
/-- Pointwise evaluation of `MobileSensing.hippoRankOneVec`. -/
@[simp, grind =] theorem hippoRankOneVec_apply (N : ℕ) (n : Fin N) :
    hippoRankOneVec N n = Real.sqrt ((2 * (n : ℝ) + 1) / 2) := rfl

private lemma hippoRankOneVec_mul (N : ℕ) (n k : Fin N) :
    hippoRankOneVec N n * hippoRankOneVec N k =
      (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) / 2 := by
  rw [hippoRankOneVec_apply, hippoRankOneVec_apply,
    Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc Real.sqrt (2 * (n : ℝ) + 1) / Real.sqrt 2 * (Real.sqrt (2 * (k : ℝ) + 1) / Real.sqrt 2)
      = (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) /
          (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) / 2 := by rw [h2]

/-- Skew-symmetric matrix `S ∈ ℝ^{N × N}` in `A + P Pᵀ = -(1/2) I + S`. -/
noncomputable def hippoSkewPart (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n k ↦
    if k < n then -(Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) / 2
    else if n < k then (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) / 2 else 0
/-- Definitional unfolding of `MobileSensing.hippoSkewPart`. -/
theorem hippoSkewPart_def (N : ℕ) :
    hippoSkewPart N = Matrix.of fun (n k : Fin N) ↦
      if k < n then -(Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) / 2
      else if n < k then (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) / 2
      else 0 := rfl
/-- Entrywise evaluation of `MobileSensing.hippoSkewPart`. -/
@[simp, grind =] theorem hippoSkewPart_apply (N : ℕ) (n k : Fin N) :
    hippoSkewPart N n k =
      if k < n then -(Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) / 2
      else if n < k then (Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) / 2
      else 0 := rfl

/-- `MobileSensing.hippoSkewPart N` is skew-symmetric: `Sᵀ = -S`. -/
theorem hippoSkewPart_transpose (N : ℕ) : (hippoSkewPart N)ᵀ = -hippoSkewPart N := by
  ext n k; rw [Matrix.transpose_apply, Matrix.neg_apply, hippoSkewPart_apply, hippoSkewPart_apply]
  rcases lt_trichotomy n k with hnk | rfl | hkn
  · simp [hnk, lt_asymm hnk, mul_comm]; ring
  · simp
  · simp [hkn, lt_asymm hkn, mul_comm]; ring

/-- **NPLR decomposition (additive form)**: `A + P Pᵀ = -(1/2) I + S`. -/
theorem hippoLegSMatrix_add_vecMulVec_eq (N : ℕ) :
    hippoLegSMatrix N + Matrix.vecMulVec (hippoRankOneVec N) (hippoRankOneVec N) =
      -(1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) + hippoSkewPart N := by
  ext n k
  rw [Matrix.add_apply, Matrix.vecMulVec_apply, hippoRankOneVec_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, hippoSkewPart_apply]
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · rw [hippoLegSMatrix_strictLower hkn, Matrix.one_apply_ne hkn.ne']; simp [hkn]; ring
  · have hsq : Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1) = 2 * (k : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    rw [hippoLegSMatrix_diag, Matrix.one_apply_eq]; simp [hsq]; ring
  · rw [hippoLegSMatrix_strictUpper_eq_zero hnk, Matrix.one_apply_ne hnk.ne]
    simp [lt_asymm hnk, hnk]

/-- **NPLR decomposition**: `hippoLegSMatrix N = (-(1/2) I + S) - P Pᵀ`. -/
theorem hippoLegSMatrix_eq_nplr (N : ℕ) :
    hippoLegSMatrix N = (-(1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) + hippoSkewPart N) -
      Matrix.vecMulVec (hippoRankOneVec N) (hippoRankOneVec N) :=
  eq_sub_of_add_eq (hippoLegSMatrix_add_vecMulVec_eq N)

/-- The normal matrix `-(1/2) I + S` in the NPLR decomposition commutes with its transpose. -/
theorem hippoNormalPart_isNormal (N : ℕ) :
    let M : Matrix (Fin N) (Fin N) ℝ :=
      -(1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) + hippoSkewPart N
    Mᵀ * M = M * Mᵀ := by
  let c : ℝ := -(1 / 2 : ℝ)
  change (c • (1 : Matrix (Fin N) (Fin N) ℝ) + hippoSkewPart N)ᵀ *
      (c • (1 : Matrix (Fin N) (Fin N) ℝ) + hippoSkewPart N) =
    (c • (1 : Matrix (Fin N) (Fin N) ℝ) + hippoSkewPart N) *
      (c • (1 : Matrix (Fin N) (Fin N) ℝ) + hippoSkewPart N)ᵀ
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hippoSkewPart_transpose]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, smul_add, smul_neg]
  abel

/-- Exact determinant formula for the shifted HiPPO-LegS pencil `s I - A`. -/
theorem det_smul_one_sub_hippoLegSMatrix (N : ℕ) (s : ℝ) :
    (s • (1 : Matrix (Fin N) (Fin N) ℝ) - hippoLegSMatrix N).det =
      ∏ n : Fin N, (s + (n : ℝ) + 1) := by
  have hdiag : s • (1 : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal (fun _ ↦ s) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  have htri : (s • (1 : Matrix (Fin N) (Fin N) ℝ) - hippoLegSMatrix N).IsLowerTriangular := by
    rw [hdiag]; exact (Matrix.blockTriangular_diagonal _).sub (isLowerTriangular_hippoLegSMatrix N)
  rw [Matrix.det_of_isLowerTriangular _ htri]; refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    hippoLegSMatrix_diag]; ring

/-- Characteristic polynomial of `MobileSensing.hippoLegSMatrix N`. -/
theorem charpoly_hippoLegSMatrix (N : ℕ) :
    (hippoLegSMatrix N).charpoly = ∏ n : Fin N, (Polynomial.X + Polynomial.C ((n : ℝ) + 1)) := by
  rw [Matrix.charpoly, Matrix.det_of_isLowerTriangular _
    (isLowerTriangular_hippoLegSMatrix N).charmatrix]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    RingHom.mapMatrix_apply, Matrix.map_apply, hippoLegSMatrix_diag, map_neg, map_add,
    map_natCast, map_one]; ring

/-- The real eigenvalues of `hippoLegSMatrix N` are precisely `-(n + 1)` for `n : Fin N`. -/
theorem isRoot_charpoly_hippoLegSMatrix_iff (N : ℕ) (s : ℝ) :
    (hippoLegSMatrix N).charpoly.IsRoot s ↔ ∃ n : Fin N, s = -((n : ℝ) + 1) := by
  rw [charpoly_hippoLegSMatrix, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact exists_congr fun n ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every real eigenvalue of `hippoLegSMatrix N` is strictly negative. -/
theorem hippoLegSMatrix_eigenvalues_neg (N : ℕ) {s : ℝ}
    (hs : (s • (1 : Matrix (Fin N) (Fin N) ℝ) - hippoLegSMatrix N).det = 0) : s < 0 := by
  rw [det_smul_one_sub_hippoLegSMatrix, Finset.prod_eq_zero_iff] at hs
  obtain ⟨n, _, hn⟩ := hs; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Every complex root of `(hippoLegSMatrix N).charpoly` has strictly negative real part. -/
theorem hippoLegSMatrix_charpoly_complex_re_neg (N : ℕ) {z : ℂ}
    (hz : Polynomial.aeval z (hippoLegSMatrix N).charpoly = 0) : z.re < 0 := by
  rw [charpoly_hippoLegSMatrix, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨n, _, hn⟩ := hz
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
    Complex.ofReal_one] at hn
  have hz_eq : z = -(((n : ℝ) : ℂ) + 1) := by linear_combination hn
  rw [hz_eq, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
  linarith [Nat.cast_nonneg (α := ℝ) n]

end HiPPOLegS

/-! ### 3. DPLR Matrix Form and Multi-Channel S4 Parameter Count -/

section DPLRAndParamCount

/-- Complex Diagonal-Plus-Low-Rank (DPLR) matrix `diag(a) - p p*`. -/
def dplrMatrix {N : ℕ} (a p : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal a - Matrix.vecMulVec p (star p)
/-- Definitional unfolding of `MobileSensing.dplrMatrix`. -/
theorem dplrMatrix_def {N : ℕ} (a p : Fin N → ℂ) :
    dplrMatrix a p = Matrix.diagonal a - Matrix.vecMulVec p (star p) := rfl
/-- Entrywise evaluation of `MobileSensing.dplrMatrix`. -/
@[simp, grind =] theorem dplrMatrix_apply {N : ℕ} (a p : Fin N → ℂ) (i j : Fin N) :
    dplrMatrix a p i j = (if i = j then a i else 0) - p i * star (p j) := by
  simp [dplrMatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
/-- Conjugate transpose of a complex DPLR matrix conjugates the diagonal while fixing `p p*`. -/
theorem dplrMatrix_conjTranspose {N : ℕ} (a p : Fin N → ℂ) :
    (dplrMatrix a p)ᴴ = dplrMatrix (star a) p := by
  rw [dplrMatrix_def, Matrix.conjTranspose_sub, Matrix.diagonal_conjTranspose,
    Matrix.conjTranspose_vecMulVec, star_star, dplrMatrix_def]

/-- Real Diagonal-Plus-Low-Rank (DPLR) matrix `diag(a) - p pᵀ`. -/
def dplrMatrixReal {N : ℕ} (a p : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal a - Matrix.vecMulVec p p
/-- Definitional unfolding of `MobileSensing.dplrMatrixReal`. -/
theorem dplrMatrixReal_def {N : ℕ} (a p : Fin N → ℝ) :
    dplrMatrixReal a p = Matrix.diagonal a - Matrix.vecMulVec p p := rfl
/-- Entrywise evaluation of `MobileSensing.dplrMatrixReal`. -/
@[simp, grind =] theorem dplrMatrixReal_apply {N : ℕ} (a p : Fin N → ℝ) (i j : Fin N) :
    dplrMatrixReal a p i j = (if i = j then a i else 0) - p i * p j := by
  simp [dplrMatrixReal, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
/-- Every real DPLR matrix is symmetric. -/
theorem dplrMatrixReal_transpose {N : ℕ} (a p : Fin N → ℝ) :
    (dplrMatrixReal a p)ᵀ = dplrMatrixReal a p := by
  rw [dplrMatrixReal_def, Matrix.transpose_sub, Matrix.diagonal_transpose,
    Matrix.transpose_vecMulVec]
/-- Complexification of `dplrMatrixReal` via `algebraMap ℝ ℂ` coincides with `dplrMatrix`. -/
theorem dplrMatrixReal_map_ofReal {N : ℕ} (a p : Fin N → ℝ) :
    (dplrMatrixReal a p).map (algebraMap ℝ ℂ) =
      dplrMatrix (fun n ↦ (a n : ℂ)) (fun n ↦ (p n : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [dplrMatrixReal_apply, dplrMatrix_apply, h]

/-- For `N = 1`, `hippoSkewPart 1 = 0` and `hippoLegSMatrix 1` reduces to a real DPLR matrix. -/
theorem hippoLegSMatrix_one_eq_dplrMatrixReal :
    hippoLegSMatrix 1 = dplrMatrixReal (fun _ ↦ -(1 / 2 : ℝ)) (hippoRankOneVec 1) := by
  rw [hippoLegSMatrix_eq_nplr, dplrMatrixReal_def]
  congr 1; ext i j; fin_cases i; fin_cases j; simp [hippoSkewPart_apply]

/-- Parameter count of a multi-channel S4 layer with `C` output channels, `H` input features,
and state size `N`: `H` SSM blocks (`a, p, B ∈ ℝ^N`, `C ∈ ℝ^{C × N}`) plus `C * H → H` mixing. -/
def s4ParamCount (C H N : ℕ) : ℕ := H * (C * N + 3 * N) + C * H ^ 2
/-- Definitional unfolding of `MobileSensing.s4ParamCount`. -/
theorem s4ParamCount_def (C H N : ℕ) :
    s4ParamCount C H N = H * (C * N + 3 * N) + C * H ^ 2 := rfl
/-- Expanded polynomial form of `MobileSensing.s4ParamCount`. -/
theorem s4ParamCount_eq_expanded (C H N : ℕ) :
    s4ParamCount C H N = C * H * N + 3 * H * N + C * H ^ 2 := by rw [s4ParamCount_def]; ring
/-- Lower bound matching the leading terms `C * H * N + C * H ^ 2`. -/
theorem s4ParamCount_ge (C H N : ℕ) : C * H * N + C * H ^ 2 ≤ s4ParamCount C H N := by
  rw [s4ParamCount_eq_expanded]; omega
/-- Polynomial `O(C * H * N) + O(C * H^2)` upper bound for `s4ParamCount` when `1 ≤ C`. -/
theorem s4ParamCount_le_bigO {C H N : ℕ} (hC : 1 ≤ C) :
    s4ParamCount C H N ≤ 4 * (C * H * N) + C * H ^ 2 := by
  rw [s4ParamCount_eq_expanded]
  have h3 : 3 * H * N ≤ 3 * (C * H * N) := by
    calc 3 * H * N = 3 * (1 * H * N) := by ring
      _ ≤ 3 * (C * H * N) := by gcongr
  omega
/-- Big-O bound additionally accounting for `H` discretization steps and `H` mixing biases. -/
theorem s4ParamCount_with_step_and_bias_le {C H N : ℕ} (hC : 1 ≤ C) (hH : 1 ≤ H) (hN : 1 ≤ N) :
    s4ParamCount C H N + 2 * H ≤ 5 * (C * H * N) + 2 * (C * H ^ 2) := by
  have h1 := s4ParamCount_le_bigO (H := H) (N := N) hC
  have hHN : H ≤ C * H * N := by
    calc H = 1 * H * 1 := by ring
      _ ≤ C * H * N := by gcongr
  have hHH : H ≤ C * H ^ 2 := by
    calc H = 1 * (H * 1) := by ring
      _ ≤ C * (H * H) := by gcongr
      _ = C * H ^ 2 := by ring
  omega

end DPLRAndParamCount

/-! ### 4. Diagonal S4D Kernel, Vandermonde Matrix, and Initializations -/

section S4DModel

/-- Discrete-time 1D S4D convolution kernel at lag `k : ℕ`: `∑ n, C n * B n * (aBar n) ^ k`. -/
def s4dDiscreteKernel {N : ℕ} (aBar B C : Fin N → ℂ) (k : ℕ) : ℂ :=
  ∑ n : Fin N, C n * B n * (aBar n) ^ k
/-- Function-level unfolding of `MobileSensing.s4dDiscreteKernel`. -/
theorem s4dDiscreteKernel_def {N : ℕ} (aBar B C : Fin N → ℂ) :
    s4dDiscreteKernel aBar B C = fun k ↦ ∑ n : Fin N, C n * B n * (aBar n) ^ k := rfl
/-- Pointwise evaluation of `MobileSensing.s4dDiscreteKernel`. -/
@[simp, grind =] theorem s4dDiscreteKernel_apply {N : ℕ} (aBar B C : Fin N → ℂ) (k : ℕ) :
    s4dDiscreteKernel aBar B C k = ∑ n : Fin N, C n * B n * (aBar n) ^ k := rfl

/-- Multi-channel discrete-time S4D convolution kernel for output channel `i : Fin Cch`. -/
def s4dMultiChannelKernel {Cch N : ℕ} (aBar B : Fin N → ℂ)
    (C : Matrix (Fin Cch) (Fin N) ℂ) (i : Fin Cch) (k : ℕ) : ℂ :=
  s4dDiscreteKernel aBar B (C i) k
/-- Function-level unfolding of `MobileSensing.s4dMultiChannelKernel`. -/
theorem s4dMultiChannelKernel_def {Cch N : ℕ} (aBar B : Fin N → ℂ)
    (C : Matrix (Fin Cch) (Fin N) ℂ) :
    s4dMultiChannelKernel aBar B C = fun i k ↦ s4dDiscreteKernel aBar B (C i) k := rfl
/-- Pointwise evaluation of `MobileSensing.s4dMultiChannelKernel`. -/
@[simp, grind =] theorem s4dMultiChannelKernel_apply {Cch N : ℕ} (aBar B : Fin N → ℂ)
    (C : Matrix (Fin Cch) (Fin N) ℂ) (i : Fin Cch) (k : ℕ) :
    s4dMultiChannelKernel aBar B C i k = s4dDiscreteKernel aBar B (C i) k := rfl

/-- The discrete S4D kernel equals the state-space power product `C ⬝ᵥ (diag(aBar)^k *ᵥ B)`. -/
theorem s4dDiscreteKernel_eq_dotProduct_diagonal_pow {N : ℕ} (aBar B C : Fin N → ℂ) (k : ℕ) :
    s4dDiscreteKernel aBar B C k = dotProduct C (((Matrix.diagonal aBar) ^ k).mulVec B) := by
  rw [s4dDiscreteKernel_apply, Matrix.diagonal_pow, dotProduct]
  simp only [Matrix.mulVec_diagonal, Pi.pow_apply]; exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- The multi-channel discrete S4D kernel at channel `i` equals `((C * diag(aBar)^k) *ᵥ B) i`. -/
theorem s4dMultiChannelKernel_eq_mul_diagonal_pow {Cch N : ℕ} (aBar B : Fin N → ℂ)
    (C : Matrix (Fin Cch) (Fin N) ℂ) (i : Fin Cch) (k : ℕ) :
    s4dMultiChannelKernel aBar B C i k = ((C * (Matrix.diagonal aBar) ^ k).mulVec B) i := by
  rw [s4dMultiChannelKernel_apply, s4dDiscreteKernel_eq_dotProduct_diagonal_pow,
    ← Matrix.mulVec_mulVec]; rfl

/-- Rectangular `L × N` Vandermonde matrix `V_{kn} = (aBar n) ^ k`. -/
def s4dVandermonde {N : ℕ} (aBar : Fin N → ℂ) (L : ℕ) : Matrix (Fin L) (Fin N) ℂ :=
  Matrix.of fun k n ↦ (aBar n) ^ (k : ℕ)
/-- Definitional unfolding of `MobileSensing.s4dVandermonde`. -/
theorem s4dVandermonde_def {N : ℕ} (aBar : Fin N → ℂ) (L : ℕ) :
    s4dVandermonde aBar L = Matrix.of fun (k : Fin L) (n : Fin N) ↦ (aBar n) ^ (k : ℕ) := rfl
/-- Entrywise evaluation of `MobileSensing.s4dVandermonde`. -/
@[simp, grind =] theorem s4dVandermonde_apply {N : ℕ} (aBar : Fin N → ℂ) (L : ℕ) (k : Fin L)
    (n : Fin N) : s4dVandermonde aBar L k n = (aBar n) ^ (k : ℕ) := rfl

/-- Vandermonde matrix-vector representation of the discrete S4D kernel. -/
theorem s4dVandermonde_mulVec_eq_s4dDiscreteKernel {N : ℕ} (aBar B C : Fin N → ℂ) (L : ℕ)
    (k : Fin L) :
    (s4dVandermonde aBar L).mulVec (fun n ↦ C n * B n) k = s4dDiscreteKernel aBar B C k := by
  rw [Matrix.mulVec_apply_eq_sum, s4dDiscreteKernel_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [s4dVandermonde_apply, mul_comm]

/-- Vandermonde matrix-matrix representation of the multi-channel discrete S4D kernel. -/
theorem s4dVandermonde_mul_eq_s4dMultiChannelKernel {Cch N : ℕ} (aBar B : Fin N → ℂ)
    (C : Matrix (Fin Cch) (Fin N) ℂ) (L : ℕ) (k : Fin L) (i : Fin Cch) :
    ((s4dVandermonde aBar L) * Matrix.of (fun n j ↦ C j n * B n)) k i =
      s4dMultiChannelKernel aBar B C i k := by
  rw [Matrix.mul_apply, s4dMultiChannelKernel_apply, s4dDiscreteKernel_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [s4dVandermonde_apply, Matrix.of_apply, mul_comm]

/-- At length `L = N`, `s4dVandermonde aBar N` equals `(Matrix.vandermonde aBar)ᵀ`. -/
theorem s4dVandermonde_self_eq_transpose_vandermonde {N : ℕ} (aBar : Fin N → ℂ) :
    s4dVandermonde aBar N = (Matrix.vandermonde aBar)ᵀ := by
  ext k n; simp [s4dVandermonde_apply, Matrix.vandermonde_apply]

/-- `s4dVandermonde aBar N` has nonzero determinant iff `aBar` is injective. -/
theorem det_s4dVandermonde_ne_zero_iff {N : ℕ} (aBar : Fin N → ℂ) :
    (s4dVandermonde aBar N).det ≠ 0 ↔ Function.Injective aBar := by
  rw [s4dVandermonde_self_eq_transpose_vandermonde, Matrix.det_transpose,
    Matrix.det_vandermonde_ne_zero_iff]

/-- **Hadamard-product sufficiency**: fixing `B = 1` and absorbing `B ∘ C` into `C` preserves
`s4dDiscreteKernel`. -/
theorem s4dDiscreteKernel_eq_one_left {N : ℕ} (aBar B C : Fin N → ℂ) :
    s4dDiscreteKernel aBar B C = s4dDiscreteKernel aBar (1 : Fin N → ℂ) (fun n ↦ B n * C n) := by
  funext k; simp only [s4dDiscreteKernel_apply, Pi.one_apply, mul_one]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm (B n) (C n)]

/-- **Hadamard-product congruence (1D)**: matching `B ∘ C` yields identical discrete kernels. -/
theorem s4dDiscreteKernel_congr {N : ℕ} (aBar : Fin N → ℂ) {B₁ C₁ B₂ C₂ : Fin N → ℂ}
    (h : ∀ n : Fin N, B₁ n * C₁ n = B₂ n * C₂ n) :
    s4dDiscreteKernel aBar B₁ C₁ = s4dDiscreteKernel aBar B₂ C₂ := by
  rw [s4dDiscreteKernel_eq_one_left aBar B₁ C₁, s4dDiscreteKernel_eq_one_left aBar B₂ C₂]
  funext k; simp only [s4dDiscreteKernel_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]

/-- **Hadamard-product congruence (multi-channel)**: matching channel-wise `B ∘ C_i` yields
identical multi-channel discrete kernels. -/
theorem s4dMultiChannelKernel_congr {Cch N : ℕ} (aBar : Fin N → ℂ) {B₁ B₂ : Fin N → ℂ}
    {C₁ C₂ : Matrix (Fin Cch) (Fin N) ℂ}
    (h : ∀ (i : Fin Cch) (n : Fin N), B₁ n * C₁ i n = B₂ n * C₂ i n) :
    s4dMultiChannelKernel aBar B₁ C₁ = s4dMultiChannelKernel aBar B₂ C₂ := by
  funext i k; exact congrFun (s4dDiscreteKernel_congr aBar (h i)) k

/-- **Vandermonde identifiability converse**: for injective `aBar`, agreement on lags `0..N-1`
forces agreement of the Hadamard products `B ∘ C`. -/
theorem hadamard_eq_of_s4dDiscreteKernel_eq {N : ℕ} {aBar : Fin N → ℂ}
    (ha : Function.Injective aBar) {B₁ C₁ B₂ C₂ : Fin N → ℂ}
    (hk : ∀ k : Fin N, s4dDiscreteKernel aBar B₁ C₁ k = s4dDiscreteKernel aBar B₂ C₂ k) :
    ∀ n : Fin N, B₁ n * C₁ n = B₂ n * C₂ n := by
  have hmul : (s4dVandermonde aBar N).mulVec (fun n ↦ C₁ n * B₁ n - C₂ n * B₂ n) = 0 := by
    ext k; rw [Pi.zero_apply, Matrix.mulVec_apply_eq_sum]
    calc ∑ n : Fin N, s4dVandermonde aBar N k n * (C₁ n * B₁ n - C₂ n * B₂ n)
        = (∑ n : Fin N, s4dVandermonde aBar N k n * (C₁ n * B₁ n)) -
            ∑ n : Fin N, s4dVandermonde aBar N k n * (C₂ n * B₂ n) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
      _ = s4dDiscreteKernel aBar B₁ C₁ k - s4dDiscreteKernel aBar B₂ C₂ k := by
          simp only [← Matrix.mulVec_apply_eq_sum, s4dVandermonde_mulVec_eq_s4dDiscreteKernel]
      _ = 0 := sub_eq_zero.mpr (hk k)
  have hv := Matrix.eq_zero_of_mulVec_eq_zero ((det_s4dVandermonde_ne_zero_iff aBar).mpr ha) hmul
  intro n; have hn := sub_eq_zero.mp (congrFun hv n)
  calc B₁ n * C₁ n = C₁ n * B₁ n := mul_comm _ _
    _ = C₂ n * B₂ n := hn
    _ = B₂ n * C₂ n := mul_comm _ _

private lemma re_ofReal_add_I_mul (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma im_ofReal_add_I_mul (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

/-- S4D-Inv diagonal state initialization: `a_n = -1/2 + i (N / π) (N / (2n + 1) - 1)`. -/
noncomputable def s4dInvDiag (N : ℕ) (n : Fin N) : ℂ :=
  (-1 / 2 : ℂ) + Complex.I * ((N : ℂ) / Real.pi) * ((N : ℂ) / (2 * (n : ℕ) + 1) - 1)
/-- Function-level unfolding of `MobileSensing.s4dInvDiag`. -/
theorem s4dInvDiag_def (N : ℕ) :
    s4dInvDiag N = fun n : Fin N ↦
      (-1 / 2 : ℂ) + Complex.I * ((N : ℂ) / Real.pi) * ((N : ℂ) / (2 * (n : ℕ) + 1) - 1) := rfl
/-- Pointwise evaluation of `MobileSensing.s4dInvDiag`. -/
@[simp, grind =] theorem s4dInvDiag_apply (N : ℕ) (n : Fin N) :
    s4dInvDiag N n =
      (-1 / 2 : ℂ) + Complex.I * ((N : ℂ) / Real.pi) * ((N : ℂ) / (2 * (n : ℕ) + 1) - 1) := rfl
private lemma s4dInvDiag_eq_ofReal (N : ℕ) (n : Fin N) :
    s4dInvDiag N n = ((-1 / 2 : ℝ) : ℂ) +
      Complex.I * (((N : ℝ) / Real.pi * ((N : ℝ) / (2 * (n : ℝ) + 1) - 1) : ℝ) : ℂ) := by
  rw [s4dInvDiag_apply]; push_cast; ring
/-- Real part of `s4dInvDiag N n` is identically `-1 / 2`. -/
theorem s4dInvDiag_re (N : ℕ) (n : Fin N) : (s4dInvDiag N n).re = -1 / 2 := by
  rw [s4dInvDiag_eq_ofReal, re_ofReal_add_I_mul]
/-- Every S4D-Inv diagonal eigenvalue has strictly negative real part. -/
theorem s4dInvDiag_re_neg (N : ℕ) (n : Fin N) : (s4dInvDiag N n).re < 0 := by
  rw [s4dInvDiag_re]; norm_num
/-- Imaginary part of `s4dInvDiag N n`. -/
theorem s4dInvDiag_im (N : ℕ) (n : Fin N) :
    (s4dInvDiag N n).im = (N : ℝ) / Real.pi * ((N : ℝ) / (2 * (n : ℝ) + 1) - 1) := by
  rw [s4dInvDiag_eq_ofReal, im_ofReal_add_I_mul]
/-- The imaginary parts of `s4dInvDiag N` are strictly decreasing in the mode index. -/
theorem strictAnti_s4dInvDiag_im (N : ℕ) :
    StrictAnti (fun n : Fin N ↦ (s4dInvDiag N n).im) := by
  intro m n hmn; dsimp only; rw [s4dInvDiag_im, s4dInvDiag_im]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le n.1) n.isLt)
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hmn_real : 2 * (m : ℝ) + 1 < 2 * (n : ℝ) + 1 := by linarith [Nat.cast_lt (α := ℝ).mpr hmn]
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_right (div_lt_div_of_pos_left hNpos hm_pos hmn_real) 1) (div_pos hNpos Real.pi_pos)
/-- `s4dInvDiag N` is injective. -/
theorem s4dInvDiag_injective (N : ℕ) : Function.Injective (s4dInvDiag N) := fun _ _ h ↦
  (strictAnti_s4dInvDiag_im N).injective (congrArg Complex.im h)
/-- The square Vandermonde matrix of `s4dInvDiag N` is always nonsingular. -/
theorem det_s4dVandermonde_s4dInvDiag_ne_zero (N : ℕ) :
    (s4dVandermonde (s4dInvDiag N) N).det ≠ 0 :=
  (det_s4dVandermonde_ne_zero_iff (s4dInvDiag N)).mpr (s4dInvDiag_injective N)

/-- S4D-Lin diagonal state initialization: `a_n = -1/2 + i π n`. -/
noncomputable def s4dLinDiag (N : ℕ) (n : Fin N) : ℂ :=
  (-1 / 2 : ℂ) + Complex.I * Real.pi * (n : ℕ)
/-- Function-level unfolding of `MobileSensing.s4dLinDiag`. -/
theorem s4dLinDiag_def (N : ℕ) :
    s4dLinDiag N = fun n : Fin N ↦ (-1 / 2 : ℂ) + Complex.I * Real.pi * (n : ℕ) := rfl
/-- Pointwise evaluation of `MobileSensing.s4dLinDiag`. -/
@[simp, grind =] theorem s4dLinDiag_apply (N : ℕ) (n : Fin N) :
    s4dLinDiag N n = (-1 / 2 : ℂ) + Complex.I * Real.pi * (n : ℕ) := rfl
private lemma s4dLinDiag_eq_ofReal (N : ℕ) (n : Fin N) :
    s4dLinDiag N n = ((-1 / 2 : ℝ) : ℂ) + Complex.I * ((Real.pi * (n : ℝ) : ℝ) : ℂ) := by
  rw [s4dLinDiag_apply]; push_cast; ring
/-- Real part of `s4dLinDiag N n` is identically `-1 / 2`. -/
theorem s4dLinDiag_re (N : ℕ) (n : Fin N) : (s4dLinDiag N n).re = -1 / 2 := by
  rw [s4dLinDiag_eq_ofReal, re_ofReal_add_I_mul]
/-- Every S4D-Lin diagonal eigenvalue has strictly negative real part. -/
theorem s4dLinDiag_re_neg (N : ℕ) (n : Fin N) : (s4dLinDiag N n).re < 0 := by
  rw [s4dLinDiag_re]; norm_num
/-- Imaginary part of `s4dLinDiag N n` equals `π * n`. -/
theorem s4dLinDiag_im (N : ℕ) (n : Fin N) : (s4dLinDiag N n).im = Real.pi * (n : ℝ) := by
  rw [s4dLinDiag_eq_ofReal, im_ofReal_add_I_mul]
/-- The imaginary parts of `s4dLinDiag N` are strictly increasing in the mode index. -/
theorem strictMono_s4dLinDiag_im (N : ℕ) :
    StrictMono (fun n : Fin N ↦ (s4dLinDiag N n).im) := by
  intro m n hmn; dsimp only; rw [s4dLinDiag_im, s4dLinDiag_im]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hmn) Real.pi_pos
/-- Consecutive S4D-Lin modes have uniform imaginary spacing `π`. -/
theorem s4dLinDiag_im_step {N n : ℕ} (hn : n + 1 < N) :
    (s4dLinDiag N ⟨n + 1, hn⟩).im - (s4dLinDiag N ⟨n, Nat.lt_of_succ_lt hn⟩).im = Real.pi := by
  simp only [s4dLinDiag_im]; push_cast; ring
/-- `s4dLinDiag N` is injective. -/
theorem s4dLinDiag_injective (N : ℕ) : Function.Injective (s4dLinDiag N) := fun _ _ h ↦
  (strictMono_s4dLinDiag_im N).injective (congrArg Complex.im h)
/-- The square Vandermonde matrix of `s4dLinDiag N` is always nonsingular. -/
theorem det_s4dVandermonde_s4dLinDiag_ne_zero (N : ℕ) :
    (s4dVandermonde (s4dLinDiag N) N).det ≠ 0 :=
  (det_s4dVandermonde_ne_zero_iff (s4dLinDiag N)).mpr (s4dLinDiag_injective N)

end S4DModel

/-! ### 5. Nontrivial `N = 2` Concrete Witnesses -/

section ConcreteWitnesses

/-- Explicit `N = 2` HiPPO-LegS witness: entries, non-diagonality, trace `-3`, shifted
determinant `(s + 1)(s + 2)`, and NPLR decomposition check. -/
theorem hippoLegSMatrix_two_witness (s : ℝ) :
    hippoLegSMatrix 2 0 0 = -1 ∧ hippoLegSMatrix 2 0 1 = 0 ∧
      hippoLegSMatrix 2 1 0 = -Real.sqrt 3 ∧ hippoLegSMatrix 2 1 1 = -2 ∧
      hippoLegSMatrix 2 1 0 ≠ 0 ∧ (hippoLegSMatrix 2).trace = -3 ∧
      (s • (1 : Matrix (Fin 2) (Fin 2) ℝ) - hippoLegSMatrix 2).det = (s + 1) * (s + 2) ∧
      (hippoLegSMatrix 2 + Matrix.vecMulVec (hippoRankOneVec 2) (hippoRankOneVec 2)) 1 0 =
        -Real.sqrt 3 / 2 := by
  have h00 : hippoLegSMatrix 2 0 0 = -1 := by rw [hippoLegSMatrix_diag]; norm_num
  have h01 : hippoLegSMatrix 2 0 1 = 0 := hippoLegSMatrix_strictUpper_eq_zero (by decide)
  have h10 : hippoLegSMatrix 2 1 0 = -Real.sqrt 3 := by
    rw [hippoLegSMatrix_strictLower (by decide)]; norm_num
  have h11 : hippoLegSMatrix 2 1 1 = -2 := by rw [hippoLegSMatrix_diag]; norm_num
  have h10_ne : hippoLegSMatrix 2 1 0 ≠ 0 := by
    rw [h10]; exact neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have htr : (hippoLegSMatrix 2).trace = -3 := by rw [trace_hippoLegSMatrix]; norm_num
  have hdet : (s • (1 : Matrix (Fin 2) (Fin 2) ℝ) - hippoLegSMatrix 2).det = (s + 1) * (s + 2) := by
    rw [det_smul_one_sub_hippoLegSMatrix, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]; ring
  have hnplr :
      (hippoLegSMatrix 2 + Matrix.vecMulVec (hippoRankOneVec 2) (hippoRankOneVec 2)) 1 0 =
        -Real.sqrt 3 / 2 := by
    rw [hippoLegSMatrix_add_vecMulVec_eq]; simp [hippoSkewPart_apply]; norm_num
  exact ⟨h00, h01, h10, h11, h10_ne, htr, hdet, hnplr⟩

/-- Explicit `N = 2` continuous-time `IsSSMSolution` witness driven by `hippoLegSMatrix 2`,
verifying the ODE, zero initial state, nontrivial dynamics, and convolution output formula. -/
theorem exists_hippoLegS_two_ssm_witness :
    ∃ (x : ℝ → Fin 2 → ℝ) (y : ℝ → ℝ),
      IsSSMSolution (hippoLegSMatrix 2) ![1, 0] ![1, 1] (fun _ ↦ 1) x y ∧ x 0 = 0 ∧
        x 1 ≠ 0 ∧ ssmKernel (hippoLegSMatrix 2) ![1, 0] ![1, 1] 0 = 1 ∧
        ∀ t : ℝ, y t = ssmOutput (hippoLegSMatrix 2) ![1, 0] ![1, 1] (fun _ ↦ 1) t := by
  let x : ℝ → Fin 2 → ℝ := fun t ↦
    ![1 - Real.exp (-t), -Real.sqrt 3 * (1 / 2 - Real.exp (-t) + 1 / 2 * Real.exp (-2 * t))]
  let y : ℝ → ℝ := fun t ↦ dotProduct ![1, 1] (x t)
  have hw := hippoLegSMatrix_two_witness 0
  have hx0_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ x s 0) (Real.exp (-t)) t := fun t ↦ by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).fun_neg.exp)).congr_deriv ?_
    ring
  have hx1_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ x s 1) (-Real.sqrt 3 * (Real.exp (-t) - Real.exp (-2 * t))) t :=
    fun t ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
        simpa using ((hasDerivAt_id' t).const_mul (-2)).exp
      have hcomb := ((hasDerivAt_const t (1 / 2 : ℝ)).fun_sub
        ((hasDerivAt_id' t).fun_neg.exp)).fun_add (h2.const_mul (1 / 2))
      refine (hcomb.const_mul (-Real.sqrt 3)).congr_deriv ?_; ring
  have hsol : IsSSMSolution (hippoLegSMatrix 2) ![1, 0] ![1, 1] (fun _ ↦ 1) x y := fun t ↦ by
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, rfl⟩
    fin_cases i
    · change HasDerivAt (fun s ↦ x s 0)
        (((hippoLegSMatrix 2).mulVec (x t) + (1 : ℝ) • ![(1 : ℝ), 0]) 0) t
      refine (hx0_deriv t).congr_deriv ?_
      rw [Pi.add_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
        smul_eq_mul, mul_one, hw.1, hw.2.1, x]; ring
    · change HasDerivAt (fun s ↦ x s 1)
        (((hippoLegSMatrix 2).mulVec (x t) + (1 : ℝ) • ![(1 : ℝ), 0]) 1) t
      refine (hx1_deriv t).congr_deriv ?_
      rw [Pi.add_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
        smul_eq_mul, hw.2.2.1, hw.2.2.2.1, x]; ring
  have hx0 : x 0 = 0 := by ext i; fin_cases i <;> simp [x]; norm_num
  have hx1_ne : x 1 ≠ 0 := fun hzero ↦ by
    have hcoord := congrFun hzero 0
    simp only [x, Matrix.cons_val_zero, Pi.zero_apply, sub_eq_zero] at hcoord
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hk0 : ssmKernel (hippoLegSMatrix 2) ![1, 0] ![1, 1] 0 = 1 := by
    rw [ssmKernel_zero, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨x, y, hsol, hx0, hx1_ne, hk0, fun t ↦ hsol.eq_ssmOutput_of_zero continuous_const hx0 t⟩

/-- Concrete `N = 2` witness for S4D-Inv and S4D-Lin initializations, spacing, and Vandermonde
invertibility. -/
theorem s4d_two_witness :
    s4dLinDiag 2 0 ≠ s4dLinDiag 2 1 ∧
      (s4dLinDiag 2 1).im - (s4dLinDiag 2 0).im = Real.pi ∧
      s4dInvDiag 2 0 ≠ s4dInvDiag 2 1 ∧ (s4dInvDiag 2 0).re = -1 / 2 ∧
      (s4dVandermonde (s4dLinDiag 2) 2).det ≠ 0 ∧
      (s4dVandermonde (s4dInvDiag 2) 2).det ≠ 0 :=
  ⟨(s4dLinDiag_injective 2).ne (by decide), s4dLinDiag_im_step (N := 2) (n := 0) (by decide),
    (s4dInvDiag_injective 2).ne (by decide), s4dInvDiag_re 2 0,
    det_s4dVandermonde_s4dLinDiag_ne_zero 2, det_s4dVandermonde_s4dInvDiag_ne_zero 2⟩

end ConcreteWitnesses

end MobileSensing
