module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garazi Muguruza, Florian Speelman,
   "Port-Based State Preparation and Applications", arXiv:2402.18356,
   https://arxiv.org/abs/2402.18356, DOI: https://doi.org/10.22331/q-2024-12-18-1573. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quantum Channels, Fidelity, and Diamond Norm

Foundational definitions and properties from Section 2.1 of Garazi Muguruza and Florian Speelman,
*Port-Based State Preparation and Applications* (`arXiv:2402.18356`), built directly on
`CslibFrontier.Foundations.Quantum`, `TauCeti`, and `Mathlib`.

## Main definitions

* `Papers.arxiv_2402_18356.binaryEntropy`: base-2 binary entropy `h(p)`.
* `Papers.arxiv_2402_18356.UnitVec`: normalized pure-state vectors in `EuclideanSpace ℂ ι`.
* `Papers.arxiv_2402_18356.fidelity`: squared Uhlmann fidelity `F(ρ, σ) = (rootFidelity ρ σ)^2`.
* `Papers.arxiv_2402_18356.QuantumChannel`: completely positive trace-preserving (CPTP) maps.
* `Papers.arxiv_2402_18356.diamondNorm`: diamond norm `‖Φ‖_◇` of a linear superoperator.
* `Papers.arxiv_2402_18356.entanglementFidelity` (`def:entanglement_fid`): entanglement fidelity.
* `Papers.arxiv_2402_18356.worstCaseChannelFidelity` (`def:wc_fid`): worst-case channel fidelity.
* `Papers.arxiv_2402_18356.averageChannelFidelity` (`def:ac_fid`): Haar-average channel fidelity.

## Main results

* `Papers.arxiv_2402_18356.fidelity_pureState_left`: `F(|ψ⟩⟨ψ|, σ) = ⟨ψ|σ|ψ⟩`.
* `Papers.arxiv_2402_18356.fuchs_van_de_graaf_lower` / `fuchs_van_de_graaf_upper` (`eq:fvdg`).
* `Papers.arxiv_2402_18356.QuantumChannel.exists_kraus`: finite-dimensional Choi–Kraus theorem.
* `Papers.arxiv_2402_18356.QuantumChannel.traceDistance_le`: CPTP trace-distance data processing.
-/

public section

namespace Papers.arxiv_2402_18356

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Base-2 Binary Entropy -/

/-- The base-2 binary entropy function `h(p) = -p log₂ p - (1 - p) log₂ (1 - p)`,
normalized from `Real.binEntropy` by dividing by `Real.log 2`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- `h(0) = 0`. -/
@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

/-- `h(1) = 0`. -/
@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

/-- `h(1/2) = 1`. -/
@[simp] theorem binaryEntropy_half : binaryEntropy (2⁻¹ : ℝ) = 1 := by
  rw [binaryEntropy, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

/-- Symmetry of binary entropy: `h(1 - p) = h(p)`. -/
theorem binaryEntropy_one_sub (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  simp only [binaryEntropy, Real.binEntropy_one_sub]

/-- Nonnegativity of binary entropy on `[0, 1]`. -/
theorem binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binaryEntropy p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

/-- Binary entropy is at most `1`. -/
theorem binaryEntropy_le_one (p : ℝ) : binaryEntropy p ≤ 1 := by
  rw [binaryEntropy, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

/-- Binary entropy is strictly increasing on `[0, 1/2]`. -/
theorem binaryEntropy_strictMonoOn : StrictMonoOn binaryEntropy (Set.Icc 0 (2⁻¹ : ℝ)) := by
  intro a ha b hb hab
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn ha hb hab)
    (Real.log_pos (by norm_num))

/-- Binary entropy is strictly decreasing on `[1/2, 1]`. -/
theorem binaryEntropy_strictAntiOn : StrictAntiOn binaryEntropy (Set.Icc (2⁻¹ : ℝ) 1) := by
  intro a ha b hb hab
  exact div_lt_div_of_pos_right (Real.binEntropy_strictAntiOn ha hb hab)
    (Real.log_pos (by norm_num))

/-- Binary entropy is concave on `[0, 1]`. -/
theorem concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  have hfun : binaryEntropy = fun x ↦ (Real.log 2)⁻¹ • Real.binEntropy x :=
    funext fun x ↦ by rw [binaryEntropy, div_eq_inv_mul, smul_eq_mul]
  rw [hfun]
  exact Real.strictConcave_binEntropy.concaveOn.smul hlog2

/-- `negMulLog` representation of `binaryEntropy`. -/
theorem binaryEntropy_eq_negMulLog_add_div (p : ℝ) :
    binaryEntropy p = (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
  rw [binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Base-2 logarithmic formula for `binaryEntropy`. -/
theorem binaryEntropy_eq_neg_mul_logb (p : ℝ) :
    binaryEntropy p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog, Real.logb, Real.logb]
  ring

/-- Elementary square-root upper bound `Real.binEntropy t ≤ 2 * √t` for `t ∈ (0, 1)`. -/
theorem binEntropy_le_two_mul_sqrt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.binEntropy t ≤ 2 * Real.sqrt t := by
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have h1 : -t * Real.log t ≤ 2 * Real.sqrt t - 2 * t := by
    have hlog : Real.log (Real.sqrt t)⁻¹ ≤ (Real.sqrt t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt)
    have hlog_eq : -Real.log t = 2 * Real.log (Real.sqrt t)⁻¹ := by
      rw [Real.log_inv, Real.log_sqrt ht0.le]
      ring
    have halg : 2 * t * ((Real.sqrt t)⁻¹ - 1) = 2 * Real.sqrt t - 2 * t := by
      have hts : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
        calc
          t * (Real.sqrt t)⁻¹ = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by rw [hsq]
          _ = Real.sqrt t := by rw [mul_assoc, mul_inv_cancel₀ hsqrt.ne', mul_one]
      calc
        2 * t * ((Real.sqrt t)⁻¹ - 1) = 2 * (t * (Real.sqrt t)⁻¹) - 2 * t := by ring
        _ = 2 * Real.sqrt t - 2 * t := by rw [hts]
    calc
      -t * Real.log t = t * (-Real.log t) := by ring
      _ = 2 * t * Real.log (Real.sqrt t)⁻¹ := by rw [hlog_eq]; ring
      _ ≤ 2 * t * ((Real.sqrt t)⁻¹ - 1) := by gcongr
      _ = 2 * Real.sqrt t - 2 * t := halg
  have h2 : -(1 - t) * Real.log (1 - t) ≤ t := by
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hlog : Real.log (1 - t)⁻¹ ≤ (1 - t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mt)
    have hlog_eq : -Real.log (1 - t) = Real.log (1 - t)⁻¹ := by rw [Real.log_inv]
    calc
      -(1 - t) * Real.log (1 - t) = (1 - t) * (-Real.log (1 - t)) := by ring
      _ = (1 - t) * Real.log (1 - t)⁻¹ := by rw [hlog_eq]
      _ ≤ (1 - t) * ((1 - t)⁻¹ - 1) := by gcongr
      _ = t := by field_simp [h1mt.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

/-- Square-root upper bound `binaryEntropy t ≤ 3 * √t` for `t ∈ [0, 1]`. -/
theorem binaryEntropy_le_three_mul_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binaryEntropy t ≤ 3 * Real.sqrt t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [binaryEntropy, div_le_iff₀ (Real.log_pos (by norm_num))]
  calc
    Real.binEntropy t ≤ 2 * Real.sqrt t := binEntropy_le_two_mul_sqrt ht0' ht1'
    _ ≤ 3 * Real.sqrt t * Real.log 2 := by nlinarith [Real.sqrt_nonneg t]

/-! ### Normalized Pure States (`UnitVec`) -/

/-- A normalized pure quantum state `|ψ⟩ ∈ ℂ^ι` with `‖ψ‖ = 1`. -/
@[ext]
structure UnitVec (ι : Type*) [Fintype ι] where
  /-- The underlying Euclidean vector. -/
  val : EuclideanSpace ℂ ι
  /-- Normalization condition `‖ψ‖ = 1`. -/
  norm_eq_one : ‖val‖ = 1

namespace UnitVec

variable {ι : Type*} [Fintype ι]

/-- The pure density matrix `|ψ⟩⟨ψ|` associated with a unit vector. -/
noncomputable def pureState (ψ : UnitVec ι) : Matrix ι ι ℂ :=
  Cslib.Quantum.pureState ψ.val

/-- Entrywise formula for `|ψ⟩⟨ψ|`. -/
theorem pureState_apply (ψ : UnitVec ι) (i j : ι) :
    ψ.pureState i j = ψ.val.ofLp i * star (ψ.val.ofLp j) :=
  Cslib.Quantum.pureState_apply ψ.val i j

/-- The pure state `|ψ⟩⟨ψ|` is positive semidefinite. -/
theorem posSemidef_pureState (ψ : UnitVec ι) : ψ.pureState.PosSemidef :=
  Cslib.Quantum.posSemidef_pureState ψ.val

/-- The pure state `|ψ⟩⟨ψ|` is idempotent: `|ψ⟩⟨ψ|² = |ψ⟩⟨ψ|`. -/
theorem pureState_mul_self (ψ : UnitVec ι) : ψ.pureState * ψ.pureState = ψ.pureState :=
  Cslib.Quantum.pureState_mul_self_of_norm_eq_one ψ.val ψ.norm_eq_one

/-- The pure state `|ψ⟩⟨ψ|` is a density matrix. -/
theorem isDensityMatrix_pureState (ψ : UnitVec ι) :
    Cslib.Quantum.IsDensityMatrix ψ.pureState :=
  Cslib.Quantum.isDensityMatrix_pureState ψ.norm_eq_one

/-- Entrywise complex conjugate `|ψ*⟩` of a unit vector `|ψ⟩`. -/
noncomputable def conj (ψ : UnitVec ι) : UnitVec ι where
  val := WithLp.toLp 2 fun i ↦ star (ψ.val.ofLp i)
  norm_eq_one := by
    have hsq : ‖(WithLp.toLp 2 fun i ↦ star (ψ.val.ofLp i) : EuclideanSpace ℂ ι)‖ ^ 2 =
        ‖ψ.val‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have hnn1 : 0 ≤ ‖(WithLp.toLp 2 fun i ↦ star (ψ.val.ofLp i) : EuclideanSpace ℂ ι)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ ‖ψ.val‖ := norm_nonneg _
    rw [← ψ.norm_eq_one]
    nlinarith

/-- Entrywise formula for `|ψ*⟩`. -/
@[simp] theorem conj_val_apply (ψ : UnitVec ι) (i : ι) :
    ψ.conj.val.ofLp i = star (ψ.val.ofLp i) := by
  rfl

/-- Conjugating a pure state transposes its density matrix: `|ψ*⟩⟨ψ*| = |ψ⟩⟨ψ|ᵀ`. -/
theorem conj_pureState (ψ : UnitVec ι) : ψ.conj.pureState = ψ.pureStateᵀ := by
  ext i j
  simp only [pureState, Cslib.Quantum.pureState_apply, conj_val_apply, transpose_apply, star_star,
    mul_comm]

/-- Computational basis state `|i⟩` as a `UnitVec`. -/
noncomputable def ket [DecidableEq ι] (i : ι) : UnitVec ι where
  val := Cslib.Quantum.ket i
  norm_eq_one := Cslib.Quantum.norm_ket i

/-- Entrywise formula for `|i⟩`. -/
@[simp] theorem ket_val_apply [DecidableEq ι] (i j : ι) :
    (ket i).val.ofLp j = if j = i then 1 else 0 :=
  Cslib.Quantum.ket_apply i j

/-- Action of a unitary matrix `U ∈ U(ι)` on a unit vector: `U|ψ⟩`. -/
noncomputable def unitaryAct [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (ψ : UnitVec ι) :
    UnitVec ι where
  val := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U : Matrix ι ι ℂ) ψ.val
  norm_eq_one := by
    have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (U : Matrix ι ι ℂ)).mp
      U.2 ψ.val
    exact h.trans ψ.norm_eq_one

/-- Entrywise formula for `U|ψ⟩`. -/
@[simp] theorem unitaryAct_val_apply [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (ψ : UnitVec ι) (i : ι) :
    (ψ.unitaryAct U).val.ofLp i = ((U : Matrix ι ι ℂ) *ᵥ ψ.val.ofLp) i := by
  rfl

/-- Unitary action on `|ψ⟩⟨ψ|` conjugates by `U`: `|Uψ⟩⟨Uψ| = U |ψ⟩⟨ψ| Uᴴ`. -/
theorem pureState_unitaryAct [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (ψ : UnitVec ι) :
    (ψ.unitaryAct U).pureState =
      (U : Matrix ι ι ℂ) * ψ.pureState * (U : Matrix ι ι ℂ)ᴴ := by
  ext i j
  simp only [pureState, Cslib.Quantum.pureState_apply, unitaryAct_val_apply, Matrix.mul_apply,
    conjTranspose_apply, mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Canonical `Nonempty` instance for `UnitVec ι` whenever `ι` is nonempty. -/
instance instNonempty [Nonempty ι] : Nonempty (UnitVec ι) := by
  classical
  exact ⟨ket (Classical.arbitrary ι)⟩

end UnitVec

/-! ### Fidelity and Fuchs–van de Graaf Inequalities -/

section Fidelity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Uhlmann fidelity `F(ρ, σ) = ‖√ρ √σ‖₁²` (`main.tex:207`). -/
noncomputable def fidelity (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (Cslib.Quantum.rootFidelity ρ σ) ^ 2

/-- Fidelity is nonnegative. -/
theorem fidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ fidelity ρ σ :=
  sq_nonneg _

/-- Fidelity between density matrices is at most `1`. -/
theorem fidelity_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    fidelity ρ σ ≤ 1 := by
  have h0 : 0 ≤ Cslib.Quantum.rootFidelity ρ σ := Cslib.Quantum.rootFidelity_nonneg ρ σ
  have h1 : Cslib.Quantum.rootFidelity ρ σ ≤ 1 := Cslib.Quantum.rootFidelity_le_one hρ hσ
  unfold fidelity
  nlinarith

/-- Symmetry of fidelity: `F(ρ, σ) = F(σ, ρ)`. -/
theorem fidelity_comm (ρ σ : Matrix ι ι ℂ) : fidelity ρ σ = fidelity σ ρ := by
  unfold fidelity Cslib.Quantum.rootFidelity
  congr 1
  rw [← Matrix.traceNorm_conjTranspose, conjTranspose_mul]
  have hρ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hσ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  rw [hρ, hσ]

/-- Pure-state fidelity equals the quadratic form overlap (`main.tex:211`):
`F(|ψ⟩⟨ψ|, σ) = ⟨ψ|σ|ψ⟩ = Re(Tr(|ψ⟩⟨ψ| σ))`. -/
theorem fidelity_pureState_left (ψ : UnitVec ι) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    fidelity ψ.pureState σ = (star ψ.val.ofLp ⬝ᵥ (σ *ᵥ ψ.val.ofLp)).re := by
  let P := ψ.pureState
  have hP_psd : P.PosSemidef := Cslib.Quantum.posSemidef_pureState ψ.val
  have hP_sq : P * P = P := Cslib.Quantum.pureState_mul_self_of_norm_eq_one ψ.val ψ.norm_eq_one
  have hP_sqrt : CFC.sqrt P = P := CFC.sqrt_unique hP_sq hP_psd.nonneg
  have hB_psd : (CFC.sqrt σ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hB_sq : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have hform : 0 ≤ star ψ.val.ofLp ⬝ᵥ (σ *ᵥ ψ.val.ofLp) :=
    hσ.dotProduct_mulVec_nonneg ψ.val.ofLp
  let c : ℝ := (star ψ.val.ofLp ⬝ᵥ (σ *ᵥ ψ.val.ofLp)).re
  have hc_nonneg : 0 ≤ c := (Complex.nonneg_iff.mp hform).1
  have hc_eq : (c : ℂ) = star ψ.val.ofLp ⬝ᵥ (σ *ᵥ ψ.val.ofLp) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hform).2
  have hPσP : P * σ * P = c • P := by
    ext i j
    simp only [P, UnitVec.pureState, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
      Matrix.smul_apply, Complex.real_smul, hc_eq, dotProduct, mulVec, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hgram : (CFC.sqrt σ * P)ᴴ * (CFC.sqrt σ * P) = c • P := by
    rw [conjTranspose_mul, hP_psd.isHermitian.eq, hB_psd.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt σ) (CFC.sqrt σ) P, hB_sq, ← Matrix.mul_assoc, hPσP]
  have hsqrt_gram : CFC.sqrt ((CFC.sqrt σ * P)ᴴ * (CFC.sqrt σ * P)) =
      Real.sqrt c • P := by
    rw [hgram]
    apply CFC.sqrt_unique _ (hP_psd.smul (Real.sqrt_nonneg c)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP_sq, Real.mul_self_sqrt hc_nonneg]
  have hroot : Cslib.Quantum.rootFidelity P σ = Real.sqrt c := by
    unfold Cslib.Quantum.rootFidelity
    rw [hP_sqrt, ← Matrix.traceNorm_conjTranspose, conjTranspose_mul, hP_psd.isHermitian.eq,
      hB_psd.isHermitian.eq]
    unfold Matrix.traceNorm
    rw [hsqrt_gram, trace_smul, show P.trace = (Cslib.Quantum.pureState ψ.val).trace from rfl,
      Cslib.Quantum.trace_pureState ψ.val, ψ.norm_eq_one]
    simp
  unfold fidelity
  rw [hroot, Real.sq_sqrt hc_nonneg]

/-- Overlap formula in trace form: `F(|ψ⟩⟨ψ|, σ) = Re(Tr(|ψ⟩⟨ψ| σ))`. -/
theorem fidelity_pureState_left_eq_trace (ψ : UnitVec ι) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    fidelity ψ.pureState σ = (ψ.pureState * σ).trace.re := by
  rw [fidelity_pureState_left ψ hσ]
  congr 1
  simp only [UnitVec.pureState, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Cslib.Quantum.pureState_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Right pure-state fidelity formula `F(ρ, |ψ⟩⟨ψ|) = ⟨ψ|ρ|ψ⟩`. -/
theorem fidelity_pureState_right {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (ψ : UnitVec ι) :
    fidelity ρ ψ.pureState = (star ψ.val.ofLp ⬝ᵥ (ρ *ᵥ ψ.val.ofLp)).re := by
  rw [fidelity_comm, fidelity_pureState_left ψ hρ]

/-- Lower Fuchs–van de Graaf inequality (`eq:fvdg`, `main.tex:215`):
`1 - √F(ρ, σ) ≤ ½ ‖ρ - σ‖₁`. -/
theorem fuchs_van_de_graaf_lower {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    1 - Real.sqrt (fidelity ρ σ) ≤ Cslib.Quantum.traceDistance ρ σ := by
  rw [fidelity, Real.sqrt_sq (Cslib.Quantum.rootFidelity_nonneg ρ σ)]
  exact Cslib.Quantum.one_sub_rootFidelity_le_traceDistance hρ hσ

/-- Upper Fuchs–van de Graaf inequality (`eq:fvdg`, `main.tex:215`):
`½ ‖ρ - σ‖₁ ≤ √(1 - F(ρ, σ))`. -/
theorem fuchs_van_de_graaf_upper {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    Cslib.Quantum.traceDistance ρ σ ≤ Real.sqrt (1 - fidelity ρ σ) :=
  Cslib.Quantum.traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ

end Fidelity

/-! ### Tensor Extensions and Quantum Channels (CPTP Maps) -/

section TensorMaps

variable {α β ι κ : Type*}

/-- The `(a, b)`-block of a matrix `X : Matrix (α × ι) (α × ι) ℂ`. -/
def blockLeft (X : Matrix (α × ι) (α × ι) ℂ) (a b : α) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ X (a, i) (b, j)

@[simp] theorem blockLeft_apply (X : Matrix (α × ι) (α × ι) ℂ) (a b : α) (i j : ι) :
    blockLeft X a b i j = X (a, i) (b, j) := by
  rfl

/-- The `(a, b)`-block of a matrix `X : Matrix (ι × β) (ι × β) ℂ`. -/
def blockRight (X : Matrix (ι × β) (ι × β) ℂ) (a b : β) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ X (i, a) (j, b)

@[simp] theorem blockRight_apply (X : Matrix (ι × β) (ι × β) ℂ) (a b : β) (i j : ι) :
    blockRight X a b i j = X (i, a) (j, b) := by
  rfl

/-- The linear map `I_α ⊗ Φ` acting on block matrices `Matrix (α × ι) (α × ι) ℂ`. -/
def tensorIdLeft (α : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix (α × ι) (α × ι) ℂ →ₗ[ℂ] Matrix (α × κ) (α × κ) ℂ where
  toFun X := Matrix.of fun p q ↦ Φ (blockLeft X p.1 q.1) p.2 q.2
  map_add' X Y := by
    ext ⟨a, k₁⟩ ⟨b, k₂⟩
    have hadd : blockLeft (X + Y) a b = blockLeft X a b + blockLeft Y a b := by
      ext i j; rfl
    simp only [Matrix.of_apply, Matrix.add_apply, hadd, map_add]
  map_smul' c X := by
    ext ⟨a, k₁⟩ ⟨b, k₂⟩
    have hsmul : blockLeft (c • X) a b = c • blockLeft X a b := by
      ext i j; rfl
    simp only [Matrix.of_apply, Matrix.smul_apply, hsmul, map_smul, RingHom.id_apply]

/-- Entrywise evaluation of `tensorIdLeft`. -/
@[simp] theorem tensorIdLeft_apply (α : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (α × ι) (α × ι) ℂ) (a b : α) (k₁ k₂ : κ) :
    tensorIdLeft α Φ X (a, k₁) (b, k₂) = Φ (blockLeft X a b) k₁ k₂ := by
  rfl

/-- `I_α ⊗ Φ` acts on Kronecker products as `(I_α ⊗ Φ)(A ⊗ₖ B) = A ⊗ₖ Φ(B)`. -/
theorem tensorIdLeft_kronecker (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (A : Matrix α α ℂ) (B : Matrix ι ι ℂ) :
    tensorIdLeft α Φ (A ⊗ₖ B) = A ⊗ₖ Φ B := by
  ext ⟨a, k₁⟩ ⟨b, k₂⟩
  have hblock : blockLeft (A ⊗ₖ B) a b = A a b • B := by
    ext i j; rfl
  rw [tensorIdLeft_apply, hblock, map_smul, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]

/-- The linear map `Φ ⊗ I_β` acting on block matrices `Matrix (ι × β) (ι × β) ℂ`. -/
def tensorIdRight (β : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix (ι × β) (ι × β) ℂ →ₗ[ℂ] Matrix (κ × β) (κ × β) ℂ where
  toFun X := Matrix.of fun p q ↦ Φ (blockRight X p.2 q.2) p.1 q.1
  map_add' X Y := by
    ext ⟨k₁, a⟩ ⟨k₂, b⟩
    have hadd : blockRight (X + Y) a b = blockRight X a b + blockRight Y a b := by
      ext i j; rfl
    simp only [Matrix.of_apply, Matrix.add_apply, hadd, map_add]
  map_smul' c X := by
    ext ⟨k₁, a⟩ ⟨k₂, b⟩
    have hsmul : blockRight (c • X) a b = c • blockRight X a b := by
      ext i j; rfl
    simp only [Matrix.of_apply, Matrix.smul_apply, hsmul, map_smul, RingHom.id_apply]

/-- Entrywise evaluation of `tensorIdRight`. -/
@[simp] theorem tensorIdRight_apply (β : Type*) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (ι × β) (ι × β) ℂ) (k₁ k₂ : κ) (a b : β) :
    tensorIdRight β Φ X (k₁, a) (k₂, b) = Φ (blockRight X a b) k₁ k₂ := by
  rfl

/-- `Φ ⊗ I_β` acts on Kronecker products as `(Φ ⊗ I_β)(A ⊗ₖ B) = Φ(A) ⊗ₖ B`. -/
theorem tensorIdRight_kronecker (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix β β ℂ) :
    tensorIdRight β Φ (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext ⟨k₁, a⟩ ⟨k₂, b⟩
  have hblock : blockRight (A ⊗ₖ B) a b = B a b • A := by
    ext i j
    simp [blockRight_apply, kroneckerMap_apply, mul_comm]
  rw [tensorIdRight_apply, hblock, map_smul, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    mul_comm]

/-- Reindexing `α × ι ≃ ι × α` intertwines `tensorIdLeft` and `tensorIdRight`. -/
theorem reindex_prodComm_tensorIdLeft (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (α × ι) (α × ι) ℂ) :
    reindex (Equiv.prodComm α κ) (Equiv.prodComm α κ) (tensorIdLeft α Φ X) =
      tensorIdRight α Φ (reindex (Equiv.prodComm α ι) (Equiv.prodComm α ι) X) := by
  ext ⟨k₁, a⟩ ⟨k₂, b⟩
  rfl

/-- Reindexing the ancilla index commutes with `tensorIdLeft`. -/
theorem tensorIdLeft_reindex (e : α ≃ β) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (α × ι) (α × ι) ℂ) :
    tensorIdLeft β Φ (reindex (e.prodCongr (Equiv.refl ι)) (e.prodCongr (Equiv.refl ι)) X) =
      reindex (e.prodCongr (Equiv.refl κ)) (e.prodCongr (Equiv.refl κ))
        (tensorIdLeft α Φ X) := by
  ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
  rfl

/-- `tensorIdLeft` is functorial in `Φ`. -/
theorem tensorIdLeft_comp {τ : Type*} (α : Type*)
    (Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix τ τ ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (α × ι) (α × ι) ℂ) :
    tensorIdLeft α (Ψ.comp Φ) X = tensorIdLeft α Ψ (tensorIdLeft α Φ X) := by
  ext ⟨a, t₁⟩ ⟨b, t₂⟩
  rfl

end TensorMaps

/-- A completely positive trace-preserving (CPTP) quantum channel `Φ ∈ CPTP(ℂ^ι, ℂ^κ)`. -/
@[ext]
structure QuantumChannel (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- The underlying `ℂ`-linear superoperator. -/
  toLinearMap : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ
  /-- Complete positivity: `(I_k ⊗ Φ)(X) ≥ 0` for all `k : ℕ` and `X ≥ 0`. -/
  isCP : ∀ (k : ℕ) (X : Matrix (Fin k × ι) (Fin k × ι) ℂ),
    X.PosSemidef → (tensorIdLeft (Fin k) toLinearMap X).PosSemidef
  /-- Trace preservation: `Tr(Φ(X)) = Tr(X)`. -/
  trace_map : ∀ X : Matrix ι ι ℂ, (toLinearMap X).trace = X.trace

namespace QuantumChannel

section Basic

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

instance instFunLike : FunLike (QuantumChannel ι κ) (Matrix ι ι ℂ) (Matrix κ κ ℂ) where
  coe Φ := Φ.toLinearMap
  coe_injective Φ Ψ h := by
    cases Φ; cases Ψ
    congr 1
    exact DFunLike.coe_injective h

instance instLinearMapClass :
    LinearMapClass (QuantumChannel ι κ) ℂ (Matrix ι ι ℂ) (Matrix κ κ ℂ) where
  map_add Φ := Φ.toLinearMap.map_add
  map_smulₛₗ Φ := Φ.toLinearMap.map_smul

/-- `tensorIdLeft` of a channel preserves positive semidefiniteness for any finite ancilla. -/
theorem posSemidef_tensorIdLeft {α : Type*} [Finite α] (Φ : QuantumChannel ι κ)
    {X : Matrix (α × ι) (α × ι) ℂ} (hX : X.PosSemidef) :
    (tensorIdLeft α Φ.toLinearMap X).PosSemidef := by
  let _ := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eι : α × ι ≃ Fin (Fintype.card α) × ι := e.prodCongr (Equiv.refl ι)
  let eκ : α × κ ≃ Fin (Fintype.card α) × κ := e.prodCongr (Equiv.refl κ)
  have hY : (reindex eι eι X).PosSemidef := hX.submatrix eι.symm
  have hcp := Φ.isCP (Fintype.card α) (reindex eι eι X) hY
  rw [tensorIdLeft_reindex e Φ.toLinearMap X] at hcp
  have hback : ((reindex eκ eκ (tensorIdLeft α Φ.toLinearMap X)).submatrix eκ eκ) =
      tensorIdLeft α Φ.toLinearMap X := by
    ext ⟨a, k₁⟩ ⟨b, k₂⟩
    simp [reindex_apply, eκ]
  rw [← hback]
  exact hcp.submatrix eκ

/-- `tensorIdRight` of a channel preserves positive semidefiniteness for any finite ancilla. -/
theorem posSemidef_tensorIdRight {β : Type*} [Finite β] (Φ : QuantumChannel ι κ)
    {X : Matrix (ι × β) (ι × β) ℂ} (hX : X.PosSemidef) :
    (tensorIdRight β Φ.toLinearMap X).PosSemidef := by
  let swι := Equiv.prodComm β ι
  let swκ := Equiv.prodComm β κ
  have hY : (reindex swι.symm swι.symm X).PosSemidef := hX.submatrix swι
  have hcp := Φ.posSemidef_tensorIdLeft hY
  have hrew : tensorIdRight β Φ.toLinearMap X =
      reindex swκ swκ (tensorIdLeft β Φ.toLinearMap (reindex swι.symm swι.symm X)) := by
    rw [reindex_prodComm_tensorIdLeft]
    simp [swι]
  rw [hrew]
  exact hcp.submatrix swκ.symm

/-- A quantum channel is positive: it maps positive semidefinite matrices to PSD matrices. -/
theorem map_posSemidef (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (Φ ρ).PosSemidef := by
  let eι : ι ≃ Fin 1 × ι :=
    ⟨fun i ↦ (0, i), fun p ↦ p.2, fun _ ↦ rfl, fun ⟨a, i⟩ ↦ by fin_cases a; rfl⟩
  let eκ : κ ≃ Fin 1 × κ :=
    ⟨fun k ↦ (0, k), fun p ↦ p.2, fun _ ↦ rfl, fun ⟨a, k⟩ ↦ by fin_cases a; rfl⟩
  have h1 : (reindex eι eι ρ).PosSemidef := hρ.submatrix eι.symm
  have hcp := Φ.isCP 1 (reindex eι eι ρ) h1
  have hsub : (tensorIdLeft (Fin 1) Φ.toLinearMap (reindex eι eι ρ)).submatrix eκ eκ = Φ ρ := by
    ext k₁ k₂
    simp only [submatrix_apply, eκ, Equiv.coe_fn_mk, tensorIdLeft_apply]
    have hblk : blockLeft (reindex eι eι ρ) 0 0 = ρ := by
      ext i j; rfl
    rw [hblk]
    rfl
  rw [← hsub]
  exact hcp.submatrix eκ

/-- A quantum channel preserves density matrices. -/
theorem map_isDensityMatrix (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (Φ ρ) :=
  ⟨Φ.map_posSemidef hρ.posSemidef, (Φ.trace_map ρ).trans hρ.trace_eq_one⟩

/-- `I_α ⊗ Φ` preserves trace. -/
theorem trace_tensorIdLeft {α : Type*} [Fintype α] (Φ : QuantumChannel ι κ)
    (X : Matrix (α × ι) (α × ι) ℂ) :
    (tensorIdLeft α Φ.toLinearMap X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, tensorIdLeft_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact Φ.trace_map (blockLeft X a a)

/-- `Φ ⊗ I_β` preserves trace. -/
theorem trace_tensorIdRight {β : Type*} [Fintype β] (Φ : QuantumChannel ι κ)
    (X : Matrix (ι × β) (ι × β) ℂ) :
    (tensorIdRight β Φ.toLinearMap X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type_right, tensorIdRight_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact Φ.trace_map (blockRight X b b)

/-- `I_α ⊗ Φ` preserves density matrices. -/
theorem isDensityMatrix_tensorIdLeft {α : Type*} [Fintype α] (Φ : QuantumChannel ι κ)
    {ρ : Matrix (α × ι) (α × ι) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (tensorIdLeft α Φ.toLinearMap ρ) :=
  ⟨Φ.posSemidef_tensorIdLeft hρ.posSemidef, (Φ.trace_tensorIdLeft ρ).trans hρ.trace_eq_one⟩

/-- `Φ ⊗ I_β` preserves density matrices. -/
theorem isDensityMatrix_tensorIdRight {β : Type*} [Fintype β] (Φ : QuantumChannel ι κ)
    {ρ : Matrix (ι × β) (ι × β) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (tensorIdRight β Φ.toLinearMap ρ) :=
  ⟨Φ.posSemidef_tensorIdRight hρ.posSemidef, (Φ.trace_tensorIdRight ρ).trans hρ.trace_eq_one⟩

/-- The identity quantum channel. -/
def id (α : Type*) [Fintype α] : QuantumChannel α α where
  toLinearMap := LinearMap.id
  isCP _ _ hX := hX
  trace_map _ := rfl

@[simp] theorem id_apply (ρ : Matrix ι ι ℂ) : QuantumChannel.id ι ρ = ρ := by
  rfl

/-- Composition of quantum channels. -/
def comp (Ψ : QuantumChannel κ τ) (Φ : QuantumChannel ι κ) : QuantumChannel ι τ where
  toLinearMap := Ψ.toLinearMap.comp Φ.toLinearMap
  isCP k X hX := by
    rw [tensorIdLeft_comp]
    exact Ψ.isCP k _ (Φ.isCP k X hX)
  trace_map X := by
    change (Ψ.toLinearMap (Φ.toLinearMap X)).trace = X.trace
    rw [Ψ.trace_map, Φ.trace_map]

@[simp] theorem comp_apply (Ψ : QuantumChannel κ τ) (Φ : QuantumChannel ι κ)
    (ρ : Matrix ι ι ℂ) : (Ψ.comp Φ) ρ = Ψ (Φ ρ) := by
  rfl

/-- Construct a quantum channel from a finite trace-preserving Kraus family
`∑ a ∈ s, K(a)ᴴ * K(a) = 1`. -/
def ofKraus [DecidableEq ι] {α : Type*} (s : Finset α) (K : α → Matrix κ ι ℂ)
    (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) : QuantumChannel ι κ where
  toLinearMap :=
    { toFun := fun X ↦ ∑ a ∈ s, K a * X * (K a)ᴴ
      map_add' := fun X Y ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul] }
  isCP k X hX := by
    have hrew : tensorIdLeft (Fin k)
        { toFun := fun X ↦ ∑ a ∈ s, K a * X * (K a)ᴴ
          map_add' := fun X Y ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c X ↦ by
            rw [RingHom.id_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul] } X =
        ∑ a ∈ s, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K a) * X *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K a)ᴴ := by
      ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
      simp only [tensorIdLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hlhs : (K a * blockLeft X b₁ b₂ * (K a)ᴴ) r₁ r₂ =
          ∑ y : ι, (∑ z : ι, K a r₁ z * X (b₁, z) (b₂, y)) * star (K a r₂ y) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, blockLeft_apply]
      have hrhs : (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K a) * X *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K a)ᴴ) (b₁, r₁) (b₂, r₂) =
          ∑ y : ι, (∑ z : ι, K a r₁ z * X (b₁, z) (b₂, y)) * star (K a r₂ y) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single b₂]
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro x _ hx; exact Finset.sum_eq_zero fun z _ ↦ by simp [Ne.symm hx]
          · simp
        · intro x _ hx
          exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
        · simp
      exact hlhs.trans hrhs.symm
    rw [hrew]
    exact Matrix.posSemidef_sum s fun a _ ↦
      hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K a)
  trace_map X := by
    change (∑ a ∈ s, K a * X * (K a)ᴴ).trace = X.trace
    calc
      (∑ a ∈ s, K a * X * (K a)ᴴ).trace
          = ∑ a ∈ s, ((K a)ᴴ * K a * X).trace := by
            rw [trace_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [trace_mul_comm (K a * X) (K a)ᴴ, Matrix.mul_assoc]
      _ = ((∑ a ∈ s, (K a)ᴴ * K a) * X).trace := by rw [← trace_sum, ← Finset.sum_mul]
      _ = X.trace := by rw [hK, Matrix.one_mul]

@[simp] theorem ofKraus_apply [DecidableEq ι] {α : Type*} (s : Finset α) (K : α → Matrix κ ι ℂ)
    (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) (X : Matrix ι ι ℂ) :
    ofKraus s K hK X = ∑ a ∈ s, K a * X * (K a)ᴴ := by
  rfl

/-- Right partial trace `Tr_κ` as a quantum channel `CPTP(ℂ^{ι × κ}, ℂ^ι)`. -/
def partialTraceRight [DecidableEq ι] [DecidableEq κ] : QuantumChannel (ι × κ) ι :=
  let K : κ → Matrix ι (ι × κ) ℂ := fun k ↦ Matrix.of fun i p ↦ if p = (i, k) then 1 else 0
  have hK : ∑ k : κ, (K k)ᴴ * K k = 1 := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
    have hentry (k : κ) (i : ι) :
        star (K k i (i₁, k₁)) * K k i (i₂, k₂) =
          if (i₁, k₁) = (i, k) ∧ (i₂, k₂) = (i, k) then 1 else 0 := by
      simp only [K, Matrix.of_apply]
      split_ifs <;> simp_all
    simp_rw [hentry]
    by_cases h : (i₁, k₁) = (i₂, k₂)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single k₁]
      · rw [Finset.sum_eq_single i₁]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · simp
      · intro k _ hk; exact Finset.sum_eq_zero fun i _ ↦ by simp [Ne.symm hk]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right fun ⟨h1, h2⟩ ↦ h (h1.trans h2.symm)
  ofKraus Finset.univ K hK

/-- `QuantumChannel.partialTraceRight` agrees with `Cslib.Quantum.partialTraceRight`. -/
@[simp] theorem partialTraceRight_apply [DecidableEq ι] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    QuantumChannel.partialTraceRight ρ = Cslib.Quantum.partialTraceRight ρ := by
  ext i₁ i₂
  let K : κ → Matrix ι (ι × κ) ℂ := fun k ↦ Matrix.of fun i p ↦ if p = (i, k) then 1 else 0
  change (∑ k : κ, K k * ρ * (K k)ᴴ) i₁ i₂ = _
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Cslib.Quantum.partialTraceRight_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ∀ a : ι, ∀ b : κ,
      (∑ x : ι, ∑ y : κ, K k i₁ (x, y) * ρ (x, y) (a, b)) = ρ (i₁, k) (a, b) := fun a b ↦ by
    simp only [K, Matrix.of_apply]
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
    · simp
  simp_rw [h1]
  simp only [K, Matrix.of_apply]
  rw [Finset.sum_eq_single i₂]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
  · simp

/-- Left partial trace `Tr_ι` as a quantum channel `CPTP(ℂ^{ι × κ}, ℂ^κ)`. -/
def partialTraceLeft [DecidableEq ι] [DecidableEq κ] : QuantumChannel (ι × κ) κ :=
  let K : ι → Matrix κ (ι × κ) ℂ := fun i ↦ Matrix.of fun k p ↦ if p = (i, k) then 1 else 0
  have hK : ∑ i : ι, (K i)ᴴ * K i = 1 := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
    have hentry (i : ι) (k : κ) :
        star (K i k (i₁, k₁)) * K i k (i₂, k₂) =
          if (i₁, k₁) = (i, k) ∧ (i₂, k₂) = (i, k) then 1 else 0 := by
      simp only [K, Matrix.of_apply]
      split_ifs <;> simp_all
    simp_rw [hentry]
    by_cases h : (i₁, k₁) = (i₂, k₂)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single k₁]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      · intro i _ hi; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hi]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      exact ite_eq_right fun ⟨h1, h2⟩ ↦ h (h1.trans h2.symm)
  ofKraus Finset.univ K hK

/-- `QuantumChannel.partialTraceLeft` agrees with `Cslib.Quantum.partialTraceLeft`. -/
@[simp] theorem partialTraceLeft_apply [DecidableEq ι] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    QuantumChannel.partialTraceLeft ρ = Cslib.Quantum.partialTraceLeft ρ := by
  ext k₁ k₂
  let K : ι → Matrix κ (ι × κ) ℂ := fun i ↦ Matrix.of fun k p ↦ if p = (i, k) then 1 else 0
  change (∑ i : ι, K i * ρ * (K i)ᴴ) k₁ k₂ = _
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Cslib.Quantum.partialTraceLeft_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ a : ι, ∀ b : κ,
      (∑ x : ι, ∑ y : κ, K i k₁ (x, y) * ρ (x, y) (a, b)) = ρ (i, k₁) (a, b) := fun a b ↦ by
    simp only [K, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k₁]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
    · simp
  simp_rw [h1]
  simp only [K, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k₂]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
  · simp

/-- Unitary channel `ρ ↦ U ρ Uᴴ`. -/
def conjUnitary [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) : QuantumChannel ι ι :=
  ofKraus {()} (fun _ ↦ (U : Matrix ι ι ℂ)) (by
    rw [Finset.sum_singleton]
    exact (Matrix.mem_unitaryGroup_iff').mp U.2)

@[simp] theorem conjUnitary_apply [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    conjUnitary U ρ = (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ := by
  simp [conjUnitary]

/-- Constant state preparation channel `ρ ↦ Tr(ρ) • σ`. -/
def constState (σ : Matrix κ κ ℂ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    QuantumChannel ι κ where
  toLinearMap :=
    { toFun := fun X ↦ X.trace • σ
      map_add' := fun X Y ↦ by rw [trace_add, add_smul]
      map_smul' := fun c X ↦ by rw [trace_smul, RingHom.id_apply, smul_eq_mul, mul_smul] }
  isCP k X hX := by
    have hrew : tensorIdLeft (Fin k)
        { toFun := fun X ↦ X.trace • σ
          map_add' := fun X Y ↦ by rw [trace_add, add_smul]
          map_smul' := fun c X ↦ by rw [trace_smul, RingHom.id_apply, smul_eq_mul, mul_smul] } X =
        Cslib.Quantum.partialTraceRight X ⊗ₖ σ := by
      ext ⟨a, k₁⟩ ⟨b, k₂⟩
      simp [tensorIdLeft_apply, Cslib.Quantum.partialTraceRight_apply, Matrix.trace,
        Matrix.diag_apply, kroneckerMap_apply, blockLeft_apply]
    rw [hrew]
    exact (Cslib.Quantum.posSemidef_partialTraceRight hX).kronecker hσ.posSemidef
  trace_map X := by
    change (X.trace • σ).trace = X.trace
    rw [trace_smul, smul_eq_mul, hσ.trace_eq_one, mul_one]

@[simp] theorem constState_apply (σ : Matrix κ κ ℂ) (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (X : Matrix ι ι ℂ) :
    constState (ι := ι) σ hσ X = X.trace • σ := by
  rfl

/-- Appending a fixed density matrix `σ` on the right: `ρ ↦ ρ ⊗ₖ σ`. -/
def appendRight (σ : Matrix κ κ ℂ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    QuantumChannel ι (ι × κ) where
  toLinearMap :=
    { toFun := fun X ↦ X ⊗ₖ σ
      map_add' := fun X Y ↦ Matrix.add_kronecker X Y σ
      map_smul' := fun c X ↦ Matrix.smul_kronecker c X σ }
  isCP k X hX := by
    let e : (Fin k × (ι × κ)) ≃ ((Fin k × ι) × κ) := (Equiv.prodAssoc (Fin k) ι κ).symm
    have hrew : tensorIdLeft (Fin k)
        { toFun := fun X ↦ X ⊗ₖ σ
          map_add' := fun X Y ↦ Matrix.add_kronecker X Y σ
          map_smul' := fun c X ↦ Matrix.smul_kronecker c X σ } X =
        (X ⊗ₖ σ).submatrix e e := by
      ext ⟨a, i, r⟩ ⟨b, j, s⟩
      rfl
    rw [hrew]
    exact (hX.kronecker hσ.posSemidef).submatrix e
  trace_map X := by
    change (X ⊗ₖ σ).trace = X.trace
    rw [Matrix.trace_kronecker, hσ.trace_eq_one, mul_one]

@[simp] theorem appendRight_apply (σ : Matrix κ κ ℂ) (hσ : Cslib.Quantum.IsDensityMatrix σ)
    (X : Matrix ι ι ℂ) :
    appendRight σ hσ X = X ⊗ₖ σ := by
  rfl

/-- Helper: `Tr(A * E_{j, i}) = A_{i, j}`. -/
private theorem trace_mul_single [DecidableEq ι] (A : Matrix ι ι ℂ) (i j : ι) :
    (A * Matrix.single j i (1 : ℂ)).trace = A i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
  · simp

/-- Helper: `Tr(E_{j, i}) = δ_{i, j}`. -/
private theorem trace_single_one [DecidableEq ι] (i j : ι) :
    (Matrix.single j i (1 : ℂ)).trace = (1 : Matrix ι ι ℂ) i j := by
  have h := trace_mul_single (1 : Matrix ι ι ℂ) i j
  rwa [Matrix.one_mul] at h

/-- **Choi–Kraus theorem**: every finite-dimensional quantum channel `Φ ∈ CPTP(ℂ^ι, ℂ^κ)` admits a
finite trace-preserving Kraus representation `Φ(X) = ∑ a, K(a) * X * K(a)ᴴ` with
`∑ a, K(a)ᴴ * K(a) = 1`. -/
theorem exists_kraus [DecidableEq ι] (Φ : QuantumChannel ι κ) :
    ∃ K : (ι × κ) → Matrix κ ι ℂ,
      (∑ a : ι × κ, (K a)ᴴ * K a = 1) ∧
      ∀ X : Matrix ι ι ℂ, Φ X = ∑ a : ι × κ, K a * X * (K a)ᴴ := by
  classical
  let v : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p ↦ if p.1 = p.2 then 1 else 0
  let J : Matrix (ι × ι) (ι × ι) ℂ := Cslib.Quantum.pureState v
  have hJ_psd : J.PosSemidef := Cslib.Quantum.posSemidef_pureState v
  let C : Matrix (ι × κ) (ι × κ) ℂ := tensorIdLeft ι Φ.toLinearMap J
  have hC_psd : C.PosSemidef := Φ.posSemidef_tensorIdLeft hJ_psd
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC_psd.nonneg
  rw [Matrix.star_eq_conjTranspose] at hL
  let K : (ι × κ) → Matrix κ ι ℂ := fun a ↦ Matrix.of fun r i ↦ star (L a (i, r))
  have hJ_block (i j : ι) : blockLeft J i j = Matrix.single i j (1 : ℂ) := by
    ext i' j'
    simp only [blockLeft_apply, J, Cslib.Quantum.pureState_apply, v, Matrix.single_apply]
    by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2]
  have hsingle (i j : ι) :
      Φ (Matrix.single i j (1 : ℂ)) = ∑ a : ι × κ, K a * Matrix.single i j (1 : ℂ) * (K a)ᴴ := by
    ext r s
    have hC_eq : C (i, r) (j, s) = Φ (Matrix.single i j (1 : ℂ)) r s := by
      simp only [C, tensorIdLeft_apply, hJ_block i j]
      rfl
    rw [← hC_eq, hL, Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmul : (K a * Matrix.single i j (1 : ℂ) * (K a)ᴴ) r s =
        K a r i * star (K a s j) := by
      simp only [Matrix.mul_apply, conjTranspose_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [Ne.symm hi']
        · simp
      · intro j' _ hj'
        have hzero : (∑ i' : ι, K a r i' * Matrix.single i j (1 : ℂ) i' j') = 0 :=
          Finset.sum_eq_zero fun i' _ ↦ by simp [Ne.symm hj']
        rw [hzero, zero_mul]
      · simp
    rw [hmul, conjTranspose_apply]
    simp [K]
  have hrepr : ∀ X : Matrix ι ι ℂ, Φ X = ∑ a : ι × κ, K a * X * (K a)ᴴ := by
    intro X
    have hX : X = ∑ i : ι, ∑ j : ι, X i j • Matrix.single i j (1 : ℂ) := by
      ext i' j'
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single j']
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      · simp
    conv_lhs => rw [hX]
    conv_rhs => rw [hX]
    simp only [map_sum, map_smul, hsingle, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
  refine ⟨K, ?_, hrepr⟩
  ext i j
  have htr := Φ.trace_map (Matrix.single j i (1 : ℂ))
  have htr_lhs : (Φ (Matrix.single j i (1 : ℂ))).trace =
      (∑ a : ι × κ, (K a)ᴴ * K a) i j := by
    rw [hrepr, trace_sum]
    calc
      ∑ a : ι × κ, (K a * Matrix.single j i (1 : ℂ) * (K a)ᴴ).trace
          = ∑ a : ι × κ, ((K a)ᴴ * K a * Matrix.single j i (1 : ℂ)).trace :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [trace_mul_comm (K a * Matrix.single j i 1) (K a)ᴴ, Matrix.mul_assoc]
      _ = ((∑ a : ι × κ, (K a)ᴴ * K a) * Matrix.single j i (1 : ℂ)).trace := by
            rw [← trace_sum, ← Finset.sum_mul]
      _ = (∑ a : ι × κ, (K a)ᴴ * K a) i j := trace_mul_single _ i j
  exact htr_lhs.symm.trans (htr.trans (trace_single_one i j))

/-- **Data-processing inequality for trace distance under any CPTP quantum channel**. -/
theorem traceDistance_le [DecidableEq ι] [DecidableEq κ] (Φ : QuantumChannel ι κ)
    (ρ σ : Matrix ι ι ℂ) :
    Cslib.Quantum.traceDistance (Φ ρ) (Φ σ) ≤ Cslib.Quantum.traceDistance ρ σ := by
  obtain ⟨K, hK, hrepr⟩ := Φ.exists_kraus
  rw [hrepr ρ, hrepr σ]
  exact Cslib.Quantum.traceDistance_kraus_le Finset.univ K hK ρ σ

end Basic

end QuantumChannel

/-! ### Diamond Norm and Channel Fidelities (Section 2.1) -/

section DiamondAndChannelFidelity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The diamond norm `‖Φ‖_◇ = sup_{k ≥ 1, ρ ∈ D(ℂ^k ⊗ ℂ^ι)} ‖(I_k ⊗ Φ)(ρ)‖₁` (`main.tex:194`). -/
noncomputable def diamondNorm (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℕ) (_ : 1 ≤ k) (ρ : Matrix (Fin k × ι) (Fin k × ι) ℂ),
    Cslib.Quantum.IsDensityMatrix ρ ∧ r = (tensorIdLeft (Fin k) Φ ρ).traceNorm }

/-- Auxiliary: the trace norm of `A ⊗ₖ B` equals `A.traceNorm * B.traceNorm`. -/
private theorem traceNorm_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  unfold Matrix.traceNorm
  have hA_psd : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB_psd : (CFC.sqrt (Bᴴ * B)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) =
      CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B) := by
    apply CFC.sqrt_unique _ (hA_psd.kronecker hB_psd).nonneg
    have hAsq := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
    have hBsq := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg
    rw [← Matrix.mul_kronecker_mul, hAsq, hBsq, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
  rw [hsqrt, Matrix.trace_kronecker]
  have hA_im : (CFC.sqrt (Aᴴ * A)).trace.im = 0 :=
    (Complex.nonneg_iff.mp hA_psd.trace_nonneg).2.symm
  have hB_im : (CFC.sqrt (Bᴴ * B)).trace.im = 0 :=
    (Complex.nonneg_iff.mp hB_psd.trace_nonneg).2.symm
  simp [Complex.mul_re, hA_im, hB_im]

/-- Auxiliary: the `(i, j)`-block of a density matrix `ρ` on `Fin k × ι` has trace norm `≤ 1`. -/
private theorem traceNorm_block_le_one {k : ℕ}
    {ρ : Matrix (Fin k × ι) (Fin k × ι) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (i j : ι) :
    (Matrix.of fun a b : Fin k ↦ ρ (a, i) (b, j)).traceNorm ≤ 1 := by
  classical
  let P : ι → Matrix (Fin k × ι) (Fin k) ℂ :=
    fun x ↦ Matrix.of fun p a ↦ if p = (a, x) then 1 else 0
  have hP_tr (x : ι) : ((P x)ᴴ * ρ * P x).trace.re ≤ 1 := by
    have hdiag : ((P x)ᴴ * ρ * P x).trace = ∑ a : Fin k, ρ (a, x) (a, x) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h1 : ∀ c : Fin k, ∀ y : ι,
          (∑ d : Fin k, ∑ z : ι, star (P x (d, z) a) * ρ (d, z) (c, y)) =
            ρ (a, x) (c, y) := fun c y ↦ by
        simp only [P, Matrix.of_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro z _ hz; simp [hz]
          · simp
        · intro d _ hd; exact Finset.sum_eq_zero fun z _ ↦ by simp [hd]
        · simp
      simp_rw [h1]
      simp only [P, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun y _ ↦ by simp [hc]
      · simp
    rw [hdiag, Complex.re_sum]
    have htot : ∑ a : Fin k, ∑ y : ι, (ρ (a, y) (a, y)).re = 1 := by
      have ht := congrArg Complex.re hρ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Complex.re_sum] using ht
    rw [← htot]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    exact Finset.single_le_sum (fun y _ ↦
      (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).1) (Finset.mem_univ x)
  let B : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b ↦ ρ (a, i) (b, j)
  have hB : B = (P i)ᴴ * ρ * P j := by
    ext a b
    simp only [B, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
    have h1 : ∀ c : Fin k, ∀ y : ι,
        (∑ d : Fin k, ∑ z : ι, star (P i (d, z) a) * ρ (d, z) (c, y)) =
          ρ (a, i) (c, y) := fun c y ↦ by
      simp only [P, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro z _ hz; simp [hz]
        · simp
      · intro d _ hd; exact Finset.sum_eq_zero fun z _ ↦ by simp [hd]
      · simp
    simp_rw [h1]
    simp only [P, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    · intro c _ hc; exact Finset.sum_eq_zero fun y _ ↦ by simp [hc]
    · simp
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace B
  let L := CFC.sqrt ρ
  have hL_psd : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hL_sq : L * L = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  let X := L * P i * U
  let Y := L * P j
  have hpos := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (X - Y)).trace_nonneg).1
  have hXX_le : (Xᴴ * X).trace.re ≤ 1 := by
    have hXX : (Xᴴ * X).trace = (Uᴴ * ((P i)ᴴ * ρ * P i) * U).trace := by
      simp only [X, conjTranspose_mul, hL_psd.isHermitian.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc L L, hL_sq]
    have hUU : U * Uᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp hU
    rw [hXX, trace_mul_comm, ← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
    exact hP_tr i
  have hYY_le : (Yᴴ * Y).trace.re ≤ 1 := by
    have hYY : (Yᴴ * Y).trace = ((P j)ᴴ * ρ * P j).trace := by
      simp only [Y, conjTranspose_mul, hL_psd.isHermitian.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc L L, hL_sq]
    rw [hYY]
    exact hP_tr j
  have hXY : (Xᴴ * Y).trace = (Uᴴ * B).trace := by
    simp only [X, Y, hB, conjTranspose_mul, hL_psd.isHermitian.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L L, hL_sq]
  have hYX_re : (Yᴴ * X).trace.re = (Uᴴ * B).trace.re := by
    calc
      (Yᴴ * X).trace.re = (star (Yᴴ * X).trace).re := (Complex.conj_re _).symm
      _ = (Yᴴ * X)ᴴ.trace.re := by rw [trace_conjTranspose]
      _ = (Xᴴ * Y).trace.re := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = (Uᴴ * B).trace.re := by rw [hXY]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, hXY, hYX_re] at hpos
  linarith

/-- Auxiliary: subadditivity of `traceNorm` over finite sums. -/
private theorem traceNorm_sum_le {α m : Type*} [Fintype m] [DecidableEq m]
    (s : Finset α) (f : α → Matrix m m ℂ) :
    (∑ x ∈ s, f x).traceNorm ≤ ∑ x ∈ s, (f x).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- The set defining `diamondNorm Φ` is bounded above. -/
theorem bddAbove_diamondNorm_set (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    BddAbove { r : ℝ | ∃ (k : ℕ) (_ : 1 ≤ k) (ρ : Matrix (Fin k × ι) (Fin k × ι) ℂ),
      Cslib.Quantum.IsDensityMatrix ρ ∧ r = (tensorIdLeft (Fin k) Φ ρ).traceNorm } := by
  classical
  refine ⟨∑ i : ι, ∑ j : ι, (Φ (Matrix.single i j (1 : ℂ))).traceNorm, ?_⟩
  rintro r ⟨k, _, ρ, hρ, rfl⟩
  let blk (i j : ι) : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b : Fin k ↦ ρ (a, i) (b, j)
  let term (i j : ι) : Matrix (Fin k × κ) (Fin k × κ) ℂ :=
    blk i j ⊗ₖ Φ (Matrix.single i j (1 : ℂ))
  have hdecomp : tensorIdLeft (Fin k) Φ ρ = ∑ i : ι, ∑ j : ι, term i j := by
    ext ⟨a, r⟩ ⟨b, s⟩
    have hblk : blockLeft ρ a b =
        ∑ i : ι, ∑ j : ι, ρ (a, i) (b, j) • Matrix.single i j (1 : ℂ) := by
      ext i' j'
      simp only [blockLeft_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single j']
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      · simp
    rw [tensorIdLeft_apply, hblk]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      term, blk, kroneckerMap_apply, Matrix.of_apply]
  rw [hdecomp]
  calc
    (∑ i : ι, ∑ j : ι, term i j).traceNorm
        ≤ ∑ i : ι, (∑ j : ι, term i j).traceNorm := traceNorm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ j : ι, (term i j).traceNorm :=
          Finset.sum_le_sum fun i _ ↦ traceNorm_sum_le _ _
    _ = ∑ i : ι, ∑ j : ι, (blk i j).traceNorm * (Φ (Matrix.single i j 1)).traceNorm := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          exact traceNorm_kronecker (blk i j) (Φ (Matrix.single i j 1))
    _ ≤ ∑ i : ι, ∑ j : ι, 1 * (Φ (Matrix.single i j 1)).traceNorm := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (traceNorm_block_le_one hρ i j)
            (Matrix.traceNorm_nonneg _)
    _ = ∑ i : ι, ∑ j : ι, (Φ (Matrix.single i j 1)).traceNorm := by simp

/-- For any density matrix `ρ`, `‖Φ(ρ)‖₁ ≤ ‖Φ‖_◇`. -/
theorem traceNorm_le_diamondNorm (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (Φ ρ).traceNorm ≤ diamondNorm Φ := by
  let ρ₁ : Matrix (Fin 1 × ι) (Fin 1 × ι) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ ρ
  have hρ₁ : Cslib.Quantum.IsDensityMatrix ρ₁ :=
    ⟨Matrix.PosSemidef.one.kronecker hρ.posSemidef, by
      simp [ρ₁, Matrix.trace_kronecker, hρ.trace_eq_one]⟩
  have hnorm : (tensorIdLeft (Fin 1) Φ ρ₁).traceNorm = (Φ ρ).traceNorm := by
    rw [show ρ₁ = (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ ρ from rfl, tensorIdLeft_kronecker,
      traceNorm_kronecker]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).traceNorm = 1 := by
      unfold Matrix.traceNorm
      simp [CFC.sqrt_one]
    rw [h1, one_mul]
  rw [← hnorm]
  exact le_csSup (bddAbove_diamondNorm_set Φ) ⟨1, le_rfl, ρ₁, hρ₁, rfl⟩

/-- The diamond norm of the zero superoperator is `0`. -/
@[simp] theorem diamondNorm_zero :
    diamondNorm (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) = 0 := by
  unfold diamondNorm
  by_cases hne : Nonempty ι
  · let _ := hne
    obtain ⟨ψ⟩ := (inferInstance : Nonempty (UnitVec ι))
    have hge := traceNorm_le_diamondNorm (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
      ψ.isDensityMatrix_pureState
    simp only [LinearMap.zero_apply, Matrix.traceNorm_zero] at hge
    have hle : sSup { r : ℝ | ∃ (k : ℕ) (_ : 1 ≤ k) (ρ : Matrix (Fin k × ι) (Fin k × ι) ℂ),
        Cslib.Quantum.IsDensityMatrix ρ ∧
          r = (tensorIdLeft (Fin k) (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) ρ).traceNorm } ≤ 0 := by
      apply Real.sSup_le _ le_rfl
      rintro r ⟨k, _, ρ, _, rfl⟩
      have h0 : tensorIdLeft (Fin k) (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) ρ = 0 := by
        ext ⟨a, i⟩ ⟨b, j⟩; rfl
      rw [h0, Matrix.traceNorm_zero]
    exact le_antisymm hle hge
  · have hemp : { r : ℝ | ∃ (k : ℕ) (_ : 1 ≤ k) (ρ : Matrix (Fin k × ι) (Fin k × ι) ℂ),
        Cslib.Quantum.IsDensityMatrix ρ ∧
          r = (tensorIdLeft (Fin k) (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) ρ).traceNorm } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, _, ρ, hρ, _⟩
      have _ : IsEmpty ι := not_nonempty_iff.mp hne
      have htr : ρ.trace = 0 := by simp [Matrix.trace]
      have := htr.symm.trans hρ.trace_eq_one
      exact zero_ne_one this
    rw [hemp, Real.sSup_empty]

/-- The diamond norm of the difference of two quantum channels is at most `2`. -/
theorem diamondNorm_sub_le_two (Φ₁ Φ₂ : QuantumChannel ι κ) :
    diamondNorm (Φ₁.toLinearMap - Φ₂.toLinearMap) ≤ 2 := by
  unfold diamondNorm
  apply Real.sSup_le _ (by norm_num)
  rintro r ⟨k, _, ρ, hρ, rfl⟩
  have hsub :
      tensorIdLeft (Fin k) (Φ₁.toLinearMap - Φ₂.toLinearMap) ρ =
        tensorIdLeft (Fin k) Φ₁.toLinearMap ρ + (-tensorIdLeft (Fin k) Φ₂.toLinearMap ρ) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [tensorIdLeft_apply, sub_eq_add_neg]
  have hd1 : Cslib.Quantum.IsDensityMatrix (tensorIdLeft (Fin k) Φ₁.toLinearMap ρ) :=
    Φ₁.isDensityMatrix_tensorIdLeft hρ
  have hd2 : Cslib.Quantum.IsDensityMatrix (tensorIdLeft (Fin k) Φ₂.toLinearMap ρ) :=
    Φ₂.isDensityMatrix_tensorIdLeft hρ
  have htr1 (X : Matrix (Fin k × κ) (Fin k × κ) ℂ) (hX : Cslib.Quantum.IsDensityMatrix X) :
      X.traceNorm = 1 := by
    change (CFC.sqrt (Xᴴ * X)).trace.re = 1
    have hsq : X * X = Xᴴ * X := by rw [hX.posSemidef.isHermitian.eq]
    rw [CFC.sqrt_unique hsq hX.posSemidef.nonneg, hX.trace_eq_one, Complex.one_re]
  rw [hsub]
  calc
    (tensorIdLeft (Fin k) Φ₁.toLinearMap ρ +
        (-tensorIdLeft (Fin k) Φ₂.toLinearMap ρ)).traceNorm
        ≤ (tensorIdLeft (Fin k) Φ₁.toLinearMap ρ).traceNorm +
          (-tensorIdLeft (Fin k) Φ₂.toLinearMap ρ).traceNorm :=
          Matrix.traceNorm_add_le _ _
    _ = 1 + 1 := by rw [Matrix.traceNorm_neg, htr1 _ hd1, htr1 _ hd2]
    _ = 2 := by norm_num

/-- **Definition 2.1 (Entanglement fidelity, `def:entanglement_fid`, `main.tex:218-223`)**:
`F(Φ₁, Φ₂) := F((Φ₁ ⊗ I)(|ϕ⁺⟩⟨ϕ⁺|), (Φ₂ ⊗ I)(|ϕ⁺⟩⟨ϕ⁺|))`. -/
noncomputable def entanglementFidelity [DecidableEq ι] (Φ₁ Φ₂ : QuantumChannel ι κ) : ℝ :=
  fidelity
    (tensorIdRight ι Φ₁.toLinearMap (Cslib.Quantum.pureState (Cslib.Quantum.maxEntangled ι)))
    (tensorIdRight ι Φ₂.toLinearMap (Cslib.Quantum.pureState (Cslib.Quantum.maxEntangled ι)))

/-- **Definition 2.2 (Worst-case fidelity, `def:wc_fid`, `main.tex:224-229`)**:
`F_wc(Φ₁, Φ₂) := inf_{|ψ_{AB}⟩} F((Φ₁ ⊗ I)(|ψ⟩⟨ψ|), (Φ₂ ⊗ I)(|ψ⟩⟨ψ|))`. -/
noncomputable def worstCaseChannelFidelity [DecidableEq ι] (Φ₁ Φ₂ : QuantumChannel ι κ) : ℝ :=
  sInf { r : ℝ | ∃ ψ : UnitVec (ι × ι),
    r = fidelity
      (tensorIdRight ι Φ₁.toLinearMap ψ.pureState)
      (tensorIdRight ι Φ₂.toLinearMap ψ.pureState) }

/-- Probability Haar measure on the compact unitary group `U(α)`. -/
noncomputable def haarUnitaryMeasure (α : Type*) [Fintype α] [DecidableEq α] :
    @MeasureTheory.Measure (Matrix.unitaryGroup α ℂ) (borel (Matrix.unitaryGroup α ℂ)) :=
  let _ : MeasurableSpace (Matrix.unitaryGroup α ℂ) := borel (Matrix.unitaryGroup α ℂ)
  let _ : BorelSpace (Matrix.unitaryGroup α ℂ) := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup α ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  MeasureTheory.Measure.haarMeasure K

/-- **Definition 2.3 (Average fidelity, `def:ac_fid`, `main.tex:232-237`)**:
`f(Φ) := ∫_U ⟨Uψ₀| Φ(|Uψ₀⟩⟨Uψ₀|) |Uψ₀⟩ dμ_Haar(U)` for a fixed reference unit vector `ψ₀`. -/
noncomputable def averageChannelFidelity [DecidableEq ι] [Nonempty ι] (Φ : QuantumChannel ι ι) :
    ℝ :=
  let _ : MeasurableSpace (Matrix.unitaryGroup ι ℂ) := borel (Matrix.unitaryGroup ι ℂ)
  let ψ₀ : UnitVec ι := UnitVec.ket (Classical.arbitrary ι)
  ∫ U : Matrix.unitaryGroup ι ℂ,
    fidelity (ψ₀.unitaryAct U).pureState (Φ (ψ₀.unitaryAct U).pureState)
      ∂(haarUnitaryMeasure ι)

end DiamondAndChannelFidelity

end Papers.arxiv_2402_18356
