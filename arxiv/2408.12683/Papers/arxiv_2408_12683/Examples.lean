module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski, "New
   Bounds on Quantum Sample Complexity of Measurement Classes", arXiv:2408.12683 (v1),
   https://arxiv.org/abs/2408.12683v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2408_12683.ShadowRiskMinimization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Concrete Quantum Non-Vacuity Witnesses & Discrepancy Counterexamples

Joint non-vacuity witness on a single qubit (`Fin 2`) with an infinite non-commuting measurement
class having two extreme points under the 24-element Clifford unitary 3-design, together with four
genuine-carrier single-qubit counterexamples documenting mathematical discrepancies in
`arXiv:2408.12683v1` under standard Lean axioms (see `Corollary1Counterexample.lean` for Note 5).

## Source correspondence

- Section III.C (Theorem 1 & Corollary 1, `main.tex:408–426`): joint non-vacuity witness
  (`qubitZObservable`, `qubitXObservable`, `qubitZ_qubitX_noncommuting`, `qubitSegmentClass`,
  `qubitSegmentClass_infinite`, `extremeConceptClass_qubitSegmentClass`,
  `qubitSegmentClass_joint_witness`).
- Note 1 (`main.tex:290`): `counterexample_shadowChannel_not_injective`.
- Note 2 (Definition 2, `main.tex:345–352`): `literalDef2ShadowNormSq`,
  `counterexample_def2_swapped_conjugation`.
- Note 3 (Proposition 1 & Corollary 2, `main.tex:359–362, 471–502`): `skewedQubitEnsemble`,
  `isTomographicallyComplete_skewedQubitEnsemble`,
  `counterexample_prop1_no_universal_subgaussian_constant`,
  `counterexample_cor2_requires_small_epsilon`.
- Note 4 (Theorem 1, `main.tex:408–416, 545–586`): `constZeroObservable`, `constOneObservable`,
  `constConceptClass`, `extremeClassShadowNormSq_constConceptClass_eq_zero`,
  `biasedLabelMeasure`, `variance_singleShadowLoss_constZero_balanced`,
  `counterexample_theorem1_zero_shadowNorm_pos_sampleComplexity`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical discussion of the counterexamples
formalized below and in `Corollary1Counterexample.lean`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder NNReal ENNReal
open MeasureTheory ProbabilityTheory QuantumInformation

namespace Papers.arxiv_2408_12683

section MatrixHelpers

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]; norm_cast; rw [Real.mul_self_sqrt (by norm_num)]; push_cast; rfl

private lemma mul_single_mul_conjTranspose_apply {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (j a b : d) :
    (U * Matrix.single j j (1 : ℂ) * Uᴴ) a b = U a j * star (U b j) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and]

private lemma single_zero_eq_diagonal :
    Matrix.single (0 : Fin 2) 0 (1 : ℂ) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

private lemma single_one_eq_diagonal :
    Matrix.single (1 : Fin 2) 1 (1 : ℂ) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

private lemma single_one_add_single_zero :
    (Matrix.single (1 : Fin 2) 1 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) +
      Matrix.single 0 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma trace_pauliX_mul_basis0 :
    (Matrix.qubitPauliX * basisDensityMatrix (0 : Fin 2)).trace.re = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Matrix.qubitPauliX_def, basisDensityMatrix_apply]

end MatrixHelpers

/-! ### 1. Joint Non-Vacuity Witness: Infinite Non-Commuting Qubit Class -/

section NonVacuityWitness

/-- Computational-basis (`Z`-axis) projective measurement on a single qubit (`Fin 2`). -/
def qubitZObservable : QuantumObservable (Fin 2) Bool :=
  QuantumObservable.mk
    (fun b ↦ CStarMatrix.ofMatrix (if b then Matrix.single 1 1 1 else Matrix.single 0 0 1))
    (fun b ↦ by
      rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
      cases b
      · change (Matrix.single (0 : Fin 2) 0 (1 : ℂ)).PosSemidef
        rw [single_zero_eq_diagonal]
        exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
      · change (Matrix.single (1 : Fin 2) 1 (1 : ℂ)).PosSemidef
        rw [single_one_eq_diagonal]
        exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp)
    (by
      rw [Fintype.sum_bool]
      change (CStarMatrix.ofMatrixₗ (R := ℂ)) (Matrix.single 1 1 1) +
        (CStarMatrix.ofMatrixₗ (R := ℂ)) (Matrix.single 0 0 1) =
        (CStarMatrix.ofMatrixₗ (R := ℂ)) 1
      rw [← map_add, single_one_add_single_zero])

/-- Effect evaluation of `qubitZObservable`. -/
@[simp, grind =] theorem qubitZObservable_apply (b : Bool) :
    qubitZObservable b =
      CStarMatrix.ofMatrix (if b then Matrix.single 1 1 1 else Matrix.single 0 0 1) := by rfl

/-- Hadamard-basis (`X`-axis) projective measurement on a single qubit (`Fin 2`). -/
def qubitXObservable : QuantumObservable (Fin 2) Bool :=
  QuantumObservable.mk
    (fun b ↦ CStarMatrix.ofMatrix (Matrix.qubitHadamard *
      (if b then Matrix.single 1 1 1 else Matrix.single 0 0 1) * Matrix.qubitHadamardᴴ))
    (fun b ↦ by
      rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
      have hpsd : (if b then Matrix.single (1 : Fin 2) 1 (1 : ℂ)
          else Matrix.single 0 0 1).PosSemidef := by
        have h := CStarMatrix.nonneg_iff_posSemidef.mp (qubitZObservable.nonneg b)
        simpa [qubitZObservable_apply] using h
      simpa [Matrix.mul_assoc] using hpsd.mul_mul_conjTranspose_same Matrix.qubitHadamard)
    (by
      rw [Fintype.sum_bool]
      change (CStarMatrix.ofMatrixₗ (R := ℂ)) (Matrix.qubitHadamard * Matrix.single 1 1 1 *
        Matrix.qubitHadamardᴴ) + (CStarMatrix.ofMatrixₗ (R := ℂ)) (Matrix.qubitHadamard *
        Matrix.single 0 0 1 * Matrix.qubitHadamardᴴ) = (CStarMatrix.ofMatrixₗ (R := ℂ)) 1
      rw [← map_add]
      refine congrArg (CStarMatrix.ofMatrixₗ (R := ℂ)) ?_
      have hU := Matrix.mem_unitaryGroup_iff.mp Matrix.qubitHadamard_mem_unitaryGroup
      calc Matrix.qubitHadamard * Matrix.single 1 1 1 * Matrix.qubitHadamardᴴ +
            Matrix.qubitHadamard * Matrix.single 0 0 1 * Matrix.qubitHadamardᴴ
          = Matrix.qubitHadamard * ((Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ) +
              Matrix.single 0 0 1) * Matrix.qubitHadamardᴴ := by noncomm_ring
        _ = 1 := by rw [single_one_add_single_zero, Matrix.mul_one]; exact hU)

/-- Effect evaluation of `qubitXObservable`. -/
@[simp, grind =] theorem qubitXObservable_apply (b : Bool) :
    qubitXObservable b = CStarMatrix.ofMatrix (Matrix.qubitHadamard *
      (if b then Matrix.single 1 1 1 else Matrix.single 0 0 1) * Matrix.qubitHadamardᴴ) := by rfl

private lemma qubitXObservable_false_matrix :
    CStarMatrix.ofMatrix.symm (qubitXObservable false) =
      Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]] := by
  change Matrix.qubitHadamard * Matrix.single 0 0 1 * Matrix.qubitHadamardᴴ = _
  ext i j; rw [mul_single_mul_conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.qubitHadamard_def, inv_sqrt_two_mul_self]

private lemma qubitXObservable_true_matrix :
    CStarMatrix.ofMatrix.symm (qubitXObservable true) =
      Matrix.of ![![(1 / 2 : ℂ), -(1 / 2)], ![-(1 / 2), 1 / 2]] := by
  change Matrix.qubitHadamard * Matrix.single 1 1 1 * Matrix.qubitHadamardᴴ = _
  ext i j; rw [mul_single_mul_conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.qubitHadamard_def, inv_sqrt_two_mul_self]

private lemma qubitZObservable_false_01 :
    ((CStarMatrix.ofMatrix.symm (qubitZObservable false)) 0 1).re = 0 := by
  change ((Matrix.single (0 : Fin 2) 0 (1 : ℂ)) 0 1).re = 0; simp

private lemma qubitXObservable_false_01 :
    ((CStarMatrix.ofMatrix.symm (qubitXObservable false)) 0 1).re = 1 / 2 := by
  rw [qubitXObservable_false_matrix]; norm_num

private lemma cstar_entry_re_add_smul (a b : ℝ) (A B : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ((CStarMatrix.ofMatrix.symm (a • A + b • B)) 0 1).re =
      a * ((CStarMatrix.ofMatrix.symm A) 0 1).re +
        b * ((CStarMatrix.ofMatrix.symm B) 0 1).re := by
  change (a • (CStarMatrix.ofMatrix.symm A) 0 1 + b • (CStarMatrix.ofMatrix.symm B) 0 1).re = _
  simp [Complex.real_smul]

/-- `qubitZObservable` and `qubitXObservable` are genuinely non-commuting quantum measurements. -/
theorem qubitZ_qubitX_noncommuting :
    CStarMatrix.ofMatrix.symm (qubitZObservable false) *
        CStarMatrix.ofMatrix.symm (qubitXObservable false) ≠
      CStarMatrix.ofMatrix.symm (qubitXObservable false) *
        CStarMatrix.ofMatrix.symm (qubitZObservable false) := by
  intro h
  have h01 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) h
  have hZ : CStarMatrix.ofMatrix.symm (qubitZObservable false) = Matrix.single 0 0 1 := rfl
  rw [hZ, qubitXObservable_false_matrix] at h01
  simp [Matrix.mul_apply] at h01

/-- `qubitZObservable` and `qubitXObservable` are distinct observables. -/
theorem qubitZObservable_ne_qubitXObservable : qubitZObservable ≠ qubitXObservable := by
  intro h; apply qubitZ_qubitX_noncommuting; rw [h]

/-- Infinite non-commuting single-qubit measurement class formed as the convex closure of
`{qubitZObservable, qubitXObservable}`. -/
def qubitSegmentClass : Set (QuantumObservable (Fin 2) Bool) :=
  convexClosure {qubitZObservable, qubitXObservable}

/-- `qubitZObservable` belongs to `qubitSegmentClass`. -/
theorem qubitZObservable_mem_qubitSegmentClass : qubitZObservable ∈ qubitSegmentClass :=
  subset_convexClosure _ (by simp)

/-- `qubitXObservable` belongs to `qubitSegmentClass`. -/
theorem qubitXObservable_mem_qubitSegmentClass : qubitXObservable ∈ qubitSegmentClass :=
  subset_convexClosure _ (by simp)

/-- `qubitSegmentClass` is nonempty. -/
theorem qubitSegmentClass_nonempty : qubitSegmentClass.Nonempty :=
  ⟨qubitZObservable, qubitZObservable_mem_qubitSegmentClass⟩

/-- `qubitSegmentClass` is infinite (contains the full real segment between `M_Z` and `M_X`). -/
theorem qubitSegmentClass_infinite : qubitSegmentClass.Infinite := by
  have hseg : Set.image (fun t : ℝ ↦ (1 - t) • effectVec qubitZObservable +
      t • effectVec qubitXObservable) (Set.Icc (0 : ℝ) 1) ⊆
      effectVec '' qubitSegmentClass := by
    rintro _ ⟨t, ht, rfl⟩
    rw [qubitSegmentClass, image_effectVec_convexClosure]
    refine subset_closure ?_
    have hz : effectVec qubitZObservable ∈ effectVec '' {qubitZObservable, qubitXObservable} :=
      ⟨qubitZObservable, by simp, rfl⟩
    have hx : effectVec qubitXObservable ∈ effectVec '' {qubitZObservable, qubitXObservable} :=
      ⟨qubitXObservable, by simp, rfl⟩
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hz) (subset_convexHull ℝ _ hx)
      (by linarith [ht.2]) ht.1 (by ring)
  have hinj : Set.InjOn (fun t : ℝ ↦ (1 - t) • effectVec qubitZObservable +
      t • effectVec qubitXObservable) (Set.Icc (0 : ℝ) 1) := by
    intro t₁ _ t₂ _ heq
    have h01 := congr_arg (fun F : Bool → CStarMatrix (Fin 2) (Fin 2) ℂ ↦
      ((CStarMatrix.ofMatrix.symm (F false)) 0 1).re) heq
    simp only [Pi.add_apply, Pi.smul_apply, cstar_entry_re_add_smul, effectVec_apply,
      qubitZObservable_false_01, qubitXObservable_false_01] at h01
    linarith
  have hinf : (effectVec '' qubitSegmentClass).Infinite :=
    ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image hinj).mono hseg
  exact hinf.of_image effectVec

/-- Extreme points of `qubitSegmentClass` are precisely `{qubitZObservable, qubitXObservable}`. -/
theorem extremeConceptClass_qubitSegmentClass :
    extremeConceptClass qubitSegmentClass = {qubitZObservable, qubitXObservable} := by
  have hfin : ({qubitZObservable, qubitXObservable} :
      Set (QuantumObservable (Fin 2) Bool)).Finite :=
    (Set.finite_singleton _).insert _
  have hclosed : IsClosed (convexHull ℝ (effectVec ''
      ({qubitZObservable, qubitXObservable} : Set (QuantumObservable (Fin 2) Bool)))) :=
    (hfin.image effectVec).isClosed_convexHull ℝ
  have hcc : convexClosure qubitSegmentClass = qubitSegmentClass := by
    apply Set.image_injective.mpr effectVec_injective
    rw [image_effectVec_convexClosure, qubitSegmentClass, image_effectVec_convexClosure,
      hclosed.closure_eq, (convex_convexHull ℝ _).convexHull_eq, hclosed.closure_eq]
  have himg : effectVec '' extremeConceptClass qubitSegmentClass =
      effectVec '' ({qubitZObservable, qubitXObservable} :
        Set (QuantumObservable (Fin 2) Bool)) := by
    rw [image_effectVec_extremeConceptClass, ← image_effectVec_convexClosure, hcc,
      qubitSegmentClass, image_effectVec_convexClosure, hclosed.closure_eq, Set.image_pair,
      convexHull_pair]
    ext v; constructor
    · intro hv
      rcases mem_extremePoints.mp hv with ⟨hmem, hex⟩
      rcases hmem with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
      by_cases h1 : t₁ = 0
      · subst h1; have : t₂ = 1 := by linarith
        subst this; simp
      · by_cases h2 : t₂ = 0
        · subst h2; have : t₁ = 1 := by linarith
          subst this; simp
        · have hopen : t₁ • effectVec qubitZObservable + t₂ • effectVec qubitXObservable ∈
              openSegment ℝ (effectVec qubitZObservable) (effectVec qubitXObservable) :=
            ⟨t₁, t₂, lt_of_le_of_ne ht₁ (Ne.symm h1), lt_of_le_of_ne ht₂ (Ne.symm h2), hsum, rfl⟩
          have hza := hex (effectVec qubitZObservable) (left_mem_segment ℝ _ _)
            (effectVec qubitXObservable) (right_mem_segment ℝ _ _) hopen
          exact absurd (effectVec_injective (hza.1.trans hza.2.symm))
            qubitZObservable_ne_qubitXObservable
    · intro hv
      rcases hv with rfl | rfl
      · refine mem_extremePoints.mpr ⟨left_mem_segment ℝ _ _, fun x hx y hy hopen ↦ ?_⟩
        rcases hx with ⟨a₁, a₂, ha₁, ha₂, hasum, rfl⟩
        rcases hy with ⟨b₁, b₂, hb₁, hb₂, hbsum, rfl⟩
        rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hcsum, hcomb⟩
        have h01 := congr_arg (fun F : Bool → CStarMatrix (Fin 2) (Fin 2) ℂ ↦
          ((CStarMatrix.ofMatrix.symm (F false)) 0 1).re) hcomb
        simp only [Pi.add_apply, Pi.smul_apply, cstar_entry_re_add_smul, effectVec_apply,
          qubitZObservable_false_01, qubitXObservable_false_01] at h01
        have ha2 : a₂ = 0 := by nlinarith
        have hb2 : b₂ = 0 := by nlinarith
        have ha1 : a₁ = 1 := by linarith
        have hb1 : b₁ = 1 := by linarith
        subst ha2; subst hb2; subst ha1; subst hb1; simp
      · refine mem_extremePoints.mpr ⟨right_mem_segment ℝ _ _, fun x hx y hy hopen ↦ ?_⟩
        rcases hx with ⟨a₁, a₂, ha₁, ha₂, hasum, rfl⟩
        rcases hy with ⟨b₁, b₂, hb₁, hb₂, hbsum, rfl⟩
        rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hcsum, hcomb⟩
        have h01 := congr_arg (fun F : Bool → CStarMatrix (Fin 2) (Fin 2) ℂ ↦
          ((CStarMatrix.ofMatrix.symm (F false)) 0 1).re) hcomb
        simp only [Pi.add_apply, Pi.smul_apply, cstar_entry_re_add_smul, effectVec_apply,
          qubitZObservable_false_01, qubitXObservable_false_01] at h01
        have ha2 : a₂ = 1 := by nlinarith
        have hb2 : b₂ = 1 := by nlinarith
        have ha1 : a₁ = 0 := by linarith
        have hb1 : b₁ = 0 := by linarith
        subst ha2; subst hb2; subst ha1; subst hb1; simp
  exact Set.image_injective.mpr effectVec_injective himg

/-- `extremeConceptClass qubitSegmentClass` is finite with cardinality `2`. -/
theorem extremeConceptClass_qubitSegmentClass_finite :
    (extremeConceptClass qubitSegmentClass).Finite := by
  rw [extremeConceptClass_qubitSegmentClass]; exact (Set.finite_singleton _).insert _

/-- Exact cardinality `(extremeConceptClass qubitSegmentClass).ncard = 2`. -/
theorem ncard_extremeConceptClass_qubitSegmentClass :
    (extremeConceptClass qubitSegmentClass).ncard = 2 := by
  rw [extremeConceptClass_qubitSegmentClass, Set.ncard_pair qubitZObservable_ne_qubitXObservable]

private lemma condLossOp_zeroOneLoss_qubitZ_hs (y : Bool) :
    (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss qubitZObservable y) *
      CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss qubitZObservable y)).trace.re ≤ 1 := by
  rw [ofMatrix_symm_condLossOp, Fintype.sum_bool]
  cases y <;> simp [zeroOneLoss_apply, qubitZObservable_apply, Matrix.trace]

private lemma condLossOp_zeroOneLoss_qubitX_hs (y : Bool) :
    (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss qubitXObservable y) *
      CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss qubitXObservable y)).trace.re ≤ 1 := by
  rw [ofMatrix_symm_condLossOp, Fintype.sum_bool]
  cases y
  · have hsimp : (zeroOneLoss false true : ℂ) • CStarMatrix.ofMatrix.symm (qubitXObservable true) +
        (zeroOneLoss false false : ℂ) • CStarMatrix.ofMatrix.symm (qubitXObservable false) =
        CStarMatrix.ofMatrix.symm (qubitXObservable true) := by simp [zeroOneLoss_apply]
    rw [hsimp, qubitXObservable_true_matrix]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  · have hsimp : (zeroOneLoss true true : ℂ) • CStarMatrix.ofMatrix.symm (qubitXObservable true) +
        (zeroOneLoss true false : ℂ) • CStarMatrix.ofMatrix.symm (qubitXObservable false) =
        CStarMatrix.ofMatrix.symm (qubitXObservable false) := by simp [zeroOneLoss_apply]
    rw [hsimp, qubitXObservable_false_matrix]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num

/-- Joint non-vacuity witness instantiating Theorem 1, Corollary 1, and unconditional single-qubit
agnostic QPAC learnability on the infinite non-commuting class `qubitSegmentClass` with the
24-element Clifford 3-design `Matrix.singleQubitClifford` and `0`–`1` loss. -/
theorem qubitSegmentClass_joint_witness :
    qubitSegmentClass.Infinite ∧
    (∃ M₁ ∈ qubitSegmentClass, ∃ M₂ ∈ qubitSegmentClass,
      CStarMatrix.ofMatrix.symm (M₁ false) * CStarMatrix.ofMatrix.symm (M₂ false) ≠
        CStarMatrix.ofMatrix.symm (M₂ false) * CStarMatrix.ofMatrix.symm (M₁ false)) ∧
    (extremeConceptClass qubitSegmentClass).ncard = 2 ∧
    IsAgnoQPACLearnable qubitSegmentClass zeroOneLoss ∧
    (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      quantumSampleComplexity qubitSegmentClass zeroOneLoss ε δ ≤
        Nat.ceil (((2 * (3 * (1 : ℝ) + 1 ^ 2 / 4) +
          2 * qsrmRangeBound Matrix.singleQubitClifford
            (isTomographicallyComplete_of_isUnitaryDesign_three
              Matrix.isUnitaryDesign_three_singleQubitClifford)
            qubitSegmentClass qubitSegmentClass_nonempty
            extremeConceptClass_qubitSegmentClass_finite zeroOneLoss 1 * (ε / 3) / 3) /
            (ε / 3) ^ 2) * Real.log (4 / δ))) := by
  have hl : IsBoundedLoss zeroOneLoss 1 := isUnitBoundedLoss_iff.mp isUnitBoundedLoss_zeroOneLoss
  refine ⟨qubitSegmentClass_infinite,
    ⟨qubitZObservable, qubitZObservable_mem_qubitSegmentClass, qubitXObservable,
      qubitXObservable_mem_qubitSegmentClass, qubitZ_qubitX_noncommuting⟩,
    ncard_extremeConceptClass_qubitSegmentClass,
    isAgnoQPACLearnable_qubit_of_finite_extremeConceptClass qubitSegmentClass_nonempty
      extremeConceptClass_qubitSegmentClass_finite zero_le_one hl,
    fun hε hδ ↦ ?_⟩
  have hK : ∀ M ∈ extremeConceptClass qubitSegmentClass, ∀ y : Bool,
      (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss M y) *
        CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss M y)).trace.re ≤ (1 : ℝ) := by
    intro M hM y
    rw [extremeConceptClass_qubitSegmentClass] at hM
    rcases hM with rfl | rfl
    · exact condLossOp_zeroOneLoss_qubitZ_hs y
    · exact condLossOp_zeroOneLoss_qubitX_hs y
  have hbd := quantumSampleComplexity_le_hs_bernstein_singleQubitClifford
    qubitSegmentClass_nonempty extremeConceptClass_qubitSegmentClass_finite zero_le_one
    (by norm_num : (0 : ℝ) ≤ 3 * 1) hl hK hε hδ
  rwa [ncard_extremeConceptClass_qubitSegmentClass, Nat.cast_ofNat,
    show (2 : ℝ) * 2 = 4 by norm_num] at hbd

end NonVacuityWitness

/-! ### 2. Note 1 Counterexample (`main.tex:290`): Non-Invertible Shadow Channel -/

section Erratum1Counterexample

/-- Counterexample to `main.tex:290` ("`Γ` is a linear mapping on `B(H)` and hence has an
inverse"): on a single qubit (`Fin 2`), the singleton unitary ensemble `{1}` yields a linear
channel `shadowChannel {1}` that annihilates `Matrix.qubitPauliX ≠ 0` and is therefore neither
injective nor tomographically complete. -/
theorem counterexample_shadowChannel_not_injective :
    let S : Finset (Matrix (Fin 2) (Fin 2) ℂ) := {1}
    S.Nonempty ∧
    (∀ U ∈ S, U ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    Matrix.qubitPauliX ≠ 0 ∧
    shadowChannel S Matrix.qubitPauliX = 0 ∧
    ¬ Function.Injective (shadowChannel S) ∧
    ¬ IsTomographicallyComplete S := by
  intro S
  have hne : S.Nonempty := Finset.singleton_nonempty 1
  have hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    intro U hmem; rw [Finset.mem_singleton.mp hmem]; exact OneMemClass.one_mem _
  have hXne : Matrix.qubitPauliX ≠ 0 := by
    intro h
    have h01 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) h
    simp [Matrix.qubitPauliX_def] at h01
  have hkill : shadowChannel S Matrix.qubitPauliX = 0 := by
    rw [shadowChannel_apply, Matrix.empiricalShadowChannel_def]
    simp only [S, Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fin.sum_univ_two,
      Matrix.qubitPauliX_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_smul, add_zero]
  have hninj : ¬ Function.Injective (shadowChannel S) := fun hinj ↦
    hXne (hinj (hkill.trans (map_zero _).symm))
  exact ⟨hne, hU, hXne, hkill, hninj, fun htc ↦ hninj htc.injective⟩

end Erratum1Counterexample

/-! ### 3. Note 2 Counterexample (Definition 2, `main.tex:345–352`): Swapped Conjugation -/

section Erratum2Counterexample

/-- Literal squared expression from Definition 2 (`main.tex:345–352`), which omits `𝔼_{U ∈ S}` and
writes `U Γ⁻¹[O] U†` instead of `U† Γ⁻¹[O] U`. -/
def literalDef2ShadowNormSq {d : Type*} [Fintype d] [DecidableEq d]
    (S : Finset (Matrix d d ℂ)) (hS : IsTomographicallyComplete S)
    (U O : Matrix d d ℂ) : ℝ :=
  sSup { r : ℝ | ∃ σ : Matrix d d ℂ, σ.IsDensityMatrix ∧
    r = ∑ j : d, ((Uᴴ * σ * U) j j).re *
      (((U * shadowChannelInv S hS O * Uᴴ) j j).re) ^ 2 }

/-- Counterexample to the literal formula in Definition 2 (`main.tex:345–352`): for the 24-element
Clifford 3-design `S = Matrix.singleQubitClifford`, `U = H * S ∈ S`, and `O = σ_X`, the literal
Definition 2 expression vanishes identically (`= 0`) for every density matrix `σ`, strictly below
the true shadow variance at `ρ = |0⟩⟨0|`. -/
theorem counterexample_def2_swapped_conjugation :
    let S := Matrix.singleQubitClifford
    let hS := isTomographicallyComplete_of_isUnitaryDesign_three
      Matrix.isUnitaryDesign_three_singleQubitClifford
    let U := Matrix.qubitHadamard * Matrix.qubitPhaseS
    U ∈ S ∧
    Matrix.qubitPauliX.IsHermitian ∧
    literalDef2ShadowNormSq S hS U Matrix.qubitPauliX = 0 ∧
    (0 : ℝ) < Var[fun ω : ShadowOutcome (Fin 2) S ↦
      (Matrix.qubitPauliX * classicalShadow S hS ω).trace.re;
      shadowOutcomeMeasure S hS (basisDensityMatrix (0 : Fin 2))
        (isDensityMatrix_basisDensityMatrix 0)] := by
  intro S hS U
  have hUmem : U ∈ S := by
    rw [Matrix.mem_singleQubitClifford_iff]
    refine ⟨Matrix.qubitHadamard * Matrix.qubitPhaseS, ?_, 1,
      Matrix.mem_pauliFour_iff.mpr (Or.inl rfl), by simp [U]⟩
    rw [Matrix.mem_cliffordSix_iff]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hXherm : Matrix.qubitPauliX.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.qubitPauliX_def]
  have hinvX : shadowChannelInv S hS Matrix.qubitPauliX = (3 : ℂ) • Matrix.qubitPauliX := by
    have h2 : Matrix.IsUnitaryDesign 2 S := Matrix.isUnitaryDesign_two_singleQubitClifford
    rw [show hS = isTomographicallyComplete_of_isUnitaryDesign_two h2 from rfl,
      shadowChannelInv_eq_twoDesignShadowInverse h2, Matrix.twoDesignShadowInverse_def]
    have htr : Matrix.qubitPauliX.trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.qubitPauliX_def]
    simp only [htr, Fintype.card_fin, Nat.cast_ofNat, zero_smul, sub_zero]; norm_num
  have hdiag0 : ∀ j : Fin 2, ((U * shadowChannelInv S hS Matrix.qubitPauliX * Uᴴ) j j).re = 0 := by
    rw [hinvX]; intro j
    fin_cases j <;>
      simp [U, Matrix.qubitHadamard_def, Matrix.qubitPhaseS_def, Matrix.qubitPauliX_def,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.mul_re]
  have hlit0 : literalDef2ShadowNormSq S hS U Matrix.qubitPauliX = 0 := by
    rw [literalDef2ShadowNormSq]
    have hset : { r : ℝ | ∃ σ : Matrix (Fin 2) (Fin 2) ℂ, σ.IsDensityMatrix ∧
        r = ∑ j : Fin 2, ((Uᴴ * σ * U) j j).re *
          (((U * shadowChannelInv S hS Matrix.qubitPauliX * Uᴴ) j j).re) ^ 2 } = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨σ, _, rfl⟩; simp only [Fin.sum_univ_two, hdiag0]; ring
      · rintro rfl
        exact ⟨basisDensityMatrix 0, isDensityMatrix_basisDensityMatrix 0, by
          simp only [Fin.sum_univ_two, hdiag0]; ring⟩
    rw [hset, csSup_singleton]
  have hvar_pos : (0 : ℝ) < Var[fun ω : ShadowOutcome (Fin 2) S ↦
      (Matrix.qubitPauliX * classicalShadow S hS ω).trace.re;
      shadowOutcomeMeasure S hS (basisDensityMatrix (0 : Fin 2))
        (isDensityMatrix_basisDensityMatrix 0)] := by
    let ρ := basisDensityMatrix (0 : Fin 2)
    have hρ := isDensityMatrix_basisDensityMatrix (0 : Fin 2)
    let μ := shadowOutcomeMeasure S hS ρ hρ
    let f : ShadowOutcome (Fin 2) S → ℝ := fun ω ↦
      (Matrix.qubitPauliX * classicalShadow S hS ω).trace.re
    have hmean : ∫ ω, f ω ∂μ = 0 := by
      rw [integral_re_trace_classicalShadow S hS Matrix.qubitPauliX ρ hρ]
      exact trace_pauliX_mul_basis0
    have hvar_eq : Var[f; μ] = ∫ ω, (f ω) ^ 2 ∂μ := by
      rw [ProbabilityTheory.variance_eq_integral (Measurable.of_discrete.aemeasurable), hmean]
      simp
    rw [hvar_eq, integral_shadowOutcomeMeasure S hS ρ hρ]
    have hHmem : Matrix.qubitHadamard ∈ S := by
      rw [Matrix.mem_singleQubitClifford_iff]
      exact ⟨Matrix.qubitHadamard, Matrix.mem_cliffordSix_iff.mpr (Or.inr (Or.inl rfl)), 1,
        Matrix.mem_pauliFour_iff.mpr (Or.inl rfl), by simp⟩
    let ω₀ : ShadowOutcome (Fin 2) S := ⟨⟨Matrix.qubitHadamard, hHmem⟩, 0⟩
    have hterm_pos : 0 < bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
        (CStarMatrix.ofMatrix ρ) ω₀ * (f ω₀) ^ 2 := by
      have hbp : bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
          (CStarMatrix.ofMatrix ρ) ω₀ = (S.card : ℝ)⁻¹ * (1 / 2) := by
        rw [bornProb_shadowSampleObservable S hS.nonempty hS.unitary ρ ω₀]
        congr 1
        have hc : (Matrix.qubitHadamardᴴ * ρ * Matrix.qubitHadamard) 0 0 = (1 / 2 : ℂ) := by
          simpa [ρ, Matrix.qubitHadamard_def, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.conjTranspose_apply, basisDensityMatrix_apply] using inv_sqrt_two_mul_self
        rw [show ω₀.unitary.1 = Matrix.qubitHadamard from rfl, show ω₀.basisIdx = 0 from rfl, hc]
        norm_num
      have hf0 : f ω₀ = 3 := by
        dsimp only [f, ω₀]
        rw [re_trace_mul_classicalShadow S hS Matrix.qubitPauliX, hinvX]
        have hc : (Matrix.qubitHadamardᴴ * ((3 : ℂ) • Matrix.qubitPauliX) *
            Matrix.qubitHadamard) 0 0 = (3 : ℂ) := by
          calc (Matrix.qubitHadamardᴴ * ((3 : ℂ) • Matrix.qubitPauliX) *
                Matrix.qubitHadamard) 0 0
              = (6 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by
                simp [Matrix.qubitHadamard_def, Matrix.qubitPauliX_def, Matrix.mul_apply,
                  Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring
            _ = 3 := by rw [inv_sqrt_two_mul_self]; norm_num
        rw [hc]; norm_num
      have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.nonempty.card_pos
      rw [hbp, hf0]; positivity
    have hnn : ∀ ω : ShadowOutcome (Fin 2) S,
        0 ≤ bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
          (CStarMatrix.ofMatrix ρ) ω * (f ω) ^ 2 := fun ω ↦
      mul_nonneg (bornProb_nonneg _ (by rwa [CStarMatrix.isDensityMatrix_def,
        Equiv.symm_apply_apply]) ω) (sq_nonneg _)
    calc (0 : ℝ) < bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
          (CStarMatrix.ofMatrix ρ) ω₀ * (f ω₀) ^ 2 := hterm_pos
      _ ≤ ∑ ω : ShadowOutcome (Fin 2) S,
          bornProb (shadowSampleObservable S hS.nonempty hS.unitary)
            (CStarMatrix.ofMatrix ρ) ω * (f ω) ^ 2 :=
        Finset.single_le_sum (fun ω _ ↦ hnn ω) (Finset.mem_univ ω₀)
  exact ⟨hUmem, hXherm, hlit0, hvar_pos⟩

end Erratum2Counterexample

/-! ### 4. Note 3 Counterexample (Proposition 1 & Corollary 2, `main.tex:359–362, 471–502`) -/

section Erratum3Counterexample

private def diagPhaseGate (m : ℕ) (k : Fin m) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.exp (Complex.I * ((k.1 + 1 : ℝ) / (m + 1 : ℝ)))]

private lemma exp_I_mul_conj_self (θ : ℝ) :
    Complex.exp (Complex.I * θ) * (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]; simp

private lemma diagPhaseGate_mem_unitaryGroup (m : ℕ) (k : Fin m) :
    diagPhaseGate m k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hz : Complex.exp (Complex.I * ((((k.1 : ℂ) + 1) / ((m : ℂ) + 1)))) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((((k.1 : ℂ) + 1) / ((m : ℂ) + 1))))) = 1 := by
    have hc : (((k.1 : ℂ) + 1) / ((m : ℂ) + 1)) =
        ((((k.1 : ℝ) + 1) / ((m : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc]; exact exp_I_mul_conj_self _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagPhaseGate, Matrix.mul_apply, Fin.sum_univ_two, hz]

private lemma diagPhaseGate_injective (m : ℕ) : Function.Injective (diagPhaseGate m) := by
  intro k₁ k₂ h
  have h11 : Complex.exp (Complex.I * ((((k₁.1 : ℝ) + 1) / ((m : ℝ) + 1) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((((k₂.1 : ℝ) + 1) / ((m : ℝ) + 1) : ℝ) : ℂ)) := by
    simpa [diagPhaseGate] using congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 1) h
  rw [Complex.exp_eq_exp_iff_exists_int] at h11
  rcases h11 with ⟨n, hn⟩
  have h2pi : (2 * (Real.pi : ℂ)) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; rfl
  rw [h2pi] at hn
  have him : ((k₁.1 : ℝ) + 1) / ((m : ℝ) + 1) =
      ((k₂.1 : ℝ) + 1) / ((m : ℝ) + 1) + (n : ℝ) * (2 * Real.pi) := by
    have hre := congr_arg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, one_mul, add_zero, zero_add, mul_zero, mul_one] at hre
    exact hre
  have hpi : (2 : ℝ) * Real.pi > 1 := by linarith [Real.pi_gt_three]
  have hlt1 : (((k₁.1 : ℝ) + 1) / ((m : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.succ_lt_succ k₁.2
  have hlt2 : (((k₂.1 : ℝ) + 1) / ((m : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.succ_lt_succ k₂.2
  have hpos1 : (0 : ℝ) < ((k₁.1 : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
  have hpos2 : (0 : ℝ) < ((k₂.1 : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      nlinarith
  subst hn0; simp only [Int.cast_zero, zero_mul, add_zero] at him
  have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hk : (k₁.1 : ℝ) = k₂.1 := by have := (div_left_inj₀ hm0).mp him; linarith
  exact Fin.ext (by exact_mod_cast hk)

private def qubitYGate : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.qubitPhaseS * Matrix.qubitHadamard

private lemma qubitYGate_mem_unitaryGroup : qubitYGate ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ Matrix.qubitPhaseS_mem_unitaryGroup Matrix.qubitHadamard_mem_unitaryGroup

/-- Skewed tomographically complete single-qubit unitary ensemble with `m` diagonal `Z`-basis
gates plus `H` (`X`-basis) and `S * H` (`Y`-basis), of cardinality `m + 2`. -/
def skewedQubitEnsemble (m : ℕ) : Finset (Matrix (Fin 2) (Fin 2) ℂ) :=
  insert Matrix.qubitHadamard (insert qubitYGate (Finset.univ.image (diagPhaseGate m)))

private lemma qubitHadamard_notMem_diag (m : ℕ) :
    Matrix.qubitHadamard ∉ Finset.univ.image (diagPhaseGate m) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro k hk
  have h01 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) hk
  simp [diagPhaseGate, Matrix.qubitHadamard_def] at h01
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' (Complex.ofReal_eq_zero.mp h01.symm)

private lemma qubitYGate_notMem_diag (m : ℕ) :
    qubitYGate ∉ Finset.univ.image (diagPhaseGate m) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro k hk
  have h01 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) hk
  simp [diagPhaseGate, qubitYGate, Matrix.qubitPhaseS_def, Matrix.qubitHadamard_def,
    Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' (Complex.ofReal_eq_zero.mp h01.symm)

private lemma qubitHadamard_ne_qubitYGate : Matrix.qubitHadamard ≠ qubitYGate := by
  intro h
  have h10 : Complex.I = (1 : ℂ) := by
    simpa [qubitYGate, Matrix.qubitPhaseS_def, Matrix.qubitHadamard_def, Matrix.mul_apply,
      Fin.sum_univ_two] using congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 0) h
  have him := congr_arg Complex.im h10
  norm_num at him

private lemma qubitHadamard_notMem_tail (m : ℕ) :
    Matrix.qubitHadamard ∉ insert qubitYGate (Finset.univ.image (diagPhaseGate m)) := by
  rw [Finset.mem_insert]; push Not
  exact ⟨qubitHadamard_ne_qubitYGate, qubitHadamard_notMem_diag m⟩

/-- Cardinality of `skewedQubitEnsemble m` is `m + 2`. -/
theorem skewedQubitEnsemble_card (m : ℕ) : (skewedQubitEnsemble m).card = m + 2 := by
  rw [skewedQubitEnsemble, Finset.card_insert_of_notMem (qubitHadamard_notMem_tail m),
    Finset.card_insert_of_notMem (qubitYGate_notMem_diag m),
    Finset.card_image_of_injective _ (diagPhaseGate_injective m), Finset.card_univ,
    Fintype.card_fin]

private lemma single_basis_channel_diag (m : ℕ) (k : Fin m) (O : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ j : Fin 2, (((diagPhaseGate m k)ᴴ * O * diagPhaseGate m k) j j) •
      (diagPhaseGate m k * Matrix.single j j 1 * (diagPhaseGate m k)ᴴ) =
      Matrix.of ![![O 0 0, 0], ![0, O 1 1]] := by
  have hz : Complex.exp (Complex.I * (((k.1 : ℂ) + 1) / ((m : ℂ) + 1))) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (((k.1 : ℂ) + 1) / ((m : ℂ) + 1)))) = 1 := by
    have hc : (((k.1 : ℂ) + 1) / ((m : ℂ) + 1)) =
        ((((k.1 : ℝ) + 1) / ((m : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc]; exact exp_I_mul_conj_self _
  ext a b
  rw [Matrix.sum_apply, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_single_mul_conjTranspose_apply]
  fin_cases a <;> fin_cases b
  · simp [diagPhaseGate]
  · simp [diagPhaseGate]
  · simp [diagPhaseGate]
  · have hstep : (((diagPhaseGate m k)ᴴ * O * diagPhaseGate m k) 0 0 *
        (diagPhaseGate m k 1 0 * star (diagPhaseGate m k 1 0)) +
        ((diagPhaseGate m k)ᴴ * O * diagPhaseGate m k) 1 1 *
        (diagPhaseGate m k 1 1 * star (diagPhaseGate m k 1 1))) =
        O 1 1 * (Complex.exp (Complex.I * (((k.1 : ℂ) + 1) / ((m : ℂ) + 1))) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * (((k.1 : ℂ) + 1) / ((m : ℂ) + 1))))) ^ 2 := by
      simp [diagPhaseGate, Matrix.mul_apply, Fin.sum_univ_two]; ring
    exact hstep.trans (by rw [hz]; simp)

private lemma single_basis_channel_H (O : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ j : Fin 2, ((Matrix.qubitHadamardᴴ * O * Matrix.qubitHadamard) j j) •
      (Matrix.qubitHadamard * Matrix.single j j 1 * Matrix.qubitHadamardᴴ) =
      Matrix.of ![![(O 0 0 + O 1 1) / 2, (O 0 1 + O 1 0) / 2],
        ![(O 0 1 + O 1 0) / 2, (O 0 0 + O 1 1) / 2]] := by
  have h4 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, inv_sqrt_two_mul_self]; norm_num
  ext a b
  rw [Matrix.sum_apply, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_single_mul_conjTranspose_apply]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.qubitHadamard_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [h4] <;> ring

private lemma single_basis_channel_Y (O : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ j : Fin 2, ((qubitYGateᴴ * O * qubitYGate) j j) •
      (qubitYGate * Matrix.single j j 1 * qubitYGateᴴ) =
      Matrix.of ![![(O 0 0 + O 1 1) / 2, (O 0 1 - O 1 0) / 2],
        ![(O 1 0 - O 0 1) / 2, (O 0 0 + O 1 1) / 2]] := by
  have h4 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, inv_sqrt_two_mul_self]; norm_num
  ext a b
  rw [Matrix.sum_apply, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_single_mul_conjTranspose_apply]
  fin_cases a <;> fin_cases b <;>
    simp [qubitYGate, Matrix.qubitPhaseS_def, Matrix.qubitHadamard_def, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;> simp [h4, Complex.I_sq] <;> ring

private lemma shadowChannel_skewedQubitEnsemble_apply (m : ℕ) (O : Matrix (Fin 2) (Fin 2) ℂ) :
    shadowChannel (skewedQubitEnsemble m) O =
      ((m + 2 : ℂ)⁻¹) • Matrix.of
        ![![((m + 1 : ℂ) * O 0 0 + O 1 1), O 0 1],
          ![O 1 0, (O 0 0 + (m + 1 : ℂ) * O 1 1)]] := by
  rw [shadowChannel_apply, Matrix.empiricalShadowChannel_def, skewedQubitEnsemble_card,
    skewedQubitEnsemble, Finset.sum_insert (qubitHadamard_notMem_tail m),
    Finset.sum_insert (qubitYGate_notMem_diag m),
    Finset.sum_image (fun a _ b _ h ↦ diagPhaseGate_injective m h)]
  simp_rw [single_basis_channel_diag, single_basis_channel_H, single_basis_channel_Y]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · push_cast; rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For every `m ≥ 1`, `skewedQubitEnsemble m` is tomographically complete on a single qubit. -/
theorem isTomographicallyComplete_skewedQubitEnsemble {m : ℕ} (hm : 1 ≤ m) :
    IsTomographicallyComplete (skewedQubitEnsemble m) := by
  rw [isTomographicallyComplete_def]
  refine ⟨⟨Matrix.qubitHadamard, Finset.mem_insert_self _ _⟩, fun U hU ↦ ?_, fun O₁ O₂ hEq ↦ ?_⟩
  · rw [skewedQubitEnsemble, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hU
    rcases hU with rfl | rfl | ⟨k, _, rfl⟩
    · exact Matrix.qubitHadamard_mem_unitaryGroup
    · exact qubitYGate_mem_unitaryGroup
    · exact diagPhaseGate_mem_unitaryGroup m k
  · rw [shadowChannel_skewedQubitEnsemble_apply, shadowChannel_skewedQubitEnsemble_apply] at hEq
    have hinv_ne : ((m + 2 : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : m + 2 ≠ 0))
    have hmat := smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) hinv_ne hEq
    have h00 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) hmat
    have h01 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) hmat
    have h10 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 0) hmat
    have h11 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 1) hmat
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hsum : O₁ 0 0 + O₁ 1 1 = O₂ 0 0 + O₂ 1 1 := by
      have hm2_ne : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
      apply mul_left_cancel₀ hm2_ne; linear_combination h00 + h11
    have hd00 : O₁ 0 0 = O₂ 0 0 := by
      apply mul_left_cancel₀ hm_ne; linear_combination h00 - hsum
    have hd11 : O₁ 1 1 = O₂ 1 1 := by linear_combination hsum - hd00
    ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma shadowChannelInv_skewedQubitEnsemble_pauliX {m : ℕ} (hm : 1 ≤ m) :
    shadowChannelInv (skewedQubitEnsemble m) (isTomographicallyComplete_skewedQubitEnsemble hm)
      Matrix.qubitPauliX = (m + 2 : ℂ) • Matrix.qubitPauliX := by
  apply (isTomographicallyComplete_skewedQubitEnsemble hm).injective
  rw [shadowChannel_shadowChannelInv, map_smul, shadowChannel_skewedQubitEnsemble_apply,
    smul_smul, mul_inv_cancel₀ (by exact_mod_cast (by omega : m + 2 ≠ 0)), one_smul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.qubitPauliX_def]

private lemma hadamard_conj_pauliX_diag (c : ℂ) :
    (Matrix.qubitHadamardᴴ * (c • Matrix.qubitPauliX) * Matrix.qubitHadamard) 0 0 = c ∧
    (Matrix.qubitHadamardᴴ * (c • Matrix.qubitPauliX) * Matrix.qubitHadamard) 1 1 = -c := by
  constructor
  · calc (Matrix.qubitHadamardᴴ * (c • Matrix.qubitPauliX) * Matrix.qubitHadamard) 0 0
        = (2 : ℂ) * c * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by
          simp [Matrix.qubitHadamard_def, Matrix.qubitPauliX_def, Matrix.mul_apply,
            Fin.sum_univ_two]; ring
      _ = c := by rw [inv_sqrt_two_mul_self]; ring
  · calc (Matrix.qubitHadamardᴴ * (c • Matrix.qubitPauliX) * Matrix.qubitHadamard) 1 1
        = -(2 : ℂ) * c * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by
          simp [Matrix.qubitHadamard_def, Matrix.qubitPauliX_def, Matrix.mul_apply,
            Fin.sum_univ_two]; ring
      _ = -c := by rw [inv_sqrt_two_mul_self]; ring

private lemma yGate_conj_pauliX_diag_re (r : ℝ) (j : Fin 2) :
    ((qubitYGateᴴ * ((r : ℂ) • Matrix.qubitPauliX) * qubitYGate) j j).re = 0 := by
  fin_cases j <;>
    simp [qubitYGate, Matrix.qubitPhaseS_def, Matrix.qubitHadamard_def, Matrix.qubitPauliX_def,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re]

private lemma hadamard_conj_trace_re {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σ.IsDensityMatrix) :
    ((Matrix.qubitHadamardᴴ * σ * Matrix.qubitHadamard) 0 0).re +
      ((Matrix.qubitHadamardᴴ * σ * Matrix.qubitHadamard) 1 1).re = 1 := by
  have htr1 : (Matrix.qubitHadamardᴴ * σ * Matrix.qubitHadamard).trace = 1 := by
    have hHH : Matrix.qubitHadamard * Matrix.qubitHadamardᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp Matrix.qubitHadamard_mem_unitaryGroup
    rw [Matrix.trace_mul_cycle, hHH, Matrix.one_mul, hσ.trace]
  simpa [Matrix.trace, Fin.sum_univ_two] using congr_arg Complex.re htr1

private lemma shadowNormSq_skewedQubitEnsemble_pauliX {m : ℕ} (hm : 1 ≤ m) :
    shadowNormSq (skewedQubitEnsemble m) (isTomographicallyComplete_skewedQubitEnsemble hm)
      (tracelessPart Matrix.qubitPauliX) = (m + 2 : ℝ) := by
  let S := skewedQubitEnsemble m
  let hS := isTomographicallyComplete_skewedQubitEnsemble hm
  have htr : tracelessPart Matrix.qubitPauliX = Matrix.qubitPauliX := by
    rw [tracelessPart_def]
    have h0 : Matrix.qubitPauliX.trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.qubitPauliX_def]
    simp [h0]
  rw [htr, shadowNormSq_def]
  have hthird (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.IsDensityMatrix) :
      Matrix.empiricalShadowThirdMoment S σ (shadowChannelInv S hS Matrix.qubitPauliX) =
        (m + 2 : ℝ) := by
    dsimp only [S, hS]
    rw [shadowChannelInv_skewedQubitEnsemble_pauliX hm, Matrix.empiricalShadowThirdMoment_def,
      skewedQubitEnsemble_card, skewedQubitEnsemble,
      Finset.sum_insert (qubitHadamard_notMem_tail m),
      Finset.sum_insert (qubitYGate_notMem_diag m),
      Finset.sum_image (fun a _ b _ h ↦ diagPhaseGate_injective m h)]
    have hdiag (k : Fin m) : ∑ j : Fin 2, (((diagPhaseGate m k)ᴴ * σ * diagPhaseGate m k) j j).re *
        ((((diagPhaseGate m k)ᴴ * ((m + 2 : ℂ) • Matrix.qubitPauliX) *
          diagPhaseGate m k) j j).re) ^ 2 = 0 := by
      simp [diagPhaseGate, Matrix.qubitPauliX_def, Matrix.mul_apply, Fin.sum_univ_two]
    have hY : ∑ j : Fin 2, ((qubitYGateᴴ * σ * qubitYGate) j j).re *
        (((qubitYGateᴴ * ((m + 2 : ℂ) • Matrix.qubitPauliX) * qubitYGate) j j).re) ^ 2 = 0 := by
      have hcast : (m + 2 : ℂ) = ((m + 2 : ℝ) : ℂ) := by norm_cast
      rw [hcast, Fin.sum_univ_two, yGate_conj_pauliX_diag_re, yGate_conj_pauliX_diag_re]; ring
    have hH : ∑ j : Fin 2, ((Matrix.qubitHadamardᴴ * σ * Matrix.qubitHadamard) j j).re *
        (((Matrix.qubitHadamardᴴ * ((m + 2 : ℂ) • Matrix.qubitPauliX) *
          Matrix.qubitHadamard) j j).re) ^ 2 = (m + 2 : ℝ) ^ 2 := by
      have htrσ := hadamard_conj_trace_re hσ
      rw [Fin.sum_univ_two, (hadamard_conj_pauliX_diag (m + 2 : ℂ)).1,
        (hadamard_conj_pauliX_diag (m + 2 : ℂ)).2]
      have hre0 : (m + 2 : ℂ).re = (m + 2 : ℝ) := by norm_cast
      have hre1 : (-(m + 2 : ℂ)).re = -(m + 2 : ℝ) := by simp
      rw [hre0, hre1]; nlinarith
    simp_rw [hdiag, Finset.sum_const_zero, add_zero, hY, add_zero, hH]
    have hpos : (0 : ℝ) < m + 2 := by positivity
    push_cast; field_simp [hpos.ne']
  have hset : (fun σ ↦ Matrix.empiricalShadowThirdMoment S σ
      (shadowChannelInv S hS Matrix.qubitPauliX)) '' {σ | σ.IsDensityMatrix} = {(m + 2 : ℝ)} := by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨σ, hσ, hr⟩ ↦ hr.symm.trans (hthird σ hσ),
      fun hr ↦ ⟨basisDensityMatrix 0, isDensityMatrix_basisDensityMatrix 0,
        (hthird _ (isDensityMatrix_basisDensityMatrix 0)).trans hr.symm⟩⟩
  change sSup ((fun σ ↦ Matrix.empiricalShadowThirdMoment S σ
    (shadowChannelInv S hS Matrix.qubitPauliX)) '' {σ | σ.IsDensityMatrix}) = (m + 2 : ℝ)
  rw [hset, csSup_singleton]

private lemma skewedQubitEnsemble_tail_prob {m : ℕ} (hm : 1 ≤ m) :
    let S := skewedQubitEnsemble m
    let hS := isTomographicallyComplete_skewedQubitEnsemble hm
    let ρ := basisDensityMatrix (0 : Fin 2)
    let hρ := isDensityMatrix_basisDensityMatrix (0 : Fin 2)
    (Measure.pi fun _ : Fin 1 ↦ shadowOutcomeMeasure S hS ρ hρ).real
      {ωs | (m + 1 : ℝ) < |(1 : ℝ)⁻¹ *
        (∑ i : Fin 1, (Matrix.qubitPauliX * classicalShadow S hS (ωs i)).trace.re) -
        (Matrix.qubitPauliX * ρ).trace.re|} = (m + 2 : ℝ)⁻¹ := by
  intro S hS ρ hρ
  let μ := shadowOutcomeMeasure S hS ρ hρ
  let E₁ : Set (ShadowOutcome (Fin 2) S) :=
    {ω | (m + 1 : ℝ) < |(Matrix.qubitPauliX * classicalShadow S hS ω).trace.re|}
  have hpi : (Measure.pi fun _ : Fin 1 ↦ μ).real
      {ωs | (m + 1 : ℝ) < |(1 : ℝ)⁻¹ *
        (∑ i : Fin 1, (Matrix.qubitPauliX * classicalShadow S hS (ωs i)).trace.re) -
        (Matrix.qubitPauliX * ρ).trace.re|} = μ.real E₁ := by
    have hset : {ωs : Fin 1 → ShadowOutcome (Fin 2) S | (m + 1 : ℝ) < |(1 : ℝ)⁻¹ *
        (∑ i : Fin 1, (Matrix.qubitPauliX * classicalShadow S hS (ωs i)).trace.re) -
        (Matrix.qubitPauliX * ρ).trace.re|} = Set.univ.pi (fun _ : Fin 1 ↦ E₁) := by
      ext ωs; rw [show (Matrix.qubitPauliX * ρ).trace.re = 0 from trace_pauliX_mul_basis0]
      simp [E₁]
    rw [hset, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_one]; rfl
  rw [hpi]
  have hE1_eq : μ.real E₁ = ∫ ω, E₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    rw [show (E₁.indicator fun _ ↦ (1 : ℝ)) = E₁.indicator 1 from rfl,
      integral_indicator_one MeasurableSet.of_discrete]
  rw [hE1_eq, integral_shadowOutcomeMeasure S hS ρ hρ]
  have hHmem : Matrix.qubitHadamard ∈ S := Finset.mem_insert_self _ _
  have hval (ω : ShadowOutcome (Fin 2) S) : ω ∈ E₁ ↔ ω.unitary.1 = Matrix.qubitHadamard := by
    simp only [E₁, Set.mem_ofPred_eq]
    rw [re_trace_mul_classicalShadow S hS Matrix.qubitPauliX,
      shadowChannelInv_skewedQubitEnsemble_pauliX hm]
    have hU := ω.unitary.2
    change ω.unitary.1 ∈ skewedQubitEnsemble m at hU
    rw [skewedQubitEnsemble, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hU
    rcases hU with hH | hY | ⟨k, _, hD⟩
    · rw [hH]; refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
      have hj : ω.basisIdx = 0 ∨ ω.basisIdx = 1 := by
        have := ω.basisIdx.isLt; omega
      rcases hj with hj | hj <;> rw [hj]
      · rw [(hadamard_conj_pauliX_diag (m + 2 : ℂ)).1]
        have hre : (m + 2 : ℂ).re = (m + 2 : ℝ) := by norm_cast
        rw [hre, abs_of_nonneg (by positivity)]; linarith
      · rw [(hadamard_conj_pauliX_diag (m + 2 : ℂ)).2]
        have hre : (-(m + 2 : ℂ)).re = -(m + 2 : ℝ) := by simp
        rw [hre, abs_neg, abs_of_nonneg (by positivity)]; linarith
    · rw [hY]
      refine ⟨fun hgt ↦ False.elim ?_, fun heq ↦ absurd heq.symm qubitHadamard_ne_qubitYGate⟩
      have hcast : (m + 2 : ℂ) = ((m + 2 : ℝ) : ℂ) := by norm_cast
      rw [hcast, yGate_conj_pauliX_diag_re, abs_zero] at hgt; linarith
    · rw [← hD]; refine ⟨fun hgt ↦ False.elim ?_, fun heq ↦ absurd
        (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) (qubitHadamard_notMem_diag m)⟩
      have hz : (((diagPhaseGate m k)ᴴ * ((m + 2 : ℂ) • Matrix.qubitPauliX) *
          diagPhaseGate m k) ω.basisIdx ω.basisIdx).re = 0 := by
        have hj : ω.basisIdx = 0 ∨ ω.basisIdx = 1 := by
          have := ω.basisIdx.isLt; omega
        rcases hj with hj | hj <;> rw [hj] <;>
          simp [diagPhaseGate, Matrix.qubitPauliX_def, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hz, abs_zero] at hgt; linarith
  have hsum_eq : (∑ ω : ShadowOutcome (Fin 2) S,
      bornProb (shadowSampleObservable S hS.nonempty hS.unitary) (CStarMatrix.ofMatrix ρ) ω •
        E₁.indicator (fun _ ↦ (1 : ℝ)) ω) =
      ∑ V ∈ S, ∑ j : Fin 2, (if V = Matrix.qubitHadamard then
        (S.card : ℝ)⁻¹ * ((Vᴴ * ρ * V) j j).re else 0) := by
    rw [← sum_shadowOutcome S]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [smul_eq_mul, bornProb_shadowSampleObservable S hS.nonempty hS.unitary ρ ω]
    by_cases hH : ω.unitary.1 = Matrix.qubitHadamard
    · rw [Set.indicator_of_mem ((hval ω).mpr hH), ite_eq_left_iff.mpr fun h ↦ False.elim (h hH),
        mul_one]
    · rw [Set.indicator_of_notMem (mt (hval ω).mp hH),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hH h), mul_zero]
  rw [hsum_eq, Finset.sum_eq_single Matrix.qubitHadamard
    (fun V _ hVne ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hVne h))
    (fun h ↦ absurd hHmem h)]
  simp only [ite_true, Fin.sum_univ_two, ← mul_add]
  dsimp only [ρ]
  rw [hadamard_conj_trace_re hρ, mul_one,
    show (S.card : ℝ) = (m + 2 : ℝ) by exact_mod_cast skewedQubitEnsemble_card m]

/-- Counterexample to Proposition 1 (`main.tex:359–362`) without the small-deviation restriction or
Bernstein range term: for every universal constant `C : ℝ`, there exist a tomographically complete
single-qubit ensemble `S`, density matrix `ρ`, Hermitian observable `O`, `ε > 0`, and `δ ∈ (0, 1)`
such that `1 ≥ C * (1 / ε²) * log(1 / δ) * ‖tracelessPart O‖_shadow²` while the `n = 1` empirical
average exceeds error `ε` with probability strictly greater than `δ`. -/
theorem counterexample_prop1_no_universal_subgaussian_constant (C : ℝ) :
    ∃ (S : Finset (Matrix (Fin 2) (Fin 2) ℂ)) (hS : IsTomographicallyComplete S)
      (ρ O : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.IsDensityMatrix),
      O.IsHermitian ∧
      ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ < 1 ∧
        C * (1 / ε ^ 2) * Real.log (1 / δ) * shadowNormSq S hS (tracelessPart O) ≤ (1 : ℝ) ∧
        δ < (Measure.pi fun _ : Fin 1 ↦ shadowOutcomeMeasure S hS ρ hρ).real
          {ωs | ε < |(1 : ℝ)⁻¹ * (∑ i : Fin 1, (O * classicalShadow S hS (ωs i)).trace.re) -
            (O * ρ).trace.re|} := by
  let K : ℕ := max 2 (Nat.ceil (8 * max C 1))
  let M : ℕ := K ^ 2
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKC : 8 * max C 1 ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hM1 : 1 ≤ M := by
    have : 4 ≤ K ^ 2 := by nlinarith
    omega
  let S := skewedQubitEnsemble M
  have hS := isTomographicallyComplete_skewedQubitEnsemble hM1
  refine ⟨S, hS, basisDensityMatrix 0, Matrix.qubitPauliX, isDensityMatrix_basisDensityMatrix 0,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.qubitPauliX_def],
    (M + 1 : ℝ), (2 * (M + 2 : ℝ))⁻¹, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [inv_lt_one_iff₀]; right
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  · rw [shadowNormSq_skewedQubitEnsemble_pauliX hM1, one_div, one_div, inv_inv]
    have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hM_eq : (M : ℝ) = (K : ℝ) ^ 2 := by exact_mod_cast rfl
    have harg_le : 2 * (M + 2 : ℝ) ≤ (2 * (K : ℝ)) ^ 2 := by rw [hM_eq]; nlinarith
    have hlog_le : Real.log (2 * (M + 2 : ℝ)) ≤ 4 * (K : ℝ) := by
      have hle1 : Real.log (2 * (M + 2 : ℝ)) ≤ Real.log ((2 * (K : ℝ)) ^ 2) :=
        Real.log_le_log (by positivity) harg_le
      have hsq_log : Real.log ((2 * (K : ℝ)) ^ 2) = 2 * Real.log (2 * (K : ℝ)) := by
        rw [Real.log_pow]; norm_num
      have hle2 : Real.log (2 * (K : ℝ)) ≤ 2 * (K : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
      linarith
    have hC_le : C ≤ max C 1 := le_max_left C 1
    have hM_real : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hlog_nn : 0 ≤ Real.log (2 * (M + 2 : ℝ)) := Real.log_nonneg (by linarith)
    have hM1_pos : (0 : ℝ) < M + 1 := by positivity
    have hM2_le : (M + 2 : ℝ) ≤ 2 * (M + 1 : ℝ) := by linarith
    have hKsq_le : (K : ℝ) ^ 2 ≤ M + 1 := by rw [hM_eq]; linarith
    calc C * ((M + 1 : ℝ) ^ 2)⁻¹ * Real.log (2 * (M + 2 : ℝ)) * (M + 2 : ℝ)
        ≤ max C 1 * ((M + 1 : ℝ) ^ 2)⁻¹ * (4 * (K : ℝ)) * (2 * (M + 1 : ℝ)) := by
          have h1 : C * ((M + 1 : ℝ) ^ 2)⁻¹ ≤ max C 1 * ((M + 1 : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
          have h2 : C * ((M + 1 : ℝ) ^ 2)⁻¹ * Real.log (2 * (M + 2 : ℝ)) ≤
              max C 1 * ((M + 1 : ℝ) ^ 2)⁻¹ * (4 * (K : ℝ)) := by
            calc C * ((M + 1 : ℝ) ^ 2)⁻¹ * Real.log (2 * (M + 2 : ℝ))
                ≤ max C 1 * ((M + 1 : ℝ) ^ 2)⁻¹ * Real.log (2 * (M + 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 hlog_nn
              _ ≤ max C 1 * ((M + 1 : ℝ) ^ 2)⁻¹ * (4 * (K : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_le (by positivity)
          calc C * ((M + 1 : ℝ) ^ 2)⁻¹ * Real.log (2 * (M + 2 : ℝ)) * (M + 2 : ℝ)
              ≤ max C 1 * ((M + 1 : ℝ) ^ 2)⁻¹ * (4 * (K : ℝ)) * (M + 2 : ℝ) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ ≤ max C 1 * ((M + 1 : ℝ) ^ 2)⁻¹ * (4 * (K : ℝ)) * (2 * (M + 1 : ℝ)) :=
                mul_le_mul_of_nonneg_left hM2_le (by positivity)
      _ = 8 * max C 1 * (K : ℝ) / (M + 1 : ℝ) := by field_simp [hM1_pos.ne']; ring
      _ ≤ 1 := by
          rw [div_le_one hM1_pos]
          have hK_nn : (0 : ℝ) ≤ K := by positivity
          have : 8 * max C 1 * (K : ℝ) ≤ (K : ℝ) * (K : ℝ) :=
            mul_le_mul_of_nonneg_right hKC hK_nn
          nlinarith
  · rw [skewedQubitEnsemble_tail_prob hM1]
    have hpos : (0 : ℝ) < M + 2 := by positivity
    rw [inv_lt_inv₀ (by positivity) hpos]; linarith

/-- Explicit concrete refutation of Corollary 2 (`main.tex:471–476`) without its "small enough
`ε > 0`" hypothesis: at `m = 20`, `n = 1`, `ε = 21`, `v = 22`, the actual deviation probability
`1 / 22` strictly exceeds `2 * exp(-21² / (4 * 22))`. -/
theorem counterexample_cor2_requires_small_epsilon :
    let S := skewedQubitEnsemble 20
    let hS := isTomographicallyComplete_skewedQubitEnsemble (by omega : 1 ≤ 20)
    let ρ := basisDensityMatrix (0 : Fin 2)
    let hρ := isDensityMatrix_basisDensityMatrix (0 : Fin 2)
    2 * Real.exp (-(1 : ℝ) * (21 : ℝ) ^ 2 /
      (4 * shadowNormSq S hS (tracelessPart Matrix.qubitPauliX))) <
    (Measure.pi fun _ : Fin 1 ↦ shadowOutcomeMeasure S hS ρ hρ).real
      {ωs | (21 : ℝ) < |(1 : ℝ)⁻¹ *
        (∑ i : Fin 1, (Matrix.qubitPauliX * classicalShadow S hS (ωs i)).trace.re) -
        (Matrix.qubitPauliX * ρ).trace.re|} := by
  intro S hS ρ hρ
  have h21 : (21 : ℝ) = ((20 : ℕ) + 1 : ℝ) := by norm_num
  rw [h21, skewedQubitEnsemble_tail_prob (m := 20) (by omega),
    shadowNormSq_skewedQubitEnsemble_pauliX (by omega : 1 ≤ 20)]
  norm_num
  have hexp : Real.exp (-(441 / 88 : ℝ)) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by norm_num)
  have h5 : Real.exp (-5 : ℝ) < 1 / 44 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)]
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  linarith

end Erratum3Counterexample

/-! ### 5. Note 4 Counterexample (Theorem 1, `main.tex:408–416, 545–586`): Label Variance -/

section Erratum4Counterexample

/-- Constant-`false` POVM `(I, 0)` on a single qubit (`Fin 2`). -/
def constZeroObservable : QuantumObservable (Fin 2) Bool :=
  QuantumObservable.mk (fun b ↦ if b then 0 else 1)
    (fun b ↦ by cases b <;> simp) (by rw [Fintype.sum_bool]; simp)

/-- Constant-`true` POVM `(0, I)` on a single qubit (`Fin 2`). -/
def constOneObservable : QuantumObservable (Fin 2) Bool :=
  QuantumObservable.mk (fun b ↦ if b then 1 else 0)
    (fun b ↦ by cases b <;> simp) (by rw [Fintype.sum_bool]; simp)

/-- Evaluation of `constZeroObservable`. -/
@[simp, grind =] theorem constZeroObservable_apply (b : Bool) :
    constZeroObservable b = if b then 0 else 1 := by rfl

/-- Evaluation of `constOneObservable`. -/
@[simp, grind =] theorem constOneObservable_apply (b : Bool) :
    constOneObservable b = if b then 1 else 0 := by rfl

/-- `constZeroObservable` and `constOneObservable` are distinct. -/
theorem constZeroObservable_ne_constOneObservable :
    constZeroObservable ≠ constOneObservable := by
  intro h
  have h0 := congr_arg (fun M : QuantumObservable (Fin 2) Bool ↦
    (CStarMatrix.ofMatrix.symm (M false)) 0 0) h
  simp at h0

/-- Two-element constant measurement class `{constZeroObservable, constOneObservable}`. -/
def constConceptClass : Set (QuantumObservable (Fin 2) Bool) :=
  {constZeroObservable, constOneObservable}

/-- `constConceptClass` is nonempty. -/
theorem constConceptClass_nonempty : constConceptClass.Nonempty :=
  ⟨constZeroObservable, by simp [constConceptClass]⟩

/-- Every element of `constConceptClass` is an extreme point of its convex closure. -/
theorem extremeConceptClass_constConceptClass :
    extremeConceptClass constConceptClass = constConceptClass := by
  have hfin : constConceptClass.Finite := (Set.finite_singleton _).insert _
  refine Set.Subset.antisymm (extremeConceptClass_subset_of_finite hfin) ?_
  intro M hM
  have hclosed : IsClosed (convexHull ℝ (effectVec '' constConceptClass)) :=
    (hfin.image effectVec).isClosed_convexHull ℝ
  rw [← effectVec_injective.mem_set_image, image_effectVec_extremeConceptClass,
    hclosed.closure_eq, constConceptClass, Set.image_pair, convexHull_pair]
  rcases hM with rfl | rfl
  · refine mem_extremePoints.mpr ⟨left_mem_segment ℝ _ _, fun x hx y hy hopen ↦ ?_⟩
    rcases hx with ⟨a₁, a₂, ha₁, ha₂, hasum, rfl⟩
    rcases hy with ⟨b₁, b₂, hb₁, hb₂, hbsum, rfl⟩
    rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hcsum, hcomb⟩
    have h00 := congr_arg (fun F : Bool → CStarMatrix (Fin 2) (Fin 2) ℂ ↦
      ((CStarMatrix.ofMatrix.symm (F true)) 0 0).re) hcomb
    have heval : ∀ (u v : ℝ) (A B : CStarMatrix (Fin 2) (Fin 2) ℂ),
        ((CStarMatrix.ofMatrix.symm (u • A + v • B)) 0 0).re =
          u * ((CStarMatrix.ofMatrix.symm A) 0 0).re +
            v * ((CStarMatrix.ofMatrix.symm B) 0 0).re := fun u v A B ↦ by
      change (u • (CStarMatrix.ofMatrix.symm A) 0 0 + v • (CStarMatrix.ofMatrix.symm B) 0 0).re = _
      simp [Complex.real_smul]
    simp only [Pi.add_apply, Pi.smul_apply, heval, effectVec_apply, constZeroObservable_apply,
      constOneObservable_apply, ite_true] at h00
    have hz : ((CStarMatrix.ofMatrix.symm (0 : CStarMatrix (Fin 2) (Fin 2) ℂ)) 0 0).re = 0 := by
      simp
    have ho : ((CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) 0 0).re = 1 := by
      simp
    rw [hz, ho] at h00
    have ha2 : a₂ = 0 := by nlinarith
    have hb2 : b₂ = 0 := by nlinarith
    have ha1 : a₁ = 1 := by linarith
    have hb1 : b₁ = 1 := by linarith
    subst ha2; subst hb2; subst ha1; subst hb1; simp
  · refine mem_extremePoints.mpr ⟨right_mem_segment ℝ _ _, fun x hx y hy hopen ↦ ?_⟩
    rcases hx with ⟨a₁, a₂, ha₁, ha₂, hasum, rfl⟩
    rcases hy with ⟨b₁, b₂, hb₁, hb₂, hbsum, rfl⟩
    rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hcsum, hcomb⟩
    have h00 := congr_arg (fun F : Bool → CStarMatrix (Fin 2) (Fin 2) ℂ ↦
      ((CStarMatrix.ofMatrix.symm (F false)) 0 0).re) hcomb
    have heval : ∀ (u v : ℝ) (A B : CStarMatrix (Fin 2) (Fin 2) ℂ),
        ((CStarMatrix.ofMatrix.symm (u • A + v • B)) 0 0).re =
          u * ((CStarMatrix.ofMatrix.symm A) 0 0).re +
            v * ((CStarMatrix.ofMatrix.symm B) 0 0).re := fun u v A B ↦ by
      change (u • (CStarMatrix.ofMatrix.symm A) 0 0 + v • (CStarMatrix.ofMatrix.symm B) 0 0).re = _
      simp [Complex.real_smul]
    simp only [Pi.add_apply, Pi.smul_apply, heval, effectVec_apply, constZeroObservable_apply,
      constOneObservable_apply, Bool.false_eq_true, ite_false] at h00
    have hz : ((CStarMatrix.ofMatrix.symm (0 : CStarMatrix (Fin 2) (Fin 2) ℂ)) 0 0).re = 0 := by
      simp
    have ho : ((CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) 0 0).re = 1 := by
      simp
    rw [hz, ho] at h00
    have ha1 : a₁ = 0 := by nlinarith
    have hb1 : b₁ = 0 := by nlinarith
    have ha2 : a₂ = 1 := by linarith
    have hb2 : b₂ = 1 := by linarith
    subst ha1; subst hb1; subst ha2; subst hb2; simp

/-- `extremeConceptClass constConceptClass` is finite. -/
theorem extremeConceptClass_constConceptClass_finite :
    (extremeConceptClass constConceptClass).Finite := by
  rw [extremeConceptClass_constConceptClass]; exact (Set.finite_singleton _).insert _

/-- The extreme-class squared shadow norm `V_{C*}` of `constConceptClass` is identically `0` for
every tomographically complete unitary ensemble `S`. -/
theorem extremeClassShadowNormSq_constConceptClass_eq_zero
    (S : Finset (Matrix (Fin 2) (Fin 2) ℂ)) (hS : IsTomographicallyComplete S) :
    extremeClassShadowNormSq S hS constConceptClass constConceptClass_nonempty
      extremeConceptClass_constConceptClass_finite zeroOneLoss = 0 := by
  refine le_antisymm ((extremeClassShadowNormSq_le_iff S hS constConceptClass_nonempty
      extremeConceptClass_constConceptClass_finite zeroOneLoss).mpr fun M hM y ↦ ?_)
    (extremeClassShadowNormSq_nonneg S hS constConceptClass constConceptClass_nonempty
      extremeConceptClass_constConceptClass_finite zeroOneLoss)
  have htr0 : tracelessPart (CStarMatrix.ofMatrix.symm (condLossOp zeroOneLoss M y)) = 0 := by
    have h0 : CStarMatrix.ofMatrix.symm (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 := rfl
    have h1 : CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    have htr1 : tracelessPart (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [tracelessPart_def]; simp [Matrix.trace]
    have htr0' : tracelessPart (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [tracelessPart_def]; simp
    rw [ofMatrix_symm_condLossOp, extremeConceptClass_constConceptClass, constConceptClass] at *
    rcases hM with rfl | rfl <;> cases y <;>
      simp [zeroOneLoss_apply, h0, h1, htr1, htr0']
  rw [htr0, shadowNormSq_def]
  have hset : (fun σ ↦ Matrix.empiricalShadowThirdMoment S σ (shadowChannelInv S hS 0)) ''
      {σ : Matrix (Fin 2) (Fin 2) ℂ | σ.IsDensityMatrix} = {0} := by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, map_zero]
    exact ⟨fun ⟨_, _, hr⟩ ↦ by simpa [Matrix.empiricalShadowThirdMoment_def] using hr.symm,
      fun hr ↦ ⟨basisDensityMatrix 0, isDensityMatrix_basisDensityMatrix 0, by
        simpa [Matrix.empiricalShadowThirdMoment_def] using hr.symm⟩⟩
  rw [hset, csSup_singleton]

/-- Single-qubit distribution fixed at `|0⟩⟨0|` with binary label `false` of probability `p` and
`true` of probability `1 - p`. -/
def biasedLabelMeasure (p : ℝ) : Measure (Matrix (Fin 2) (Fin 2) ℂ × Bool) :=
  (ENNReal.ofReal p) • Measure.dirac (basisDensityMatrix 0, false) +
    (ENNReal.ofReal (1 - p)) • Measure.dirac (basisDensityMatrix 0, true)

/-- For `p ∈ [0, 1]`, `biasedLabelMeasure p` is a valid quantum sample distribution. -/
theorem isQuantumSampleDistribution_biasedLabelMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsQuantumSampleDistribution (biasedLabelMeasure p) := by
  rw [isQuantumSampleDistribution_iff]
  refine ⟨⟨by
    simp only [biasedLabelMeasure, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]; simp⟩, ?_⟩
  have hae_dirac (y : Bool) :
      ∀ᵐ s ∂Measure.dirac (basisDensityMatrix (0 : Fin 2), y), s.1.IsDensityMatrix := by
    rw [MeasureTheory.ae_dirac_eq]; exact isDensityMatrix_basisDensityMatrix 0
  rw [biasedLabelMeasure, ae_add_measure_iff]
  exact ⟨ae_iff.mpr (by rw [smul_apply, smul_eq_mul, ae_iff.mp (hae_dirac false), mul_zero]),
    ae_iff.mpr (by rw [smul_apply, smul_eq_mul, ae_iff.mp (hae_dirac true), mul_zero])⟩

private lemma integral_biasedLabelMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Matrix (Fin 2) (Fin 2) ℂ × Bool → ℝ) (hf : Measurable f) :
    ∫ s, f s ∂biasedLabelMeasure p =
      p * f (basisDensityMatrix 0, false) + (1 - p) * f (basisDensityMatrix 0, true) := by
  have hint1 : Integrable f ((ENNReal.ofReal p) • Measure.dirac (basisDensityMatrix 0, false)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable f ((ENNReal.ofReal (1 - p)) •
      Measure.dirac (basisDensityMatrix 0, true)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [biasedLabelMeasure, integral_add_measure hint1 hint2, integral_smul_measure,
    integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    integral_dirac' _ _ hf.stronglyMeasurable]
  simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

/-- Under a balanced qubit distribution (`P(Y = false) = P(Y = true) = 1 / 2`), the single-shadow
loss variance of `constZeroObservable` equals `1 / 4 > 0 = V_{C*}`. -/
theorem variance_singleShadowLoss_constZero_balanced
    (S : Finset (Matrix (Fin 2) (Fin 2) ℂ)) (hS : IsTomographicallyComplete S) :
    Var[fun q : (Matrix (Fin 2) (Fin 2) ℂ × Bool) × ShadowOutcome (Fin 2) S ↦
      singleShadowLoss S hS zeroOneLoss constZeroObservable q.1.2 q.2;
      jointShadowSampleMeasure S hS (biasedLabelMeasure (1 / 2))] = 1 / 4 := by
  have hD := isQuantumSampleDistribution_biasedLabelMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hval (y : Bool) (ω : ShadowOutcome (Fin 2) S) :
      singleShadowLoss S hS zeroOneLoss constZeroObservable y ω = if y then 1 else 0 := by
    rw [singleShadowLoss_apply, Fintype.sum_bool]
    have h0 : CStarMatrix.ofMatrix.symm (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 := rfl
    have h1 : CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    have htr_re : (classicalShadow S hS ω).trace.re = 1 := by
      rw [trace_classicalShadow S hS ω]; norm_num
    cases y
    · simp only [zeroOneLoss_apply, constZeroObservable_apply, ite_true, ite_false,
        Bool.false_eq_true, h0, Matrix.trace_zero, Complex.zero_re, mul_zero,
        zero_mul, add_zero]
    · simp only [zeroOneLoss_apply, constZeroObservable_apply, ite_true, ite_false,
        Bool.true_eq_false, Bool.false_eq_true, h0, h1,
        Matrix.trace_zero, Complex.zero_re, zero_mul, one_mul, zero_add]
      exact htr_re
  have hmean : ∫ q, singleShadowLoss S hS zeroOneLoss constZeroObservable q.1.2 q.2
      ∂jointShadowSampleMeasure S hS (biasedLabelMeasure (1 / 2)) = 1 / 2 := by
    rw [integral_singleShadowLoss_eq_genLoss S hS hD, genLoss_apply,
      integral_biasedLabelMeasure (by norm_num) (by norm_num) _
        (measurable_sampleLoss zeroOneLoss constZeroObservable)]
    simp [sampleLoss_apply, zeroOneLoss_apply,
      (isDensityMatrix_basisDensityMatrix (0 : Fin 2)).trace]; norm_num
  have hmeas : Measurable fun q : (Matrix (Fin 2) (Fin 2) ℂ × Bool) × ShadowOutcome (Fin 2) S ↦
      singleShadowLoss S hS zeroOneLoss constZeroObservable q.1.2 q.2 :=
    (measurable_of_finite fun r : Bool × ShadowOutcome (Fin 2) S ↦
      singleShadowLoss S hS zeroOneLoss constZeroObservable r.1 r.2).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  rw [ProbabilityTheory.variance_eq_integral hmeas.aemeasurable, hmean]
  have hsq_eq : (fun q : (Matrix (Fin 2) (Fin 2) ℂ × Bool) × ShadowOutcome (Fin 2) S ↦
      (singleShadowLoss S hS zeroOneLoss constZeroObservable q.1.2 q.2 - 1 / 2) ^ 2) =
      fun _ ↦ (1 / 4 : ℝ) := by
    ext ⟨⟨_, y⟩, ω⟩; rw [hval y ω]; cases y <;> norm_num
  have := isProbabilityMeasure_jointShadowSampleMeasure S hS hD
  rw [hsq_eq, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- Counterexample to the literal Theorem 1 formula (`main.tex:408–416, 545–586`): on
`constConceptClass` with `0`–`1` loss and `Matrix.singleQubitClifford`, `V_{C*} = 0`, yet
`1 ≤ quantumSampleComplexity constConceptClass zeroOneLoss (1 / 8) (1 / 4)`, so no universal
constant `C : ℝ` satisfies `n_C(ε, δ) ≤ C * (V_{C*} / ε²) * log(|C*| / δ)`. -/
theorem counterexample_theorem1_zero_shadowNorm_pos_sampleComplexity :
    let S := Matrix.singleQubitClifford
    let hS := isTomographicallyComplete_of_isUnitaryDesign_three
      Matrix.isUnitaryDesign_three_singleQubitClifford
    extremeClassShadowNormSq S hS constConceptClass constConceptClass_nonempty
      extremeConceptClass_constConceptClass_finite zeroOneLoss = 0 ∧
    1 ≤ quantumSampleComplexity constConceptClass zeroOneLoss (1 / 8) (1 / 4) ∧
    ∀ C : ℝ, C * (extremeClassShadowNormSq S hS constConceptClass constConceptClass_nonempty
      extremeConceptClass_constConceptClass_finite zeroOneLoss / (1 / 8 : ℝ) ^ 2) *
      Real.log (((extremeConceptClass constConceptClass).ncard : ℝ) / (1 / 4)) <
      (quantumSampleComplexity constConceptClass zeroOneLoss (1 / 8) (1 / 4) : ℝ) := by
  intro S hS
  have hV0 := extremeClassShadowNormSq_constConceptClass_eq_zero S hS
  have hl : IsBoundedLoss zeroOneLoss 1 := isUnitBoundedLoss_iff.mp isUnitBoundedLoss_zeroOneLoss
  have hdm0 :
      CStarMatrix.IsDensityMatrix (CStarMatrix.ofMatrix (basisDensityMatrix (0 : Fin 2))) := by
    rw [CStarMatrix.isDensityMatrix_def, Equiv.symm_apply_apply]
    exact isDensityMatrix_basisDensityMatrix 0
  have hge1 : 1 ≤ quantumSampleComplexity constConceptClass zeroOneLoss (1 / 8) (1 / 4) := by
    have hex : ∃ N, ∃ A : QuantumLearner (Fin 2) Bool,
        AgnoQPACLearnsAt A constConceptClass zeroOneLoss (1 / 8) (1 / 4) N :=
      ⟨_, _, agnoQPACLearnsAt_qsrmLearner_bernstein S hS constConceptClass_nonempty
        extremeConceptClass_constConceptClass_finite zero_le_one hl
        (by norm_num) (by norm_num)⟩
    refine le_quantumSampleComplexity_of_forall hex fun N A hA ↦ ?_
    by_contra hlt
    have hN0 : N = 0 := by omega
    subst hN0
    let D₀ := biasedLabelMeasure (5 / 8)
    let D₁ := biasedLabelMeasure (3 / 8)
    have hD₀ := isQuantumSampleDistribution_biasedLabelMeasure (p := 5 / 8)
      (by norm_num) (by norm_num)
    have hD₁ := isQuantumSampleDistribution_biasedLabelMeasure (p := 3 / 8)
      (by norm_num) (by norm_num)
    have hgen0 (M : QuantumObservable (Fin 2) Bool) :
        genLoss D₀ zeroOneLoss M =
          5 / 8 - (1 / 4 : ℝ) * bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix 0)) false := by
      rw [genLoss_apply, integral_biasedLabelMeasure (by norm_num) (by norm_num) _
        (measurable_sampleLoss zeroOneLoss M)]
      have hsum := sum_bornProb_eq_one M hdm0
      rw [Fintype.sum_bool] at hsum
      simp only [sampleLoss_apply, Fintype.sum_bool, zeroOneLoss_apply, ite_true, ite_false,
        Bool.false_eq_true, Bool.true_eq_false, zero_mul, one_mul, add_zero, zero_add]
      linarith
    have hgen1 (M : QuantumObservable (Fin 2) Bool) :
        genLoss D₁ zeroOneLoss M =
          3 / 8 + (1 / 4 : ℝ) * bornProb M (CStarMatrix.ofMatrix (basisDensityMatrix 0)) false := by
      rw [genLoss_apply, integral_biasedLabelMeasure (by norm_num) (by norm_num) _
        (measurable_sampleLoss zeroOneLoss M)]
      have hsum := sum_bornProb_eq_one M hdm0
      rw [Fintype.sum_bool] at hsum
      simp only [sampleLoss_apply, Fintype.sum_bool, zeroOneLoss_apply, ite_true, ite_false,
        Bool.false_eq_true, Bool.true_eq_false, zero_mul, one_mul, add_zero, zero_add]
      linarith
    have h0mat : CStarMatrix.ofMatrix.symm (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 := rfl
    have h1mat : CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
    have hopt0 : optLoss D₀ zeroOneLoss constConceptClass = 3 / 8 := by
      refine le_antisymm ((optLoss_le_genLoss hD₀ zeroOneLoss
          (by simp [constConceptClass] : constZeroObservable ∈ constConceptClass)).trans_eq ?_)
        ((le_optLoss_iff hD₀ zeroOneLoss constConceptClass_nonempty).mpr fun M _ ↦ ?_)
      · rw [hgen0, bornProb_ofMatrix]; simp [h1mat,
          (isDensityMatrix_basisDensityMatrix (0 : Fin 2)).trace]; norm_num
      · rw [hgen0]; linarith [bornProb_le_one M hdm0 false]
    have hopt1 : optLoss D₁ zeroOneLoss constConceptClass = 3 / 8 := by
      refine le_antisymm ((optLoss_le_genLoss hD₁ zeroOneLoss
          (by simp [constConceptClass] : constOneObservable ∈ constConceptClass)).trans_eq ?_)
        ((le_optLoss_iff hD₁ zeroOneLoss constConceptClass_nonempty).mpr fun M _ ↦ ?_)
      · rw [hgen1, bornProb_ofMatrix]; simp [h0mat]
      · rw [hgen1]; linarith [bornProb_nonneg M hdm0 false]
    have hs0 := (agnoQPACLearnsAt_iff.mp hA) 1 (by omega) D₀ hD₀
    have hs1 := (agnoQPACLearnsAt_iff.mp hA) 1 (by omega) D₁ hD₁
    let g₀ (s : Matrix (Fin 2) (Fin 2) ℂ × Bool) : ℝ :=
      ∑ ω : Fin (A.numOutcomes 1),
        {ω' | genLoss D₀ zeroOneLoss (A.select 1 (fun _ ↦ s.2) ω') <
          optLoss D₀ zeroOneLoss constConceptClass + 1 / 8}.indicator
        (fun ω' ↦ bornProb (A.meas 1 (fun _ ↦ s.2)) (nSampleState (fun _ ↦ s.1)) ω') ω
    let g₁ (s : Matrix (Fin 2) (Fin 2) ℂ × Bool) : ℝ :=
      ∑ ω : Fin (A.numOutcomes 1),
        {ω' | genLoss D₁ zeroOneLoss (A.select 1 (fun _ ↦ s.2) ω') <
          optLoss D₁ zeroOneLoss constConceptClass + 1 / 8}.indicator
        (fun ω' ↦ bornProb (A.meas 1 (fun _ ↦ s.2)) (nSampleState (fun _ ↦ s.1)) ω') ω
    have hsucc_pi (D : Measure (Matrix (Fin 2) (Fin 2) ℂ × Bool))
        (hD : IsQuantumSampleDistribution D)
        (g : Matrix (Fin 2) (Fin 2) ℂ × Bool → ℝ)
        (hg : ∀ s : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ × Bool,
          ∑ ω : Fin (A.numOutcomes 1),
            {ω' | genLoss D zeroOneLoss (A.select 1 (fun i ↦ (s i).2) ω') <
              optLoss D zeroOneLoss constConceptClass + 1 / 8}.indicator
            (fun ω' ↦ bornProb (A.meas 1 (fun i ↦ (s i).2))
              (nSampleState (fun i ↦ (s i).1)) ω') ω = g (s 0)) :
        learnerSuccessProb A D zeroOneLoss constConceptClass (1 / 8) 1 = ∫ s, g s ∂D := by
      have := hD.isProbabilityMeasure
      rw [learnerSuccessProb_apply]
      have heq : (fun s : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ × Bool ↦
          ∑ ω : Fin (A.numOutcomes 1),
            {ω' | genLoss D zeroOneLoss (A.select 1 (fun i ↦ (s i).2) ω') <
              optLoss D zeroOneLoss constConceptClass + 1 / 8}.indicator
            (fun ω' ↦ bornProb (A.meas 1 (fun i ↦ (s i).2))
              (nSampleState (fun i ↦ (s i).1)) ω') ω) = fun s ↦ g (s 0) := funext hg
      rw [heq]
      let e := MeasurableEquiv.funUnique (Fin 1) (Matrix (Fin 2) (Fin 2) ℂ × Bool)
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 ↦ D) D :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ D) 0
      exact hmp.integral_comp' (g := g)
    have hmeas_g (P : Bool → Fin (A.numOutcomes 1) → Prop) :
        Measurable fun s : Matrix (Fin 2) (Fin 2) ℂ × Bool ↦
          ∑ ω : Fin (A.numOutcomes 1), {ω' | P s.2 ω'}.indicator
            (fun ω' ↦ bornProb (A.meas 1 (fun _ ↦ s.2)) (nSampleState (fun _ ↦ s.1)) ω') ω := by
      refine Finset.measurable_sum _ fun ω _ ↦ ?_
      rw [show (fun s : Matrix (Fin 2) (Fin 2) ℂ × Bool ↦
          {ω' | P s.2 ω'}.indicator
            (fun ω' ↦ bornProb (A.meas 1 (fun _ ↦ s.2)) (nSampleState (fun _ ↦ s.1)) ω') ω) =
          fun s ↦ ∑ y : Bool, (if s.2 = y then (1 : ℝ) else 0) *
            ({ω' | P y ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
              bornProb (A.meas 1 (fun _ ↦ y)) (nSampleState (fun _ ↦ s.1)) ω) by
        ext ⟨ρ, y⟩; by_cases h : P y ω <;> simp [h]]
      refine Finset.measurable_sum _ fun y _ ↦
        ((measurable_of_finite fun b : Bool ↦ if b = y then (1 : ℝ) else 0).comp
          measurable_snd).mul (measurable_const.mul ?_)
      have hcont : Continuous fun ρ : Matrix (Fin 2) (Fin 2) ℂ ↦
          bornProb (A.meas 1 (fun _ ↦ y)) (nSampleState (fun _ : Fin 1 ↦ ρ)) ω :=
        (continuous_bornProb _ ω).comp
          (continuous_nSampleState.comp (continuous_pi fun _ ↦ continuous_id))
      exact hcont.measurable.comp measurable_fst
    have hs0_eq : learnerSuccessProb A D₀ zeroOneLoss constConceptClass (1 / 8) 1 =
        (5 / 8 : ℝ) * g₀ (basisDensityMatrix 0, false) +
          (3 / 8 : ℝ) * g₀ (basisDensityMatrix 0, true) := by
      rw [hsucc_pi D₀ hD₀ g₀ (fun s ↦ by
        have h1 : (fun i : Fin 1 ↦ (s i).1) = fun _ ↦ (s 0).1 :=
          funext fun i ↦ by fin_cases i; rfl
        have h2 : (fun i : Fin 1 ↦ (s i).2) = fun _ ↦ (s 0).2 :=
          funext fun i ↦ by fin_cases i; rfl
        simp only [g₀, h1, h2])]
      exact (integral_biasedLabelMeasure (p := 5 / 8) (by norm_num) (by norm_num) g₀
        (hmeas_g fun y ω' ↦ genLoss D₀ zeroOneLoss (A.select 1 (fun _ ↦ y) ω') <
          optLoss D₀ zeroOneLoss constConceptClass + 1 / 8)).trans (by norm_num)
    have hs1_eq : learnerSuccessProb A D₁ zeroOneLoss constConceptClass (1 / 8) 1 =
        (3 / 8 : ℝ) * g₁ (basisDensityMatrix 0, false) +
          (5 / 8 : ℝ) * g₁ (basisDensityMatrix 0, true) := by
      rw [hsucc_pi D₁ hD₁ g₁ (fun s ↦ by
        have h1 : (fun i : Fin 1 ↦ (s i).1) = fun _ ↦ (s 0).1 :=
          funext fun i ↦ by fin_cases i; rfl
        have h2 : (fun i : Fin 1 ↦ (s i).2) = fun _ ↦ (s 0).2 :=
          funext fun i ↦ by fin_cases i; rfl
        simp only [g₁, h1, h2])]
      exact (integral_biasedLabelMeasure (p := 3 / 8) (by norm_num) (by norm_num) g₁
        (hmeas_g fun y ω' ↦ genLoss D₁ zeroOneLoss (A.select 1 (fun _ ↦ y) ω') <
          optLoss D₁ zeroOneLoss constConceptClass + 1 / 8)).trans (by norm_num)
    have hdisj (y : Bool) : g₀ (basisDensityMatrix 0, y) + g₁ (basisDensityMatrix 0, y) ≤ 1 := by
      have hns := isDensityMatrix_nSampleState (n := 1)
        (fun _ ↦ isDensityMatrix_basisDensityMatrix (0 : Fin 2))
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans
        (sum_bornProb_eq_one (A.meas 1 fun _ ↦ y) hns).le
      by_cases h0 : genLoss D₀ zeroOneLoss (A.select 1 (fun _ ↦ y) ω) <
          optLoss D₀ zeroOneLoss constConceptClass + 1 / 8
      · have hnot1 : ¬ genLoss D₁ zeroOneLoss (A.select 1 (fun _ ↦ y) ω) <
            optLoss D₁ zeroOneLoss constConceptClass + 1 / 8 := by
          rw [hgen0, hopt0] at h0; rw [hgen1, hopt1]; linarith
        rw [Set.indicator_of_mem h0, Set.indicator_of_notMem hnot1, add_zero]
      · rw [Set.indicator_of_notMem h0, zero_add]
        exact Set.indicator_le_self' (fun _ _ ↦ bornProb_nonneg _ hns _) ω
    have hnn0 (y : Bool) : 0 ≤ g₀ (basisDensityMatrix 0, y) :=
      Finset.sum_nonneg fun ω _ ↦ Set.indicator_apply_nonneg fun _ ↦
        bornProb_nonneg _ (isDensityMatrix_nSampleState fun _ ↦
          isDensityMatrix_basisDensityMatrix 0) ω
    have hnn1 (y : Bool) : 0 ≤ g₁ (basisDensityMatrix 0, y) :=
      Finset.sum_nonneg fun ω _ ↦ Set.indicator_apply_nonneg fun _ ↦
        bornProb_nonneg _ (isDensityMatrix_nSampleState fun _ ↦
          isDensityMatrix_basisDensityMatrix 0) ω
    have hle1 (y : Bool) : g₀ (basisDensityMatrix 0, y) ≤ 1 := by linarith [hdisj y, hnn1 y]
    linarith [hdisj false, hdisj true, hnn0 false, hnn0 true, hle1 false, hle1 true]
  refine ⟨hV0, hge1, fun C ↦ ?_⟩
  rw [hV0]; simp only [zero_div, mul_zero, zero_mul]
  exact_mod_cast
    (by omega : 0 < quantumSampleComplexity constConceptClass zeroOneLoss (1 / 8) (1 / 4))

end Erratum4Counterexample

end Papers.arxiv_2408_12683
end
