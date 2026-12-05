module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chenghong Zhu, Keming He,
   Yingjian Liu, Xin Wang, "Hypothesis testing of symmetry in quantum dynamics",
   arXiv:2411.14292 (v1), https://arxiv.org/abs/2411.14292. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14292.BoundsAndOptimality
public import Papers.arxiv_2411_14292.TSymmetryProtocols
public import Papers.arxiv_2411_14292.ZSymmetryProtocols
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Source Discrepancy Witnesses and Genuine-Carrier Counterexamples

Genuine-carrier counterexamples on qubit unitary groups (`d = Fin 2`, `haarDiagonalMeasure`,
`haarOrthogonalMeasure`, `haarUnitaryMeasure`, `haarSO2Measure`) under standard Lean axioms.

## Source correspondence
From `arXiv:2411.14292v1` (`PRA_v2.tex`):
* Theorem 2 (`L590, 599`, Eqs. (7)–(8)) & §II.B (`L1597, 1606`, Eqs. (S20)–(S22)): `plusIState`,
  `literalMeasureChoi`, `haarSO2Measure`, `commonEigenstate_trace_ne_optTypeIIError`.
* Theorem 1 (`\label{thm:upper_bound_main}`, `L576–586, 647, 1619–1625`):
  `not_exists_isCommonEigenstate_haarOrthogonal_odd` (`m = 1, 3, 5`).
* Table 1 (`\label{table:t_symmetry_input}`, `L641`), `\label{exmp:Tsym}` (`L1642, 1729`), §II.D
  (`L1761`, Eq. (S36)), & §III (`\label{lem:lower_bound_ep}`, `L1869`, Eq. (S48)):
  `literalTSymState6`, `normalizedLiteralTSymState6`, `literalPostprocessMat`,
  `literalLowerBoundDualS48`.

## Formalization Notes
In `arXiv:2411.14292v1` (`PRA_v2.tex`): (1) under Eq. (S1), `L599, 1597` requires entrywise
conjugation on `|\psi\rangle\langle\psi|` (`plusIState` on `haarSO2Measure`), and Eq. (8) gives
`\beta(\mathcal{C}_\psi)` (Eq. (S22)) rather than `\beta_0^{(m)}` (`zSymRepState 2`); (2) on odd
slot counts, `\mathrm{O}(2)` has no normalized ancilla-free common eigenstate; (3) the printed
6-slot matching `(05)(13)(24)` (`L641, 1642, 1729`) has `2 + 4`-cycle overlaps, squared norm
`(41 - \sqrt{7})/36 \ne 1`, and normalized Type-II error `> 1/10`; (4) Eq. (S36) (`L1761`) gives
OR rather than AND (`2/3 \ne 1/3` on `|00\rangle`); (5) Eq. (S48) (`L1869`) writes
`\Omega_U^{(m)} - t \Omega_{\mu_1}^{(m)} \succeq 0` (`1` vs primal `\le 1/2` at `\mu_1 = \mu_U`).
-/
public section
noncomputable section
namespace Papers.arxiv_2411_14292
open MeasureTheory Metric Real
open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
/-! ### 1. Unconjugated Measurement Choi Operator & Common-Eigenstate Non-Minimality -/
/-- Unconjugated bipartite operator $|\psi\rangle\langle\psi| \otimes |0\rangle\langle 0| +
(I - |\psi\rangle\langle\psi|) \otimes |1\rangle\langle 1|$. -/
def literalMeasureChoi {d : Type*} [DecidableEq d] {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) :
    Matrix ((Fin m → d) × Fin 2) ((Fin m → d) × Fin 2) ℂ :=
  stateProj ψ ⊗ₖ Matrix.single 0 0 1 + (1 - stateProj ψ) ⊗ₖ Matrix.single 1 1 1
theorem literalMeasureChoi_def {d : Type*} [DecidableEq d] {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → d)) : literalMeasureChoi ψ =
      stateProj ψ ⊗ₖ Matrix.single 0 0 1 + (1 - stateProj ψ) ⊗ₖ Matrix.single 1 1 1 := by rfl
@[simp, grind =] theorem literalMeasureChoi_apply {d : Type*} [DecidableEq d] {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → d)) (p q : (Fin m → d) × Fin 2) :
    literalMeasureChoi ψ p q = stateProj ψ p.1 q.1 * Matrix.single (0 : Fin 2) 0 1 p.2 q.2 +
      (1 - stateProj ψ) p.1 q.1 * Matrix.single (1 : Fin 2) 1 1 p.2 q.2 := by rfl
private def so2ToOrthogonalHom : Circle →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    rw [Matrix.mem_orthogonalGroup_iff]; have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [sq, Complex.normSq_apply] using Circle.normSq_coe z
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
/-- Homomorphism embedding `Circle` into `Matrix.unitaryGroup (Fin 2) ℂ` as $\mathrm{SO}(2)$. -/
def so2ToUnitaryHom : Circle →* Matrix.unitaryGroup (Fin 2) ℂ :=
  (orthogonalToUnitaryHom (Fin 2)).comp so2ToOrthogonalHom
@[simp, grind =] theorem so2ToUnitaryHom_apply (z : Circle) (i j : Fin 2) :
    ((so2ToUnitaryHom z : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      ((!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] :
        Matrix (Fin 2) (Fin 2) ℝ) i j : ℂ) := by rfl
theorem continuous_so2ToUnitaryHom : Continuous so2ToUnitaryHom := by
  refine (continuous_orthogonalToUnitaryHom (Fin 2)).comp
    (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _)
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
/-- Normalized Haar probability measure on $\mathrm{SO}(2) \subset \mathrm{U}(2)$. -/
def haarSO2Measure : Measure (Matrix.unitaryGroup (Fin 2) ℂ) :=
  (TauCeti.haarProb Circle).map so2ToUnitaryHom
theorem haarSO2Measure_def : haarSO2Measure = (TauCeti.haarProb _).map so2ToUnitaryHom := by rfl
instance instIsProbabilityMeasureHaarSO2Measure : IsProbabilityMeasure haarSO2Measure :=
  haarSO2Measure_def ▸ (Measure.isProbabilityMeasure_map_iff
    continuous_so2ToUnitaryHom.measurable.aemeasurable).mpr inferInstance
/-- Single-qubit circular-polarization state $(|0\rangle + i|1\rangle)/\sqrt{2}$. -/
def plusIState : EuclideanSpace ℂ (Fin 1 → Fin 2) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (basisState ![0] + Complex.I • basisState ![1])
theorem plusIState_def : plusIState =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • (basisState ![0] + Complex.I • basisState ![1]) := by rfl
private lemma sum_fin1_fin2 {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Fin 2) → α) :
    ∑ b : Fin 1 → Fin 2, f b = f ![0] + f ![1] := by
  rw [← Equiv.sum_comp ⟨fun x : Fin 2 ↦ ![x], fun b ↦ b 0, fun _ ↦ rfl,
    fun b ↦ by ext i; fin_cases i; rfl⟩, Fin.sum_univ_two]; rfl
@[simp, grind =] theorem plusIState_apply (b : Fin 1 → Fin 2) : plusIState b =
    if b 0 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
  rw [plusIState_def]; conv_lhs => rw [show b = ![b 0] by ext i; fin_cases i; rfl]
  generalize b 0 = x; fin_cases x <;> simp [basisState_apply]
theorem norm_plusIState : ‖plusIState‖ = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [norm_nonneg plusIState, show ‖plusIState‖ ^ 2 = 1 by
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_fin2]
    simp [plusIState_apply, Complex.norm_real, h2]; norm_num]
theorem so2ToUnitaryHom_mulVec_plusIState (z : Circle) :
    unitaryTensorPow 1 (so2ToUnitaryHom z).1 *ᵥ plusIState.ofLp =
      star (z : ℂ) • plusIState.ofLp := by
  have hz : star (z : ℂ) = (z : ℂ).re - Complex.I * (z : ℂ).im := by apply Complex.ext <;> simp
  funext b; rw [show b = ![b 0] by ext i; fin_cases i; rfl]; generalize b 0 = x
  simp only [Matrix.mulVec, dotProduct, sum_fin1_fin2, Pi.smul_apply, smul_eq_mul,
    unitaryTensorPow_apply, Fin.prod_univ_one, so2ToUnitaryHom_apply, plusIState_apply,
    Matrix.cons_val_zero, hz]
  fin_cases x <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg]
  · ring
  · linear_combination ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((z : ℂ).im : ℂ) * Complex.I_sq
private lemma continuous_unitaryTensorPow_one :
    Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ unitaryTensorPow 1 U.1) :=
  (continuous_unitaryTensorPow (d := Fin 2) 1).comp continuous_subtype_val
theorem isCommonEigenstate_plusIState : IsCommonEigenstate haarSO2Measure 1 plusIState := by
  rw [isCommonEigenstate_iff_expectation_eq_one _ norm_plusIState, haarSO2Measure_def]
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      ‖⟪plusIState, WithLp.toLp 2 (unitaryTensorPow 1 U.1 *ᵥ plusIState.ofLp)⟫_ℂ‖ ^ 2) := by
    refine (continuous_norm.comp ?_).pow 2
    rw [show (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
        ⟪plusIState, WithLp.toLp 2 (unitaryTensorPow 1 U.1 *ᵥ plusIState.ofLp)⟫_ℂ) =
      fun U ↦ ∑ i, star (plusIState.ofLp i) *
        ∑ j, unitaryTensorPow 1 U.1 i j * plusIState.ofLp j from funext fun _ ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul <| continuous_finsetSum _
      fun j _ ↦ (continuous_unitaryTensorPow_one.matrix_elem i j).mul continuous_const
  rw [integral_map continuous_so2ToUnitaryHom.measurable.aemeasurable hcont.aestronglyMeasurable]
  simp_rw [so2ToUnitaryHom_mulVec_plusIState, WithLp.toLp_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_plusIState]; simp
/-- `choiOperator (measureChannel plusIState _)` differs from `literalMeasureChoi plusIState`. -/
theorem choiOperator_measureChannel_ne_literalMeasureChoi :
    QuantumInformation.choiOperator (measureChannel plusIState norm_plusIState).toCP.toLinearMap ≠
      literalMeasureChoi plusIState := by
  intro h; have hent := congrArg
    (fun M : Matrix ((Fin 1 → Fin 2) × Fin 2) ((Fin 1 → Fin 2) × Fin 2) ℂ ↦
      (M (![0], 0) (![1], 0)).im) h
  rw [choiOperator_measureChannel, literalMeasureChoi_def] at hent
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply, stateProj_apply,
    Matrix.single_apply, Fin.isValue, and_self, ↓reduceIte, mul_one, one_ne_zero, mul_zero,
    add_zero, plusIState_apply, Matrix.cons_val_zero, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, Complex.conj_im, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, one_div] at hent
  nlinarith [show 0 < (Real.sqrt 2)⁻¹ by positivity]
private lemma linkProductLeft_kronecker_eq {β γ : Type*} [Fintype β]
    (X A : Matrix β β ℂ) (B : Matrix γ γ ℂ) :
    Matrix.linkProductLeft X (A ⊗ₖ B) = (Xᵀ * A).trace • B := by
  ext c₁ c₂; simp [Matrix.linkProductLeft_apply, Matrix.kroneckerMap_apply, Matrix.trace,
    Matrix.mul_apply, Finset.sum_mul, mul_assoc]
theorem literalMeasureChoi_plusIState_outcome (z : Circle) :
    let U : Matrix (Fin 2) (Fin 2) ℂ := (so2ToUnitaryHom z).1
    Matrix.linkProductLeft (unitaryTensorPow 1 U * stateProj plusIState * (unitaryTensorPow 1 U)ᴴ)
      (literalMeasureChoi plusIState) = Matrix.single 1 1 1 := by
  dsimp only; set W := unitaryTensorPow 1 (so2ToUnitaryHom z).1
  have hconj : W * stateProj plusIState * Wᴴ = stateProj plusIState := by
    have h1 (k) := congrFun (so2ToUnitaryHom_mulVec_plusIState z) k
    have hz : star (z : ℂ) * (z : ℂ) = 1 := by simp [← Circle.coe_inv_eq_conj]
    ext i j; trans (W *ᵥ plusIState.ofLp) i * star ((W *ᵥ plusIState.ofLp) j)
    · simp only [Matrix.mul_apply, stateProj_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [h1 i, h1 j, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul,
        star_star, stateProj_apply]
      linear_combination plusIState.ofLp i * star (plusIState.ofLp j) * hz
  have htr0 : ((stateProj plusIState)ᵀ * stateProj plusIState).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      sum_fin1_fin2, stateProj_apply, plusIState_apply, Matrix.cons_val_zero, Fin.isValue,
      ↓reduceIte, one_ne_zero, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 4 * (Complex.I ^ 2 + 1) * Complex.I_sq
  have htr1 : ((stateProj plusIState)ᵀ * (1 - stateProj plusIState)).trace = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_transpose, trace_stateProj,
      norm_plusIState, htr0]; norm_num
  rw [hconj, literalMeasureChoi_def, Matrix.linkProductLeft_add_right,
    linkProductLeft_kronecker_eq, linkProductLeft_kronecker_eq, htr0, htr1, zero_smul, zero_add,
    one_smul]
/-- Operational Type-I error separation of `literalMeasureChoi plusIState` (`1`) vs `0`. -/
theorem literalMeasureChoi_plusIState_typeIError_ne_zero :
    (∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
        Matrix.linkProductLeft (unitaryTensorPow 1 U.1 * stateProj plusIState *
          (unitaryTensorPow 1 U.1)ᴴ) (literalMeasureChoi plusIState) 1 1 ∂haarSO2Measure).re = 1 ∧
      typeIError haarSO2Measure 1 (parallelProtocolComb plusIState) = 0 := by
  refine ⟨?_, typeIError_parallelProtocolComb haarSO2Measure norm_plusIState
    isCommonEigenstate_plusIState⟩
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      Matrix.linkProductLeft (unitaryTensorPow 1 U.1 * stateProj plusIState *
        (unitaryTensorPow 1 U.1)ᴴ) (literalMeasureChoi plusIState) 1 1) :=
    (Matrix.continuous_linkProductLeft.comp (((continuous_unitaryTensorPow_one.mul
      continuous_const).mul continuous_unitaryTensorPow_one.matrix_conjTranspose).prodMk
      continuous_const)).matrix_elem 1 1
  rw [haarSO2Measure_def, integral_map continuous_so2ToUnitaryHom.measurable.aemeasurable
    hcont.aestronglyMeasurable]
  simp_rw [literalMeasureChoi_plusIState_outcome]; simp
/-- Common eigenstates need not minimize Type-II error (`zSymRepState 2` has `1 / 3 > 1 / 4`). -/
theorem commonEigenstate_trace_ne_optTypeIIError :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    ‖zSymRepState 2‖ = 1 ∧ IsCommonEigenstate μ₀ 2 (zSymRepState 2) ∧
      (performanceOp μ₁ 2 * stateChoiTest (zSymRepState 2)).trace.re = 1 / 3 ∧
      optTypeIIErrorICO μ₀ μ₁ 2 0 ≤ 1 / 4 ∧
      (performanceOp μ₁ 2 * stateChoiTest (zSymRepState 2)).trace.re ≠
        optTypeIIErrorICO μ₀ μ₁ 2 0 := by
  dsimp only; set μ₀ := haarDiagonalMeasure (Fin 2); set μ₁ := haarUnitaryMeasure (Fin 2)
  have htr : (performanceOp μ₁ 2 * stateChoiTest (zSymRepState 2)).trace.re = 1 / 3 := by
    rw [zSymRep00_trace_performanceOp]; norm_num
  have h2 := optTypeIIErrorPar_zero_le_of_isCommonEigenstate μ₀ μ₁ norm_zSymState2
    isCommonEigenstate_zSymState2
  rw [zSymState2_trace_performanceOp] at h2; norm_num at h2
  have hico : optTypeIIErrorICO μ₀ μ₁ 2 0 ≤ 1 / 4 :=
    (optTypeIIErrorICO_le_optTypeIIErrorPar μ₀ μ₁ 2 le_rfl).trans h2
  exact ⟨norm_zSymRepState 2, isCommonEigenstate_zSymRepState 2, htr, hico, by linarith⟩
/-! ### 2. Nonexistence of Odd-Slot Common Eigenstates for Qubit T-Symmetry -/
private lemma orthogonalToUnitaryHom_mem_support {d : Type*} [Fintype d] [DecidableEq d]
    (O : Matrix.orthogonalGroup d ℝ) :
    orthogonalToUnitaryHom d O ∈ (haarOrthogonalMeasure d).support := by
  rw [Measure.support_eq_forall_isOpen]; intro V hOV hV_open
  rw [haarOrthogonalMeasure_def,
    Measure.map_apply (continuous_orthogonalToUnitaryHom d).measurable hV_open.measurableSet]
  exact (hV_open.preimage (continuous_orthogonalToUnitaryHom d)).measure_pos
    (TauCeti.haarProb (Matrix.orthogonalGroup d ℝ)) ⟨O, hOV⟩
private lemma unitaryTensorPow_neg_odd {d : Type*} {m : ℕ} (hm : Odd m) (A : Matrix d d ℂ) :
    unitaryTensorPow m (-A) = -unitaryTensorPow m A := by
  ext σ τ; rw [unitaryTensorPow_apply, Matrix.neg_apply, unitaryTensorPow_apply]
  rw [show (∏ k : Fin m, (-A) (σ k) (τ k)) = ∏ k : Fin m, (-1 : ℂ) * A (σ k) (τ k) from
    Finset.prod_congr rfl fun _ _ ↦ by simp, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hm.neg_one_pow, neg_one_mul]
/-- No normalized ancilla-free common eigenstate of `haarOrthogonalMeasure (Fin 2)` exists on odd
slot counts `m`. -/
theorem not_exists_isCommonEigenstate_haarOrthogonal_odd {m : ℕ} (hm : Odd m) :
    ¬ ∃ ψ : EuclideanSpace ℂ (Fin m → Fin 2),
      ‖ψ‖ = 1 ∧ IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) m ψ := by
  rintro ⟨ψ, hψ, heig⟩
  let J₀ : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let F₀ : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  set J := (orthogonalToUnitaryHom (Fin 2) J₀).1; set F := (orthogonalToUnitaryHom (Fin 2) F₀).1
  have ⟨hJJ, hFF, hFJF⟩ : J * J = -1 ∧ F * F = 1 ∧ F * J * F = -J := by
    refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, F, J₀, F₀, Matrix.mul_apply, Fin.sum_univ_two])
  have hsupp :=
    (isCommonEigenstate_iff_forall_mem_support (haarOrthogonalMeasure (Fin 2)) hψ).mp heig
  obtain ⟨cJ, hcJ⟩ := hsupp _ (orthogonalToUnitaryHom_mem_support J₀)
  obtain ⟨cF, hcF⟩ := hsupp _ (orthogonalToUnitaryHom_mem_support F₀)
  set WJ := unitaryTensorPow m J; set WF := unitaryTensorPow m F
  have hWJ2 : WJ * WJ = -1 := by
    rw [← unitaryTensorPow_mul, hJJ, unitaryTensorPow_neg_odd hm, unitaryTensorPow_one]
  have hWF2 : WF * WF = 1 := by rw [← unitaryTensorPow_mul, hFF, unitaryTensorPow_one]
  have hWFJWF : WF * WJ * WF = -WJ := by
    rw [← unitaryTensorPow_mul, ← unitaryTensorPow_mul, hFJF, unitaryTensorPow_neg_odd hm]
  obtain ⟨b, hb⟩ : ∃ b, ψ.ofLp b ≠ 0 := Function.ne_iff.mp fun h0 ↦ by
    rw [show ψ = 0 by ext i; exact congrFun h0 i, norm_zero] at hψ; norm_num at hψ
  have cancel {x y : ℂ} (h : x • ψ.ofLp = y • ψ.ofLp) : x = y :=
    mul_right_cancel₀ hb (congrFun h b)
  have hcJ_sq : cJ * cJ = -1 := cancel <| by
    rw [← smul_smul, ← hcJ, ← Matrix.mulVec_smul, ← hcJ, Matrix.mulVec_mulVec, hWJ2,
      Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]
  have hcF_sq : cF * cF = 1 := cancel <| by
    rw [← smul_smul, ← hcF, ← Matrix.mulVec_smul, ← hcF, Matrix.mulVec_mulVec, hWF2,
      Matrix.one_mulVec, one_smul]
  have heq : cF * cJ * cF = -cJ := cancel <| by
    rw [mul_assoc, ← smul_smul, ← smul_smul, ← hcF, ← Matrix.mulVec_smul, ← hcJ,
      Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← hcF, Matrix.mulVec_mulVec, hWFJWF,
      Matrix.neg_mulVec, hcJ, neg_smul]
  have hcJ0 : cJ = 0 := by linear_combination (1 / 2 : ℂ) * heq - (1 / 2 : ℂ) * cJ * hcF_sq
  rw [hcJ0, zero_mul] at hcJ_sq; norm_num at hcJ_sq
theorem not_exists_isCommonEigenstate_haarOrthogonal_one :
    ¬ ∃ ψ, ‖ψ‖ = 1 ∧ IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) 1 ψ :=
  not_exists_isCommonEigenstate_haarOrthogonal_odd ⟨0, rfl⟩
theorem not_exists_isCommonEigenstate_haarOrthogonal_three :
    ¬ ∃ ψ, ‖ψ‖ = 1 ∧ IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) 3 ψ :=
  not_exists_isCommonEigenstate_haarOrthogonal_odd ⟨1, rfl⟩
theorem not_exists_isCommonEigenstate_haarOrthogonal_five :
    ¬ ∃ ψ, ‖ψ‖ = 1 ∧ IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) 5 ψ :=
  not_exists_isCommonEigenstate_haarOrthogonal_odd ⟨2, rfl⟩
/-! ### 3. Printed 6-Slot T-Symmetry First Bell Matching `(05)(13)(24)` -/
/-- Six-qubit permutation for $|\Phi^+\rangle_{05}|\Phi^+\rangle_{13}|\Phi^+\rangle_{24}$. -/
def tSym6LiteralPerm051324 : Equiv.Perm (Fin 6) :=
  ⟨![0, 5, 1, 3, 2, 4], ![0, 2, 4, 3, 5, 1], by decide, by decide⟩
private lemma sum_fin3_fin2_eq {α : Type*} [AddCommMonoid α] (f : (Fin 3 → Fin 2) → α) :
    ∑ a : Fin 3 → Fin 2, f a = ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, f ![i, j, l] := by
  rw [← Equiv.sum_comp (⟨fun p : (Fin 2 × Fin 2) × Fin 2 ↦ ![p.1.1, p.1.2, p.2],
    fun a ↦ ((a 0, a 1), a 2), fun _ ↦ by ext <;> simp, fun a ↦ by ext i; fin_cases i <;> rfl⟩),
    Fintype.sum_prod_type, Fintype.sum_prod_type]; rfl
private def pairIdx (τ σ : Equiv.Perm (Fin (2 * 3))) (s : Fin 6) : Fin 3 :=
  ⟨(τ.symm (σ ⟨s.1, by omega⟩)).1 / 2, by omega⟩
private lemma inner_bellMatching6_of_indices (τ σ : Equiv.Perm (Fin (2 * 3)))
    (U M : Matrix (Fin 2) (Fin 2) ℂ) (hUM : U * Uᵀ = M) (idx : Fin 6 → Fin 3)
    (hidx : ∀ s, pairIdx τ σ s = idx s) :
    ⟪bellMatchingState (k := 3) τ,
        WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ (bellMatchingState (k := 3) σ).ofLp)⟫_ℂ =
      ((2 : ℂ)⁻¹) ^ 3 * ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, M (![i, j, l] (idx 0))
        (![i, j, l] (idx 1)) * M (![i, j, l] (idx 2)) (![i, j, l] (idx 3)) *
        M (![i, j, l] (idx 4)) (![i, j, l] (idx 5)) := by
  rw [inner_bellMatchingState_unitaryTensorPow_eq_sum (k := 3), sum_fin3_fin2_eq, ← hUM]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fin.prod_univ_three]; change (U * Uᵀ) (![i, j, l] (pairIdx τ σ 0))
    (![i, j, l] (pairIdx τ σ 1)) * (U * Uᵀ) (![i, j, l] (pairIdx τ σ 2))
    (![i, j, l] (pairIdx τ σ 3)) * (U * Uᵀ) (![i, j, l] (pairIdx τ σ 4))
    (![i, j, l] (pairIdx τ σ 5)) = _; simp only [hidx]
/-- `2 + 4`-cycle cross-overlaps of `bellMatchingState tSym6LiteralPerm051324` on `SU(2)`. -/
theorem inner_bellMatchingState6_literal_cross_su2
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2; let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    let U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
    let v₁ := bellMatchingState (k := 3) tSym6LiteralPerm051324
    let v₂ := bellMatchingState (k := 3) (Equiv.swap (3 : Fin 6) 4)
    let v₃ := bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2)
    let val : ℂ := (1 / 2 : ℂ) * (((x - y) * (x ^ 2 - 6 * x * y + y ^ 2) : ℝ) : ℂ)
    ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₂.ofLp)⟫_ℂ = val ∧
      ⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₁.ofLp)⟫_ℂ = val ∧
      ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₃.ofLp)⟫_ℂ = val ∧
      ⟪v₃, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₁.ofLp)⟫_ℂ = val := by
  dsimp only; set U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ); set M := U * Uᵀ
  set x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2; set y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
  set val : ℂ := (1 / 2 : ℂ) * (((x - y) * (x ^ 2 - 6 * x * y + y ^ 2) : ℝ) : ℂ)
  have hM10 : M 1 0 = M 0 1 := by simp [M, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have htr2 := su2_mul_transpose_sq_trace p; dsimp only at htr2
  have hfin {S : ℂ} (hS : S = (M 0 0 + M 1 1) *
      (M 0 0 * M 0 0 + 2 * (M 0 1 * M 0 1) + M 1 1 * M 1 1)) :
      ((2 : ℂ)⁻¹) ^ 3 * S = val := by
    rw [hS, ← show M.trace * (M * M).trace =
      (M 0 0 + M 1 1) * (M 0 0 * M 0 0 + 2 * (M 0 1 * M 0 1) + M 1 1 * M 1 1) by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hM10]; ring]
    dsimp only [M, val, x, y]; rw [su2_mul_transpose_trace p, htr2]; push_cast; ring
  have go {τ σ} (idx) (h : ∀ s, pairIdx τ σ s = idx s) :=
    inner_bellMatching6_of_indices τ σ U M rfl idx h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [go ![0, 1, 2, 2, 1, 0] (by decide)]; exact hfin (by simp [Fin.sum_univ_two, hM10]; ring)
  · rw [go ![0, 2, 0, 2, 1, 1] (by decide)]; exact hfin (by simp [Fin.sum_univ_two, hM10]; ring)
  · rw [go ![0, 2, 1, 1, 2, 0] (by decide)]; exact hfin (by simp [Fin.sum_univ_two, hM10]; ring)
  · rw [go ![0, 2, 1, 1, 0, 2] (by decide)]; exact hfin (by simp [Fin.sum_univ_two, hM10]; ring)
/-- Six-slot superposition combining `tSym6LiteralPerm051324` (`(05)(13)(24)`) with `(01)(24)(35)`
and `(02)(13)(45)` using weights $(\sqrt{7} - 2)/6$ and $(\sqrt{7} + 1)/6$. -/
def literalTSymState6 : EuclideanSpace ℂ (Fin 6 → Fin 2) :=
  (((Real.sqrt 7 - 2) / 6 : ℝ) : ℂ) • bellMatchingState (k := 3) tSym6LiteralPerm051324 +
    (((Real.sqrt 7 + 1) / 6 : ℝ) : ℂ) • bellMatchingState (k := 3) (Equiv.swap (3 : Fin 6) 4) +
    (((Real.sqrt 7 + 1) / 6 : ℝ) : ℂ) • bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2)
theorem literalTSymState6_def : literalTSymState6 =
    (((Real.sqrt 7 - 2) / 6 : ℝ) : ℂ) • bellMatchingState (k := 3) tSym6LiteralPerm051324 +
      (((Real.sqrt 7 + 1) / 6 : ℝ) : ℂ) • bellMatchingState (k := 3) (Equiv.swap (3 : Fin 6) 4) +
      (((Real.sqrt 7 + 1) / 6 : ℝ) : ℂ) •
        bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2) := by rfl
theorem literalTSymState6_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2; let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    ⟪literalTSymState6, WithLp.toLp 2 (unitaryTensorPow 6
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ literalTSymState6.ofLp)⟫_ℂ =
      ((x ^ 3 - 6 * x ^ 2 * y + 6 * x * y ^ 2 - y ^ 3 +
        ((5 - Real.sqrt 7) / 36) * (x - y) : ℝ) : ℂ) := by
  dsimp only; obtain ⟨h12, h21, h13, h31⟩ := inner_bellMatchingState6_literal_cross_su2 p
  obtain ⟨_, _, _, _, h23, h32⟩ := inner_bellMatchingState6_cross_su2 p
  dsimp only at h12 h21 h13 h31 h23 h32
  change ⟪literalTSymState6, WithLp.toLp 2 (unitaryTensorPow (2 * 3)
    (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ literalTSymState6.ofLp)⟫_ℂ = _
  rw [literalTSymState6_def]; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, WithLp.toLp_add, WithLp.toLp_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [inner_bellMatchingState_su2_self (k := 3) tSym6LiteralPerm051324 p,
    inner_bellMatchingState_su2_self (k := 3) (Equiv.swap (3 : Fin 6) 4) p,
    inner_bellMatchingState_su2_self (k := 3) (Equiv.swap (1 : Fin 6) 2) p, h12, h21, h13, h31,
    h23, h32]
  set x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2; set y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
  have hxy : (x : ℂ) + (y : ℂ) = 1 := by
    have hnorm : ‖p.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at hnorm
    simpa using congrArg Complex.ofReal (by dsimp [x, y]; linarith : x + y = 1)
  have hsq7 : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_mul]
  linear_combination ((1 / 24 : ℂ) * (3 * (x : ℂ) ^ 3 - 21 * (x : ℂ) ^ 2 * (y : ℂ) +
      21 * (x : ℂ) * (y : ℂ) ^ 2 - 3 * (y : ℂ) ^ 3) +
      (1 / 36 : ℂ) * ((x : ℂ) - (y : ℂ)) * ((x : ℂ) + (y : ℂ)) ^ 2) * hsq7 +
    ((5 - (Real.sqrt 7 : ℂ)) / 36) * ((x : ℂ) - (y : ℂ)) * ((x : ℂ) + (y : ℂ) + 1) * hxy
theorem norm_sq_literalTSymState6 : ‖literalTSymState6‖ ^ 2 = (41 - Real.sqrt 7) / 36 := by
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨WithLp.toLp 2 ![1, 0, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_four]⟩
  have hU1 : (su2OfSphere p₀ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p₀, coe_su2OfSphere_apply,
      pauliExpansionMat_apply_zero_zero, pauliExpansionMat_apply_zero_one,
      pauliExpansionMat_apply_one_zero, pauliExpansionMat_apply_one_one]
  have hamp := literalTSymState6_amplitude p₀; dsimp only [p₀] at hamp
  rw [hU1, unitaryTensorPow_one, Matrix.one_mulVec, WithLp.toLp_ofLp,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_inj] at hamp
  simp at hamp; linarith
theorem norm_literalTSymState6_ne_one : ‖literalTSymState6‖ ≠ 1 := by
  intro h1; have hsq := norm_sq_literalTSymState6; rw [h1, one_pow] at hsq
  have h7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [show Real.sqrt 7 = 5 by linarith] at h7sq; norm_num at h7sq
private lemma sqrt7_lt3 : Real.sqrt 7 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
private lemma literalTSymState6_trace_eq :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 6 * stateChoiTest literalTSymState6).trace =
      ((1 / 10 + ((5 - Real.sqrt 7) / 36) / 5 + ((5 - Real.sqrt 7) / 36) ^ 2 / 3 : ℝ) : ℂ) := by
  set δ : ℝ := (5 - Real.sqrt 7) / 36
  let f : ℝ → ℝ → ℝ := fun x y ↦ x ^ 3 - 6 * x ^ 2 * y + 6 * x * y ^ 2 - y ^ 3 + δ * (x - y)
  rw [stateChoiTest_def, stateProj_def, trace_performanceOp_haar_pure_eq_integral]; congr 1
  simp_rw [literalTSymState6_amplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_uniformSphere4_pair_02_eq_intervalIntegral (fun x y ↦ (f x y) ^ 2) (by fun_prop)]
  let G : ℝ → ℝ := fun t ↦ (7 / 32) * (2 * t - 1) ^ 7 +
    ((7 / 20) * (δ - 3 / 4)) * (2 * t - 1) ^ 5 + ((1 / 6) * (δ - 3 / 4) ^ 2) * (2 * t - 1) ^ 3
  have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt G ((f x (1 - x)) ^ 2) x := by
    have hu : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    convert (((hu.pow 7).const_mul (7 / 32 : ℝ)).add
      ((hu.pow 5).const_mul ((7 / 20 : ℝ) * (δ - 3 / 4)))).add
      ((hu.pow 3).const_mul ((1 / 6 : ℝ) * (δ - 3 / 4) ^ 2)) using 1
    dsimp only [f]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ (f x (1 - x)) ^ 2).intervalIntegrable 0 1)]
  dsimp only [G]; ring
theorem literalTSymState6_trace_ne_one_tenth :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 6 * stateChoiTest literalTSymState6).trace ≠
      (1 / 10 : ℂ) := by
  rw [literalTSymState6_trace_eq, show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by norm_num,
    ne_eq, Complex.ofReal_inj]; intro h
  nlinarith [sqrt7_lt3, sq_nonneg ((5 - Real.sqrt 7) / 36)]
/-- Normalized 6-slot state obtained by rescaling `literalTSymState6` to unit Euclidean norm. -/
def normalizedLiteralTSymState6 : EuclideanSpace ℂ (Fin 6 → Fin 2) :=
  ((‖literalTSymState6‖⁻¹ : ℝ) : ℂ) • literalTSymState6
theorem normalizedLiteralTSymState6_def :
    normalizedLiteralTSymState6 = ((‖literalTSymState6‖⁻¹ : ℝ) : ℂ) • literalTSymState6 := by rfl
theorem norm_normalizedLiteralTSymState6 : ‖normalizedLiteralTSymState6‖ = 1 := by
  have hpos : 0 < ‖literalTSymState6‖ := by
    by_contra hle; push Not at hle; have hsq := norm_sq_literalTSymState6
    rw [le_antisymm hle (norm_nonneg _)] at hsq; linarith [sqrt7_lt3]
  rw [normalizedLiteralTSymState6_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
theorem isCommonEigenstate_normalizedLiteralTSymState6 :
    IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) 6 normalizedLiteralTSymState6 := by
  refine isCommonEigenstate_haarOrthogonal_of_fixed fun O ↦ ?_
  rw [normalizedLiteralTSymState6_def, literalTSymState6_def]; simp only [WithLp.ofLp_smul,
    WithLp.ofLp_add, Matrix.mulVec_smul, Matrix.mulVec_add,
    bellMatchingState_orthogonal_fixed (k := 3) tSym6LiteralPerm051324 O,
    bellMatchingState_orthogonal_fixed (k := 3) (Equiv.swap (3 : Fin 6) 4) O,
    bellMatchingState_orthogonal_fixed (k := 3) (Equiv.swap (1 : Fin 6) 2) O]
theorem normalizedLiteralTSymState6_typeIIError_gt :
    1 / 10 < typeIIError (haarUnitaryMeasure (Fin 2)) 6
      (parallelProtocolComb normalizedLiteralTSymState6) := by
  set δ : ℝ := (5 - Real.sqrt 7) / 36
  have hδ : 0 < δ := by dsimp only [δ]; linarith [sqrt7_lt3]
  have htest : stateChoiTest normalizedLiteralTSymState6 =
      ((((‖literalTSymState6‖ ^ 2) ^ 2 : ℝ) : ℂ))⁻¹ • stateChoiTest literalTSymState6 := by
    ext p q; rw [normalizedLiteralTSymState6_def]
    simp only [stateChoiTest_apply, Matrix.smul_apply, smul_eq_mul, WithLp.ofLp_smul,
      Pi.smul_apply, star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      Complex.ofReal_pow, Complex.ofReal_inv]; ring
  rw [typeIIError_parallelProtocolComb, htest, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    literalTSymState6_trace_eq, show ‖literalTSymState6‖ ^ 2 = 1 + δ by
      rw [norm_sq_literalTSymState6]; dsimp only [δ]; ring,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div,
    lt_div_iff₀ (by positivity : 0 < (1 + δ) ^ 2)]
  change (1 / 10 : ℝ) * (1 + δ) ^ 2 < 1 / 10 + δ / 5 + δ ^ 2 / 3; nlinarith [sq_pos_of_pos hδ]
theorem normalizedLiteralTSymState6_typeIIError_ne :
    typeIIError (haarUnitaryMeasure (Fin 2)) 6
        (parallelProtocolComb normalizedLiteralTSymState6) ≠ 1 / 10 ∧
      typeIIError (haarUnitaryMeasure (Fin 2)) 6 (parallelProtocolComb tSymState6) = 1 / 10 :=
  ⟨normalizedLiteralTSymState6_typeIIError_gt.ne', tSymState6_typeIIError_re⟩
/-! ### 4. Printed Naive-Repetition Postprocessing Channel -/
/-- Postprocessing matrix $|0\rangle\langle 0| - (\prod_j \langle 1|\rho_j|1\rangle) Z$. -/
def literalPostprocessMat (s : ℕ) (ρ : Fin s → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 0 1 - (∏ j : Fin s, ρ j 1 1) • QuantumInformation.pauliZMat.map Complex.ofReal
theorem literalPostprocessMat_def (s : ℕ) (ρ : Fin s → Matrix (Fin 2) (Fin 2) ℂ) :
    literalPostprocessMat s ρ = Matrix.single 0 0 1 -
      (∏ j : Fin s, ρ j 1 1) • QuantumInformation.pauliZMat.map Complex.ofReal := by rfl
@[simp, grind =] theorem literalPostprocessMat_apply (s : ℕ)
    (ρ : Fin s → Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    literalPostprocessMat s ρ a b = Matrix.single (0 : Fin 2) 0 1 a b -
      (∏ j : Fin s, ρ j 1 1) * (QuantumInformation.pauliZMat a b : ℂ) := by rfl
/-- Haar `(0, 0)` expectation `2 / 3 ≠ 1 / 3` of `literalPostprocessMat 2` on `zSymState1`. -/
theorem literalPostprocessMat_zSymState1_two_expectation :
    let μ₁ := haarUnitaryMeasure (Fin 2); let β_lit : ℝ := ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (literalPostprocessMat 2 (fun _ : Fin 2 ↦ combApplyUnitary
        (parallelProtocolComb zSymState1) U.1) 0 0).re ∂μ₁
    β_lit = 2 / 3 ∧ (performanceOp μ₁ 2 * stateChoiTest (zSymRepState 2)).trace.re = 1 / 3 ∧
      β_lit ≠ (performanceOp μ₁ 2 * stateChoiTest (zSymRepState 2)).trace.re := by
  dsimp only; set μ₁ := haarUnitaryMeasure (Fin 2)
  let q : Matrix.unitaryGroup (Fin 2) ℂ → ℝ := fun U ↦ ‖U.1 0 0‖ ^ 2
  have hq1 (U : Matrix.unitaryGroup (Fin 2) ℂ) :
      ‖⟪zSymState1, WithLp.toLp 2 (unitaryTensorPow 1 U.1 *ᵥ zSymState1.ofLp)⟫_ℂ‖ ^ 2 = q U := by
    rw [zSymState1_def, inner_basisState_unitaryTensorPow, unitaryTensorPow_apply,
      Fin.prod_univ_one, Matrix.cons_val_zero]
  have hq2 (U : Matrix.unitaryGroup (Fin 2) ℂ) : ‖⟪zSymRepState 2, WithLp.toLp 2
      (unitaryTensorPow 2 U.1 *ᵥ (zSymRepState 2).ofLp)⟫_ℂ‖ ^ 2 = q U ^ 2 := by
    rw [zSymRepState_def, inner_basisState_unitaryTensorPow, unitaryTensorPow_apply,
      Fin.prod_univ_two, norm_mul]; dsimp only [q]; ring
  have hpt (U : Matrix.unitaryGroup (Fin 2) ℂ) : (literalPostprocessMat 2 (fun _ : Fin 2 ↦
      combApplyUnitary (parallelProtocolComb zSymState1) U.1) 0 0).re = 2 * q U - q U ^ 2 := by
    rw [literalPostprocessMat_apply, Fin.prod_univ_two,
      combApplyUnitary_parallelProtocolComb_one_one norm_zSymState1 U,
      QuantumInformation.pauliZMat_apply_zero_zero, Matrix.single_apply]
    simp only [and_self, ↓reduceIte, Complex.ofReal_one, mul_one, ← Complex.ofReal_pow, hq1 U]
    change ((1 : ℂ) - ((1 - (q U : ℂ)) * (1 - (q U : ℂ)))).re = _
    rw [show (1 : ℂ) - ((1 - (q U : ℂ)) * (1 - (q U : ℂ))) =
      ((2 * q U - q U ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hq_cont : Continuous q :=
    (continuous_norm.comp (continuous_subtype_val.matrix_elem 0 0)).pow 2
  have hq2_cont : Continuous fun U ↦ q U ^ 2 := hq_cont.pow 2
  have hint : (∫ U : Matrix.unitaryGroup (Fin 2) ℂ, (literalPostprocessMat 2
      (fun _ : Fin 2 ↦ combApplyUnitary (parallelProtocolComb zSymState1) U.1) 0 0).re ∂μ₁) =
      2 / 3 := by
    simp_rw [hpt]; rw [integral_sub ((hq_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul 2)
      (hq2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul]
    simp_rw [← hq2, ← hq1]
    rw [expectation_abs_sq_eq_re_trace_performanceOp μ₁ zSymState1,
      zSymState1_trace_performanceOp,
      expectation_abs_sq_eq_re_trace_performanceOp μ₁ (zSymRepState 2),
      zSymRep00_trace_performanceOp]; norm_num
  have htr2 : (performanceOp μ₁ 2 * stateChoiTest (zSymRepState 2)).trace.re = 1 / 3 := by
    rw [zSymRep00_trace_performanceOp]; norm_num
  exact ⟨hint, htr2, by linarith⟩
/-! ### 5. Printed Dual SDP Constraint -/
/-- Dual SDP value $\sup \{(1 - \epsilon) t : \Omega_{\mu_U}^{(m)} - t \Omega_{\mu_1}^{(m)}
\succeq 0\}$ pairing `performanceOp (haarUnitaryMeasure d) m` against `performanceOp μ₁ m`. -/
def literalLowerBoundDualS48 {d : Type*} [Fintype d] [DecidableEq d]
    (μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) : ℝ :=
  Matrix.sdpDualVal (performanceOp μ₁ m) (performanceOp (haarUnitaryMeasure d) m) (1 - ε)
theorem literalLowerBoundDualS48_def {d : Type*} [Fintype d] [DecidableEq d]
    (μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) : literalLowerBoundDualS48 μ₁ m ε =
      Matrix.sdpDualVal (performanceOp μ₁ m)
        (performanceOp (haarUnitaryMeasure d) m) (1 - ε) := by rfl
theorem literalLowerBoundDualS48_haarUnitary_eq {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (m : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    literalLowerBoundDualS48 (haarUnitaryMeasure d) m ε = 1 - ε := by
  have hpsd := performanceOp_posSemidef (haarUnitaryMeasure d) m
  have hne := performanceOp_ne_zero (haarUnitaryMeasure d) m
  rw [literalLowerBoundDualS48_def, hpsd.sdpDualVal_eq_mul_invTwoPowMaxRelativeEntropy hne hpsd
    (sub_nonneg.mpr hε), hpsd.invTwoPowMaxRelativeEntropy_self hne, mul_one]
/-- Counterexample on `Fin 2`, `m = 1`, `ε = 0`: `literalLowerBoundDualS48 μ₁ 1 0 = 1 > 1 / 2`. -/
theorem literalLowerBoundDualS48_counterexample :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    literalLowerBoundDualS48 μ₁ 1 0 = 1 ∧ lowerBoundPrimal μ₀ μ₁ 1 0 ≤ 1 / 2 ∧
      optTypeIIErrorICO μ₀ μ₁ 1 0 ≤ 1 / 2 ∧
      literalLowerBoundDualS48 μ₁ 1 0 ≠ lowerBoundPrimal μ₀ μ₁ 1 0 ∧
      ¬ (literalLowerBoundDualS48 μ₁ 1 0 ≤ optTypeIIErrorICO μ₀ μ₁ 1 0) := by
  dsimp only; set μ₀ := haarDiagonalMeasure (Fin 2); set μ₁ := haarUnitaryMeasure (Fin 2)
  have hlit : literalLowerBoundDualS48 μ₁ 1 0 = 1 := by
    simpa using literalLowerBoundDualS48_haarUnitary_eq (d := Fin 2) 1 zero_le_one
  have hico : optTypeIIErrorICO μ₀ μ₁ 1 0 ≤ 1 / 2 := by
    have h2 := optTypeIIErrorPar_zero_le_of_isCommonEigenstate μ₀ μ₁
      norm_zSymState1 isCommonEigenstate_zSymState1
    rw [zSymState1_trace_performanceOp] at h2; norm_num at h2
    linarith [optTypeIIErrorICO_le_optTypeIIErrorPar μ₀ μ₁ 1 le_rfl]
  have hprimal := (lowerBound_le_optTypeIIError μ₀ μ₁ 1 le_rfl).trans hico
  exact ⟨hlit, hprimal, hico, by linarith, by linarith⟩
end Papers.arxiv_2411_14292
