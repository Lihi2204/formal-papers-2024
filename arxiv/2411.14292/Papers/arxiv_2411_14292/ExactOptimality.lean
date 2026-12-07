module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chenghong Zhu, Keming He,
   Yingjian Liu, Xin Wang, "Hypothesis testing of symmetry in quantum dynamics",
   arXiv:2411.14292 (v2), https://arxiv.org/abs/2411.14292. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.MaxRelativeEntropy
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2411_14292.BoundsAndOptimality
public import Papers.arxiv_2411_14292.SU2LowerBound
public import Papers.arxiv_2411_14292.TSymmetryProtocols
public import Papers.arxiv_2411_14292.ZSymmetryProtocols

/-!
# Exact Optimality of Qubit Z- and T-Symmetry Testing, Causal Collapse, and Quadratic Scaling

Proves Loewner dominance of qubit performance operators, exact optimal Type-II error probabilities
across parallel, sequential, and ICO quantum combs for Z-symmetry (`1 ≤ m ≤ 5`) and T-symmetry
(`1 ≤ m ≤ 6`), strict entanglement advantage, and quadratic-versus-linear query scaling.

## Source correspondence (`arXiv:2411.14292v2`, `PRA_v2.tex`)
* Theorem 3, Eq. (10) (L605–619) & App. Lemma `\label{lem:lower_bound_ep}` (L1862–1892): §1.
* Tables 1–2 (`\label{table:t_symmetry_input}`, L631–671), Examples
  `\label{exmp:Tsym}`, `\label{exmp:diag}` (L1631–1753), and App. §IV (L1895–1953): §§2–3.
* Abstract, Concluding remarks, and App. §II.D (L499, L530, L631, L649, L675–676, L1778–1842): §4.

## Formalization Notes
None. -/

public section
noncomputable section
namespace Papers.arxiv_2411_14292

open MeasureTheory Filter Asymptotics
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Performance-Operator Loewner Dominance and All-`m` Lower Bounds -/
private def unvecMat {α : Type*} (v : (α × α) → ℂ) : Matrix α α ℂ := Matrix.of fun o i ↦ v (i, o)
private lemma unvecMat_apply {α} (v : (α × α) → ℂ) (o i : α) : unvecMat v o i = v (i, o) := rfl
private lemma dotProduct_choiRankOne_mulVec {α} [Fintype α] (v : (α × α) → ℂ) (M : Matrix α α ℂ) :
    star v ⬝ᵥ (Matrix.choiRankOne M *ᵥ v) = ((‖((unvecMat v)ᴴ * M).trace‖ ^ 2 : ℝ) : ℂ) := by
  have htr : star v ⬝ᵥ Matrix.vecKet M = ((unvecMat v)ᴴ * M).trace := by
    simp only [dotProduct, Pi.star_apply, Matrix.vecKet_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, unvecMat_apply]
    exact Fintype.sum_prod_type fun p ↦ star (v p) * M p.2 p.1
  have hfac : star v ⬝ᵥ (Matrix.vecMulVec (Matrix.vecKet M) (star (Matrix.vecKet M)) *ᵥ v) =
      (star v ⬝ᵥ Matrix.vecKet M) * star (star v ⬝ᵥ Matrix.vecKet M) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul, star_sum, star_mul, star_star]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.choiRankOne_def, hfac, htr, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
private lemma dotProduct_performanceOp_mulVec (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ))
    [IsFiniteMeasure μ] (m : ℕ) (v : ((Fin m → Fin 2) × (Fin m → Fin 2)) → ℂ) :
    star v ⬝ᵥ (performanceOp μ m *ᵥ v) = ((∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
      ‖((unvecMat v)ᴴ * unitaryTensorPow m U.1).trace‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  let qCLM : Matrix _ _ ℂ →L[ℂ] ℂ :=
    { toFun := fun X ↦ star v ⬝ᵥ (X *ᵥ v)
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply]
      cont := continuous_finsetSum _ fun i _ ↦ continuous_const.mul <|
        continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const }
  have hcomm : star v ⬝ᵥ (performanceOp μ m *ᵥ v) = ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
      star v ⬝ᵥ (Matrix.choiRankOne (unitaryTensorPow m U.1) *ᵥ v) ∂μ := performanceOp_def μ m ▸
    (qCLM.integral_comp_comm (integrable_choiRankOne_unitaryTensorPow μ m)).symm
  rw [hcomm]; simp_rw [dotProduct_choiRankOne_mulVec]; exact integral_ofReal
private lemma continuous_norm_sq_trace_unitaryTensorPow (m : ℕ)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) : Continuous (fun U :
      Matrix.unitaryGroup (Fin 2) ℂ ↦ ‖(Aᴴ * unitaryTensorPow m U.1).trace‖ ^ 2) :=
  ((Continuous.matrix_trace (continuous_const.mul
    ((continuous_unitaryTensorPow (d := Fin 2) m).comp continuous_subtype_val))).norm).pow 2
private lemma posSemidef_performanceOp_sub_of_integral_le
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {m : ℕ} {c : ℝ} (hle : ∀ A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
      c * (∫ U, ‖(Aᴴ * unitaryTensorPow m U.1).trace‖ ^ 2 ∂μ₀) ≤
        ∫ U, ‖(Aᴴ * unitaryTensorPow m U.1).trace‖ ^ 2 ∂μ₁) :
    (performanceOp μ₁ m - c • performanceOp μ₀ m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((performanceOp_isHermitian μ₁ m).sub
    ((performanceOp_isHermitian μ₀ m).smul (IsSelfAdjoint.all c))) fun v ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_performanceOp_mulVec, dotProduct_performanceOp_mulVec, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.nonneg_iff]
  exact ⟨by rw [Complex.ofReal_re]; linarith [hle (unvecMat v)], (Complex.ofReal_im _).symm⟩
/-- For every query count `m : ℕ`, the qubit Haar unitary performance operator dominates
`zLowerConst m` times the diagonal Z-symmetry performance operator in the Loewner order. -/
theorem posSemidef_performanceOp_sub_zLowerConst (m : ℕ) :
    (performanceOp (haarUnitaryMeasure (Fin 2)) m -
      zLowerConst m • performanceOp (haarDiagonalMeasure (Fin 2)) m).PosSemidef := by
  refine posSemidef_performanceOp_sub_of_integral_le _ _ fun A ↦ ?_
  rw [haarDiagonalMeasure_def, haarUnitaryMeasure_def, integral_map
    (continuous_diagonalToUnitaryHom (Fin 2)).measurable.aemeasurable
    (continuous_norm_sq_trace_unitaryTensorPow m A).aestronglyMeasurable]
  have hdiag (z : Fin 2 → Circle) : (diagonalToUnitaryHom (Fin 2) z).1 =
      Matrix.diagonal (fun j ↦ (z j : ℂ)) := by ext i j; simp [Matrix.diagonal_apply]
  simp_rw [unitaryTensorPow_def, hdiag]; exact zSymmetry_trace_moment_lower_bound m A
/-- For every query count `m : ℕ`, the qubit Haar unitary performance operator dominates
`tLowerConst m` times the orthogonal T-symmetry performance operator in the Loewner order. -/
theorem posSemidef_performanceOp_sub_tLowerConst (m : ℕ) :
    (performanceOp (haarUnitaryMeasure (Fin 2)) m -
      tLowerConst m • performanceOp (haarOrthogonalMeasure (Fin 2)) m).PosSemidef := by
  refine posSemidef_performanceOp_sub_of_integral_le _ _ fun A ↦ ?_
  rw [haarOrthogonalMeasure_def, haarUnitaryMeasure_def, integral_map
    (continuous_orthogonalToUnitaryHom (Fin 2)).measurable.aemeasurable
    (continuous_norm_sq_trace_unitaryTensorPow m A).aestronglyMeasurable]
  have horth (O : Matrix.orthogonalGroup (Fin 2) ℝ) : (orthogonalToUnitaryHom (Fin 2) O).1 =
      O.1.map Complex.ofReal := by ext i j; simp
  simp_rw [unitaryTensorPow_def, horth]; exact tSymmetry_trace_moment_lower_bound m A
private lemma mul_le_lowerBoundDual_of_posSemidef {d} [Fintype d] [DecidableEq d] [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    {m : ℕ} {c ε : ℝ} (hε : ε ≤ 1)
    (hsub : (performanceOp μ₁ m - c • performanceOp μ₀ m).PosSemidef) :
    (1 - ε) * c ≤ lowerBoundDual μ₀ μ₁ m ε := by
  obtain ⟨C, hC, hPC, hQC⟩ := exists_lowerBoundPrimal_attained μ₀ μ₁ m hε
  have hle : (1 - ε) * c ≤ (performanceOp μ₁ m * C).trace.re :=
    (performanceOp_posSemidef μ₁ m).mul_le_re_trace_mul_of_sub_posSemidef
      hC hsub (sub_nonneg.mpr hε) hPC
  rwa [hQC, lowerBoundPrimal_eq_lowerBoundDual μ₀ μ₁ m hε] at hle
private lemma maxRelativeEntropy_performanceOp_le_of_posSemidef {d} [Fintype d] [DecidableEq d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) {m : ℕ} {c : ℝ} (hc : 0 < c)
    (hsub : (performanceOp μ₁ m - c • performanceOp μ₀ m).PosSemidef) :
    Matrix.maxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) ≤
      (Real.logb 2 c⁻¹ : EReal) := Matrix.PosSemidef.maxRelativeEntropy_le_of_le <| by
  rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (inv_pos.mpr hc)]
  have heq : c⁻¹ • performanceOp μ₁ m - performanceOp μ₀ m =
      c⁻¹ • (performanceOp μ₁ m - c • performanceOp μ₀ m) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  exact heq ▸ hsub.smul (inv_nonneg.mpr hc.le)
/-- For every `m : ℕ`, `zLowerConst m` lower-bounds the zero-error Z-symmetry dual SDP value. -/
theorem zLowerConst_le_lowerBoundDual_zero (m : ℕ) : zLowerConst m ≤
    lowerBoundDual (haarDiagonalMeasure (Fin 2)) (haarUnitaryMeasure (Fin 2)) m 0 := by
  simpa using mul_le_lowerBoundDual_of_posSemidef _ _ zero_le_one
    (posSemidef_performanceOp_sub_zLowerConst m)
/-- For every `m : ℕ`, `tLowerConst m` lower-bounds the zero-error T-symmetry dual SDP value. -/
theorem tLowerConst_le_lowerBoundDual_zero (m : ℕ) : tLowerConst m ≤
    lowerBoundDual (haarOrthogonalMeasure (Fin 2)) (haarUnitaryMeasure (Fin 2)) m 0 := by
  simpa using mul_le_lowerBoundDual_of_posSemidef _ _ zero_le_one
    (posSemidef_performanceOp_sub_tLowerConst m)
/-- All-`m` dual SDP and optimal ICO Type-II error lower bounds for qubit Z-symmetry testing. -/
theorem zSymmetry_optTypeIIError_lower_bound (m : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    (1 - ε) * zLowerConst m ≤ lowerBoundDual μ₀ μ₁ m ε ∧
      (1 - ε) * zLowerConst m ≤ optTypeIIErrorICO μ₀ μ₁ m ε :=
  have h1 := mul_le_lowerBoundDual_of_posSemidef _ _ hε.2
    (posSemidef_performanceOp_sub_zLowerConst m)
  ⟨h1, h1.trans (lowerBoundDual_le_optTypeIIErrorICO _ _ m hε.1 hε.2)⟩
/-- All-`m` dual SDP and optimal ICO Type-II error lower bounds for qubit T-symmetry testing. -/
theorem tSymmetry_optTypeIIError_lower_bound (m : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    (1 - ε) * tLowerConst m ≤ lowerBoundDual μ₀ μ₁ m ε ∧
      (1 - ε) * tLowerConst m ≤ optTypeIIErrorICO μ₀ μ₁ m ε :=
  have h1 := mul_le_lowerBoundDual_of_posSemidef _ _ hε.2
    (posSemidef_performanceOp_sub_tLowerConst m)
  ⟨h1, h1.trans (lowerBoundDual_le_optTypeIIErrorICO _ _ m hε.1 hε.2)⟩
/-- All-`m` quantum max-relative entropy upper bound for qubit Z-symmetry testing. -/
theorem maxRelativeEntropy_haarDiagonal_le (m : ℕ) :
    Matrix.maxRelativeEntropy (performanceOp (haarDiagonalMeasure (Fin 2)) m)
      (performanceOp (haarUnitaryMeasure (Fin 2)) m) ≤ (Real.logb 2 (zLowerConst m)⁻¹ : EReal) :=
  maxRelativeEntropy_performanceOp_le_of_posSemidef _ _ (zLowerConst_pos m)
    (posSemidef_performanceOp_sub_zLowerConst m)
/-- All-`m` quantum max-relative entropy upper bound for qubit T-symmetry testing. -/
theorem maxRelativeEntropy_haarOrthogonal_le (m : ℕ) :
    Matrix.maxRelativeEntropy (performanceOp (haarOrthogonalMeasure (Fin 2)) m)
      (performanceOp (haarUnitaryMeasure (Fin 2)) m) ≤ (Real.logb 2 (tLowerConst m)⁻¹ : EReal) :=
  maxRelativeEntropy_performanceOp_le_of_posSemidef _ _ (tLowerConst_pos m)
    (posSemidef_performanceOp_sub_tLowerConst m)

/-! ### 2. Master Optimality Bridges and Exact Qubit Z-Symmetry Optimality (`1 ≤ m ≤ 5`) -/
/-- Master optimality bridge from Loewner dominance and a zero-Type-I-error parallel comb:
primal/dual SDP bounds, max-relative entropy, and parallel/sequential/ICO errors all collapse. -/
theorem exact_optimality_of_parallelComb_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    {m : ℕ} {c : ℝ} (hc : 0 < c) (hpsd : (performanceOp μ₁ m - c • performanceOp μ₀ m).PosSemidef)
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJ : IsParallelComb J)
    (hα : typeIError μ₀ m J = 0) (hβ : typeIIError μ₁ m J = c) :
    lowerBoundDual μ₀ μ₁ m 0 = c ∧ lowerBoundPrimal μ₀ μ₁ m 0 = c ∧
      Matrix.invTwoPowMaxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) = c ∧
      Matrix.maxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) =
        (Real.logb 2 c⁻¹ : EReal) ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      lowerBoundPrimal μ₀ μ₁ m ε = (1 - ε) * c ∧ lowerBoundDual μ₀ μ₁ m ε = (1 - ε) * c ∧
        optTypeIIErrorPar μ₀ μ₁ m ε = (1 - ε) * c ∧ optTypeIIErrorSeq μ₀ μ₁ m ε = (1 - ε) * c ∧
        optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * c ∧
        optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * optTypeIIErrorICO μ₀ μ₁ m 0 := by
  have hpar_le : optTypeIIErrorPar μ₀ μ₁ m 0 ≤ c := by
    rw [optTypeIIErrorPar_def, ← hβ]
    exact optTypeIIError_le_of_mem (fun _ ↦ IsParallelComb.isQuantumComb) μ₀ μ₁ hJ hα.le
  have hdual0 : lowerBoundDual μ₀ μ₁ m 0 = c := le_antisymm
    ((lowerBoundDual_le_optTypeIIErrorICO μ₀ μ₁ m le_rfl zero_le_one).trans
      ((optTypeIIErrorICO_le_optTypeIIErrorPar μ₀ μ₁ m le_rfl).trans hpar_le))
    (by simpa using mul_le_lowerBoundDual_of_posSemidef μ₀ μ₁ zero_le_one hpsd)
  have hinv : Matrix.invTwoPowMaxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) = c :=
    by have h := lowerBoundDual_eq_mul_invTwoPowMaxRelativeEntropy μ₀ μ₁ m
         (zero_le_one : (0 : ℝ) ≤ 1); rw [hdual0, sub_zero, one_mul] at h; exact h.symm
  have hdmax : Matrix.maxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) =
      (Real.logb 2 c⁻¹ : EReal) := by
    set D := Matrix.maxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m)
    have h0 (h : Matrix.invTwoPowMaxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) = 0)
        : False := hc.ne' (hinv.symm.trans h)
    have hcoe : D = (D.toReal : EReal) := (EReal.coe_toReal
      (h0 ∘ Matrix.invTwoPowMaxRelativeEntropy_eq_zero_of_eq_top)
      (h0 ∘ Matrix.invTwoPowMaxRelativeEntropy_eq_zero_of_eq_bot)).symm
    have hpow := (Matrix.invTwoPowMaxRelativeEntropy_eq_of_eq_coe hcoe).symm.trans hinv
    have hlog : -D.toReal = Real.logb 2 c := by
      rw [← hpow, Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    rw [hcoe, show D.toReal = Real.logb 2 c⁻¹ by rw [Real.logb_inv]; linarith]
  refine ⟨hdual0, (lowerBoundPrimal_eq_lowerBoundDual μ₀ μ₁ m zero_le_one).trans hdual0, hinv,
    hdmax, fun ε hε ↦ ?_⟩
  obtain ⟨hprop, hPS, hSI, hId⟩ := unified_optimality_of_exists_parallelComb μ₀ μ₁
    ⟨J, hJ, hα, hβ.trans hdual0.symm⟩ hε; rw [hdual0] at hId
  have hdε := (lowerBoundDual_eq_one_sub_mul_zero μ₀ μ₁ m hε.2).trans (congrArg _ hdual0)
  exact ⟨(lowerBoundPrimal_eq_lowerBoundDual μ₀ μ₁ m hε.2).trans hdε, hdε,
    hPS.trans (hSI.trans hId), hSI.trans hId, hId, hprop⟩
private lemma upperBoundZero_eq_of_par_zero {d} [Fintype d] [DecidableEq d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    {m : ℕ} {c : ℝ} {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1)
    (heig : IsCommonEigenstate μ₀ m ψ) (htr : (performanceOp μ₁ m * stateChoiTest ψ).trace.re = c)
    (hpar0 : optTypeIIErrorPar μ₀ μ₁ m 0 = c) : upperBoundZero μ₀ μ₁ m = c :=
  le_antisymm (htr ▸ upperBoundZero_le_of_isCommonEigenstate μ₀ μ₁ hψ heig)
    (hpar0 ▸ optTypeIIError_zero_le_upperBoundZero μ₀ μ₁ ⟨ψ, hψ, heig⟩)
/-- Master optimality bridge from Loewner dominance and a matching normalized common eigenstate:
adds exact evaluation of `upperBoundZero` to `exact_optimality_of_parallelComb_le`. -/
theorem exact_optimality_of_commonEigenstate_le
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    {m : ℕ} {c : ℝ} (hc : 0 < c) (hpsd : (performanceOp μ₁ m - c • performanceOp μ₀ m).PosSemidef)
    {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) (heig : IsCommonEigenstate μ₀ m ψ)
    (htr : (performanceOp μ₁ m * stateChoiTest ψ).trace.re = c) :
    lowerBoundDual μ₀ μ₁ m 0 = c ∧ lowerBoundPrimal μ₀ μ₁ m 0 = c ∧ upperBoundZero μ₀ μ₁ m = c ∧
      Matrix.invTwoPowMaxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) = c ∧
      Matrix.maxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) =
        (Real.logb 2 c⁻¹ : EReal) ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      lowerBoundPrimal μ₀ μ₁ m ε = (1 - ε) * c ∧ lowerBoundDual μ₀ μ₁ m ε = (1 - ε) * c ∧
        optTypeIIErrorPar μ₀ μ₁ m ε = (1 - ε) * c ∧ optTypeIIErrorSeq μ₀ μ₁ m ε = (1 - ε) * c ∧
        optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * c ∧
        optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * optTypeIIErrorICO μ₀ μ₁ m 0 := by
  obtain ⟨hd0, hp0, hinv, hdmax, hall⟩ := exact_optimality_of_parallelComb_le μ₀ μ₁ hc hpsd
    (isParallelComb_parallelProtocolComb hψ) (typeIError_parallelProtocolComb μ₀ hψ heig)
    ((typeIIError_parallelProtocolComb μ₁ ψ).trans htr)
  exact ⟨hd0, hp0, upperBoundZero_eq_of_par_zero μ₀ μ₁ hψ heig htr
    (by simpa using (hall 0 ⟨le_rfl, zero_le_one⟩).2.2.1), hinv, hdmax, hall⟩
/-- Explicit value of `zLowerConst` at `m = 1`. -/
@[simp] theorem zLowerConst_one : zLowerConst 1 = 1 / 2 := by rw [zLowerConst_def]; norm_num
/-- Explicit value of `zLowerConst` at `m = 2`. -/
@[simp] theorem zLowerConst_two : zLowerConst 2 = 1 / 4 := by rw [zLowerConst_def]; norm_num
/-- Explicit value of `zLowerConst` at `m = 3`. -/
@[simp] theorem zLowerConst_three : zLowerConst 3 = 1 / 6 := by
  rw [zLowerConst_def]; norm_num; decide
/-- Explicit value of `zLowerConst` at `m = 4`. -/
@[simp] theorem zLowerConst_four : zLowerConst 4 = 1 / 9 := by
  rw [zLowerConst_def]; norm_num; decide
/-- Explicit value of `zLowerConst` at `m = 5`. -/
@[simp] theorem zLowerConst_five : zLowerConst 5 = 1 / 12 := by
  rw [zLowerConst_def]; norm_num; decide
/-- Unified exact optimality for qubit Z-symmetry testing over `1 ≤ m ≤ 5` and `ε ∈ [0, 1]`. -/
theorem zSymmetry_exact_optimality {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    let c := zLowerConst m
    lowerBoundPrimal μ₀ μ₁ m ε = (1 - ε) * c ∧ lowerBoundDual μ₀ μ₁ m ε = (1 - ε) * c ∧
      optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * c ∧ optTypeIIErrorSeq μ₀ μ₁ m ε = (1 - ε) * c ∧
      optTypeIIErrorPar μ₀ μ₁ m ε = (1 - ε) * c ∧
      optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * optTypeIIErrorICO μ₀ μ₁ m 0 ∧
      upperBoundZero μ₀ μ₁ m = c ∧
      Matrix.maxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) =
        (Real.logb 2 c⁻¹ : EReal) := by
  obtain ⟨ψ, hψ, heig, htr⟩ : ∃ ψ : EuclideanSpace ℂ (Fin m → Fin 2), ‖ψ‖ = 1 ∧
      IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) m ψ ∧
      (performanceOp (haarUnitaryMeasure (Fin 2)) m * stateChoiTest ψ).trace.re = zLowerConst m :=
    by interval_cases m
       · exact ⟨zSymState1, norm_zSymState1, isCommonEigenstate_zSymState1,
           by rw [zSymState1_trace_performanceOp, zLowerConst_one]; norm_num⟩
       · exact ⟨zSymState2, norm_zSymState2, isCommonEigenstate_zSymState2,
           by rw [zSymState2_trace_performanceOp, zLowerConst_two]; norm_num⟩
       · exact ⟨zSymState3, norm_zSymState3, isCommonEigenstate_zSymState3,
           by rw [zSymState3_trace_performanceOp, zLowerConst_three]; norm_num⟩
       · exact ⟨zSymState4, norm_zSymState4, isCommonEigenstate_zSymState4,
           by rw [zSymState4_trace_performanceOp, zLowerConst_four]; norm_num⟩
       · exact ⟨zSymState5, norm_zSymState5, isCommonEigenstate_zSymState5,
           by rw [zSymState5_trace_performanceOp, zLowerConst_five]; norm_num⟩
  obtain ⟨_, _, hub, _, hdmax, hall⟩ := exact_optimality_of_commonEigenstate_le
    (haarDiagonalMeasure (Fin 2)) (haarUnitaryMeasure (Fin 2)) (zLowerConst_pos m)
    (posSemidef_performanceOp_sub_zLowerConst m) hψ heig htr
  obtain ⟨hp, hd, hpar, hseq, hico, hprop⟩ := hall ε hε
  exact ⟨hp, hd, hico, hseq, hpar, hprop, hub, hdmax⟩
private lemma zSymmetry_slot_eq {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5) {c : ℝ}
    (hc : zLowerConst m = c) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * c ∧ optTypeIIErrorSeq μ₀ μ₁ m ε = (1 - ε) * c ∧
      optTypeIIErrorPar μ₀ μ₁ m ε = (1 - ε) * c ∧ upperBoundZero μ₀ μ₁ m = c := by
  obtain ⟨_, _, hi, hs, hp, _, hu, _⟩ := zSymmetry_exact_optimality hm1 hm5 hε
  exact hc ▸ ⟨hi, hs, hp, hu⟩
/-- Exact optimality for 1-slot qubit Z-symmetry testing (`zLowerConst 1 = 1 / 2`). -/
theorem zSymmetry_exact_optimality_one {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 1 ε = (1 - ε) * (1 / 2) ∧
      optTypeIIErrorSeq μ₀ μ₁ 1 ε = (1 - ε) * (1 / 2) ∧
      optTypeIIErrorPar μ₀ μ₁ 1 ε = (1 - ε) * (1 / 2) ∧ upperBoundZero μ₀ μ₁ 1 = 1 / 2 :=
  zSymmetry_slot_eq le_rfl (by decide) zLowerConst_one hε
/-- Exact optimality for 2-slot qubit Z-symmetry testing (`zLowerConst 2 = 1 / 4`). -/
theorem zSymmetry_exact_optimality_two {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 2 ε = (1 - ε) * (1 / 4) ∧
      optTypeIIErrorSeq μ₀ μ₁ 2 ε = (1 - ε) * (1 / 4) ∧
      optTypeIIErrorPar μ₀ μ₁ 2 ε = (1 - ε) * (1 / 4) ∧ upperBoundZero μ₀ μ₁ 2 = 1 / 4 :=
  zSymmetry_slot_eq (by decide) (by decide) zLowerConst_two hε
/-- Exact optimality for 3-slot qubit Z-symmetry testing (`zLowerConst 3 = 1 / 6`). -/
theorem zSymmetry_exact_optimality_three {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 3 ε = (1 - ε) * (1 / 6) ∧
      optTypeIIErrorSeq μ₀ μ₁ 3 ε = (1 - ε) * (1 / 6) ∧
      optTypeIIErrorPar μ₀ μ₁ 3 ε = (1 - ε) * (1 / 6) ∧ upperBoundZero μ₀ μ₁ 3 = 1 / 6 :=
  zSymmetry_slot_eq (by decide) (by decide) zLowerConst_three hε
/-- Exact optimality for 4-slot qubit Z-symmetry testing (`zLowerConst 4 = 1 / 9`). -/
theorem zSymmetry_exact_optimality_four {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 4 ε = (1 - ε) * (1 / 9) ∧
      optTypeIIErrorSeq μ₀ μ₁ 4 ε = (1 - ε) * (1 / 9) ∧
      optTypeIIErrorPar μ₀ μ₁ 4 ε = (1 - ε) * (1 / 9) ∧ upperBoundZero μ₀ μ₁ 4 = 1 / 9 :=
  zSymmetry_slot_eq (by decide) (by decide) zLowerConst_four hε
/-- Exact optimality for 5-slot qubit Z-symmetry testing (`zLowerConst 5 = 1 / 12`). -/
theorem zSymmetry_exact_optimality_five {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarDiagonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 5 ε = (1 - ε) * (1 / 12) ∧
      optTypeIIErrorSeq μ₀ μ₁ 5 ε = (1 - ε) * (1 / 12) ∧
      optTypeIIErrorPar μ₀ μ₁ 5 ε = (1 - ε) * (1 / 12) ∧ upperBoundZero μ₀ μ₁ 5 = 1 / 12 :=
  zSymmetry_slot_eq (by decide) le_rfl zLowerConst_five hε

/-! ### 3. Exact Qubit T-Symmetry Optimality (`1 ≤ m ≤ 6`) and Odd-Slot No-Improvement -/
/-- Explicit value of `tLowerConst` at `m = 1`. -/
@[simp] theorem tLowerConst_one : tLowerConst 1 = 1 := by rw [tLowerConst_def]; norm_num
/-- Explicit value of `tLowerConst` at `m = 2`. -/
@[simp] theorem tLowerConst_two : tLowerConst 2 = 1 / 3 := by rw [tLowerConst_def]; norm_num
/-- Explicit value of `tLowerConst` at `m = 3`. -/
@[simp] theorem tLowerConst_three : tLowerConst 3 = 1 / 3 := by rw [tLowerConst_def]; norm_num
/-- Explicit value of `tLowerConst` at `m = 4`. -/
@[simp] theorem tLowerConst_four : tLowerConst 4 = 1 / 6 := by rw [tLowerConst_def]; norm_num
/-- Explicit value of `tLowerConst` at `m = 5`. -/
@[simp] theorem tLowerConst_five : tLowerConst 5 = 1 / 6 := by rw [tLowerConst_def]; norm_num
/-- Explicit value of `tLowerConst` at `m = 6`. -/
@[simp] theorem tLowerConst_six : tLowerConst 6 = 1 / 10 := by rw [tLowerConst_def]; norm_num
/-- Parity step invariance of `tLowerConst`: `tLowerConst (2 * k + 1) = tLowerConst (2 * k)`. -/
theorem tLowerConst_two_mul_add_one (k : ℕ) : tLowerConst (2 * k + 1) = tLowerConst (2 * k) := by
  rw [tLowerConst_def, tLowerConst_def, show (2 * k + 1) / 2 = (2 * k) / 2 by omega]
/-- Unified exact optimality for qubit T-symmetry testing over `1 ≤ m ≤ 6` and `ε ∈ [0, 1]`. -/
theorem tSymmetry_exact_optimality {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    let c := tLowerConst m
    lowerBoundPrimal μ₀ μ₁ m ε = (1 - ε) * c ∧ lowerBoundDual μ₀ μ₁ m ε = (1 - ε) * c ∧
      optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * c ∧ optTypeIIErrorSeq μ₀ μ₁ m ε = (1 - ε) * c ∧
      optTypeIIErrorPar μ₀ μ₁ m ε = (1 - ε) * c ∧
      optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * optTypeIIErrorICO μ₀ μ₁ m 0 ∧
      Matrix.maxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) =
        (Real.logb 2 c⁻¹ : EReal) := by
  have h2p := isParallelComb_parallelProtocolComb norm_tSymState2
  have h2α := typeIError_parallelProtocolComb _ norm_tSymState2 isCommonEigenstate_tSymState2
  have h4p := isParallelComb_parallelProtocolComb norm_tSymState4
  have h4α := typeIError_parallelProtocolComb _ norm_tSymState4 isCommonEigenstate_tSymState4
  obtain ⟨J, hJ, hα, hβ⟩ : ∃ J, IsParallelComb J ∧
      typeIError (haarOrthogonalMeasure (Fin 2)) m J = 0 ∧
      typeIIError (haarUnitaryMeasure (Fin 2)) m J = tLowerConst m := by
    interval_cases m
    · exact ⟨_, isParallelComb_constAcceptComb (Fin 2) 1, typeIError_constAcceptComb _ 1,
        by simp [tLowerConst_one]⟩
    · exact ⟨_, h2p, h2α, by rw [tSymState2_typeIIError_re, tLowerConst_two]⟩
    · exact ⟨_, isParallelComb_discardLastSlotComb h2p 0,
        by rw [typeIError_discardLastSlotComb, h2α],
        by rw [typeIIError_discardLastSlotComb, tSymState2_typeIIError_re, tLowerConst_three]⟩
    · exact ⟨_, h4p, h4α, by rw [tSymState4_typeIIError_re, tLowerConst_four]⟩
    · exact ⟨_, isParallelComb_discardLastSlotComb h4p 0,
        by rw [typeIError_discardLastSlotComb, h4α],
        by rw [typeIIError_discardLastSlotComb, tSymState4_typeIIError_re, tLowerConst_five]⟩
    · exact ⟨_, isParallelComb_parallelProtocolComb norm_tSymState6,
        typeIError_parallelProtocolComb _ norm_tSymState6 isCommonEigenstate_tSymState6,
        by rw [tSymState6_typeIIError_re, tLowerConst_six]⟩
  obtain ⟨_, _, _, hdmax, hall⟩ := exact_optimality_of_parallelComb_le
    (haarOrthogonalMeasure (Fin 2)) (haarUnitaryMeasure (Fin 2)) (tLowerConst_pos m)
    (posSemidef_performanceOp_sub_tLowerConst m) hJ hα hβ
  obtain ⟨hp, hd, hpar, hseq, hico, hprop⟩ := hall ε hε
  exact ⟨hp, hd, hico, hseq, hpar, hprop, hdmax⟩
private lemma tSymmetry_even_slot_eq {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6) {c : ℝ}
    (hc : tLowerConst m = c) {ψ : EuclideanSpace ℂ (Fin m → Fin 2)} (hψ : ‖ψ‖ = 1)
    (heig : IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) m ψ)
    (hβ : typeIIError (haarUnitaryMeasure (Fin 2)) m (parallelProtocolComb ψ) = c)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * c ∧ optTypeIIErrorSeq μ₀ μ₁ m ε = (1 - ε) * c ∧
      optTypeIIErrorPar μ₀ μ₁ m ε = (1 - ε) * c ∧ upperBoundZero μ₀ μ₁ m = c := by
  obtain ⟨_, _, hi, hs, hp, _, _⟩ := tSymmetry_exact_optimality hm1 hm6 hε
  have hp0 := (tSymmetry_exact_optimality hm1 hm6 ⟨le_rfl, zero_le_one⟩).2.2.2.2.1
  rw [sub_zero, one_mul, hc] at hp0; rw [hc] at hi hs hp
  exact ⟨hi, hs, hp, upperBoundZero_eq_of_par_zero _ _ hψ heig
    ((typeIIError_parallelProtocolComb _ ψ).symm.trans hβ) hp0⟩
private lemma tSymmetry_odd_slot_eq {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6) {c : ℝ}
    (hc : tLowerConst m = c) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * c ∧ optTypeIIErrorSeq μ₀ μ₁ m ε = (1 - ε) * c ∧
      optTypeIIErrorPar μ₀ μ₁ m ε = (1 - ε) * c := by
  obtain ⟨_, _, hi, hs, hp, _, _⟩ := tSymmetry_exact_optimality hm1 hm6 hε
  exact hc ▸ ⟨hi, hs, hp⟩
/-- Exact optimality for 1-slot qubit T-symmetry testing (`tLowerConst 1 = 1`). -/
theorem tSymmetry_exact_optimality_one {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 1 ε = 1 - ε ∧ optTypeIIErrorSeq μ₀ μ₁ 1 ε = 1 - ε ∧
      optTypeIIErrorPar μ₀ μ₁ 1 ε = 1 - ε := by
  simpa only [mul_one] using tSymmetry_odd_slot_eq le_rfl (by decide) tLowerConst_one hε
/-- Exact optimality for 2-slot qubit T-symmetry testing, including `upperBoundZero = 1 / 3`. -/
theorem tSymmetry_exact_optimality_two {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 2 ε = (1 - ε) * (1 / 3) ∧
      optTypeIIErrorSeq μ₀ μ₁ 2 ε = (1 - ε) * (1 / 3) ∧
      optTypeIIErrorPar μ₀ μ₁ 2 ε = (1 - ε) * (1 / 3) ∧ upperBoundZero μ₀ μ₁ 2 = 1 / 3 :=
  tSymmetry_even_slot_eq (by decide) (by decide) tLowerConst_two norm_tSymState2
    isCommonEigenstate_tSymState2 tSymState2_typeIIError_re hε
/-- Exact optimality for 3-slot qubit T-symmetry testing (`tLowerConst 3 = 1 / 3`). -/
theorem tSymmetry_exact_optimality_three {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 3 ε = (1 - ε) * (1 / 3) ∧
      optTypeIIErrorSeq μ₀ μ₁ 3 ε = (1 - ε) * (1 / 3) ∧
      optTypeIIErrorPar μ₀ μ₁ 3 ε = (1 - ε) * (1 / 3) :=
  tSymmetry_odd_slot_eq (by decide) (by decide) tLowerConst_three hε
/-- Exact optimality for 4-slot qubit T-symmetry testing, including `upperBoundZero = 1 / 6`. -/
theorem tSymmetry_exact_optimality_four {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 4 ε = (1 - ε) * (1 / 6) ∧
      optTypeIIErrorSeq μ₀ μ₁ 4 ε = (1 - ε) * (1 / 6) ∧
      optTypeIIErrorPar μ₀ μ₁ 4 ε = (1 - ε) * (1 / 6) ∧ upperBoundZero μ₀ μ₁ 4 = 1 / 6 :=
  tSymmetry_even_slot_eq (by decide) (by decide) tLowerConst_four norm_tSymState4
    isCommonEigenstate_tSymState4 tSymState4_typeIIError_re hε
/-- Exact optimality for 5-slot qubit T-symmetry testing (`tLowerConst 5 = 1 / 6`). -/
theorem tSymmetry_exact_optimality_five {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 5 ε = (1 - ε) * (1 / 6) ∧
      optTypeIIErrorSeq μ₀ μ₁ 5 ε = (1 - ε) * (1 / 6) ∧
      optTypeIIErrorPar μ₀ μ₁ 5 ε = (1 - ε) * (1 / 6) :=
  tSymmetry_odd_slot_eq (by decide) (by decide) tLowerConst_five hε
/-- Exact optimality for 6-slot qubit T-symmetry testing, including `upperBoundZero = 1 / 10`. -/
theorem tSymmetry_exact_optimality_six {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorICO μ₀ μ₁ 6 ε = (1 - ε) * (1 / 10) ∧
      optTypeIIErrorSeq μ₀ μ₁ 6 ε = (1 - ε) * (1 / 10) ∧
      optTypeIIErrorPar μ₀ μ₁ 6 ε = (1 - ε) * (1 / 10) ∧ upperBoundZero μ₀ μ₁ 6 = 1 / 10 :=
  tSymmetry_even_slot_eq (by decide) le_rfl tLowerConst_six norm_tSymState6
    isCommonEigenstate_tSymState6 tSymState6_typeIIError_re hε
/-- Odd-slot no-improvement from `2` to `3` queries in qubit T-symmetry testing across combs. -/
theorem tSymmetry_three_slots_eq_two_slots {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorPar μ₀ μ₁ 3 ε = optTypeIIErrorPar μ₀ μ₁ 2 ε ∧
      optTypeIIErrorSeq μ₀ μ₁ 3 ε = optTypeIIErrorSeq μ₀ μ₁ 2 ε ∧
      optTypeIIErrorICO μ₀ μ₁ 3 ε = optTypeIIErrorICO μ₀ μ₁ 2 ε :=
  have h3 := tSymmetry_exact_optimality_three hε; have h2 := tSymmetry_exact_optimality_two hε
  ⟨h3.2.2.trans h2.2.2.1.symm, h3.2.1.trans h2.2.1.symm, h3.1.trans h2.1.symm⟩
/-- Odd-slot no-improvement from `4` to `5` queries in qubit T-symmetry testing across combs. -/
theorem tSymmetry_five_slots_eq_four_slots {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let μ₀ := haarOrthogonalMeasure (Fin 2); let μ₁ := haarUnitaryMeasure (Fin 2)
    optTypeIIErrorPar μ₀ μ₁ 5 ε = optTypeIIErrorPar μ₀ μ₁ 4 ε ∧
      optTypeIIErrorSeq μ₀ μ₁ 5 ε = optTypeIIErrorSeq μ₀ μ₁ 4 ε ∧
      optTypeIIErrorICO μ₀ μ₁ 5 ε = optTypeIIErrorICO μ₀ μ₁ 4 ε :=
  have h5 := tSymmetry_exact_optimality_five hε; have h4 := tSymmetry_exact_optimality_four hε
  ⟨h5.2.2.trans h4.2.2.1.symm, h5.2.1.trans h4.2.1.symm, h5.1.trans h4.1.symm⟩

/-! ### 4. Strict Entanglement Advantage and Quadratic-vs-Linear Asymptotic Scaling -/
/-- Strict entanglement advantage on `2` slots for qubit Z-symmetry testing (`1 / 4 < 1 / 3`). -/
theorem zSymmetry_entanglement_advantage_two :
    typeIIError (haarUnitaryMeasure (Fin 2)) 2 (parallelProtocolComb zSymState2) <
      typeIIError (haarUnitaryMeasure (Fin 2)) 2 (parallelProtocolComb (zSymRepState 2)) := by
  rw [zSymState2_typeIIError, zSymRep00_typeIIError]; norm_num
/-- Strict entanglement advantage on `3` slots for qubit Z-symmetry (`1 / 6 < 3 / 16 < 1 / 4`). -/
theorem zSymmetry_entanglement_advantage_three :
    let β (ψ) := typeIIError (haarUnitaryMeasure (Fin 2)) 3 (parallelProtocolComb ψ)
    β zSymState3 < β zSymRep12State ∧ β zSymRep12State < β (zSymRepState 3) ∧
      β zSymState3 < β (zSymRepState 3) := by
  dsimp only; rw [zSymState3_typeIIError, zSymRep12State_typeIIError, zSymRep000_typeIIError]
  norm_num
/-- Strict entanglement advantage on `4` slots (`1 / 9 < 2 / 15 < 11 / 80 < 1 / 5`). -/
theorem zSymmetry_entanglement_advantage_four :
    let β (ψ) := typeIIError (haarUnitaryMeasure (Fin 2)) 4 (parallelProtocolComb ψ)
    β zSymState4 < β zSymRep13State ∧ β zSymState4 < β zSymRep22State ∧
      β zSymState4 < β (zSymRepState 4) ∧ β zSymRep13State < β zSymRep22State ∧
      β zSymRep22State < β (zSymRepState 4) := by
  dsimp only; rw [zSymState4_typeIIError, zSymRep13State_typeIIError, zSymRep22State_typeIIError,
    zSymRepState_typeIIError]; norm_num
/-- Strict entanglement advantage on `5` slots for qubit Z-symmetry testing (`1 / 12 < 1 / 6`). -/
theorem zSymmetry_entanglement_advantage_five :
    typeIIError (haarUnitaryMeasure (Fin 2)) 5 (parallelProtocolComb zSymState5) <
      typeIIError (haarUnitaryMeasure (Fin 2)) 5 (parallelProtocolComb (zSymRepState 5)) := by
  rw [zSymState5_typeIIError, zSymRepState_typeIIError]; norm_num
/-- For every `k ≥ 2`, `zLowerConst k` is strictly below the `k`-fold naive repetition error. -/
theorem zLowerConst_lt_zSymRepState_typeIIError {k : ℕ} (hk : 2 ≤ k) : zLowerConst k <
    typeIIError (haarUnitaryMeasure (Fin 2)) k (parallelProtocolComb (zSymRepState k)) := by
  rw [zSymRepState_typeIIError, zLowerConst_def, Nat.cast_add, Nat.cast_one]
  have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; split_ifs with hev
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.lt_of_le_of_ne hk fun h ↦ hev (h ▸ by decide)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
/-- Strict entanglement advantage on `4` slots for qubit T-symmetry testing (`1 / 6 < 1 / 5`). -/
theorem tSymmetry_entanglement_advantage_four :
    typeIIError (haarUnitaryMeasure (Fin 2)) 4 (parallelProtocolComb tSymState4) <
      typeIIError (haarUnitaryMeasure (Fin 2)) 4 (parallelProtocolComb (tSymRepState 2)) := by
  have hrep : typeIIError (haarUnitaryMeasure (Fin 2)) 4 (parallelProtocolComb (tSymRepState 2)) =
      1 / ((2 * 2 + 1 : ℕ) : ℝ) := tSymRepState_typeIIError_re 2
  rw [tSymState4_typeIIError_re, hrep]; norm_num
/-- Strict entanglement advantage on `6` slots for T-symmetry (`1 / 10 < 5 / 42 < 1 / 7`). -/
theorem tSymmetry_entanglement_advantage_six :
    let β (ψ) := typeIIError (haarUnitaryMeasure (Fin 2)) 6 (parallelProtocolComb ψ)
    β tSymState6 < β tSymRep42State ∧ β tSymState6 < β (tSymRepState 3) ∧
      β tSymRep42State < β (tSymRepState 3) := by
  have hrep : typeIIError (haarUnitaryMeasure (Fin 2)) 6 (parallelProtocolComb (tSymRepState 3)) =
      1 / ((2 * 3 + 1 : ℕ) : ℝ) := tSymRepState_typeIIError_re 3
  dsimp only; rw [tSymState6_typeIIError_re, tSymRep42State_typeIIError_re, hrep]; norm_num
/-- For `k ≥ 2`, `tLowerConst (2 * k)` is strictly below the `2k`-slot naive repetition error. -/
theorem tLowerConst_lt_tSymRepState_typeIIError {k : ℕ} (hk : 2 ≤ k) : tLowerConst (2 * k) <
    typeIIError (haarUnitaryMeasure (Fin 2)) (2 * k) (parallelProtocolComb (tSymRepState k)) := by
  rw [tSymRepState_typeIIError_re, tLowerConst_def, show (2 * k) / 2 = k by omega]; push_cast
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
private lemma isTheta_of_pos_sandwich {f g : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hg : ∀ n : ℕ, 0 ≤ g n) (h : ∀ n : ℕ, c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n) : f =Θ[atTop] g := by
  have hf_nn (n : ℕ) : 0 ≤ f n := (mul_nonneg hc₁.le (hg n)).trans (h n).1
  refine ⟨IsBigO.of_bound c₂ (Eventually.of_forall fun n ↦ ?_),
    IsBigO.of_bound c₁⁻¹ (Eventually.of_forall fun n ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (hf_nn n), Real.norm_of_nonneg (hg n)]; exact (h n).2
  · rw [Real.norm_of_nonneg (hg n), Real.norm_of_nonneg (hf_nn n)]
    exact (le_inv_mul_iff₀ hc₁).mpr (h n).1
/-- Global explicit quadratic bounds `1 / (m + 1)^2 ≤ zLowerConst m ≤ 4 / (m + 1)^2`. -/
theorem zLowerConst_quadratic_bounds (m : ℕ) :
    1 / ((m : ℝ) + 1) ^ 2 ≤ zLowerConst m ∧ zLowerConst m ≤ 4 * (1 / ((m : ℝ) + 1) ^ 2) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; rw [zLowerConst_def]; split_ifs with hev
  · exact ⟨by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith,
      by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 1 ≤ m by rcases m with _ | m; exacts [absurd Even.zero hev, by omega])
    exact ⟨by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith,
      by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
/-- Global explicit quadratic bounds `1 / (m + 1)^2 ≤ tLowerConst m ≤ 8 / (m + 1)^2`. -/
theorem tLowerConst_quadratic_bounds (m : ℕ) :
    1 / ((m : ℝ) + 1) ^ 2 ≤ tLowerConst m ∧ tLowerConst m ≤ 8 * (1 / ((m : ℝ) + 1) ^ 2) := by
  rw [tLowerConst_def]; set k : ℕ := m / 2; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h2k_le : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
  have hm_le : (m : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (show m ≤ 2 * k + 1 by omega)
  exact ⟨by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith,
    by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
/-- Global explicit linear bounds on the `2k`-slot Bell-state naive repetition Type-II error. -/
theorem tSymRepState_linear_bounds (k : ℕ) :
    let β :=
      typeIIError (haarUnitaryMeasure (Fin 2)) (2 * k) (parallelProtocolComb (tSymRepState k))
    (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) ≤ β ∧ β ≤ 1 * (1 / ((k : ℝ) + 1)) := by
  dsimp only; rw [tSymRepState_typeIIError_re]; push_cast
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨by rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith,
    by rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]; linarith⟩
/-- Quadratic asymptotic scaling `Θ((m + 1)⁻²)` of `zLowerConst`. -/
theorem isTheta_zLowerConst : zLowerConst =Θ[atTop] fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 :=
  isTheta_of_pos_sandwich (c₁ := 1) (c₂ := 4) one_pos (fun _ ↦ by positivity) fun m ↦ by
    simpa only [one_mul] using zLowerConst_quadratic_bounds m
/-- Quadratic asymptotic scaling `Θ((m + 1)⁻²)` of `tLowerConst`. -/
theorem isTheta_tLowerConst : tLowerConst =Θ[atTop] fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 :=
  isTheta_of_pos_sandwich (c₁ := 1) (c₂ := 8) one_pos (fun _ ↦ by positivity) fun m ↦ by
    simpa only [one_mul] using tLowerConst_quadratic_bounds m
/-- Linear asymptotic decay `Θ((k + 1)⁻¹)` of the `k`-fold naive repetition Z-symmetry error. -/
theorem isTheta_zSymRepState_typeIIError : (fun k : ℕ ↦
      typeIIError (haarUnitaryMeasure (Fin 2)) k (parallelProtocolComb (zSymRepState k)))
      =Θ[atTop] fun k : ℕ ↦ 1 / ((k : ℝ) + 1) :=
  isTheta_of_pos_sandwich (c₁ := 1) (c₂ := 1) one_pos (fun _ ↦ by positivity) fun k ↦ by
    rw [zSymRepState_typeIIError, Nat.cast_add, Nat.cast_one, one_mul]; exact ⟨le_rfl, le_rfl⟩
/-- Linear asymptotic decay `Θ((k + 1)⁻¹)` of the `2k`-slot naive repetition T-symmetry error. -/
theorem isTheta_tSymRepState_typeIIError : (fun k : ℕ ↦
      typeIIError (haarUnitaryMeasure (Fin 2)) (2 * k) (parallelProtocolComb (tSymRepState k)))
      =Θ[atTop] fun k : ℕ ↦ 1 / ((k : ℝ) + 1) :=
  isTheta_of_pos_sandwich (c₁ := 1 / 2) (c₂ := 1) (by positivity) (fun _ ↦ by positivity)
    tSymRepState_linear_bounds

end Papers.arxiv_2411_14292
