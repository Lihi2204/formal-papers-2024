module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v1),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2412_11554.Defs
public import Papers.arxiv_2412_11554.SupportInequalities
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Order.Lattice.Nat
import Papers.arxiv_2412_11554.OracleControl
import Papers.arxiv_2412_11554.PopulationAndUniqueness

/-!
# Strict Dual Feasibility, Deterministic Recovery, and General Tail Consistency

This module formalizes strict dual feasibility of the primal-dual witness construction,
deterministic support/precision/sign recovery and debiasing on the good covariance event, the
general tail condition with inverse sample-size and quantile maps, and non-asymptotic elementwise,
support, and sign consistency for ACCORD under general tail decay from arXiv:2412.11554v1,
using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open scoped BigOperators NNReal ENNReal Matrix Topology

section StrictDualFeasibility
variable {p : ℕ}

private theorem isSymm_of_posSemidef'' {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    S.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian.eq

/-- Sharp strict dual feasibility: if an oracle ACCORD estimator `ΩTilde` satisfies the tight
diagonal-remainder and sample-noise bound `< α * lam / (2 - α)` together with
`κ_{Γ*} d ‖S - Σ*‖_∞ < 1` under irrepresentability, then `Z̃ = lam⁻¹ • (ΩTilde_D⁻¹ - ΩTilde S)`
satisfies `‖Z̃_{Sᶜ}‖_∞ < 1`, `IsAccordKKT S lam ΩTilde Z̃`, `IsAccordEstimator S lam ΩTilde`, and
every global ACCORD estimator equals `ΩTilde`. -/
theorem strict_dual_feasibility_sharp {SigmaStar ΘStar S ΩTilde : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    (hS : S.PosSemidef) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α)
    (hTilde : IsOracleAccordEstimator S (matrixSupport ΘStar) lam ΩTilde)
    (hκWd : kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) *
      Matrix.entryMaxNorm (S - SigmaStar) < 1)
    (hBound : Matrix.entryMaxNorm (accordDiagRemainder (trueAccordParam ΘStar)
        (ΩTilde - trueAccordParam ΘStar)) +
      kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) +
      (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm (S - SigmaStar) *
        Matrix.entryMaxNorm (ΩTilde - trueAccordParam ΘStar) < α * lam / (2 - α)) :
    let ZTilde : Matrix (Fin p) (Fin p) ℝ := lam⁻¹ • (ΩTilde.diagPart⁻¹ - ΩTilde * S)
    Matrix.entryMaxNorm (restrictSupport (matrixSupport ΘStar)ᶜ ZTilde) < 1 ∧
      IsAccordKKT S lam ΩTilde ZTilde ∧ IsAccordEstimator S lam ΩTilde ∧
      ∀ ΩHat, IsAccordEstimator S lam ΩHat → ΩHat = ΩTilde := by
  intro ZTilde
  have hDom := PosDef.mem_accordDom hΘ
  have hSymmS := isSymm_of_posSemidef'' hSigma.posSemidef
  have hSymmEmp := isSymm_of_posSemidef'' hS
  let S_supp := matrixSupport ΘStar
  let ΩStar := trueAccordParam ΘStar
  have hΩDom : ΩStar ∈ accordDom p := trueAccordParam_mem_accordDom hDom
  have hSupp_swap : ∀ ij : Fin p × Fin p, ij.swap ∈ S_supp ↔ ij ∈ S_supp :=
    mem_matrixSupport_swap_iff_of_isSymm (isSymm_of_posSemidef'' hΘ.posSemidef)
  let W := S - SigmaStar
  let Δ := ΩTilde - ΩStar
  let Γ := accordPopHessian SigmaStar ΩStar
  let A := submatrixSS Γ S_supp
  let B := submatrixScS Γ S_supp
  let E := accordDiagRemainder ΩStar Δ + ΩStar * W + Δ * W
  have hA_unit : IsUnit A := isUnit_submatrixSS_accordPopHessian hSigma hΩDom S_supp
  obtain ⟨Z₀, hKKT₀⟩ := (isSupportConstrainedAccordEstimator_iff_exists_kkt hS hlam.le
    (fun i ↦ mem_matrixSupport_iff.mpr (mem_accordDom_iff.mp hDom i).ne')).mp
    (isOracleAccordEstimator_iff.mp hTilde)
  rcases isSupportConstrainedAccordKKT_iff.mp hKKT₀ with
    ⟨hΩTilde_dom, hΩTilde_supp, hZ₀_sub, hSS_eq⟩
  have hZTilde_on_S : ∀ i j : Fin p, (i, j) ∈ S_supp → ZTilde i j = Z₀ i j := fun i j hij ↦ by
    have h0 := congr_fun (congr_fun hSS_eq i) j
    rw [restrictSupport_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
      Matrix.zero_apply] at h0
    simp only [ZTilde, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at h0
    field_simp [hlam.ne']; linarith
  have hKKT_eq : -ΩTilde.diagPart⁻¹ + ΩTilde * S + lam • ZTilde = 0 := by
    ext i j; simp only [ZTilde, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Matrix.zero_apply]; field_simp [hlam.ne']; ring
  have hΔ_supp : ∀ ij, ij ∉ S_supp → Δ ij.1 ij.2 = 0 := fun ⟨i, j⟩ hij ↦ by
    have h1 : ΩStar i j = 0 := by
      by_contra hnz
      have hmem : (i, j) ∈ matrixSupport ΩStar := mem_matrixSupport_iff.mpr hnz
      rw [show ΩStar = trueAccordParam ΘStar from rfl, matrixSupport_trueAccordParam hDom] at hmem
      exact hij hmem
    simp [Δ, hΩTilde_supp (i, j) hij, h1]
  have hΔ_supp_sub : matrixSupport Δ ⊆ S_supp := fun ⟨i, j⟩ hij ↦ by
    by_contra hns; exact (mem_matrixSupport_iff.mp hij) (hΔ_supp (i, j) hns)
  have hGrad_id : (Δ * SigmaStar + ΩStar.diagPart⁻¹ * Δ.diagPart * ΩStar.diagPart⁻¹) +
      E + lam • ZTilde = 0 := by
    have hΩTilde_eq : ΩTilde = ΩStar + Δ := (add_sub_cancel ΩStar ΩTilde).symm
    rw [← hKKT_eq]
    conv_rhs =>
      rw [hΩTilde_eq, (add_sub_cancel SigmaStar S).symm, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, trueAccordParam_mul_cov hDom hInv]
    rw [← hΩTilde_eq]; dsimp [E]; rw [accordDiagRemainder_def, ← hΩTilde_eq]; abel
  have hVec_id : Γ *ᵥ vecColMajor Δ + vecColMajor E + lam • vecColMajor ZTilde = 0 := by
    have hv := congrArg vecColMajor hGrad_id
    rw [vecColMajor_add, vecColMajor_add, vecColMajor_smul, vecColMajor_zero] at hv
    rwa [← accordPopHessian_mulVec_vecColMajor hSymmS Δ] at hv
  have hΔ_vec : vecColMajorS S_supp Δ =
      -(A⁻¹ *ᵥ vecColMajorS S_supp E) - lam • (A⁻¹ *ᵥ vecColMajorS S_supp ZTilde) := by
    have hA_eq : A *ᵥ vecColMajorS S_supp Δ =
        -(vecColMajorS S_supp E + lam • vecColMajorS S_supp ZTilde) := by
      ext ji; have h0 := congr_fun hVec_id ji.1
      rw [submatrixSS_mulVec_vecColMajorS Γ S_supp hSupp_swap hΔ_supp]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecColMajorS_apply,
        vecColMajor_apply, Pi.neg_apply] at h0 ⊢; linarith
    have hmulA : A⁻¹ *ᵥ (A *ᵥ vecColMajorS S_supp Δ) = vecColMajorS S_supp Δ := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit), Matrix.one_mulVec]
    rw [← hmulA, hA_eq, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul]
    ext ji; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hZSc_vec : vecColMajorSc S_supp ZTilde =
      lam⁻¹ • ((B * A⁻¹) *ᵥ vecColMajorS S_supp E) +
        (B * A⁻¹) *ᵥ vecColMajorS S_supp ZTilde - lam⁻¹ • vecColMajorSc S_supp E := by
    have hSc_eq : lam • vecColMajorSc S_supp ZTilde = (B * A⁻¹) *ᵥ vecColMajorS S_supp E +
        lam • ((B * A⁻¹) *ᵥ vecColMajorS S_supp ZTilde) - vecColMajorSc S_supp E := by
      have hsub : lam • vecColMajorSc S_supp ZTilde =
          -(B *ᵥ vecColMajorS S_supp Δ) - vecColMajorSc S_supp E := by
        ext ji; have h0 := congr_fun hVec_id ji.1
        rw [submatrixScS_mulVec_vecColMajorS Γ S_supp hSupp_swap hΔ_supp]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecColMajorSc_apply,
          vecColMajor_apply, Pi.sub_apply, Pi.neg_apply] at h0 ⊢; linarith
      rw [hsub, hΔ_vec, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      ext ji; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hsmul := congrArg (fun v : {ij : Fin p × Fin p // ij ∉ S_supp} → ℝ ↦ lam⁻¹ • v) hSc_eq
    rwa [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, smul_sub, smul_add, smul_smul,
      inv_mul_cancel₀ hlam.ne', one_smul] at hsmul
  have hIrrep_op : Matrix.linftyOpNorm (B * A⁻¹) ≤ 1 - α := by
    simpa [B, A, Γ, ΩStar, S_supp] using irrepresentabilityCondition_iff.mp hIrrep
  have hα_le : α ≤ 1 := by linarith [Matrix.linftyOpNorm_nonneg (B * A⁻¹), hIrrep_op]
  have hZ_S_norm : ‖vecColMajorS S_supp ZTilde‖ ≤ 1 := by
    rw [norm_vecColMajorS hSupp_swap, entryMaxNorm_le_iff_of_nonneg zero_le_one]; intro i j
    by_cases hij : (i, j) ∈ S_supp
    · rw [restrictSupport_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h), hZTilde_on_S i j hij]
      exact hZ₀_sub.abs_le_one i j
    · simp [hij]
  have hE_bound : Matrix.entryMaxNorm E ≤
      Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ) + kappaOmega ΘStar * Matrix.entryMaxNorm W +
        (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm W * Matrix.entryMaxNorm Δ := by
    have hΩW : Matrix.entryMaxNorm (ΩStar * W) ≤ kappaOmega ΘStar * Matrix.entryMaxNorm W := by
      rw [kappaOmega_def ΘStar]; exact entryMaxNorm_mul_le ΩStar W
    have hΔW : Matrix.entryMaxNorm (Δ * W) ≤
        (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm W * Matrix.entryMaxNorm Δ :=
      ((entryMaxNorm_mul_le Δ W).trans (mul_le_mul_of_nonneg_right
        (linftyOpNorm_le_of_support_subset hΔ_supp_sub) (Matrix.entryMaxNorm_nonneg W))).trans_eq
        (by ring)
    exact (Matrix.entryMaxNorm_add_le _ _).trans
      (add_le_add ((Matrix.entryMaxNorm_add_le _ _).trans (add_le_add le_rfl hΩW)) hΔW)
  have hZSc_lt : Matrix.entryMaxNorm (restrictSupport S_suppᶜ ZTilde) < 1 := by
    rw [← norm_vecColMajorSc hSupp_swap ZTilde, hZSc_vec]
    have h1 : ‖lam⁻¹ • ((B * A⁻¹) *ᵥ vecColMajorS S_supp E)‖ ≤
        lam⁻¹ * ((1 - α) * Matrix.entryMaxNorm E) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlam).le]
      exact mul_le_mul_of_nonneg_left ((norm_mulVec_le_linftyOpNorm _ _).trans
        (mul_le_mul hIrrep_op ((norm_vecColMajorS hSupp_swap E).symm ▸
          entryMaxNorm_restrictSupport_le S_supp E) (norm_nonneg _) (by linarith)))
        (inv_pos.mpr hlam).le
    have h2 : ‖(B * A⁻¹) *ᵥ vecColMajorS S_supp ZTilde‖ ≤ 1 - α :=
      (norm_mulVec_le_linftyOpNorm _ _).trans
        ((mul_le_mul hIrrep_op hZ_S_norm (norm_nonneg _) (by linarith)).trans_eq (mul_one _))
    have h3 : ‖lam⁻¹ • vecColMajorSc S_supp E‖ ≤ lam⁻¹ * Matrix.entryMaxNorm E := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlam).le]
      exact mul_le_mul_of_nonneg_left ((norm_vecColMajorSc hSupp_swap E).symm ▸
        entryMaxNorm_restrictSupport_le S_suppᶜ E) (inv_pos.mpr hlam).le
    have htri :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    have h2α_pos : 0 < 2 - α := by linarith
    have hmul := mul_lt_mul_of_pos_left (hE_bound.trans_lt hBound)
      (mul_pos h2α_pos (inv_pos.mpr hlam))
    have heq : (2 - α) * lam⁻¹ * (α * lam / (2 - α)) = α := by field_simp [h2α_pos.ne', hlam.ne']
    linarith
  have hZTilde_sub : MemEntryL1Subdiff ΩTilde ZTilde := by
    rw [memEntryL1Subdiff_iff]; intro i j
    by_cases hij : (i, j) ∈ S_supp
    · rw [hZTilde_on_S i j hij]; exact memEntryL1Subdiff_iff.mp hZ₀_sub i j
    · refine ⟨fun hne ↦ absurd (hΩTilde_supp (i, j) hij) hne, fun _ ↦ abs_le.mp ?_⟩
      exact (by simp [restrictSupport_apply, hij] :
        |ZTilde i j| = |restrictSupport S_suppᶜ ZTilde i j|) ▸
        (Matrix.abs_entry_le_entryMaxNorm (restrictSupport S_suppᶜ ZTilde) i j).trans hZSc_lt.le
  have hKKT : IsAccordKKT S lam ΩTilde ZTilde :=
    isAccordKKT_iff.mpr ⟨hΩTilde_dom, hZTilde_sub, hKKT_eq⟩
  have hEst : IsAccordEstimator S lam ΩTilde :=
    (isAccordEstimator_iff_exists_kkt hS hlam.le).mpr ⟨ZTilde, hKKT⟩
  refine ⟨hZSc_lt, hKKT, hEst, fun ΩHat hHat ↦ ?_⟩
  obtain ⟨hDiag_eq, hMulS_eq, hL1_fn⟩ :=
    accord_solution_invariance_posSemidef hS hlam.le hHat hEst
  have hfrob_Z : Matrix.frobInner ZTilde (ΩHat - ΩTilde) = 0 := by
    have hfrob_diag : Matrix.frobInner (-ΩTilde.diagPart⁻¹) (ΩHat - ΩTilde) = 0 := by
      rw [Matrix.frobInner_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; have hii := congr_fun (congr_fun hDiag_eq i) i
        simp only [diagPart_apply, ↓reduceIte] at hii; simp [Matrix.sub_apply, hii]
      · simp [inv_diagPart_apply hΩTilde_dom, hij]
    have hfrob_mul : Matrix.frobInner (ΩTilde * S) (ΩHat - ΩTilde) = 0 := by
      rw [frobInner_eq_trace_transpose_mul, Matrix.transpose_mul, hSymmEmp.eq, Matrix.mul_assoc,
        Matrix.trace_mul_comm, Matrix.mul_assoc, hMulS_eq, Matrix.mul_zero, Matrix.trace_zero]
    have hgrad : Matrix.frobInner (-ΩTilde.diagPart⁻¹ + ΩTilde * S) (ΩHat - ΩTilde) = 0 := by
      rw [Matrix.frobInner_add_left, hfrob_diag, hfrob_mul, add_zero]
    rw [eq_neg_of_add_eq_zero_left hKKT_eq, ← neg_smul, Matrix.frobInner_smul_left] at hgrad
    exact mul_left_cancel₀ (neg_ne_zero.mpr hlam.ne') (by simpa using hgrad)
  have hterm_nn : ∀ i j : Fin p, 0 ≤ |ΩHat i j| - ZTilde i j * ΩHat i j := fun i j ↦
    sub_nonneg.mpr ((le_abs_self _).trans <| ((abs_mul (ZTilde i j) (ΩHat i j)).le.trans
      (mul_le_mul_of_nonneg_right (hZTilde_sub.abs_le_one i j) (abs_nonneg _))).trans_eq
      (one_mul _))
  have hsum_zero : ∑ i : Fin p, ∑ j : Fin p, (|ΩHat i j| - ZTilde i j * ΩHat i j) = 0 := by
    have hself : ∀ i j : Fin p, ZTilde i j * ΩTilde i j = |ΩTilde i j| := fun i j ↦ by
      rcases lt_trichotomy (ΩTilde i j) 0 with hlt | heq | hgt
      · rw [(memEntryL1Subdiff_iff.mp hZTilde_sub i j).1 hlt.ne]
        simp [Real.sign_of_neg hlt, abs_of_neg hlt]
      · simp [heq]
      · rw [(memEntryL1Subdiff_iff.mp hZTilde_sub i j).1 hgt.ne']
        simp [Real.sign_of_pos hgt, abs_of_pos hgt]
    calc ∑ i : Fin p, ∑ j : Fin p, (|ΩHat i j| - ZTilde i j * ΩHat i j)
        = ΩHat.entryL1Norm - (ΩTilde.entryL1Norm + Matrix.frobInner ZTilde (ΩHat - ΩTilde)) := by
          rw [Matrix.entryL1Norm_def, Matrix.entryL1Norm_def, Matrix.frobInner_eq_sum]
          simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.sub_apply]; rw [← hself i j]; ring
      _ = 0 := by rw [hfrob_Z, add_zero, hL1_fn hlam, sub_self]
  have hHat_supp : ∀ ij, ij ∉ S_supp → ΩHat ij.1 ij.2 = 0 := fun ⟨i, j⟩ hij ↦ by
    by_contra hne
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hterm_nn a b).mp hsum_zero i (Finset.mem_univ i)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm_nn i b).mp h0 j
      (Finset.mem_univ j)
    have hz_lt : |ZTilde i j| < 1 := (by simp [restrictSupport_apply, hij] :
        |ZTilde i j| = |restrictSupport S_suppᶜ ZTilde i j|) ▸
      (Matrix.abs_entry_le_entryMaxNorm (restrictSupport S_suppᶜ ZTilde) i j).trans_lt hZSc_lt
    have hlt := (le_abs_self _).trans_lt (((abs_mul (ZTilde i j) (ΩHat i j)).trans_lt
      (mul_lt_mul_of_pos_right hz_lt (abs_pos.mpr hne))).trans_eq (one_mul _))
    linarith
  have hHat_oracle : IsOracleAccordEstimator S S_supp lam ΩHat := by
    rw [isOracleAccordEstimator_iff, isSupportConstrainedAccordEstimator_iff]
    rcases isAccordEstimator_iff.mp hHat with ⟨hDomHat, hMinHat⟩
    exact ⟨hDomHat, hHat_supp, fun Ω hΩ _ ↦ hMinHat Ω hΩ⟩
  exact isOracleAccordEstimator_unique_of_bdd hSigma hΘ hS hlam.le hκWd hHat_oracle hTilde

/-- Strict dual feasibility under the bound `≤ α * lam / 4`: for `0 < α` with irrepresentability
and `κ_{Γ*} d ‖S - Σ*‖_∞ < 1`, the oracle dual matrix `Z̃ = lam⁻¹ • (ΩTilde_D⁻¹ - ΩTilde S)`
satisfies `‖Z̃_{Sᶜ}‖_∞ < 1`, `IsAccordKKT S lam ΩTilde Z̃`, `IsAccordEstimator S lam ΩTilde`, and
uniqueness `ΩHat = ΩTilde` for all ACCORD estimators. -/
theorem strict_dual_feasibility {SigmaStar ΘStar S ΩTilde : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    (hS : S.PosSemidef) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α)
    (hTilde : IsOracleAccordEstimator S (matrixSupport ΘStar) lam ΩTilde)
    (hκWd : kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) *
      Matrix.entryMaxNorm (S - SigmaStar) < 1)
    (hBound : Matrix.entryMaxNorm (accordDiagRemainder (trueAccordParam ΘStar)
        (ΩTilde - trueAccordParam ΘStar)) +
      kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) +
      (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm (S - SigmaStar) *
        Matrix.entryMaxNorm (ΩTilde - trueAccordParam ΘStar) ≤ α * lam / 4) :
    let ZTilde : Matrix (Fin p) (Fin p) ℝ := lam⁻¹ • (ΩTilde.diagPart⁻¹ - ΩTilde * S)
    Matrix.entryMaxNorm (restrictSupport (matrixSupport ΘStar)ᶜ ZTilde) < 1 ∧
      IsAccordKKT S lam ΩTilde ZTilde ∧ IsAccordEstimator S lam ΩTilde ∧
      ∀ ΩHat, IsAccordEstimator S lam ΩHat → ΩHat = ΩTilde := by
  have hα_le : α ≤ 1 := sub_nonneg.mp
    ((Matrix.linftyOpNorm_nonneg _).trans (irrepresentabilityCondition_iff.mp hIrrep))
  exact strict_dual_feasibility_sharp hSigma hΘ hInv hS hlam hα hIrrep hTilde hκWd
    (hBound.trans_lt (div_lt_div_of_pos_left (mul_pos hα hlam) (by linarith) (by linarith)))

end StrictDualFeasibility

section GoodEventRecovery
variable {p : ℕ}

private theorem real_sign_eq_of_abs_sub_lt {a b : ℝ} (h : |a - b| < |b|) :
    Real.sign a = Real.sign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [abs_of_neg hb] at h
    rw [Real.sign_of_neg (by linarith [(abs_lt.mp h).2]), Real.sign_of_neg hb]
  · simp only [sub_zero, abs_zero] at h; linarith [abs_nonneg a]
  · rw [abs_of_pos hb] at h
    rw [Real.sign_of_pos (by linarith [(abs_lt.mp h).1]), Real.sign_of_pos hb]

/-- Support inclusion, threshold inclusion, and full support/sign recovery from an entrywise
error bound `‖Ω - Ω*‖_∞ ≤ r` for any support-constrained ACCORD estimator on
`matrixSupport Θ*`. -/
theorem support_and_sign_of_oracle_bound
    {S ΘStar Ω : Matrix (Fin p) (Fin p) ℝ} {lam r : ℝ} (hDom : ΘStar ∈ accordDom p)
    (hO : IsSupportConstrainedAccordEstimator S (matrixSupport ΘStar) lam Ω)
    (hbound : Matrix.entryMaxNorm (Ω - trueAccordParam ΘStar) ≤ r) :
    matrixSupport Ω ⊆ matrixSupport ΘStar ∧
      (∀ i j : Fin p, r < |trueAccordParam ΘStar i j| → Ω i j ≠ 0) ∧
      (r < omegaMin ΘStar → matrixSupport Ω = matrixSupport ΘStar ∧
        ∀ i j : Fin p, Real.sign (Ω i j) = Real.sign (trueAccordParam ΘStar i j)) := by
  have hSupp_sub : matrixSupport Ω ⊆ matrixSupport ΘStar := fun ⟨i, j⟩ hij ↦ by
    by_contra hns
    exact (mem_matrixSupport_iff.mp hij)
      ((isSupportConstrainedAccordEstimator_iff.mp hO).2.1 (i, j) hns)
  have hThresh : ∀ i j : Fin p, r < |trueAccordParam ΘStar i j| → Ω i j ≠ 0 :=
    fun i j hij hzero ↦ by
      have hdiff :=
        (Matrix.abs_entry_le_entryMaxNorm (Ω - trueAccordParam ΘStar) i j).trans hbound
      simp only [Matrix.sub_apply] at hdiff; rw [hzero, zero_sub, abs_neg] at hdiff; linarith
  refine ⟨hSupp_sub, hThresh, fun hMin ↦ ⟨Finset.Subset.antisymm hSupp_sub fun ⟨i, j⟩ hij ↦
    mem_matrixSupport_iff.mpr (hThresh i j (lt_of_lt_of_le hMin (omegaMin_le_abs_of_mem hij))),
    fun i j ↦ ?_⟩⟩
  by_cases hij : (i, j) ∈ matrixSupport ΘStar
  · exact real_sign_eq_of_abs_sub_lt
      (((Matrix.abs_entry_le_entryMaxNorm (Ω - trueAccordParam ΘStar) i j).trans
        hbound).trans_lt (lt_of_lt_of_le hMin (omegaMin_le_abs_of_mem hij)))
  · have h1 : Ω i j = 0 := (isSupportConstrainedAccordEstimator_iff.mp hO).2.1 (i, j) hij
    have h2 : trueAccordParam ΘStar i j = 0 := by
      by_contra hnz
      exact hij ((matrixSupport_trueAccordParam hDom) ▸ mem_matrixSupport_iff.mpr hnz)
    rw [h1, h2]

/-- Precision-matrix entrywise error bound
`‖ΩHat_D ΩHat - Θ*‖_∞ ≤ (7 / 3) κ_{Ω*} ‖ΩHat - Ω*‖_∞` whenever `‖ΩHat - Ω*‖_∞ ≤ 1 / (3 γ₁)`. -/
theorem entryMaxNorm_accordInvTransform_sub_le {ΘStar ΩHat : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar ∈ accordDom p)
    (hΔ : Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ≤ 1 / (3 * gammaOne ΘStar)) :
    Matrix.entryMaxNorm (ΩHat.diagPart * ΩHat - ΘStar) ≤
      (7 / 3 : ℝ) * kappaOmega ΘStar *
        Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) := by
  let ΩStar := trueAccordParam ΘStar
  let Δ := ΩHat - ΩStar
  have hΩDom : ΩStar ∈ accordDom p := trueAccordParam_mem_accordDom hΘ
  have hInvT : ΩStar.diagPart * ΩStar = ΘStar := by
    dsimp [ΩStar]; rw [← accordInvTransform_def, trueAccordParam_def]
    exact accordInvTransform_accordTransform hΘ
  have hSplit :
      ΩHat.diagPart * ΩHat - ΘStar = ΩHat.diagPart * Δ + Δ.diagPart * ΩStar := by
    ext i j; have hij := congr_fun (congr_fun hInvT i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, diagPart_mul_apply, Δ] at hij ⊢; linarith
  have hDiag_op :
      Matrix.linftyOpNorm ΩHat.diagPart ≤ (4 / 3 : ℝ) * kappaOmega ΘStar := by
    rw [linftyOpNorm_diagPart,
      entryMaxNorm_le_iff_of_nonneg (mul_nonneg (by norm_num) (kappaOmega_nonneg ΘStar))]
    intro i j; by_cases hij : i = j
    · subst hij; rw [diagPart_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hΩi := mem_accordDom_iff.mp hΩDom i
      have h1 : |Δ i i| ≤ ΩStar i i / 3 := by
        have h1a := (Matrix.abs_entry_le_entryMaxNorm Δ i i).trans hΔ
        have hinv := (inv_anti₀ (inv_pos.mpr hΩi)
          (inv_trueAccordParam_diag_le_gammaOne hΘ i)).trans_eq (inv_inv (ΩStar i i))
        rw [one_div, mul_inv_rev, mul_comm (gammaOne ΘStar)⁻¹] at h1a; nlinarith
      have hΩ_le : ΩStar i i ≤ kappaOmega ΘStar := by
        rw [kappaOmega_def]
        exact (le_abs_self _).trans ((Matrix.abs_entry_le_entryMaxNorm ΩStar i i).trans
          (entryMaxNorm_le_linftyOpNorm ΩStar))
      rw [show ΩHat i i = ΩStar i i + Δ i i by simp [Δ]]
      exact (abs_add_le _ _).trans (by linarith [abs_of_pos hΩi])
    · simp only [diagPart_apply, hij, ↓reduceIte, abs_zero]
      exact mul_nonneg (by norm_num) (kappaOmega_nonneg ΘStar)
  have hTerm1 : Matrix.entryMaxNorm (ΩHat.diagPart * Δ) ≤
      (4 / 3 : ℝ) * kappaOmega ΘStar * Matrix.entryMaxNorm Δ :=
    (entryMaxNorm_mul_le ΩHat.diagPart Δ).trans
      (mul_le_mul_of_nonneg_right hDiag_op (Matrix.entryMaxNorm_nonneg Δ))
  have hTerm2 :
      Matrix.entryMaxNorm (Δ.diagPart * ΩStar) ≤
        kappaOmega ΘStar * Matrix.entryMaxNorm Δ :=
    (entryMaxNorm_mul_le _ _).trans (by
      rw [linftyOpNorm_diagPart]
      exact (mul_le_mul (entryMaxNorm_diagPart_le Δ)
        ((entryMaxNorm_le_linftyOpNorm ΩStar).trans_eq (kappaOmega_def ΘStar).symm)
        (Matrix.entryMaxNorm_nonneg ΩStar) (Matrix.entryMaxNorm_nonneg Δ)).trans_eq
        (mul_comm _ _))
  rw [hSplit]; exact (Matrix.entryMaxNorm_add_le _ _).trans (by linarith)

/-- Core sample-covariance error threshold (prior to `1 / v_*` capping) for entrywise,
precision-matrix, and support recovery of the ACCORD estimator. -/
noncomputable def accordConsistencyDelta (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ)
    (α : ℝ) : ℝ :=
  min (min (1 / (3 * gammaOne ΘStar))
        (min (1 / (3 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar))
          (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)))) /
      (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)))
    (2 / (27 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 *
      kappaOmega ΘStar * (1 + 10 / α) ^ 2))

/-- Definitional formula for `accordConsistencyDelta`. -/
theorem accordConsistencyDelta_def (SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) :
    accordConsistencyDelta SigmaStar ΘStar α =
      min (min (1 / (3 * gammaOne ΘStar))
            (min (1 / (3 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar))
              (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)))) /
          (3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)))
        (2 / (27 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 *
          kappaOmega ΘStar * (1 + 10 / α) ^ 2)) := by rfl

/-- Strict positivity of `accordConsistencyDelta` for `p ≥ 1`, positive definite `Σ*, Θ*`, and
`α > 0`. -/
theorem accordConsistencyDelta_pos (hp : 1 ≤ p) {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) {α : ℝ} (hα : 0 < α) :
    0 < accordConsistencyDelta SigmaStar ΘStar α := by
  have hκΓ := kappaGamma_pos hp hSigma hΘ; have hκΩ := kappaOmega_pos_of_posDef hp hΘ
  have hγ := gammaOne_pos_of_posDef hp hΘ
  have hd : (0 : ℝ) < (maxRowDegree ΘStar : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (maxRowDegree_pos_of_posDef hp hΘ)
  have hα10 : 0 < 1 + 10 / α := by positivity
  rw [accordConsistencyDelta_def]
  exact lt_min (div_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    (by positivity)) (by positivity)

/-- Deterministic recovery bundle on the good sample-covariance event `‖S - Σ*‖_∞ ≤ δBar` with
`0 ≤ δBar ≤ accordConsistencyDelta Σ* Θ* α` and `lam = (10 κ_{Ω*} / α) δBar`. -/
theorem support_recovery_on_good_event (hp : 1 ≤ p)
    {SigmaStar ΘStar S : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    (hS : S.PosSemidef) {α δBar : ℝ} (hα : 0 < α)
    (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α)
    (hδ_nn : 0 ≤ δBar) (hδ_le : δBar ≤ accordConsistencyDelta SigmaStar ΘStar α)
    (hW : Matrix.entryMaxNorm (S - SigmaStar) ≤ δBar) :
    let lam := (10 * kappaOmega ΘStar / α) * δBar
    let C := 3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)
    (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧
      ∀ ΩHat, IsAccordEstimator S lam ΩHat →
        Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ≤ C * δBar ∧
          Matrix.entryMaxNorm (ΩHat.diagPart * ΩHat - ΘStar) ≤
            (7 / 3 : ℝ) * kappaOmega ΘStar *
              Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ∧
          matrixSupport ΩHat ⊆ matrixSupport ΘStar ∧
          (∀ i j : Fin p, C * δBar < |trueAccordParam ΘStar i j| → ΩHat i j ≠ 0) ∧
          (C * δBar < omegaMin ΘStar →
            matrixSupport ΩHat = matrixSupport ΘStar ∧
              ∀ i j : Fin p,
                Real.sign (ΩHat i j) = Real.sign (trueAccordParam ΘStar i j)) := by
  intro lam C
  have hDom := PosDef.mem_accordDom hΘ
  let ΩStar := trueAccordParam ΘStar
  have hκΓ := kappaGamma_pos hp hSigma hΘ; have hκΩ := kappaOmega_pos_of_posDef hp hΘ
  have hγ := gammaOne_pos_of_posDef hp hΘ
  have hd : (0 : ℝ) < (maxRowDegree ΘStar : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (maxRowDegree_pos_of_posDef hp hΘ)
  rcases eq_or_lt_of_le hδ_nn with rfl | hδ_pos
  · have hW_zero : S = SigmaStar := sub_eq_zero.mp
      ((Matrix.entryMaxNorm_eq_zero_iff (S - SigmaStar)).mp
        (le_antisymm hW (Matrix.entryMaxNorm_nonneg _)))
    have hSigma_inv : SigmaStar = ΘStar⁻¹ := (Matrix.inv_eq_right_inv hInv).symm
    have hlam0 : lam = 0 := by simp [lam]
    obtain ⟨hΩ_dom, hΩ_min, hΩ_uniq⟩ := accordRisk_unique_min_trueAccordParam hΘ
    have hEst : IsAccordEstimator S lam ΩStar := by
      rw [hW_zero, hSigma_inv, hlam0, isAccordEstimator_iff]
      exact ⟨hΩ_dom, fun Ω hΩ ↦ by simpa [accordObj_def] using hΩ_min Ω hΩ⟩
    have hUniq : ∀ ΩHat, IsAccordEstimator S lam ΩHat → ΩHat = ΩStar := fun ΩHat hHat ↦ by
      rw [hW_zero, hSigma_inv, hlam0, isAccordEstimator_iff] at hHat
      exact (hΩ_uniq ΩHat hHat.1).mp (le_antisymm
        (by simpa [accordObj_def] using hHat.2 ΩStar hΩ_dom) (hΩ_min ΩHat hHat.1))
    refine ⟨⟨ΩStar, hEst, hUniq⟩, fun ΩHat hHat ↦ ?_⟩; rw [hUniq ΩHat hHat]
    have hInvT : ΩStar.diagPart * ΩStar = ΘStar := by
      dsimp [ΩStar]; rw [← accordInvTransform_def, trueAccordParam_def]
      exact accordInvTransform_accordTransform hDom
    refine ⟨by simp [ΩStar], by rw [hInvT, sub_self, Matrix.entryMaxNorm_zero]; simp [ΩStar],
      (matrixSupport_trueAccordParam hDom).subset,
      fun i j hij ↦ abs_pos.mp (by simpa only [mul_zero] using hij),
      fun _ ↦ ⟨matrixSupport_trueAccordParam hDom, fun _ _ ↦ rfl⟩⟩
  · have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hκW_le :
        kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) ≤ (α / 10 : ℝ) * lam :=
      (mul_le_mul_of_nonneg_left hW hκΩ.le).trans_eq (by dsimp [lam]; field_simp [hα.ne'])
    have hr_le_Cδ : 3 * kappaGamma SigmaStar ΘStar *
        (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) ≤ C * δBar :=
      (mul_le_mul_of_nonneg_left (by
        linarith : kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam ≤
          (α / 10 + 1) * lam)
        (by positivity)).trans_eq (by dsimp [C, lam]; field_simp [hα.ne'])
    rw [accordConsistencyDelta_def] at hδ_le
    rcases le_min_iff.mp hδ_le with ⟨hδ_term1, hδ_term2⟩
    have hCδ_le := mul_comm C δBar ▸ (le_div_iff₀ hC_pos).mp hδ_term1
    have hr_le := hr_le_Cδ.trans hCδ_le
    obtain ⟨⟨ΩTilde, hTilde, _⟩, hTilde_bound⟩ :=
      oracle_accord_error_bound hp hSigma hΘ hInv hS hlam_pos.le hr_le
    have hΔ_le : Matrix.entryMaxNorm (ΩTilde - ΩStar) ≤ C * δBar :=
      (hTilde_bound ΩTilde hTilde).trans hr_le_Cδ
    have hΔ_g1 := hΔ_le.trans (hCδ_le.trans (min_le_left _ _))
    have hΔ_d := hΔ_le.trans (hCδ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hRem_le : Matrix.entryMaxNorm (accordDiagRemainder ΩStar (ΩTilde - ΩStar)) ≤
        (α / 10 : ℝ) * lam := by
      have hR2 : (3 / 2 : ℝ) * gammaOne ΘStar ^ 3 *
          Matrix.entryMaxNorm (ΩTilde - ΩStar) ^ 2 ≤
          (3 / 2 : ℝ) * gammaOne ΘStar ^ 3 * (C * δBar) ^ 2 := by
        gcongr; exact Matrix.entryMaxNorm_nonneg _
      have hC_sq : (3 / 2 : ℝ) * gammaOne ΘStar ^ 3 * (C * δBar) ^ 2 =
          ((27 / 2 : ℝ) * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 *
            kappaOmega ΘStar * (1 + 10 / α) ^ 2 * δBar) * ((α / 10 : ℝ) * lam) := by
        dsimp [C, lam]; field_simp [hα.ne']; ring
      have hcoeff_le : (27 / 2 : ℝ) * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 *
          kappaOmega ΘStar * (1 + 10 / α) ^ 2 * δBar ≤ 1 := by
        have hden : (27 : ℝ) * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ^ 2 *
            kappaOmega ΘStar * (1 + 10 / α) ^ 2 ≠ 0 := by positivity
        exact (mul_le_mul_of_nonneg_left hδ_term2 (by positivity)).trans_eq
          (by field_simp [hden])
      exact ((entryMaxNorm_accordDiagRemainder_le hp hDom hΔ_g1).2.trans hR2).trans
        (hC_sq ▸ (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_eq (one_mul _))
    have hdΔW_le : (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm (S - SigmaStar) *
        Matrix.entryMaxNorm (ΩTilde - ΩStar) ≤ (α / 30 : ℝ) * lam := by
      have hdΔ : (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm (ΩTilde - ΩStar) ≤
          kappaOmega ΘStar / 3 :=
        (mul_le_mul_of_nonneg_left hΔ_d hd.le).trans_eq (by field_simp [hd.ne'])
      nlinarith [mul_le_mul_of_nonneg_right hdΔ (Matrix.entryMaxNorm_nonneg (S - SigmaStar))]
    have hStrict_bound :
        Matrix.entryMaxNorm (accordDiagRemainder ΩStar (ΩTilde - ΩStar)) +
          kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) +
          (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm (S - SigmaStar) *
            Matrix.entryMaxNorm (ΩTilde - ΩStar) ≤ α * lam / 4 := by
      have halam_nn : 0 ≤ α * lam := by positivity
      linarith
    have hκWd_lt : kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) *
        Matrix.entryMaxNorm (S - SigmaStar) < 1 := by
      have h1 : 3 * kappaGamma SigmaStar ΘStar *
          (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar)) ≤
          kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)) :=
        (by linarith [show 0 ≤ 3 * kappaGamma SigmaStar ΘStar * lam by positivity] :
          3 * kappaGamma SigmaStar ΘStar *
              (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar)) ≤
            3 * kappaGamma SigmaStar ΘStar *
              (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam)).trans
          (hr_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 := (le_div_iff₀ (by positivity : 0 < 3 * (maxRowDegree ΘStar : ℝ))).mp h1
      have h3 : 9 * (kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) *
          Matrix.entryMaxNorm (S - SigmaStar)) ≤ 1 := le_of_mul_le_mul_left (by nlinarith) hκΩ
      linarith
    obtain ⟨_, _, hEst, hUniq⟩ := strict_dual_feasibility hSigma hΘ hInv hS hlam_pos hα hIrrep
      hTilde hκWd_lt hStrict_bound
    refine ⟨⟨ΩTilde, hEst, hUniq⟩, fun ΩHat hHat ↦ ?_⟩; rw [hUniq ΩHat hHat]
    have hs := support_and_sign_of_oracle_bound hDom (isOracleAccordEstimator_iff.mp hTilde) hΔ_le
    exact ⟨hΔ_le, entryMaxNorm_accordInvTransform_sub_le hDom hΔ_g1, hs.1, hs.2.1, hs.2.2⟩

/-- Exact equivalence between the refitted (debiased) ACCORD problem on `matrixSupport ΩHat` and
the oracle ACCORD problem on `matrixSupport ΘStar` whenever
`matrixSupport ΩHat = matrixSupport ΘStar`. -/
theorem isDebiasedAccordEstimator_iff_isOracleAccordEstimator
    {S ΩHat ΘStar ΩBreve : Matrix (Fin p) (Fin p) ℝ} {lam φ : ℝ}
    (hSupp : matrixSupport ΩHat = matrixSupport ΘStar) :
    IsDebiasedAccordEstimator S ΩHat lam φ ΩBreve ↔
      IsOracleAccordEstimator S (matrixSupport ΘStar) (φ * lam) ΩBreve := by
  rw [isDebiasedAccordEstimator_iff, hSupp, isOracleAccordEstimator_iff]

/-- Deterministic recovery for the second-stage debiased ACCORD estimator (`0 ≤ φ ≤ 1`) whenever
the first-stage estimator recovers `matrixSupport ΩHat = matrixSupport ΘStar` and the oracle
control bound holds at penalty `lam`. -/
theorem debiased_recovery_on_good_event (hp : 1 ≤ p)
    {SigmaStar ΘStar S ΩHat : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    (hS : S.PosSemidef) {lam φ : ℝ} (hlam : 0 ≤ lam) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hSupp : matrixSupport ΩHat = matrixSupport ΘStar)
    (hr : 3 * kappaGamma SigmaStar ΘStar *
        (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) ≤
      min (1 / (3 * gammaOne ΘStar))
        (min (1 / (3 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar))
          (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ))))) :
    (∃! ΩBreve, IsDebiasedAccordEstimator S ΩHat lam φ ΩBreve) ∧
      ∀ ΩBreve, IsDebiasedAccordEstimator S ΩHat lam φ ΩBreve →
        Matrix.entryMaxNorm (ΩBreve - trueAccordParam ΘStar) ≤
            3 * kappaGamma SigmaStar ΘStar *
              (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + φ * lam) ∧
          Matrix.entryMaxNorm (ΩBreve - trueAccordParam ΘStar) ≤
            3 * kappaGamma SigmaStar ΘStar *
              (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) ∧
          Matrix.entryMaxNorm (ΩBreve.diagPart * ΩBreve - ΘStar) ≤
            (7 / 3 : ℝ) * kappaOmega ΘStar *
              Matrix.entryMaxNorm (ΩBreve - trueAccordParam ΘStar) ∧
          matrixSupport ΩBreve ⊆ matrixSupport ΘStar ∧
          (3 * kappaGamma SigmaStar ΘStar *
              (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) < omegaMin ΘStar →
            matrixSupport ΩBreve = matrixSupport ΘStar ∧
              ∀ i j : Fin p,
                Real.sign (ΩBreve i j) = Real.sign (trueAccordParam ΘStar i j)) := by
  have hDom := PosDef.mem_accordDom hΘ
  have hφlam_le : φ * lam ≤ lam := mul_le_of_le_one_left hlam hφ1
  have hrφ_le : 3 * kappaGamma SigmaStar ΘStar *
      (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + φ * lam) ≤
      3 * kappaGamma SigmaStar ΘStar *
        (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) := by
    have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (kappaGamma_nonneg SigmaStar ΘStar); gcongr
  obtain ⟨⟨ΩBreve₀, hB₀, hB_uniq⟩, hB_bound⟩ :=
    oracle_accord_error_bound hp hSigma hΘ hInv hS (mul_nonneg hφ0 hlam) (hrφ_le.trans hr)
  have hiff : ∀ ΩBreve, IsDebiasedAccordEstimator S ΩHat lam φ ΩBreve ↔
      IsOracleAccordEstimator S (matrixSupport ΘStar) (φ * lam) ΩBreve := fun _ ↦
    isDebiasedAccordEstimator_iff_isOracleAccordEstimator hSupp
  refine ⟨⟨ΩBreve₀, (hiff ΩBreve₀).mpr hB₀, fun Ω h ↦ hB_uniq Ω ((hiff Ω).mp h)⟩,
    fun ΩBreve hBreve ↦ ?_⟩
  have hO := (hiff ΩBreve).mp hBreve
  have hb1 := hB_bound ΩBreve hO; have hb2 := hb1.trans hrφ_le
  have hs := support_and_sign_of_oracle_bound hDom (isOracleAccordEstimator_iff.mp hO) hb2
  exact ⟨hb1, hb2, entryMaxNorm_accordInvTransform_sub_le hDom (hb2.trans (hr.trans
    (min_le_left _ _))), hs.1, hs.2.2⟩

end GoodEventRecovery

section GeneralTailConsistency
open MeasureTheory

/-- General elementwise sample-covariance tail condition `𝒯(f, v_inv)`, where `v_inv = 1 / v_*`
ranges in `(0, ∞]` (`⊤` represents `v_* = 0`, i.e., validity for all `δ > 0`). -/
structure TailCondition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n p : ℕ}
    (X : Fin n → Ω → Fin p → ℝ) (SigmaStar : Matrix (Fin p) (Fin p) ℝ)
    (f : ℕ → ℝ → ℝ) (v_inv : ℝ≥0∞) : Prop where
  v_inv_pos : 0 < v_inv
  pos : ∀ m, 1 ≤ m → ∀ δ, 0 < δ → 0 < f m δ
  continuousOn_delta : ∀ m, 1 ≤ m → ContinuousOn (f m) (Set.Ioi 0)
  mono_delta : ∀ m, 1 ≤ m → MonotoneOn (f m) (Set.Ioi 0)
  tendsto_delta : ∀ m, 1 ≤ m → Filter.Tendsto (f m) Filter.atTop Filter.atTop
  mono_n : ∀ δ, 0 < δ → MonotoneOn (fun m : ℕ ↦ f m δ) (Set.Ici 1)
  tendsto_n : ∀ δ, 0 < δ → Filter.Tendsto (fun m : ℕ ↦ f m δ) Filter.atTop Filter.atTop
  prob_le : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal δ ≤ v_inv → ∀ i j : Fin p,
    μ.real {ω | δ ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - SigmaStar i j|} ≤
      (f n δ)⁻¹

/-- Upper-quantile tail threshold `δ̄_f(n, r) = sup {δ > 0 | f n δ ≤ r}`. -/
noncomputable def tailThreshold (f : ℕ → ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  sSup {δ : ℝ | 0 < δ ∧ f n δ ≤ r}

theorem tailThreshold_def (f : ℕ → ℝ → ℝ) (n : ℕ) (r : ℝ) :
    tailThreshold f n r = sSup {δ : ℝ | 0 < δ ∧ f n δ ≤ r} := by rfl

theorem tailThreshold_nonneg (f : ℕ → ℝ → ℝ) (n : ℕ) (r : ℝ) : 0 ≤ tailThreshold f n r :=
  Real.sSup_nonneg fun _ hx ↦ hx.1.le

/-- Inverse sample-size tail threshold `n̄_f(δ, r) = sup {m ≥ 1 | f m δ ≤ r}`. -/
noncomputable def tailSampleBound (f : ℕ → ℝ → ℝ) (δ r : ℝ) : ℕ :=
  sSup {m : ℕ | 1 ≤ m ∧ f m δ ≤ r}

theorem tailSampleBound_def (f : ℕ → ℝ → ℝ) (δ r : ℝ) :
    tailSampleBound f δ r = sSup {m : ℕ | 1 ≤ m ∧ f m δ ≤ r} := by rfl

/-- Caps a real threshold `δ` by `v_inv ∈ (0, ∞]`, matching `min δ (1 / v_*)`. -/
noncomputable def capByVInv (δ : ℝ) (v_inv : ℝ≥0∞) : ℝ :=
  if v_inv = ⊤ then δ else min δ v_inv.toReal

theorem capByVInv_def (δ : ℝ) (v_inv : ℝ≥0∞) :
    capByVInv δ v_inv = if v_inv = ⊤ then δ else min δ v_inv.toReal := by rfl

@[simp] theorem capByVInv_top (δ : ℝ) : capByVInv δ ⊤ = δ := by rw [capByVInv_def]; simp

@[simp] theorem capByVInv_ofReal {δ b : ℝ} (hb : 0 ≤ b) :
    capByVInv δ (ENNReal.ofReal b) = min δ b := by
  rw [capByVInv_def]; simp [ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb]

theorem capByVInv_pos {δ : ℝ} {v_inv : ℝ≥0∞} (hδ : 0 < δ) (hv : 0 < v_inv) :
    0 < capByVInv δ v_inv := by
  rw [capByVInv_def]; split_ifs with htop
  exacts [hδ, lt_min hδ (ENNReal.toReal_pos hv.ne' htop)]

theorem capByVInv_le_left (δ : ℝ) (v_inv : ℝ≥0∞) : capByVInv δ v_inv ≤ δ := by
  rw [capByVInv_def]; split_ifs; exacts [le_rfl, min_le_left _ _]

theorem ofReal_capByVInv_le (δ : ℝ) (v_inv : ℝ≥0∞) :
    ENNReal.ofReal (capByVInv δ v_inv) ≤ v_inv := by
  rw [capByVInv_def]; split_ifs with htop
  · simp [htop]
  · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_toReal htop)

/-- Sufficient condition `n ≥ 1` and `(∀ m ≥ 1, f m δ ≤ r → m < n)` for
`tailSampleBound f δ r < n`. -/
theorem tailSampleBound_lt_of_forall_lt {f : ℕ → ℝ → ℝ} {n : ℕ} {δ r : ℝ}
    (hn : 1 ≤ n) (h : ∀ m : ℕ, 1 ≤ m → f m δ ≤ r → m < n) : tailSampleBound f δ r < n := by
  rw [tailSampleBound_def]
  rcases Set.eq_empty_or_nonempty {m : ℕ | 1 ≤ m ∧ f m δ ≤ r} with hE | hNE
  · simp [hE]; omega
  · exact Nat.lt_of_le_pred hn (csSup_le hNE fun m hm ↦ Nat.le_pred_of_lt (h m hm.1 hm.2))

/-- Inversion lemma: if `tailSampleBound f δ r < n` for `δ > 0`,
then `tailThreshold f n r ≤ δ`. -/
theorem tailThreshold_le_of_tailSampleBound_lt {f : ℕ → ℝ → ℝ} {n : ℕ} {δ r : ℝ}
    (hδ : 0 < δ) (hMono : ∀ m, 1 ≤ m → MonotoneOn (f m) (Set.Ioi 0))
    (hTendsto : Filter.Tendsto (fun m : ℕ ↦ f m δ) Filter.atTop Filter.atTop)
    (hn : tailSampleBound f δ r < n) : tailThreshold f n r ≤ δ := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hTendsto (r + 1))
  have hBdd : BddAbove {m : ℕ | 1 ≤ m ∧ f m δ ≤ r} := ⟨N, fun m hm ↦ by
    by_contra hgt; push Not at hgt; linarith [hN m hgt.le, hm.2]⟩
  have hr_lt : r < f n δ := by
    by_contra hle; push Not at hle
    exact absurd (le_csSup hBdd ⟨hn1, hle⟩ : n ≤ tailSampleBound f δ r) (not_le_of_gt hn)
  rw [tailThreshold_def]; refine Real.sSup_le (fun δ' hδ' ↦ ?_) hδ.le
  by_contra hgt; push Not at hgt; linarith [hMono n hn1 hδ hδ'.1 hgt.le, hδ'.2]

/-- Entrywise-maximum sample covariance tail probability bound: under `TailCondition`,
if `1 ≤ n`, `1 ≤ p`, and `tailThreshold f n (p ^ τ) ≤ v_inv`, then
`μ.real {ω | tailThreshold f n (p ^ τ) < ‖S(ω) - Σ*‖_∞} ≤ p ^ (-(τ - 2))`. -/
theorem measureReal_entryMaxNorm_sub_gt_tailThreshold_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {X : Fin n → Ω → Fin p → ℝ} {SigmaStar : Matrix (Fin p) (Fin p) ℝ}
    {f : ℕ → ℝ → ℝ} {v_inv : ℝ≥0∞}
    (hTail : TailCondition μ X SigmaStar f v_inv) {τ : ℝ}
    (hv : ENNReal.ofReal (tailThreshold f n ((p : ℝ) ^ τ)) ≤ v_inv) :
    μ.real {ω | tailThreshold f n ((p : ℝ) ^ τ) <
        Matrix.entryMaxNorm (TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) - SigmaStar)} ≤
      (p : ℝ) ^ (-(τ - 2)) := by
  let r : ℝ := (p : ℝ) ^ τ
  let δBar : ℝ := tailThreshold f n r
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos τ
  have hδBar_nn : 0 ≤ δBar := tailThreshold_nonneg f n r
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (hTail.tendsto_delta n hn) (r + 1))
  have hS_bdd : BddAbove {δ : ℝ | 0 < δ ∧ f n δ ≤ r} := ⟨M, fun δ hδ ↦ by
    by_contra hgt; push Not at hgt; linarith [hM δ hgt.le, hδ.2]⟩
  have hsub_union :
      {ω | δBar < Matrix.entryMaxNorm
          (TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) - SigmaStar)} ⊆
      ⋃ ij : Fin p × Fin p,
        {ω | δBar < |TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) ij.1 ij.2 -
          SigmaStar ij.1 ij.2|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hle
    exact absurd ((entryMaxNorm_le_iff_of_nonneg hδBar_nn).mpr fun i j ↦ hle (i, j))
      (not_le_of_gt hω)
  have hEntry : ∀ i j : Fin p,
      μ.real {ω | δBar <
        |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - SigmaStar i j|} ≤ r⁻¹ := by
    intro i j
    rcases eq_or_lt_of_le hδBar_nn with hδBar_zero | hδBar_pos
    · have hr_lt_all : ∀ δ : ℝ, 0 < δ → r < f n δ := fun δ hδ ↦ by
        by_contra hle; push Not at hle
        have hle' := (le_csSup hS_bdd ⟨hδ, hle⟩).trans_eq (tailThreshold_def f n r).symm
        linarith
      obtain ⟨u, hu_pos, hu_le⟩ : ∃ u : ℝ, 0 < u ∧ ENNReal.ofReal u ≤ v_inv := by
        rcases eq_or_ne v_inv ⊤ with rfl | htop
        · exact ⟨1, zero_lt_one, le_top⟩
        · exact ⟨v_inv.toReal, ENNReal.toReal_pos hTail.v_inv_pos.ne' htop,
            (ENNReal.ofReal_toReal htop).le⟩
      let δk : ℕ → ℝ := fun k ↦ u / ((k : ℝ) + 1)
      let A : ℕ → Set Ω := fun k ↦
        {ω | δk k ≤ |TauCeti.sampleSecondMoment (fun l m ↦ X l ω m) i j - SigmaStar i j|}
      have hSub_A :
          {ω | δBar < |TauCeti.sampleSecondMoment (fun l m ↦ X l ω m) i j - SigmaStar i j|} ⊆
          ⋃ k : ℕ, A k := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, ← hδBar_zero] at hω
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hω hu_pos)
        rw [one_div, lt_div_iff₀ hu_pos, mul_comm] at hk
        exact Set.mem_iUnion.mpr ⟨k, by
          simp only [A, Set.mem_ofPred_eq, δk, div_eq_mul_inv]; exact hk.le⟩
      have hA_mono : Monotone A := fun a b hab ω hω ↦ le_trans (div_le_div_of_nonneg_left
        hu_pos.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)) hω
      have hA_bound : ∀ k : ℕ, μ.real (A k) ≤ r⁻¹ := fun k ↦ by
        have hδk_pos : 0 < δk k := by dsimp [δk]; positivity
        have hv_k : ENNReal.ofReal (δk k) ≤ v_inv := (ENNReal.ofReal_le_ofReal
          (div_le_self hu_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k]))).trans hu_le
        exact (hTail.prob_le (δk k) hδk_pos hv_k i j).trans
          (inv_anti₀ hr_pos (hr_lt_all (δk k) hδk_pos).le)
      exact (measureReal_mono hSub_A (measure_ne_top μ _)).trans (le_of_tendsto
        ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
          (MeasureTheory.tendsto_measure_iUnion_atTop hA_mono))
        (Filter.Eventually.of_forall hA_bound))
    · let seq : ℕ → ℝ := fun k ↦ δBar + 1 / ((k : ℝ) + 1)
      have hseq_gt : ∀ k : ℕ, δBar < seq k := fun k ↦ lt_add_of_pos_right δBar (by positivity)
      have hseq_pos : ∀ k : ℕ, seq k ∈ Set.Ioi (0 : ℝ) := fun k ↦ hδBar_pos.trans (hseq_gt k)
      have hr_le_seq : ∀ k : ℕ, r ≤ f n (seq k) := fun k ↦ by
        by_contra hlt; push Not at hlt
        have hle' :=
          (le_csSup hS_bdd ⟨hseq_pos k, hlt.le⟩).trans_eq (tailThreshold_def f n r).symm
        linarith [hseq_gt k]
      have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝 δBar) := by
        have hden : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
        simpa [seq] using (tendsto_const_nhds (x := δBar)).add (tendsto_inv_atTop_zero.comp hden)
      have hr_le : r ≤ f n δBar := ge_of_tendsto
        ((hTail.continuousOn_delta n hn δBar hδBar_pos).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Filter.Eventually.of_forall hseq_pos⟩))
        (Filter.Eventually.of_forall hr_le_seq)
      exact (measureReal_mono (fun ω h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact h.le)
        (measure_ne_top μ _)).trans
        ((hTail.prob_le δBar hδBar_pos hv i j).trans (inv_anti₀ hr_pos hr_le))
  have hpow : ((p : ℝ) ^ 2) * r⁻¹ = (p : ℝ) ^ (-(τ - 2)) := by
    rw [show r = (p : ℝ) ^ τ from rfl, ← Real.rpow_neg hp_pos.le, ← Real.rpow_natCast (p : ℝ) 2,
      ← Real.rpow_add hp_pos]; congr 1; ring
  calc μ.real
        {ω | δBar < Matrix.entryMaxNorm
          (TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) - SigmaStar)}
      ≤ μ.real (⋃ ij : Fin p × Fin p,
          {ω | δBar < |TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) ij.1 ij.2 -
            SigmaStar ij.1 ij.2|}) :=
        measureReal_mono hsub_union (measure_ne_top μ _)
    _ ≤ ∑ ij : Fin p × Fin p, μ.real {ω | δBar <
          |TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) ij.1 ij.2 -
            SigmaStar ij.1 ij.2|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin p × Fin p, r⁻¹ := Finset.sum_le_sum fun ij _ ↦ hEntry ij.1 ij.2
    _ = ((p : ℝ) ^ 2) * r⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ = (p : ℝ) ^ (-(τ - 2)) := hpow

/-- Probability lower bound `1 - p ^ (-(τ - 2)) ≤ μ.real {ω | ‖S(ω) - Σ*‖_∞ ≤ δ̄_f(n, p^τ)}`
for the good sample-covariance event. -/
theorem measureReal_entryMaxNorm_sub_le_tailThreshold_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {X : Fin n → Ω → Fin p → ℝ} {SigmaStar : Matrix (Fin p) (Fin p) ℝ}
    {f : ℕ → ℝ → ℝ} {v_inv : ℝ≥0∞}
    (hTail : TailCondition μ X SigmaStar f v_inv) {τ : ℝ}
    (hv : ENNReal.ofReal (tailThreshold f n ((p : ℝ) ^ τ)) ≤ v_inv) :
    1 - (p : ℝ) ^ (-(τ - 2)) ≤
      μ.real {ω | Matrix.entryMaxNorm
        (TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) - SigmaStar) ≤
        tailThreshold f n ((p : ℝ) ^ τ)} := by
  let δBar := tailThreshold f n ((p : ℝ) ^ τ)
  let good : Set Ω := {ω |
    Matrix.entryMaxNorm (TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) - SigmaStar) ≤ δBar}
  let bad : Set Ω := {ω |
    δBar < Matrix.entryMaxNorm (TauCeti.sampleSecondMoment (fun k j ↦ X k ω j) - SigmaStar)}
  have hbad := measureReal_entryMaxNorm_sub_gt_tailThreshold_le hn hp hTail hv (τ := τ)
  have h1 : (1 : ℝ) ≤ μ.real good + μ.real bad := by
    calc (1 : ℝ) = μ.real (Set.univ : Set Ω) := by simp
      _ ≤ μ.real (good ∪ bad) := measureReal_mono (fun ω _ ↦ by
          simp only [good, bad, Set.mem_union, Set.mem_ofPred_eq]; exact le_or_gt _ _)
          (measure_ne_top μ _)
      _ ≤ μ.real good + μ.real bad := measureReal_union_le _ _
  linarith

/-- Non-asymptotic elementwise, precision-matrix, and support-inclusion consistency of the ACCORD
estimator under a general tail condition `𝒯(f, v_inv)` (Theorem A.4, for any `τ : ℝ`). -/
theorem general_tail_consistency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hp : 1 ≤ p)
    {X : Fin n → Ω → Fin p → ℝ} {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    {f : ℕ → ℝ → ℝ} {v_inv : ℝ≥0∞}
    (hTail : TailCondition μ X SigmaStar f v_inv)
    {α τ : ℝ} (hα : 0 < α) (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α)
    (hn_gt : tailSampleBound f
      (capByVInv (accordConsistencyDelta SigmaStar ΘStar α) v_inv) ((p : ℝ) ^ τ) < n) :
    let δBar := tailThreshold f n ((p : ℝ) ^ τ)
    let lam := (10 * kappaOmega ΘStar / α) * δBar
    let C := 3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)
    1 - (p : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
      let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
      (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧
        ∀ ΩHat, IsAccordEstimator S lam ΩHat →
          Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ≤ C * δBar ∧
            Matrix.entryMaxNorm (ΩHat.diagPart * ΩHat - ΘStar) ≤
              (7 / 3 : ℝ) * kappaOmega ΘStar *
                Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ∧
            matrixSupport ΩHat ⊆ matrixSupport ΘStar ∧
            ∀ i j : Fin p, C * δBar < |trueAccordParam ΘStar i j| → ΩHat i j ≠ 0} := by
  intro δBar lam C
  let δReq := capByVInv (accordConsistencyDelta SigmaStar ΘStar α) v_inv
  have hδReq_pos := capByVInv_pos (accordConsistencyDelta_pos hp hSigma hΘ hα) hTail.v_inv_pos
  have hδBar_le_req : δBar ≤ δReq := tailThreshold_le_of_tailSampleBound_lt hδReq_pos
    hTail.mono_delta (hTail.tendsto_n δReq hδReq_pos) hn_gt
  refine (measureReal_entryMaxNorm_sub_le_tailThreshold_ge (by omega : 1 ≤ n) hp hTail
    ((ENNReal.ofReal_le_ofReal hδBar_le_req).trans (ofReal_capByVInv_le _ _)) (τ := τ)).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  have hrec := support_recovery_on_good_event hp hSigma hΘ hInv
    (sampleSecondMoment_posSemidef fun k j ↦ X k ω j) hα hIrrep
    (tailThreshold_nonneg f n ((p : ℝ) ^ τ)) (hδBar_le_req.trans (capByVInv_le_left _ _)) hω
  exact ⟨hrec.1, fun ΩHat hHat ↦ ⟨(hrec.2 ΩHat hHat).1, (hrec.2 ΩHat hHat).2.1,
    (hrec.2 ΩHat hHat).2.2.1, (hrec.2 ΩHat hHat).2.2.2.1⟩⟩

/-- Non-asymptotic exact support and sign consistency of the ACCORD estimator under a general
tail condition `𝒯(f, v_inv)` when the sample size additionally exceeds the minimum-signal
threshold `tailSampleBound f (min (C⁻¹ * ω₀) δ_req) (p ^ τ)` (Theorem A.5). -/
theorem general_tail_sign_consistency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hp : 1 ≤ p)
    {X : Fin n → Ω → Fin p → ℝ} {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    {f : ℕ → ℝ → ℝ} {v_inv : ℝ≥0∞}
    (hTail : TailCondition μ X SigmaStar f v_inv)
    {α τ ω₀ : ℝ} (hα : 0 < α) (hIrrep : IrrepresentabilityCondition SigmaStar ΘStar α)
    (hω₀_pos : 0 < ω₀) (hω₀_lt : ω₀ < omegaMin ΘStar)
    (hn_gt : tailSampleBound f
      (min ((3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α))⁻¹ * ω₀)
        (capByVInv (accordConsistencyDelta SigmaStar ΘStar α) v_inv))
      ((p : ℝ) ^ τ) < n) :
    let δBar := tailThreshold f n ((p : ℝ) ^ τ)
    let lam := (10 * kappaOmega ΘStar / α) * δBar
    let C := 3 * kappaGamma SigmaStar ΘStar * kappaOmega ΘStar * (1 + 10 / α)
    1 - (p : ℝ) ^ (-(τ - 2)) ≤ μ.real {ω |
      let S := TauCeti.sampleSecondMoment (fun k j ↦ X k ω j)
      (∃! ΩHat, IsAccordEstimator S lam ΩHat) ∧
        ∀ ΩHat, IsAccordEstimator S lam ΩHat →
          Matrix.entryMaxNorm (ΩHat - trueAccordParam ΘStar) ≤ C * δBar ∧
            matrixSupport ΩHat = matrixSupport ΘStar ∧
            ∀ i j : Fin p,
              Real.sign (ΩHat i j) = Real.sign (trueAccordParam ΘStar i j)} := by
  intro δBar lam C
  have hκΓ := kappaGamma_pos hp hSigma hΘ; have hκΩ := kappaOmega_pos_of_posDef hp hΘ
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let δReq := min (C⁻¹ * ω₀) (capByVInv (accordConsistencyDelta SigmaStar ΘStar α) v_inv)
  have hδReq_pos : 0 < δReq := lt_min (mul_pos (inv_pos.mpr hC_pos) hω₀_pos)
    (capByVInv_pos (accordConsistencyDelta_pos hp hSigma hΘ hα) hTail.v_inv_pos)
  have hδBar_le_req : δBar ≤ δReq := tailThreshold_le_of_tailSampleBound_lt hδReq_pos
    hTail.mono_delta (hTail.tendsto_n δReq hδReq_pos) hn_gt
  have hδBar_le_cap := hδBar_le_req.trans (min_le_right _ _)
  have hCδBar_lt : C * δBar < omegaMin ΘStar := by
    have hle : C * δBar ≤ C * (C⁻¹ * ω₀) :=
      mul_le_mul_of_nonneg_left (hδBar_le_req.trans (min_le_left _ _)) hC_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hle; exact hle.trans_lt hω₀_lt
  refine (measureReal_entryMaxNorm_sub_le_tailThreshold_ge (by omega : 1 ≤ n) hp hTail
    ((ENNReal.ofReal_le_ofReal hδBar_le_cap).trans (ofReal_capByVInv_le _ _)) (τ := τ)).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  have hrec := support_recovery_on_good_event hp hSigma hΘ hInv
    (sampleSecondMoment_posSemidef fun k j ↦ X k ω j) hα hIrrep
    (tailThreshold_nonneg f n ((p : ℝ) ^ τ)) (hδBar_le_cap.trans (capByVInv_le_left _ _)) hω
  exact ⟨hrec.1, fun ΩHat hHat ↦ let hO := hrec.2 ΩHat hHat; let hS := hO.2.2.2.2 hCδBar_lt
    ⟨hO.1, hS.1, hS.2⟩⟩

end GeneralTailConsistency

end Papers.arxiv_2412_11554
