module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Liu, Chris Manzie, Peter M. Dower,
   "A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for
   Linear Time-Varying Systems", arXiv:2401.06352 (v2), https://arxiv.org/abs/2401.06352, DOI:
   https://doi.org/10.1109/TAC.2024.3512619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06352.LTVUnderApprox
public import Papers.arxiv_2401_06352.LTVOverApprox
public import Papers.arxiv_2401_06352.NumericalExample

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4: `Fin 2` Tightness and Assumption 3 Non-Vacuity Witnesses

This module provides unconditional, non-degenerate `Fin 2` joint-hypothesis non-vacuity witnesses
on the 2D isotropic integrator (`A = 0`, `B = I`, `U = E(0, I)`, `X = E(0, I)`, `T = 1`) for
Assumption 3 (`HasUniqueUnderApproxFVPSol`), Theorem 5(a)–(b), Corollary 3, Corollary 4, and
Remark 8 (`IsUnderApproxIVP`, `IsOverApproxIVP`, `underApprox_frs_ltv`, `frs_subset_overApprox_ltv`,
`mem_frontier_underApprox_and_frs_of_pmp`, `mem_frontier_overApprox_and_frs_of_boundary_sol`) of
Vincent Liu, Chris Manzie, and Peter M. Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal
Approximations of Reachable Sets for Linear Time-Varying Systems*, `arXiv:2401.06352v2`. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.06352».isotropicIntegrator_hasUniqueUnderApproxFVPSol_fin2`: unconditional
  `Fin 2` non-vacuity witness for Assumption 3 (`HasUniqueUnderApproxFVPSol`) with `S ≡ I`.
* `Papers.«arxiv-2401.06352».isotropicIntegrator_tight_underApprox_witness_fin2`: joint `Fin 2`
  non-vacuity witness for Assumption 3, Theorem 5(a)–(b), and Corollary 3.
* `Papers.«arxiv-2401.06352».isotropicIntegrator_tight_overApprox_witness_fin2`: joint `Fin 2`
  non-vacuity witness for Corollary 4 (`mem_frontier_overApprox_and_brs_of_boundary_sol`).
* `Papers.«arxiv-2401.06352».isotropicIntegrator_tight_underApprox_frs_witness_fin2`: joint `Fin 2`
  non-vacuity witness for Remark 8 forward under-approximation (`IsUnderApproxIVP`,
  `underApprox_frs_ltv`, `mem_frontier_underApprox_and_frs_of_pmp`).
* `Papers.«arxiv-2401.06352».isotropicIntegrator_tight_overApprox_frs_witness_fin2`: joint `Fin 2`
  non-vacuity witness for Remark 8 forward over-approximation (`IsOverApproxIVP`,
  `frs_subset_overApprox_ltv`, `mem_frontier_overApprox_and_frs_of_boundary_sol`).
-/

public section

namespace Papers.arxiv_2401_06352

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

private lemma toEuclideanLin_one_fin2 :
    Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) = LinearMap.id := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma cfcSqrt_sq_smul_one_fin2 {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hc2 : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ c ^ 2 • 1 :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (sq_nonneg c))
  have hc1 : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ c • 1 :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hc)
  rw [CFC.sqrt_eq_iff (c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (c • 1) hc2 hc1,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]

private lemma cfcSqrt_inv_sq_smul_one_fin2 {c : ℝ} (hc : 0 < c) :
    (CFC.sqrt (c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)))⁻¹ =
      c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [cfcSqrt_sq_smul_one_fin2 hc.le]
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc.ne',
      one_smul])

private lemma qStarOp_id_posDef_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (t : ℝ) :
    qStarOp (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 t M = M⁻¹ := by
  rw [qStarOp_apply, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
    hM.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg]

private lemma underForcingOp_id_posDef_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef)
    (t : ℝ) :
    underForcingOp (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 (fun _ ↦ 1) t M =
      (2 : ℝ) • CFC.sqrt M := by
  rw [underForcingOp_apply, qStarOp_id_posDef_fin2 hM t, ← hM.posSemidef.inv_sqrt, Matrix.mul_one,
    Matrix.transpose_one, Matrix.one_mul, ← two_smul ℝ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv (CFC.sqrt M) (posDef_sqrt hM).det_pos.ne'.isUnit, Matrix.one_mul]

private lemma hasDerivAt_quad_smul_one_fin2 (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ((2 : ℝ) - τ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((-2 * (2 - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) t :=
  ((((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).pow 2).congr_deriv
    (by dsimp; ring)).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma eq_zero_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_d : ∀ t ∈ Ioo 0 1, HasDerivAt f 0 t)
    (hf1 : f 1 = 0) : ∀ t ∈ Icc 0 1, f t = 0 := by
  have hdiff : DifferentiableOn ℝ f (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hf_d t ht).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont hdiff
    (by rw [interior_Icc]; intro t ht; rw [(hf_d t ht).deriv])
  have hanti : MonotoneOn (fun t ↦ -f t) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont.neg hdiff.neg
      (by rw [interior_Icc]; intro t ht; rw [show (fun s ↦ -f s) = -f from rfl,
        (hf_d t ht).neg.deriv, neg_zero])
  intro t ht
  have hle := hmono ht (right_mem_Icc.mpr zero_le_one) ht.2
  have hge := hanti ht (right_mem_Icc.mpr zero_le_one) ht.2
  linarith

private lemma isUnderApproxFVP_isotropic_fin2 :
    IsUnderApproxFVP (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 0 1 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun t ↦ ((2 : ℝ) - t) ^ 2 • 1) := by
  rw [isUnderApproxFVP_iff]
  refine ⟨continuousOn_const, fun _ _ ↦ Submonoid.one_mem _, continuousOn_const,
    (((continuousOn_const.sub continuousOn_id).pow 2).smul continuousOn_const),
    fun t ht ↦ Matrix.PosDef.one.smul (sq_pos_of_pos (by linarith [ht.2])), rfl, by norm_num,
    fun t _ ↦ by simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)), fun t ht ↦ ?_⟩
  have hQ_pd : (((2 : ℝ) - t) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos (by linarith [ht.2]))
  refine (hasDerivAt_quad_smul_one_fin2 t).congr_deriv ?_
  rw [Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, zero_add, zero_sub,
    underForcingOp_id_posDef_fin2 hQ_pd t, cfcSqrt_sq_smul_one_fin2 (by linarith [ht.2]),
    smul_smul, ← neg_smul]
  congr 1; ring

private lemma unique_underApproxFVP_isotropic_fin2
    {q' : ℝ → EuclideanSpace ℝ (Fin 2)} {Q' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hFVP : IsUnderApproxFVP (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 0 1 1 (fun _ ↦ 1) q' Q') :
    EqOn q' (fun _ ↦ 0) (Icc 0 1) ∧ EqOn Q' (fun t ↦ ((2 : ℝ) - t) ^ 2 • 1) (Icc 0 1) := by
  rw [isUnderApproxFVP_iff] at hFVP
  rcases hFVP with ⟨_, _, hq'_cont, hQ'_cont, hQ'_pd, hq'_term, hQ'_term, hq'_deriv, hQ'_deriv⟩
  have hq'_eq : EqOn q' (fun _ ↦ 0) (Icc 0 1) := fun t ht ↦ by
    ext i
    let projCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      ({ toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hproj_d : ∀ τ ∈ Ioo 0 1, HasDerivAt (fun s ↦ q' s i) 0 τ := fun τ hτ ↦ by
      have hd : HasDerivAt q' 0 τ := by simpa using hq'_deriv τ hτ
      have hcd := projCLM.hasFDerivAt.comp_hasDerivAt τ hd
      rw [map_zero] at hcd
      exact hcd
    exact eq_zero_on_Icc_of_hasDerivAt_zero
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp_continuousOn hq'_cont)
      hproj_d (by simp [hq'_term]) t ht
  have hQ'_eq : EqOn Q' (fun t ↦ ((2 : ℝ) - t) ^ 2 • 1) (Icc 0 1) := by
    let Q₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ((2 : ℝ) - t) ^ 2 • 1
    let E : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Q' t - Q₀ t
    let f : ℝ → ℝ := fun t ↦ Matrix.trace (E t * E t)
    let g : ℝ → ℝ := fun t ↦ Real.exp (4 * t) * f t
    have hE_cont : ContinuousOn E (Icc 0 1) := hQ'_cont.sub
      (((continuous_const.sub continuous_id).pow 2).smul continuous_const).continuousOn
    have hE_symm : ∀ t ∈ Icc 0 1, (E t).IsSymm := fun t ht ↦ by
      have hQ's : (Q' t).IsSymm := by
        simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hQ'_pd t ht).isHermitian.eq
      have hQ₀s : (Q₀ t).IsSymm := by simp [Q₀, Matrix.IsSymm, Matrix.transpose_smul]
      exact hQ's.sub hQ₀s
    have hf_sum : ∀ t ∈ Icc 0 1, f t = ∑ i : Fin 2, ∑ j : Fin 2, (E t i j) ^ 2 := fun t ht ↦ by
      simp only [f, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [(hE_symm t ht).apply j i]
    have hf_nn : ∀ t ∈ Icc 0 1, 0 ≤ f t := fun t ht ↦ (hf_sum t ht) ▸
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let traceCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin 2) ℝ ℝ).toContinuousLinearMap
    have hf_cont : ContinuousOn f (Icc 0 1) := traceCLM.continuous.comp_continuousOn (by
      rw [continuousOn_iff_continuous_domRestrict] at hE_cont ⊢; exact hE_cont.matrix_mul hE_cont)
    have hM_mul_c : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ∀ c : ℝ,
        M * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = c • M := fun M c ↦ by
      rw [Matrix.mul_smul, Matrix.mul_one]
    have hc_mul_M : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ∀ c : ℝ,
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * M = c • M := fun M c ↦ by
      rw [Matrix.smul_mul, Matrix.one_mul]
    have hc_mul_c : ∀ c : ℝ,
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (c • 1) = c ^ 2 • 1 := fun c ↦ by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq]
    have hf_deriv : ∀ t ∈ Ioo 0 1,
        let M := CFC.sqrt (Q' t); let c := (2 : ℝ) - t
        HasDerivAt f (-4 * Matrix.trace ((M + c • 1) * (M - c • 1) * (M - c • 1))) t := by
      intro t ht M c
      have hQ'd : HasDerivAt Q' ((-2 : ℝ) • M) t := by
        have hd := hQ'_deriv t ht
        rwa [Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, zero_add, zero_sub,
          underForcingOp_id_posDef_fin2 (hQ'_pd t (Ioo_subset_Icc_self ht)) t, ← neg_smul] at hd
      have hQ₀d : HasDerivAt Q₀ ((-2 : ℝ) • (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) t :=
        (hasDerivAt_quad_smul_one_fin2 t).congr_deriv (by rw [smul_smul])
      have hEd : HasDerivAt E ((-2 : ℝ) • (M - c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) t :=
        (hQ'd.sub hQ₀d).congr_deriv (by rw [smul_sub])
      refine (traceCLM.hasFDerivAt.comp_hasDerivAt t (hEd.mul hEd)).congr_deriv ?_
      dsimp only [traceCLM]
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply]
      rw [Matrix.trace_add, Matrix.trace_mul_comm (E t) ((-2 : ℝ) • (M - c • 1)), ← two_mul,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (M - c • 1) (E t)]
      have hE_fac : E t = (M + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (M - c • 1) := by
        have hM2 := sqrt_mul_sqrt_of_posDef (hQ'_pd t (Ioo_subset_Icc_self ht))
        dsimp only [E, Q₀]
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hM2, hM_mul_c, hc_mul_M, hc_mul_c]
        abel
      rw [hE_fac, Matrix.mul_assoc]; ring
    have hmat_quad : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ∀ c : ℝ,
        (M + c • 1) * (M + c • 1) - (M + c • 1) =
          M * M + (2 * c - 1) • M + (c * (c - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro M c
      have h1 : (M + c • 1) * (M + c • 1) - (M + c • 1) =
          M * M + ((2 * c) • M - M) + (c ^ 2 • 1 - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hM_mul_c, hc_mul_M, hc_mul_c,
          two_mul, add_smul]
        abel
      rw [h1, show (2 * c) • M - M = (2 * c - 1) • M from by rw [sub_smul, one_smul],
        show c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - c • 1 = (c * (c - 1)) • 1 from by
          rw [sq, ← sub_smul, mul_sub_one]]
    have htrace_le : ∀ t ∈ Ioo 0 1,
        let M := CFC.sqrt (Q' t); let c := (2 : ℝ) - t
        Matrix.trace ((M + c • 1) * (M - c • 1) * (M - c • 1)) ≤ f t := by
      intro t ht M c
      let D := M - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let K := M * M + (2 * c - 1) • M + (c * (c - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have hcomm : (M + c • 1) * D = D * (M + c • 1) := by
        dsimp only [D]
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
          Matrix.mul_add, hM_mul_c, hc_mul_M, hc_mul_c]
        abel
      have hE_eq : E t = D * (M + c • 1) := by
        have hM2 := sqrt_mul_sqrt_of_posDef (hQ'_pd t (Ioo_subset_Icc_self ht))
        dsimp only [E, Q₀, D]
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hM2, hM_mul_c, hc_mul_M, hc_mul_c]
        abel
      have hdiff_eq : f t - Matrix.trace ((M + c • 1) * D * D) = Matrix.trace (D * K * D) := by
        have h1 : f t = Matrix.trace (D * ((M + c • 1) * (M + c • 1)) * D) := by
          dsimp only [f]
          calc Matrix.trace (E t * E t)
              = Matrix.trace ((D * (M + c • 1)) * (D * (M + c • 1))) := by rw [hE_eq]
            _ = Matrix.trace ((D * (M + c • 1)) * ((M + c • 1) * D)) := by rw [← hcomm]
            _ = Matrix.trace (D * ((M + c • 1) * (M + c • 1)) * D) := by
                  simp only [Matrix.mul_assoc]
        have h2 : Matrix.trace ((M + c • 1) * D * D) = Matrix.trace (D * (M + c • 1) * D) := by
          rw [Matrix.trace_mul_comm ((M + c • 1) * D) D, ← Matrix.mul_assoc]
        rw [h1, h2, ← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, hmat_quad M c]
      have hM_pd := posDef_sqrt (hQ'_pd t (Ioo_subset_Icc_self ht))
      have hc_gt : 1 < c := by dsimp only [c]; linarith [ht.2]
      have hM2_psd : (M * M).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self M
        rwa [hM_pd.isHermitian.eq] at h
      have hK_psd : K.PosSemidef := (hM2_psd.add (hM_pd.posSemidef.smul (by linarith))).add
        (Matrix.PosSemidef.one.smul (mul_nonneg (by linarith) (by linarith)))
      have hD_symm : Dᴴ = D := by
        have hDs : D.IsSymm := (isSymm_sqrt (Q' t)).sub (by simp [Matrix.IsSymm])
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hDs.eq
      linarith [(by simpa only [hD_symm] using hK_psd.mul_mul_conjTranspose_same D :
        (D * K * D).PosSemidef).trace_nonneg]
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont
    have hg_d : ∀ t ∈ Ioo 0 1, ∃ d, HasDerivAt g d t ∧ 0 ≤ d := fun t ht ↦ by
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (4 * τ)) (4 * Real.exp (4 * t)) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).const_mul (4 : ℝ)).exp)
      refine ⟨Real.exp (4 * t) * (4 * f t + -4 * Matrix.trace
          ((CFC.sqrt (Q' t) + ((2 : ℝ) - t) • 1) * (CFC.sqrt (Q' t) - ((2 : ℝ) - t) • 1) *
            (CFC.sqrt (Q' t) - ((2 : ℝ) - t) • 1))),
        (hexp.mul (hf_deriv t ht)).congr_deriv (by ring),
        mul_nonneg (Real.exp_pos _).le (by linarith [htrace_le t ht])⟩
    have hg_mono : MonotoneOn g (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont
      (by rw [interior_Icc]; intro t ht; exact (hg_d t ht).choose_spec.1.differentiableAt
        |>.differentiableWithinAt)
      (by rw [interior_Icc]; intro t ht; obtain ⟨d, hd, hnn⟩ := hg_d t ht; rwa [hd.deriv])
    intro t ht
    have hg_le : g t ≤ g 1 := hg_mono ht (right_mem_Icc.mpr zero_le_one) ht.2
    have hE1 : E 1 = 0 := by simp [E, Q₀, hQ'_term]; norm_num
    have hg1 : g 1 = 0 := by simp [g, f, hE1]
    have hf0 : f t = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (hg1 ▸ hg_le) (Real.exp_pos (4 * t))) (hf_nn t ht)
    have hsum0 : ∑ i : Fin 2, ∑ j : Fin 2, (E t i j) ^ 2 = 0 := (hf_sum t ht) ▸ hf0
    have hE0 : E t = 0 := by
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ sq_nonneg (E t k l)).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        sq_nonneg (E t i l)).mp hi j (Finset.mem_univ j))
    exact sub_eq_zero.mp hE0
  exact ⟨hq'_eq, hQ'_eq⟩

/-- Unconditional `Fin 2` non-vacuity witness for **Assumption 3** (`HasUniqueUnderApproxFVPSol`)
on the 2D isotropic integrator `ẋ = u` with `U = E(0, I)`, `X = E(0, I)`, `T = 1`, and
`S(t) ≡ I`. -/
theorem isotropicIntegrator_hasUniqueUnderApproxFVPSol_fin2 :
    HasUniqueUnderApproxFVPSol (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 0 1 1 (fun _ ↦ 1) := by
  rw [hasUniqueUnderApproxFVPSol_iff]
  exact ⟨fun _ ↦ 0, fun t ↦ ((2 : ℝ) - t) ^ 2 • 1, isUnderApproxFVP_isotropic_fin2,
    fun _ _ hFVP ↦ unique_underApproxFVP_isotropic_fin2 hFVP⟩

private lemma ltvPropagator_zero_fin2 {s : ℝ} (hs : s ∈ Icc 0 1) :
    ltvPropagator (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 1 s 1 = 1 := by
  let Φ := fun τ ↦ ltvPropagator (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 1 τ 1
  have hΦ_cont : Continuous Φ :=
    (continuous_ltvPropagator (by norm_num) continuousOn_const).comp
      (continuous_id.prodMk continuous_const)
  ext i j
  let entryCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  have h1 : Φ 1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := by
    simp only [Φ, ltvPropagator_self (T := 1) (by norm_num) continuousOn_const 1, sub_self]
  exact sub_eq_zero.mp (eq_zero_on_Icc_of_hasDerivAt_zero
    (((continuous_apply_apply i j).comp hΦ_cont).continuousOn.sub continuousOn_const)
    (fun τ hτ ↦ by
      have hd := hasDerivAt_ltvPropagator_left (n := 2)
        (A := fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) (T := 1) (by norm_num)
        continuousOn_const (Ioo_subset_Icc_self hτ) 1
      rw [Matrix.zero_mul] at hd
      exact ((entryCLM.hasFDerivAt.comp_hasDerivAt τ hd).sub_const _).congr_deriv
        (by simp [entryCLM])) h1 s hs)

private lemma isotropicIntegrator_traj_fin2 :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) := 0; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T : ℝ := 1; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((2 : ℝ) - s) • e₀
    let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
    Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) 0 T u_star ∧
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T),
        HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s) := by
  dsimp only
  set A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  set B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  set p : EuclideanSpace ℝ (Fin 2) := 0; set P : Matrix (Fin 2) (Fin 2) ℝ := 1
  set T : ℝ := 1; set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((2 : ℝ) - s) • e₀
  set u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  refine ⟨Dynamics.isAdmissibleControlOn_const 0 T (show u_star 0 ∈ ellipsoidSet p P by
      rw [mem_ellipsoidSet_iff]
      simp [u_star, p, P, inv_one, he₀_norm]),
    LipschitzOnWith.absolutelyContinuousOnInterval (K := 1) (by
      rw [lipschitzOnWith_iff_dist_le_mul]; intro a _ b _
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, x_star, ← sub_smul, norm_smul, he₀_norm,
        mul_one, Real.norm_eq_abs, show 2 - a - (2 - b) = -(a - b) by ring, abs_neg, le_rfl]),
    Eventually.of_forall (fun s ↦ (((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)).smul_const
      e₀).congr_deriv (by simp [ltvField_apply, A, B]))⟩

private lemma isotropicIntegrator_geom_fin2 :
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) := 0; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x_e : EuclideanSpace ℝ (Fin 2) := 0; let X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T : ℝ := 1; let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ((2 : ℝ) - t) ^ 2 • 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((2 : ℝ) - s) • e₀
    x_star T ∈ frontier (ellipsoidSet x_e X_e) ∧
      (∀ s ∈ Icc 0 T, ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - 0) = e₀) ∧
      (∀ s ∈ Icc 0 T,
        CFC.sqrt ((CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹) =
          (2 - s)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ u ∈ ellipsoidSet p P, -1 ≤ ⟪e₀, u⟫_ℝ) := by
  dsimp only
  set B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  set p : EuclideanSpace ℝ (Fin 2) := 0; set P : Matrix (Fin 2) (Fin 2) ℝ := 1
  set x_e : EuclideanSpace ℝ (Fin 2) := 0; set X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
  set T : ℝ := 1; set Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ((2 : ℝ) - t) ^ 2 • 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((2 : ℝ) - s) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frontier_ellipsoidSet_eq x_e Matrix.PosDef.one, mem_ofPred_eq, ellipsoidQuad_apply]
    dsimp only [x_star, x_e, X_e, T]
    rw [sub_zero, inv_one, toEuclideanLin_one_fin2, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, norm_smul, he₀_norm]
    norm_num
  · intro s hs
    rw [cfcSqrt_inv_sq_smul_one_fin2 (c := 2 - s) (by linarith [hs.2]), sub_zero,
      map_smul, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, toEuclideanLin_one_fin2,
      LinearMap.id_apply, smul_smul, mul_inv_cancel₀ (by linarith [hs.2] : 2 - s ≠ 0), one_smul]
  · intro s hs
    have hQ_pd : (Q s).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos (by linarith [hs.2]))
    dsimp only [B, P, Q]
    rw [← qStarOp_apply (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 s ((2 - s) ^ 2 • 1),
      qStarOp_id_posDef_fin2 hQ_pd s, ← hQ_pd.posSemidef.inv_sqrt,
      cfcSqrt_inv_sq_smul_one_fin2 (c := 2 - s) (by linarith [hs.2])]
  · intro u hu
    rw [mem_ellipsoidSet_iff] at hu
    simp only [p, P, sub_zero, inv_one, toEuclideanLin_one_fin2, LinearMap.id_apply,
      real_inner_self_eq_norm_sq] at hu
    have hcs : |⟪e₀, u⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm e₀ u).trans
      (by rw [he₀_norm, one_mul]; nlinarith [norm_nonneg u])
    exact (abs_le.mp hcs).1

/-- Unconditional `Fin 2` joint-hypothesis non-vacuity witness for **Assumption 3**,
**Theorem 5(a)–(b)** (`underApprox_brs_ltv_of_assumption3`,
`mem_ellipsoidSet_underApprox_of_orthog_align`), and **Corollary 3**
(`mem_frontier_underApprox_and_brs_of_pmp`) on the 2D isotropic integrator (`t = 0, T = 1`). -/
theorem isotropicIntegrator_tight_underApprox_witness_fin2 :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) := 0; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x_e : EuclideanSpace ℝ (Fin 2) := 0; let X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T : ℝ := 1; let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ((2 : ℝ) - t) ^ 2 • 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((2 : ℝ) - s) • e₀
    let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
    let w_hat : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
    let q_w : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ (CFC.sqrt (qStarOp B P s (Q s))).toEuclideanLin (w_hat s)
    HasUniqueUnderApproxFVPSol A B p P x_e X_e T S ∧
      IsUnderApproxFVP A B p P x_e X_e T S q Q ∧
      (∀ t ∈ Icc 0 T, (⋃ _ : Fin 1, ellipsoidSet (q t) (Q t)) ⊆
        Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
          (ellipsoidSet x_e X_e)) ∧
      Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) 0 T u_star ∧
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T),
        HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s) ∧
      x_star T ∈ frontier (ellipsoidSet x_e X_e) ∧
      (let lam := fun s ↦ (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s T).toEuclideanLin
          ((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star T - x_e));
        ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ u ∈ ellipsoidSet p P,
          ⟪-lam s, (B s).toEuclideanLin u⟫_ℝ ≤ ⟪-lam s, (B s).toEuclideanLin (u_star s)⟫_ℝ) ∧
      (∀ s ∈ Icc 0 T, q_w s ≠ 0) ∧
      (∀ s ∈ Icc 0 T,
        q_w s ≠ 0 → (‖w_hat s‖)⁻¹ • (S s).toEuclideanLin (w_hat s) = (‖q_w s‖)⁻¹ • q_w s) ∧
      x_star 0 ∈ ellipsoidSet (q 0) (Q 0) ∧
      x_star 0 ∈ frontier (ellipsoidSet (q 0) (Q 0)) ∩
        frontier (Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) 0 T
          (ellipsoidSet x_e X_e)) := by
  dsimp only
  set A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  set B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  set p : EuclideanSpace ℝ (Fin 2) := 0; set P : Matrix (Fin 2) (Fin 2) ℝ := 1
  set x_e : EuclideanSpace ℝ (Fin 2) := 0; set X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
  set T : ℝ := 1; set S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  set q : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  set Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ((2 : ℝ) - t) ^ 2 • 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((2 : ℝ) - s) • e₀
  set u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
  have hUniq := isotropicIntegrator_hasUniqueUnderApproxFVPSol_fin2
  have hFVP := isUnderApproxFVP_isotropic_fin2
  have hThm5a : ∀ t ∈ Icc 0 T, (⋃ _ : Fin 1, ellipsoidSet (q t) (Q t)) ⊆
      Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e) := by
    obtain ⟨q', Q', hFVP', hsub⟩ := underApprox_brs_ltv_of_assumption3 (n_q := 1) (by norm_num)
      continuousOn_const continuousOn_const Matrix.PosDef.one Matrix.PosDef.one (fun _ ↦ hUniq)
    obtain ⟨hq'_eq, hQ'_eq⟩ := unique_underApproxFVP_isotropic_fin2 (hFVP' 0)
    intro t ht
    have hset : (⋃ i : Fin 1, ellipsoidSet (q' i t) (Q' i t)) =
        (⋃ _ : Fin 1, ellipsoidSet (q t) (Q t)) := by
      congr 1; funext i; rw [Fin.eq_zero i, hq'_eq ht, hQ'_eq ht]
    exact hset ▸ hsub t ht
  obtain ⟨hu_adm, hx_ac, hx_deriv⟩ := isotropicIntegrator_traj_fin2
  obtain ⟨hx_term, hw_hat, hQ_star, hu_ge⟩ := isotropicIntegrator_geom_fin2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  have hmax :
      (let lam := fun s ↦ (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s T).toEuclideanLin
          ((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star T - x_e));
        ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ u ∈ ellipsoidSet p P,
          ⟪-lam s, (B s).toEuclideanLin u⟫_ℝ ≤ ⟪-lam s, (B s).toEuclideanLin (u_star s)⟫_ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs u hu ↦ ?_
    have hprop : ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s T = 1 := by
      rw [show (fun τ ↦ -(A τ)ᵀ) = fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) by ext; simp [A]]
      exact ltvPropagator_zero_fin2 hs
    have hlam : (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s T).toEuclideanLin
        ((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star T - x_e)) = (2 : ℝ) • e₀ := by
      rw [hprop]; simp [x_star, x_e, X_e, T, inv_one]; norm_num
    dsimp only; rw [hlam]
    have hle := hu_ge u hu
    simp only [B, toEuclideanLin_one_fin2, LinearMap.id_apply, u_star, inner_neg_left,
      inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]
    linarith
  have hq_w : ∀ s ∈ Icc 0 T,
      (CFC.sqrt (qStarOp B P s (Q s))).toEuclideanLin
        (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)) = (2 - s)⁻¹ • e₀ := fun s hs ↦ by
    rw [hw_hat s hs, qStarOp_apply, hQ_star s hs]; simp [map_smul]; rfl
  have hqw_ne : ∀ s ∈ Icc 0 T,
      (CFC.sqrt (qStarOp B P s (Q s))).toEuclideanLin
        (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)) ≠ 0 := fun s hs h0 ↦ by
    rw [hq_w s hs, smul_eq_zero] at h0
    rcases h0 with hinv | he
    · exact (inv_ne_zero (by linarith [hs.2])) hinv
    · exact absurd (congrArg norm he) (by rw [he₀_norm, norm_zero]; norm_num)
  have halign : ∀ s ∈ Icc 0 T,
      let w := ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      let qw := (CFC.sqrt (qStarOp B P s (Q s))).toEuclideanLin w
      qw ≠ 0 → (‖w‖)⁻¹ • (S s).toEuclideanLin w = (‖qw‖)⁻¹ • qw := fun s hs _ ↦ by
    have hqw_s := hq_w s hs
    rw [hw_hat s hs] at hqw_s
    rw [hw_hat s hs, hqw_s]
    have hinv_pos : 0 < (2 - s)⁻¹ := inv_pos.mpr (by linarith [hs.2])
    rw [he₀_norm, inv_one, one_smul, show S s = 1 from rfl, toEuclideanLin_one_fin2,
      LinearMap.id_apply, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hinv_pos.le,
      smul_smul, inv_mul_cancel₀ hinv_pos.ne', one_smul]
  refine ⟨hUniq, hFVP, hThm5a, hu_adm, hx_ac, hx_deriv, hx_term, hmax, hqw_ne, halign,
    mem_ellipsoidSet_underApprox_of_orthog_align (left_mem_Icc.mpr zero_le_one)
      continuousOn_const continuousOn_const Matrix.PosDef.one hFVP hu_adm hx_ac hx_deriv
      ((isClosed_ellipsoidSet x_e X_e).frontier_eq ▸ hx_term).1 halign,
    mem_frontier_underApprox_and_brs_of_pmp (by norm_num) (left_mem_Icc.mpr zero_le_one)
      continuousOn_const continuousOn_const Matrix.PosDef.one Matrix.PosDef.one hFVP hu_adm hx_ac
      hx_deriv hx_term hmax halign⟩

/-- Unconditional `Fin 2` joint-hypothesis non-vacuity witness for **Corollary 4**
(`mem_frontier_overApprox_and_brs_of_boundary_sol`) on the 2D isotropic integrator
(`t = 0, T = 1`, `κ s = (2 - s)⁻¹`). -/
theorem isotropicIntegrator_tight_overApprox_witness_fin2 :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) := 0; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x_e : EuclideanSpace ℝ (Fin 2) := 0; let X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T : ℝ := 1; let κ : ℝ → ℝ := fun s ↦ ((2 : ℝ) - s)⁻¹
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ((2 : ℝ) - t) ^ 2 • 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((2 : ℝ) - s) • e₀
    let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
    let w_hat : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
    let Q_star : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun s ↦ (CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹
    ContinuousOn κ (Icc 0 T) ∧ (∀ s ∈ Icc 0 T, 0 < κ s) ∧
      IsOverApproxFVP A B p P x_e X_e T κ q Q ∧
      Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) 0 T u_star ∧
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T),
        HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s) ∧
      x_star T ∈ frontier (ellipsoidSet x_e X_e) ∧
      (∀ s ∈ Icc 0 T, w_hat s ≠ 0) ∧
      (∀ s ∈ Icc 0 T, w_hat s ≠ 0 →
        κ s = ‖(CFC.sqrt (Q_star s)).toEuclideanLin (w_hat s)‖ / ‖w_hat s‖) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ u ∈ ellipsoidSet p P,
        ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s))), u⟫_ℝ ≤
          ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s))),
            u_star s⟫_ℝ) ∧
      x_star 0 ∈
        frontier (ellipsoidSet (q 0) (Q 0)) ∩
          frontier (Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) 0 T
            (ellipsoidSet x_e X_e)) := by
  dsimp only
  set A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  set B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  set p : EuclideanSpace ℝ (Fin 2) := 0; set P : Matrix (Fin 2) (Fin 2) ℝ := 1
  set x_e : EuclideanSpace ℝ (Fin 2) := 0; set X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
  set T : ℝ := 1; set κ : ℝ → ℝ := fun s ↦ ((2 : ℝ) - s)⁻¹
  set q : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  set Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ((2 : ℝ) - t) ^ 2 • 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((2 : ℝ) - s) • e₀
  set u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e₀
  have hκ_pos : ∀ s ∈ Icc 0 T, 0 < κ s := fun _ hs ↦ inv_pos.mpr (by linarith [hs.2])
  have hκ_cont : ContinuousOn κ (Icc 0 T) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun _ hs ↦ by dsimp; linarith [hs.2]
  have hFVP : IsOverApproxFVP A B p P x_e X_e T κ q Q := by
    rw [isOverApproxFVP_iff]
    refine ⟨continuousOn_const,
      (((continuousOn_const.sub continuousOn_id).pow 2).smul continuousOn_const),
      fun t ht ↦ Matrix.PosDef.one.smul (sq_pos_of_pos (by linarith [ht.2])), rfl,
      by norm_num [Q, T, X_e],
      fun t _ ↦ by simpa [A, B, p, q] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)),
      fun t ht ↦ (hasDerivAt_quad_smul_one_fin2 t).congr_deriv ?_⟩
    have hne : 2 - t ≠ 0 := by linarith [ht.2]
    rw [overForcingOp_apply]
    simp only [A, B, P, κ, Q, Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
      zero_sub, Matrix.transpose_one, Matrix.mul_one, inv_inv, smul_smul, ← add_smul, ← neg_smul]
    congr 1; field_simp [hne]; ring
  obtain ⟨hu_adm, hx_ac, hx_deriv⟩ := isotropicIntegrator_traj_fin2
  obtain ⟨hx_term, hw_hat, hQ_star, hu_ge⟩ := isotropicIntegrator_geom_fin2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  have hw_ne : ∀ s ∈ Icc 0 T,
      ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s) ≠ 0 := fun s hs h0 ↦ by
    rw [hw_hat s hs] at h0
    exact absurd (congrArg norm h0) (by simp [EuclideanSpace.single])
  have hκ_eq :
      let w := fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      let Q_star := fun s ↦ (CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹
      ∀ s ∈ Icc 0 T, w s ≠ 0 → κ s = ‖(CFC.sqrt (Q_star s)).toEuclideanLin (w s)‖ / ‖w s‖ := by
    intro w Q_star s hs _; dsimp only [w, Q_star]
    rw [hw_hat s hs, hQ_star s hs, map_smul, LinearMap.smul_apply, toEuclideanLin_one_fin2,
      LinearMap.id_apply, norm_smul, he₀_norm, mul_one, div_one,
      Real.norm_of_nonneg (hκ_pos s hs).le]
  have hu_max :
      let w := fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ u ∈ ellipsoidSet p P,
        ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w s))), u⟫_ℝ ≤
          ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w s))), u_star s⟫_ℝ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs u hu ↦ ?_
    have hl_eq : (B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin
        (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s))) = (2 - s)⁻¹ • e₀ := by
      rw [hw_hat s hs, cfcSqrt_inv_sq_smul_one_fin2 (by linarith [hs.2])]
      simp [B]; rfl
    rw [hl_eq]
    have hle := hu_ge u hu
    have hκs : (0 : ℝ) < (2 - s)⁻¹ := hκ_pos s hs
    simp only [u_star, ← smul_neg, inner_smul_left, starRingEnd_apply, star_trivial, inner_neg_left,
      inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm]
    linarith [mul_le_mul_of_nonneg_left hle hκs.le]
  exact ⟨hκ_cont, hκ_pos, hFVP, hu_adm, hx_ac, hx_deriv, hx_term, hw_ne, hκ_eq, hu_max,
    mem_frontier_overApprox_and_brs_of_boundary_sol (by norm_num : (0 : ℝ) < T)
      continuousOn_const continuousOn_const Matrix.PosDef.one Matrix.PosDef.one hκ_cont hκ_pos
      hFVP (left_mem_Icc.mpr zero_le_one) hu_adm hx_ac hx_deriv hx_term hκ_eq hu_max⟩

private lemma ltvPropagator_zero_right_zero_fin2 {s : ℝ} (hs : s ∈ Icc 0 1) :
    ltvPropagator (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 1 s 0 = 1 := by
  let A₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  have h01 : ltvPropagator A₀ 1 0 1 = 1 := ltvPropagator_zero_fin2 (left_mem_Icc.mpr zero_le_one)
  have hswap : ltvPropagator A₀ 1 1 0 * ltvPropagator A₀ 1 0 1 = 1 :=
    ltvPropagator_mul_swap zero_le_one continuousOn_const 1 0
  rw [h01, Matrix.mul_one] at hswap
  rw [← ltvPropagator_mul zero_le_one continuousOn_const s 1 0, ltvPropagator_zero_fin2 hs,
    hswap, Matrix.mul_one]

private lemma hasDerivAt_add_quad_smul_one_fin2 (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ((1 : ℝ) + τ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((2 * (1 + s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) s :=
  ((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).pow 2).congr_deriv
    (by dsimp; ring)).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma isUnderApproxIVP_isotropic_fin2 :
    IsUnderApproxIVP (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 0 1 0 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun s ↦ ((1 : ℝ) + s) ^ 2 • 1) := by
  rw [isUnderApproxIVP_iff]
  refine ⟨continuousOn_const, fun _ _ ↦ Submonoid.one_mem _, continuousOn_const,
    (((continuousOn_const.add continuousOn_id).pow 2).smul continuousOn_const),
    fun s hs ↦ Matrix.PosDef.one.smul (sq_pos_of_pos (by linarith [hs.1])), rfl, by norm_num,
    fun s _ ↦ by simpa using hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2)), fun s hs ↦ ?_⟩
  have hQ_pd : (((1 : ℝ) + s) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos (by linarith [hs.1]))
  refine (hasDerivAt_add_quad_smul_one_fin2 s).congr_deriv ?_
  rw [Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, zero_add, zero_add,
    underForcingOp_id_posDef_fin2 hQ_pd s, cfcSqrt_sq_smul_one_fin2 (by linarith [hs.1]),
    smul_smul]

private lemma isOverApproxIVP_isotropic_fin2 :
    IsOverApproxIVP (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 0 1 0 1 (fun s ↦ ((1 : ℝ) + s)⁻¹)
      (fun _ ↦ 0) (fun s ↦ ((1 : ℝ) + s) ^ 2 • 1) := by
  rw [isOverApproxIVP_iff]
  refine ⟨continuousOn_const,
    (((continuousOn_const.add continuousOn_id).pow 2).smul continuousOn_const),
    fun s hs ↦ Matrix.PosDef.one.smul (sq_pos_of_pos (by linarith [hs.1])), rfl, by norm_num,
    fun s _ ↦ by simpa using hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2)), fun s hs ↦ ?_⟩
  have hne : 1 + s ≠ 0 := by linarith [hs.1]
  refine (hasDerivAt_add_quad_smul_one_fin2 s).congr_deriv ?_
  rw [overForcingOp_apply]
  simp only [Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, zero_add,
    Matrix.transpose_one, Matrix.mul_one, inv_inv, smul_smul, ← add_smul]
  congr 1; field_simp [hne]; ring

private lemma isotropicIntegrator_frs_traj_fin2 :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) := 0; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T : ℝ := 1; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((1 : ℝ) + s) • e₀
    let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) 0 T u_star ∧
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T),
        HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s) := by
  dsimp only
  set A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  set B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  set p : EuclideanSpace ℝ (Fin 2) := 0; set P : Matrix (Fin 2) (Fin 2) ℝ := 1
  set T : ℝ := 1; set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((1 : ℝ) + s) • e₀
  set u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  refine ⟨Dynamics.isAdmissibleControlOn_const 0 T (show u_star 0 ∈ ellipsoidSet p P by
      rw [mem_ellipsoidSet_iff]
      simp [u_star, p, P, inv_one, he₀_norm]),
    LipschitzOnWith.absolutelyContinuousOnInterval (K := 1) (by
      rw [lipschitzOnWith_iff_dist_le_mul]; intro a _ b _
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, x_star, ← sub_smul, norm_smul, he₀_norm,
        mul_one, Real.norm_eq_abs, show 1 + a - (1 + b) = a - b by ring, le_rfl]),
    Eventually.of_forall (fun s ↦ (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).smul_const
      e₀).congr_deriv (by simp [ltvField_apply, A, B]))⟩

private lemma isotropicIntegrator_frs_geom_fin2 :
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) := 0; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x_e : EuclideanSpace ℝ (Fin 2) := 0; let X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T : ℝ := 1; let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ ((1 : ℝ) + s) ^ 2 • 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((1 : ℝ) + s) • e₀
    x_star 0 ∈ frontier (ellipsoidSet x_e X_e) ∧
      (∀ s ∈ Icc 0 T, ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - 0) = e₀) ∧
      (∀ s ∈ Icc 0 T,
        CFC.sqrt ((CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹) =
          (1 + s)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ u ∈ ellipsoidSet p P, ⟪e₀, u⟫_ℝ ≤ 1) := by
  dsimp only
  set B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  set p : EuclideanSpace ℝ (Fin 2) := 0; set P : Matrix (Fin 2) (Fin 2) ℝ := 1
  set x_e : EuclideanSpace ℝ (Fin 2) := 0; set X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
  set T : ℝ := 1; set Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ ((1 : ℝ) + s) ^ 2 • 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((1 : ℝ) + s) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frontier_ellipsoidSet_eq x_e Matrix.PosDef.one, mem_ofPred_eq, ellipsoidQuad_apply]
    dsimp only [x_star, x_e, X_e]
    rw [sub_zero, inv_one, toEuclideanLin_one_fin2, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, norm_smul, he₀_norm]
    norm_num
  · intro s hs
    rw [cfcSqrt_inv_sq_smul_one_fin2 (c := 1 + s) (by linarith [hs.1]), sub_zero,
      map_smul, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, toEuclideanLin_one_fin2,
      LinearMap.id_apply, smul_smul, mul_inv_cancel₀ (by linarith [hs.1] : 1 + s ≠ 0), one_smul]
  · intro s hs
    have hQ_pd : (Q s).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos (by linarith [hs.1]))
    dsimp only [B, P, Q]
    rw [← qStarOp_apply (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 s ((1 + s) ^ 2 • 1),
      qStarOp_id_posDef_fin2 hQ_pd s, ← hQ_pd.posSemidef.inv_sqrt,
      cfcSqrt_inv_sq_smul_one_fin2 (c := 1 + s) (by linarith [hs.1])]
  · intro u hu
    rw [mem_ellipsoidSet_iff] at hu
    simp only [p, P, sub_zero, inv_one, toEuclideanLin_one_fin2, LinearMap.id_apply,
      real_inner_self_eq_norm_sq] at hu
    have hcs : |⟪e₀, u⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm e₀ u).trans
      (by rw [he₀_norm, one_mul]; nlinarith [norm_nonneg u])
    exact (abs_le.mp hcs).2

/-- Unconditional `Fin 2` joint-hypothesis non-vacuity witness for **Remark 8**
(`IsUnderApproxIVP`, `underApprox_frs_ltv`, `mem_frontier_underApprox_and_frs_of_pmp`) on the 2D
isotropic integrator (`t = 0, T = 1`). -/
theorem isotropicIntegrator_tight_underApprox_frs_witness_fin2 :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) := 0; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x_e : EuclideanSpace ℝ (Fin 2) := 0; let X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
    let t : ℝ := 0; let T : ℝ := 1; let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ ((1 : ℝ) + s) ^ 2 • 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((1 : ℝ) + s) • e₀
    let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    let w_hat : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
    let q_w : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ (CFC.sqrt (qStarOp B P s (Q s))).toEuclideanLin (w_hat s)
    IsUnderApproxIVP A B p P x_e X_e t T S q Q ∧
      ((⋃ _ : Fin 1, ellipsoidSet (q T) (Q T)) ⊆
        Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
          (ellipsoidSet x_e X_e)) ∧
      Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) t T u_star ∧
      AbsolutelyContinuousOnInterval x_star t T ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s) ∧
      x_star t ∈ frontier (ellipsoidSet x_e X_e) ∧
      (let lam := fun s ↦ (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s t).toEuclideanLin
          (-((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star t - x_e)));
        ∀ᵐ s ∂volume.restrict (Icc t T), ∀ u ∈ ellipsoidSet p P,
          ⟪-lam s, (B s).toEuclideanLin u⟫_ℝ ≤ ⟪-lam s, (B s).toEuclideanLin (u_star s)⟫_ℝ) ∧
      (∀ s ∈ Icc t T, q_w s ≠ 0) ∧
      (∀ s ∈ Icc t T,
        q_w s ≠ 0 → (‖w_hat s‖)⁻¹ • (S s).toEuclideanLin (w_hat s) = (‖q_w s‖)⁻¹ • q_w s) ∧
      x_star T ∈ frontier (ellipsoidSet (q T) (Q T)) ∩
        frontier (Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
          (ellipsoidSet x_e X_e)) := by
  intro A B p P x_e X_e t T S q Q e₀ x_star u_star w_hat q_w
  have hIVP : IsUnderApproxIVP A B p P x_e X_e t T S q Q := isUnderApproxIVP_isotropic_fin2
  have hSub : (⋃ _ : Fin 1, ellipsoidSet (q T) (Q T)) ⊆
      Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e) :=
    underApprox_frs_ltv (le_refl 0) zero_le_one continuousOn_const continuousOn_const
      Matrix.PosDef.one Matrix.PosDef.one (fun (_ : Fin 1) ↦ hIVP)
  obtain ⟨hu_adm, hx_ac, hx_deriv⟩ := isotropicIntegrator_frs_traj_fin2
  obtain ⟨hx_init, hw_hat, hQ_star, hu_le⟩ := isotropicIntegrator_frs_geom_fin2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  have hmax :
      (let lam := fun s ↦ (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s t).toEuclideanLin
          (-((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star t - x_e)));
        ∀ᵐ s ∂volume.restrict (Icc t T), ∀ u ∈ ellipsoidSet p P,
          ⟪-lam s, (B s).toEuclideanLin u⟫_ℝ ≤ ⟪-lam s, (B s).toEuclideanLin (u_star s)⟫_ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs u hu ↦ ?_
    have hprop : ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s t = 1 := by
      rw [show (fun τ ↦ -(A τ)ᵀ) = fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) by ext; simp [A]]
      exact ltvPropagator_zero_right_zero_fin2 hs
    have hlam : (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s t).toEuclideanLin
        (-((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star t - x_e))) = -((2 : ℝ) • e₀) := by
      rw [hprop]; simp [x_star, x_e, X_e, t, inv_one]
    dsimp only; rw [hlam, neg_neg]
    have hle := hu_le u hu
    simp only [B, toEuclideanLin_one_fin2, LinearMap.id_apply, u_star,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]
    linarith
  have hq_w : ∀ s ∈ Icc t T, q_w s = (1 + s)⁻¹ • e₀ := fun s hs ↦ by
    dsimp only [q_w, w_hat]
    rw [hw_hat s hs, qStarOp_apply, hQ_star s hs]; simp [map_smul]; rfl
  have hqw_ne : ∀ s ∈ Icc t T, q_w s ≠ 0 := fun s hs h0 ↦ by
    rw [hq_w s hs, smul_eq_zero] at h0
    rcases h0 with hinv | he
    · exact (inv_ne_zero (by linarith [hs.1])) hinv
    · exact absurd (congrArg norm he) (by rw [he₀_norm, norm_zero]; norm_num)
  have halign : ∀ s ∈ Icc t T,
      q_w s ≠ 0 → (‖w_hat s‖)⁻¹ • (S s).toEuclideanLin (w_hat s) = (‖q_w s‖)⁻¹ • q_w s := by
    intro s hs _
    have hw_s : w_hat s = e₀ := hw_hat s hs
    have hinv_pos : 0 < (1 + s)⁻¹ := inv_pos.mpr (by linarith [hs.1])
    rw [hw_s, hq_w s hs, he₀_norm, inv_one, one_smul, show S s = 1 from rfl,
      toEuclideanLin_one_fin2, LinearMap.id_apply, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg hinv_pos.le, smul_smul, inv_mul_cancel₀ hinv_pos.ne', one_smul]
  exact ⟨hIVP, hSub, hu_adm, hx_ac, hx_deriv, hx_init, hmax, hqw_ne, halign,
    mem_frontier_underApprox_and_frs_of_pmp (le_refl 0) zero_le_one continuousOn_const
      continuousOn_const Matrix.PosDef.one Matrix.PosDef.one hIVP hu_adm hx_ac hx_deriv hx_init
      hmax halign⟩

/-- Unconditional `Fin 2` joint-hypothesis non-vacuity witness for **Remark 8**
(`IsOverApproxIVP`, `frs_subset_overApprox_ltv`, `mem_frontier_overApprox_and_frs_of_boundary_sol`)
on the 2D isotropic integrator (`t = 0, T = 1`, `κ s = (1 + s)⁻¹`). -/
theorem isotropicIntegrator_tight_overApprox_frs_witness_fin2 :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) := 0; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x_e : EuclideanSpace ℝ (Fin 2) := 0; let X_e : Matrix (Fin 2) (Fin 2) ℝ := 1
    let t : ℝ := 0; let T : ℝ := 1; let κ : ℝ → ℝ := fun s ↦ ((1 : ℝ) + s)⁻¹
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ ((1 : ℝ) + s) ^ 2 • 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ((1 : ℝ) + s) • e₀
    let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    let w_hat : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
    let Q_star : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun s ↦ (CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹
    ContinuousOn κ (Icc t T) ∧ (∀ s ∈ Icc t T, 0 < κ s) ∧
      IsOverApproxIVP A B p P x_e X_e t T κ q Q ∧
      (Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
          (ellipsoidSet x_e X_e) ⊆
        ⋂ _ : Fin 1, ellipsoidSet (q T) (Q T)) ∧
      Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) t T u_star ∧
      AbsolutelyContinuousOnInterval x_star t T ∧
      (∀ᵐ s ∂volume.restrict (Icc t T),
        HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s) ∧
      x_star t ∈ frontier (ellipsoidSet x_e X_e) ∧
      (∀ s ∈ Icc t T, w_hat s ≠ 0) ∧
      (∀ s ∈ Icc t T, w_hat s ≠ 0 →
        κ s = ‖(CFC.sqrt (Q_star s)).toEuclideanLin (w_hat s)‖ / ‖w_hat s‖) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T), ∀ u ∈ ellipsoidSet p P,
        ⟪(B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s)), u⟫_ℝ ≤
          ⟪(B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s)),
            u_star s⟫_ℝ) ∧
      x_star T ∈
        frontier (ellipsoidSet (q T) (Q T)) ∩
          frontier (Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
            (ellipsoidSet x_e X_e)) := by
  intro A B p P x_e X_e t T κ q Q e₀ x_star u_star w_hat Q_star
  have hκ_pos : ∀ s ∈ Icc t T, 0 < κ s := fun _ hs ↦ inv_pos.mpr (by linarith [hs.1])
  have hκ_cont : ContinuousOn κ (Icc t T) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun _ hs ↦ by dsimp [t, T]; linarith [hs.1]
  have hIVP : IsOverApproxIVP A B p P x_e X_e t T κ q Q := isOverApproxIVP_isotropic_fin2
  have hSup : Dynamics.forwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
      (ellipsoidSet x_e X_e) ⊆ ⋂ _ : Fin 1, ellipsoidSet (q T) (Q T) :=
    frs_subset_overApprox_ltv (le_refl 0) zero_le_one continuousOn_const continuousOn_const
      Matrix.PosDef.one Matrix.PosDef.one (fun (_ : Fin 1) ↦ hκ_cont) (fun (_ : Fin 1) ↦ hκ_pos)
      (fun (_ : Fin 1) ↦ hIVP)
  obtain ⟨hu_adm, hx_ac, hx_deriv⟩ := isotropicIntegrator_frs_traj_fin2
  obtain ⟨hx_init, hw_hat, hQ_star, hu_le⟩ := isotropicIntegrator_frs_geom_fin2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  have hw_ne : ∀ s ∈ Icc t T, w_hat s ≠ 0 := fun s hs h0 ↦ by
    dsimp only [w_hat] at h0
    rw [hw_hat s hs] at h0
    exact absurd (congrArg norm h0) (by simp [EuclideanSpace.single])
  have hκ_eq : ∀ s ∈ Icc t T, w_hat s ≠ 0 →
      κ s = ‖(CFC.sqrt (Q_star s)).toEuclideanLin (w_hat s)‖ / ‖w_hat s‖ := by
    intro s hs _
    dsimp only [w_hat, Q_star]
    rw [hw_hat s hs, hQ_star s hs, map_smul, LinearMap.smul_apply, toEuclideanLin_one_fin2,
      LinearMap.id_apply, norm_smul, he₀_norm, mul_one, div_one,
      Real.norm_of_nonneg (hκ_pos s hs).le]
  have hu_max : ∀ᵐ s ∂volume.restrict (Icc t T), ∀ u ∈ ellipsoidSet p P,
      ⟪(B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s)), u⟫_ℝ ≤
        ⟪(B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s)), u_star s⟫_ℝ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs u hu ↦ ?_
    have hl_eq : (B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s)) =
        (1 + s)⁻¹ • e₀ := by
      dsimp only [w_hat]
      rw [hw_hat s hs, cfcSqrt_inv_sq_smul_one_fin2 (by linarith [hs.1])]
      simp [B]; rfl
    rw [hl_eq]
    have hle := hu_le u hu
    have hκs : (0 : ℝ) < (1 + s)⁻¹ := hκ_pos s hs
    simp only [u_star, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]
    linarith [mul_le_mul_of_nonneg_left hle hκs.le]
  exact ⟨hκ_cont, hκ_pos, hIVP, hSup, hu_adm, hx_ac, hx_deriv, hx_init, hw_ne, hκ_eq, hu_max,
    mem_frontier_overApprox_and_frs_of_boundary_sol (le_refl 0) zero_le_one continuousOn_const
      continuousOn_const Matrix.PosDef.one Matrix.PosDef.one hκ_cont hκ_pos hIVP hu_adm hx_ac
      hx_deriv hx_init hκ_eq hu_max⟩

end Papers.arxiv_2401_06352
