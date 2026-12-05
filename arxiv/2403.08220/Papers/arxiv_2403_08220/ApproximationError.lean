module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianghao Cao, Thomas O'Leary-Roseberry,
   Omar Ghattas, "Derivative-informed neural operator acceleration of geometric MCMC for
   infinite-dimensional Bayesian inverse problems", arXiv:2403.08220v2,
   https://arxiv.org/abs/2403.08220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08220.SubspacePoincare

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.OperatorIdeal.Family.Carrier

/-!
# Neural Operator Approximation Error Bounds and Ky Fan Trace Maximality

Formalization of the complementary-projection trace splitting, infinite-dimensional Ky Fan
trace maximality, Proposition 7 (`prop:dis_error`), and repaired Proposition 8
(`prop:kle_error`) from Section 4.5 (`subsec:error`) and Appendix C (`app:proof_error`) of Cao,
O'Leary-Roseberry, and Ghattas (`arXiv:2403.08220v2`), re-exporting `SubspacePoincare` and
`SubspaceApproximation`:
1. Complementary-projection trace splitting (`operatorTrace_one_sub_paramProjCM_comp`).
2. Infinite-dimensional Ky Fan trace maximality, operator-norm trace perturbation bound, and
   spectral trace/tail identities (`sum_inner_le_sum_top_eigenvalues`,
   `abs_sum_inner_sub_le_opNorm`, `operatorTrace_eq_tsum_eigenvalues`,
   `operatorTrace_sub_sum_range_eigenvalues`).
3. Proposition 7 (`dis_l2_approximation_error`, `prop:dis_error`) and repaired Proposition 8
   (`norm_stochDeriv_le_lipschitz`, `kle_l2_approximation_error`, `dis_tail_le_kle_tail`,
   `prop:kle_error`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProduct NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2403_08220

section LocalHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def cfcSqrtCLM'' (T : E →L[ℝ] E) : E →L[ℝ] E := CFC.sqrt T

private lemma isPositive_cfcSqrtCLM'' (T : E →L[ℝ] E) : (cfcSqrtCLM'' T).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)

private lemma cfcSqrtCLM''_comp_self {T : E →L[ℝ] E} (hT : T.IsPositive) :
    cfcSqrtCLM'' T ∘L cfcSqrtCLM'' T = T := by
  rw [cfcSqrtCLM'', ← ContinuousLinearMap.mul_def]
  exact CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)

variable {d_y : ℕ}
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

private lemma norm_cfcSqrtCLM''_eq_obsWeightedNorm {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (y : Y_obs) :
    ‖cfcSqrtCLM'' C_n_inv y‖ = obsWeightedNorm C_n_inv y := by
  have hsq : ‖cfcSqrtCLM'' C_n_inv y‖ ^ 2 = obsWeightedNormSq C_n_inv y := by
    rw [← real_inner_self_eq_norm_sq, (isPositive_cfcSqrtCLM'' C_n_inv).inner_left_eq_inner_right,
      ← ContinuousLinearMap.comp_apply, cfcSqrtCLM''_comp_self hCn, obsWeightedNormSq_apply]
  rw [obsWeightedNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

end LocalHelpers

section TraceSplitting

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- Trace splitting identity for the complementary orthogonal projection `1 - paramProjCM ψ`:
`Tr((1 - P_ψ) H_A (1 - P_ψ)) = Tr(H_A) - ∑ i, ⟪ψ i, H_A (ψ i)⟫`. -/
theorem operatorTrace_one_sub_paramProjCM_comp {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ)
    {H_A : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr}
    (hH_tc : H_A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (CMParamSpace C_pr) (CMParamSpace C_pr)).finiteSubmodule) :
    ((1 - paramProjCM ψ) ∘L H_A ∘L (1 - paramProjCM ψ)).operatorTrace =
      H_A.operatorTrace - ∑ i : Fin r, ⟪ψ i, H_A (ψ i)⟫_ℝ := by
  set P_H := paramProjCM ψ
  set Q_H := (1 : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) - P_H
  have hQ_idem : Q_H ∘L Q_H = Q_H := by
    apply ContinuousLinearMap.ext; intro x
    have hP2 : P_H (P_H x) = P_H x := DFunLike.congr_fun (paramProjCM_comp_self hψ) x
    simp [Q_H, hP2]
  have hHQ_tc :=
    (TauCeti.OperatorIdealFamily.traceClass ℝ).comp_right_mem_finiteSubmodule hH_tc Q_H
  have hHP_tc :=
    (TauCeti.OperatorIdealFamily.traceClass ℝ).comp_right_mem_finiteSubmodule hH_tc P_H
  have hcomm : (Q_H ∘L H_A ∘L Q_H).operatorTrace = (H_A ∘L Q_H).operatorTrace := by
    rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hHQ_tc Q_H,
      ContinuousLinearMap.comp_assoc, hQ_idem]
  have hsub : (H_A ∘L Q_H).operatorTrace = H_A.operatorTrace - (H_A ∘L P_H).operatorTrace := by
    rw [show H_A ∘L Q_H = H_A - H_A ∘L P_H by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]]
    exact ContinuousLinearMap.operatorTrace_sub
      (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hH_tc _)
      (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hHP_tc _)
  have hHP_sum : H_A ∘L P_H = ∑ i : Fin r, InnerProductSpace.rankOne ℝ (H_A (ψ i)) (ψ i) := by
    apply ContinuousLinearMap.ext; intro x
    simp [P_H, InnerProductSpace.rankOne_apply, map_sum, map_smul]
  have htr_P : (H_A ∘L P_H).operatorTrace = ∑ i : Fin r, ⟪ψ i, H_A (ψ i)⟫_ℝ := by
    rw [hHP_sum, ContinuousLinearMap.operatorTrace_finset_sum fun i _ ↦
      ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (ContinuousLinearMap.rankOne_mem_traceClass (H_A (ψ i)) (ψ i)) _]
    exact Finset.sum_congr rfl fun i _ ↦ ContinuousLinearMap.operatorTrace_rankOne (H_A (ψ i)) (ψ i)
  rw [hcomm, hsub, htr_P]

end TraceSplitting

section KyFanMaximality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Infinite-dimensional Ky Fan / Courant–Fischer trace maximality (`appendix.tex:95-98`)**:
for any bounded operator `T` diagonalized in a Hilbert basis `b : HilbertBasis ℕ ℝ H` with
antitone eigenvalues `lam : ℕ → ℝ`, the trace of `T` on any orthonormal `r`-frame `u` is bounded
above by the sum of the `r` largest eigenvalues. -/
theorem sum_inner_le_sum_top_eigenvalues (T : H →L[ℝ] H)
    (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hAnti : Antitone lam)
    (hEig : ∀ j : ℕ, T (b j) = lam j • b j) {r : ℕ} {u : Fin r → H} (hu : Orthonormal ℝ u) :
    ∑ i : Fin r, ⟪u i, T (u i)⟫_ℝ ≤ ∑ j ∈ Finset.range r, lam j := by
  have hrepr (x : H) : HasSum (fun j : ℕ ↦ ⟪b j, x⟫_ℝ • b j) x := by
    simpa only [b.repr_apply_apply] using b.hasSum_repr x
  have hquad (x : H) : HasSum (fun j : ℕ ↦ lam j * ⟪b j, x⟫_ℝ ^ 2) ⟪x, T x⟫_ℝ :=
    ((((hrepr x).mapL T).congr_fun fun j ↦ by rw [map_smul, hEig j]).mapL
      (innerSL ℝ x)).congr_fun fun j ↦ by
        rw [innerSL_apply_apply, inner_smul_right, inner_smul_right, real_inner_comm x (b j)]; ring
  let a : ℕ → ℝ := fun j ↦ ∑ i : Fin r, ⟪b j, u i⟫_ℝ ^ 2
  let c : ℕ → ℝ := fun j ↦ if j < r then (1 : ℝ) else 0
  have ha_hasSum : HasSum a (r : ℝ) := by
    have hi (i : Fin r) : HasSum (fun j : ℕ ↦ ⟪b j, u i⟫_ℝ ^ 2) (1 : ℝ) := by
      have h1 := ((hrepr (u i)).mapL (innerSL ℝ (u i))).congr_fun fun j ↦ by
        rw [innerSL_apply_apply, inner_smul_right, real_inner_comm (b j) (u i), ← sq]
      rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq, hu.1 i, one_pow] at h1
    simpa [a] using hasSum_sum (s := (Finset.univ : Finset (Fin r))) fun i _ ↦ hi i
  have hc_hasSum : HasSum c (r : ℝ) := by
    have h : HasSum c (∑ j ∈ Finset.range r, c j) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by simp [c, Finset.mem_range.not.mp hj]
    rwa [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ))
      (fun j hj ↦ by simp [c, Finset.mem_range.mp hj]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hlam_a : HasSum (fun j : ℕ ↦ lam j * a j) (∑ i : Fin r, ⟪u i, T (u i)⟫_ℝ) :=
    (hasSum_sum (s := (Finset.univ : Finset (Fin r))) fun i _ ↦ hquad (u i)).congr_fun
      fun j ↦ by dsimp only [a]; rw [Finset.mul_sum]
  have hlam_c : HasSum (fun j : ℕ ↦ lam j * c j) (∑ j ∈ Finset.range r, lam j) := by
    have h : HasSum (fun j ↦ lam j * c j) (∑ j ∈ Finset.range r, lam j * c j) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by simp [c, Finset.mem_range.not.mp hj]
    rwa [Finset.sum_congr rfl (g := lam) fun j hj ↦ by simp [c, Finset.mem_range.mp hj]] at h
  have ha_le_one (j : ℕ) : a j ≤ 1 := by
    have hb := hu.sum_inner_products_le (s := Finset.univ) (b j)
    rw [b.orthonormal.1 j, one_pow] at hb
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]).trans_le hb
  have hpt (j : ℕ) : lam j * (a j - c j) ≤ lam r * (a j - c j) := by
    by_cases hj : j < r
    · have h1 := hAnti hj.le
      have h2 : a j - c j ≤ 0 := by simp [c, hj]; linarith [ha_le_one j]
      nlinarith
    · have h1 := hAnti (Nat.le_of_not_lt hj)
      have h2 : 0 ≤ a j - c j := by
        simp only [c, hj, ↓reduceIte, sub_zero]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
  have hle := hasSum_le hpt ((hlam_a.sub hlam_c).congr_fun fun j ↦ by ring)
    (by simpa [sub_self] using (ha_hasSum.sub hc_hasSum).mul_left (lam r))
  linarith

/-- Operator-norm bound on the trace perturbation over any orthonormal `r`-frame
(`appendix.tex:101`). -/
theorem abs_sum_inner_sub_le_opNorm (B : H →L[ℝ] H) {r : ℕ} {u : Fin r → H}
    (hu : Orthonormal ℝ u) :
    |∑ i : Fin r, ⟪u i, B (u i)⟫_ℝ| ≤ (r : ℝ) * ‖B‖ := by
  calc |∑ i : Fin r, ⟪u i, B (u i)⟫_ℝ|
      ≤ ∑ i : Fin r, |⟪u i, B (u i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r, ‖B‖ := Finset.sum_le_sum fun i _ ↦ by
        calc |⟪u i, B (u i)⟫_ℝ| ≤ ‖u i‖ * ‖B (u i)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u i‖ * (‖B‖ * ‖u i‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
          _ = ‖B‖ := by rw [hu.1 i]; ring
    _ = (r : ℝ) * ‖B‖ := by simp

private lemma eq_hilbertBasisDiagCLM_of_eig (T : H →L[ℝ] H)
    (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hMem : Memℓp lam ∞)
    (hEig : ∀ j : ℕ, T (b j) = lam j • b j) :
    T = ProbabilityTheory.hilbertBasisDiagCLM b lam := by
  apply ContinuousLinearMap.ext; intro x
  have hx : HasSum (fun j ↦ ⟪b j, x⟫_ℝ • b j) x := by
    simpa only [b.repr_apply_apply] using b.hasSum_repr x
  exact (hx.mapL T).unique ((hx.mapL (ProbabilityTheory.hilbertBasisDiagCLM b lam)).congr_fun
    fun j ↦ by
      rw [map_smul, map_smul, hEig j, ProbabilityTheory.hilbertBasisDiagCLM_apply_basis b hMem j])

/-- Operator trace of a positive diagonalizable operator equals the series of its eigenvalues. -/
theorem operatorTrace_eq_tsum_eigenvalues [CompleteSpace H] (T : H →L[ℝ] H)
    (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hNonneg : ∀ j, 0 ≤ lam j) (hSum : Summable lam)
    (hEig : ∀ j : ℕ, T (b j) = lam j • b j) :
    T.operatorTrace = ∑' j : ℕ, lam j := by
  have hAbs : Summable fun j : ℕ ↦ |lam j| := hSum.congr fun j ↦ (abs_of_nonneg (hNonneg j)).symm
  have hMem : Memℓp lam ∞ := memℓp_infty_iff.mpr ⟨∑' j, |lam j|, by
    rintro _ ⟨j, rfl⟩
    simpa only [Real.norm_eq_abs] using hAbs.le_tsum j fun _ _ ↦ abs_nonneg _⟩
  rw [eq_hilbertBasisDiagCLM_of_eig T b hMem hEig]
  exact ProbabilityTheory.operatorTrace_hilbertBasisDiagCLM b hAbs

/-- Tail-eigenvalue identity `T.operatorTrace - ∑ j < r, lam j = ∑' j, lam (r + j)`. -/
theorem operatorTrace_sub_sum_range_eigenvalues [CompleteSpace H] (T : H →L[ℝ] H)
    (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hNonneg : ∀ j, 0 ≤ lam j) (hSum : Summable lam)
    (hEig : ∀ j : ℕ, T (b j) = lam j • b j) (r : ℕ) :
    T.operatorTrace - ∑ j ∈ Finset.range r, lam j = ∑' j : ℕ, lam (r + j) := by
  rw [operatorTrace_eq_tsum_eigenvalues T b hNonneg hSum hEig, ← hSum.sum_add_tsum_nat_add r,
    add_sub_cancel_left]
  simp_rw [Nat.add_comm r]

private lemma nonneg_eig_of_isPositive {T : H →L[ℝ] H} (hT : T.IsPositive)
    (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hEig : ∀ j : ℕ, T (b j) = lam j • b j) (j : ℕ) :
    0 ≤ lam j := by
  have h1 := hT.re_inner_nonneg_right (b j)
  rwa [RCLike.re_to_real, hEig j, inner_smul_right, real_inner_self_eq_norm_sq,
    b.orthonormal.1 j, one_pow, mul_one] at h1

private lemma summable_eig_of_mem_traceClass [CompleteSpace H] {T : H →L[ℝ] H}
    (htc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hEig : ∀ j : ℕ, T (b j) = lam j • b j) :
    Summable lam :=
  (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htc b).congr fun j ↦ by
    rw [hEig j, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]

private lemma sum_inner_eig_eq_sum_range (T : H →L[ℝ] H) (b : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hEig : ∀ j : ℕ, T (b j) = lam j • b j) (r : ℕ) :
    ∑ i : Fin r, ⟪b i.val, T (b i.val)⟫_ℝ = ∑ j ∈ Finset.range r, lam j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hEig i.val, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i.val,
      one_pow, mul_one]

end KyFanMaximality

/-! ### Monte Carlo Expected ppGNH Estimator (`eq:mc_ppgnh`) and DIS Operator (`eq:dis_gnh`) -/

section MonteCarloDIS

variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- Monte Carlo sample estimator `\widehat{\mathcal{H}}(\{m_j\}_{j=1}^{n_{\mathrm{DIS}}})` of
the expected prior-preconditioned Gauss–Newton Hessian (`eq:mc_ppgnh`, `sec_04.tex:131`). -/
def mcPPGNH {n_DIS : ℕ} (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (samples : Fin n_DIS → M) :
    CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr :=
  ((n_DIS : ℝ)⁻¹) • ∑ j : Fin n_DIS, ppGNH C_pr C_n_inv DG (samples j)

/-- Definitional unfolding of `mcPPGNH`. -/
theorem mcPPGNH_def {n_DIS : ℕ} (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (samples : Fin n_DIS → M) :
    mcPPGNH C_pr C_n_inv DG samples =
      ((n_DIS : ℝ)⁻¹) • ∑ j : Fin n_DIS, ppGNH C_pr C_n_inv DG (samples j) := by rfl

/-- `mcPPGNH` is positive whenever `C_n_inv` is positive. -/
theorem isPositive_mcPPGNH {n_DIS : ℕ} (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (samples : Fin n_DIS → M) :
    (mcPPGNH C_pr C_n_inv DG samples).IsPositive := by
  rw [mcPPGNH_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
  refine smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_ppGNH C_pr hCn DG (samples j))

/-- `mcPPGNH` is self-adjoint whenever `C_n_inv` is positive. -/
theorem isSelfAdjoint_mcPPGNH {n_DIS : ℕ} (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (samples : Fin n_DIS → M) :
    IsSelfAdjoint (mcPPGNH C_pr C_n_inv DG samples) :=
  (isPositive_mcPPGNH C_pr hCn DG samples).isSelfAdjoint

/-- Rank-`r` DIS spectral approximation `\widehat{\Psi_r} \widehat{\Lambda_r} \widehat{\Psi_r}^*`
of the expected ppGNH (`eq:dis_gnh`, `sec_04.tex:135`). -/
def disApproxPPGNH {r : ℕ} {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr) (lam : Fin r → ℝ) :
    CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr :=
  ∑ j : Fin r, lam j • ContinuousLinearMap.smulRight (innerSL ℝ (ψ j)) (ψ j)

/-- Definitional unfolding of `disApproxPPGNH`. -/
theorem disApproxPPGNH_def {r : ℕ} {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr)
    (lam : Fin r → ℝ) :
    disApproxPPGNH ψ lam =
      ∑ j : Fin r, lam j • ContinuousLinearMap.smulRight (innerSL ℝ (ψ j)) (ψ j) := by rfl

/-- Action of `disApproxPPGNH` on a Cameron–Martin vector `x`. -/
@[simp, grind =] theorem disApproxPPGNH_apply {r : ℕ} {C_pr : M →L[ℝ] M}
    (ψ : Fin r → CMParamSpace C_pr) (lam : Fin r → ℝ) (x : CMParamSpace C_pr) :
    disApproxPPGNH ψ lam x = ∑ j : Fin r, (lam j * ⟪ψ j, x⟫_ℝ) • ψ j := by
  rw [disApproxPPGNH_def, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- For an orthonormal reduced basis `ψ`, `disApproxPPGNH ψ lam` maps each `ψ k` to
`lam k • ψ k`. -/
theorem disApproxPPGNH_apply_basis {r : ℕ} {C_pr : M →L[ℝ] M} {ψ : Fin r → CMParamSpace C_pr}
    (hψ : Orthonormal ℝ ψ) (lam : Fin r → ℝ) (k : Fin r) :
    disApproxPPGNH ψ lam (ψ k) = lam k • ψ k := by
  rw [disApproxPPGNH_apply, Finset.sum_eq_single k]
  · rw [real_inner_self_eq_norm_sq, hψ.1 k, one_pow, mul_one]
  · intro j _ hjk; rw [hψ.2 hjk, mul_zero, zero_smul]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

end MonteCarloDIS

/-! ### Proposition 7 (`prop:dis_error`) and Proposition 8 (`prop:kle_error`) -/

section ApproximationPropositions

variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

private lemma l2PriorNorm_sub_rbDINO_le {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v)
    {G : M → Y_obs} (hG_lp : MemLp G 2 (priorMeasure C_pr))
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {fNN : EuclideanSpace ℝ (Fin r) → Y_obs} (hfNN : MemLp (fNN ∘ E_r) 2 (priorMeasure C_pr)) :
    let μ := priorMeasure C_pr
    let G_r := optimalReducedMap μ (reducedProj C_pr ψ E_r) G
    l2PriorNorm μ C_n_inv (fun m ↦ G m - rbDINO v fNN E_r m) ≤
      Real.sqrt (∫ z, ‖fNN z - obsBasisAdjoint C_n_inv v (G_r (paramDecoderM C_pr ψ z))‖ ^ 2
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r)))) +
      l2PriorNorm μ C_n_inv (fun m ↦ G m - G_r m) := by
  intro μ G_r
  have hGr_lp := optimalReducedMap_memLp hPos htc hψ hExt hG_lp
  have hrb_lp : MemLp (rbDINO v fNN E_r) 2 μ := by
    rw [rbDINO_def]; exact (obsBasisOp v).comp_memLp' hfNN
  have htri : l2PriorNorm μ C_n_inv (fun m ↦ G m - rbDINO v fNN E_r m) ≤
      l2PriorNorm μ C_n_inv (fun m ↦ G m - G_r m) +
        l2PriorNorm μ C_n_inv (fun m ↦ G_r m - rbDINO v fNN E_r m) := by
    rw [show (fun m ↦ G m - rbDINO v fNN E_r m) =
        fun m ↦ (G m - G_r m) + (G_r m - rbDINO v fNN E_r m) from funext fun _ ↦ by abel]
    exact l2PriorNorm_add_le hCn (hG_lp.sub hGr_lp) (hGr_lp.sub hrb_lp)
  have hnn : l2PriorNorm μ C_n_inv (fun m ↦ G_r m - rbDINO v fNN E_r m) =
      Real.sqrt (∫ z, ‖fNN z - obsBasisAdjoint C_n_inv v (G_r (paramDecoderM C_pr ψ z))‖ ^ 2
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r)))) := by
    rw [show (fun m ↦ G_r m - rbDINO v fNN E_r m) =
        fun m ↦ -(rbDINO v fNN E_r m - G_r m) from funext fun _ ↦ by abel,
      l2PriorNorm_neg, l2PriorNorm_def,
      nn_error_change_of_variables hPos htc hv hψ hExt hG_lp hfNN.aestronglyMeasurable]
  linarith

/-- **Proposition 7 (`prop:dis_error`, `sec_04.tex:230-241`)**: decomposed `L²_μ(M; Y)`
approximation error bound for a reduced-basis DINO surrogate built from the leading `r`
eigenvectors of a sample-estimated expected ppGNH `H_hat`. -/
theorem dis_l2_approximation_error {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv)
    {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v)
    {G : M → Y_obs} {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hG : MemGaussianH1 C_pr C_n_inv G DG)
    (H_hat : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr)
    (b_DIS : HilbertBasis ℕ ℝ (CMParamSpace C_pr)) {lam_DIS : ℕ → ℝ}
    (hDIS_eig : ∀ j : ℕ, expectedPPGNH (priorMeasure C_pr) C_pr C_n_inv DG (b_DIS j) =
      lam_DIS j • b_DIS j)
    (b_hat : HilbertBasis ℕ ℝ (CMParamSpace C_pr)) {lam_hat : ℕ → ℝ}
    (hhat_anti : Antitone lam_hat)
    (hhat_eig : ∀ j : ℕ, H_hat (b_hat j) = lam_hat j • b_hat j)
    {r : ℕ} {E_hat : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hExt : E_hat ∘L cmEmbedding C_pr = paramEncoderCM (fun j : Fin r ↦ b_hat j))
    {fNN : EuclideanSpace ℝ (Fin r) → Y_obs}
    (hfNN : MemLp (fNN ∘ E_hat) 2 (priorMeasure C_pr)) :
    let μ := priorMeasure C_pr
    let ψ_hat : Fin r → CMParamSpace C_pr := fun j ↦ b_hat j
    let G_r := optimalReducedMap μ (reducedProj C_pr ψ_hat E_hat) G
    l2PriorNorm μ C_n_inv (fun m ↦ G m - rbDINO v fNN E_hat m) ≤
      Real.sqrt (∫ z, ‖fNN z - obsBasisAdjoint C_n_inv v
          (G_r (paramDecoderM C_pr ψ_hat z))‖ ^ 2
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r)))) +
      Real.sqrt ((∑' j : ℕ, lam_DIS (r + j)) +
        2 * (r : ℝ) * ‖expectedPPGNH μ C_pr C_n_inv DG - H_hat‖) := by
  intro μ ψ_hat G_r
  set H_A := expectedPPGNH μ C_pr C_n_inv DG
  let ψ_DIS : Fin r → CMParamSpace C_pr := fun j ↦ b_DIS j
  have hψ_hat : Orthonormal ℝ ψ_hat := b_hat.orthonormal.comp (f := Fin.val) Fin.val_injective
  have hψ_DIS : Orthonormal ℝ ψ_DIS := b_DIS.orthonormal.comp (f := Fin.val) Fin.val_injective
  have hHA_tc := expectedPPGNH_mem_traceClass μ C_pr C_n_inv DG
  have htr_sub := operatorTrace_sub_sum_range_eigenvalues H_A b_DIS
    (nonneg_eig_of_isPositive (isPositive_expectedPPGNH μ C_pr C_n_inv DG) b_DIS hDIS_eig)
    (summable_eig_of_mem_traceClass hHA_tc b_DIS hDIS_eig) hDIS_eig r
  have hky : ∑ i : Fin r, ⟪ψ_DIS i, H_hat (ψ_DIS i)⟫_ℝ ≤
      ∑ i : Fin r, ⟪ψ_hat i, H_hat (ψ_hat i)⟫_ℝ := by
    rw [show ∑ i : Fin r, ⟪ψ_hat i, H_hat (ψ_hat i)⟫_ℝ = ∑ j ∈ Finset.range r, lam_hat j from
      sum_inner_eig_eq_sum_range H_hat b_hat hhat_eig r]
    exact sum_inner_le_sum_top_eigenvalues H_hat b_hat hhat_anti hhat_eig hψ_DIS
  have hpert (u : Fin r → CMParamSpace C_pr) (hu : Orthonormal ℝ u) :
      |(∑ i : Fin r, ⟪u i, H_A (u i)⟫_ℝ) - ∑ i : Fin r, ⟪u i, H_hat (u i)⟫_ℝ| ≤
        (r : ℝ) * ‖H_A - H_hat‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ by
      rw [← inner_sub_right, ← sub_apply]]
    exact abs_sum_inner_sub_le_opNorm (H_A - H_hat) hu
  have hp1 := (abs_le.mp (hpert ψ_hat hψ_hat)).1
  have hp2 := (abs_le.mp (hpert ψ_DIS hψ_DIS)).2
  have hDIS_eq := sum_inner_eig_eq_sum_range H_A b_DIS hDIS_eig r
  have htrunc_sq : l2PriorNormSq μ C_n_inv (fun m ↦ G m - G_r m) ≤
      (∑' j : ℕ, lam_DIS (r + j)) + 2 * (r : ℝ) * ‖H_A - H_hat‖ := by
    calc l2PriorNormSq μ C_n_inv (fun m ↦ G m - G_r m)
        ≤ ((1 - paramProjCM ψ_hat) ∘L H_A ∘L (1 - paramProjCM ψ_hat)).operatorTrace :=
          optimalReducedMap_l2_le_trace_compl hPos htc hCn hInv hG hψ_hat hExt
      _ = H_A.operatorTrace - ∑ i : Fin r, ⟪ψ_hat i, H_A (ψ_hat i)⟫_ℝ :=
          operatorTrace_one_sub_paramProjCM_comp hψ_hat hHA_tc
      _ ≤ H_A.operatorTrace - (∑ j ∈ Finset.range r, lam_DIS j) +
            2 * (r : ℝ) * ‖H_A - H_hat‖ := by linarith
      _ = (∑' j : ℕ, lam_DIS (r + j)) + 2 * (r : ℝ) * ‖H_A - H_hat‖ := by rw [htr_sub]
  exact (l2PriorNorm_sub_rbDINO_le hPos htc hCn hv (hG.memLp_val hCn hInv) hψ_hat hExt hfNN).trans
    (add_le_add le_rfl (by rw [l2PriorNorm_def]; exact Real.sqrt_le_sqrt htrunc_sq))

omit [SecondCountableTopology M] [BorelSpace M] in
/-- **Lipschitz bound on the stochastic Gâteaux derivative (`appendix.tex:120`, repaired with
`‖cmEmbedding C_pr δm‖`)**: if `G` is `c_G`-Lipschitz from `(M, ‖·‖)` to `(Y_obs, ‖·‖_{C_n⁻¹})`,
then for every `δm : CMParamSpace C_pr`, `‖DG(m) δm‖_{C_n⁻¹} ≤ c_G ‖cmEmbedding C_pr δm‖` a.e. -/
theorem norm_stochDeriv_le_lipschitz {μ : Measure M} {C_pr : M →L[ℝ] M}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {G : M → Y_obs} {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hSD : HasStochasticDeriv μ C_pr C_n_inv G DG)
    {c_G : ℝ} (hLip : ∀ m₁ m₂ : M, obsWeightedNorm C_n_inv (G m₁ - G m₂) ≤ c_G * ‖m₁ - m₂‖)
    (δm : CMParamSpace C_pr) :
    ∀ᵐ m ∂μ, obsWeightedNorm C_n_inv (DG m δm) ≤ c_G * ‖cmEmbedding C_pr δm‖ := by
  filter_upwards [hSD δm] with m hm
  have hseq : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k ↦ by rw [one_div],
       Eventually.of_forall fun k ↦ ne_of_gt (by positivity)⟩
  have hbound (k : ℕ) :
      obsWeightedNorm C_n_inv (DG m δm) ≤
        obsWeightedNorm C_n_inv
          ((((k : ℝ) + 1)⁻¹)⁻¹ •
            (G (m + ((k : ℝ) + 1)⁻¹ • cmEmbedding C_pr δm) - G m) - DG m δm) +
        c_G * ‖cmEmbedding C_pr δm‖ := by
    set t : ℝ := ((k : ℝ) + 1)⁻¹
    have ht : 0 < t := by positivity
    let q : Y_obs := t⁻¹ • (G (m + t • cmEmbedding C_pr δm) - G m)
    have htri : obsWeightedNorm C_n_inv (DG m δm) ≤
        obsWeightedNorm C_n_inv (q - DG m δm) + obsWeightedNorm C_n_inv q := by
      simp_rw [← norm_cfcSqrtCLM''_eq_obsWeightedNorm hCn]
      have h1 := norm_add_le (cfcSqrtCLM'' C_n_inv (DG m δm - q)) (cfcSqrtCLM'' C_n_inv q)
      rwa [← map_add, sub_add_cancel, map_sub, norm_sub_rev, ← map_sub] at h1
    have hq_le : obsWeightedNorm C_n_inv q ≤ c_G * ‖cmEmbedding C_pr δm‖ := by
      rw [← norm_cfcSqrtCLM''_eq_obsWeightedNorm hCn, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht), norm_cfcSqrtCLM''_eq_obsWeightedNorm hCn]
      calc t⁻¹ * obsWeightedNorm C_n_inv (G (m + t • cmEmbedding C_pr δm) - G m)
          ≤ t⁻¹ * (c_G * ‖(m + t • cmEmbedding C_pr δm) - m‖) :=
            mul_le_mul_of_nonneg_left (hLip _ _) (inv_pos.mpr ht).le
        _ = c_G * ‖cmEmbedding C_pr δm‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
            field_simp [ht.ne']
    linarith
  exact ge_of_tendsto'
    (by simpa using (hm.comp hseq).add_const (c_G * ‖cmEmbedding C_pr δm‖)) hbound

private def kleHilbertBasis {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) (η : HilbertBasis ℕ ℝ M)
    {lam_KLE : ℕ → ℝ} (hKLE_pos : ∀ j, 0 < lam_KLE j)
    (hKLE_eig : ∀ j, C_pr (η j) = lam_KLE j • η j) :
    HilbertBasis ℕ ℝ (CMParamSpace C_pr) := by
  let ψ : ℕ → CMParamSpace C_pr := fun j ↦ (√(lam_KLE j))⁻¹ • C_pr.energyEmbedding (η j)
  have horth : Orthonormal ℝ ψ := by
    rw [orthonormal_iff_ite]; intro i j
    dsimp only [ψ]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, C_pr.inner_energyEmbedding hC,
      hKLE_eig j, inner_smul_right]
    by_cases hij : i = j
    · subst hij
      simp only [real_inner_self_eq_norm_sq, η.orthonormal.1 i, one_pow, mul_one, ↓reduceIte]
      have hs : √(lam_KLE i) ≠ 0 := (Real.sqrt_pos.mpr (hKLE_pos i)).ne'
      field_simp [hs]; exact (Real.sq_sqrt (hKLE_pos i).le).symm
    · simp [hij, η.orthonormal.2 hij]
  have hspan : ⊤ ≤ (Submodule.span ℝ (Set.range ψ)).topologicalClosure := by
    rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro h hh
    have hη (j : ℕ) : ⟪η j, cmEmbedding C_pr h⟫_ℝ = 0 := by
      have h0 : ⟪ψ j, h⟫_ℝ = 0 :=
        hh (ψ j) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩))
      rw [inner_smul_left, RCLike.conj_to_real] at h0
      have h1 := (mul_eq_zero.mp h0).resolve_left
        (inv_ne_zero (Real.sqrt_pos.mpr (hKLE_pos j)).ne')
      rw [real_inner_comm, inner_cmEmbedding_energyEmbedding C_pr h (η j), real_inner_comm]
      exact h1
    have hcm0 : cmEmbedding C_pr h = 0 := by
      apply η.repr.injective; ext j; simp [η.repr_apply_apply, hη j]
    exact cmEmbedding_injective C_pr (hcm0.trans (map_zero _).symm)
  exact HilbertBasis.mk horth hspan

private lemma trace_compl_kle_le {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv)
    {G : M → Y_obs} {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hG : MemGaussianH1 C_pr C_n_inv G DG)
    {c_G : ℝ} (hLip : ∀ m₁ m₂ : M, obsWeightedNorm C_n_inv (G m₁ - G m₂) ≤ c_G * ‖m₁ - m₂‖)
    (η : HilbertBasis ℕ ℝ M) {lam_KLE : ℕ → ℝ} (hKLE_pos : ∀ j, 0 < lam_KLE j)
    (hKLE_eig : ∀ j, C_pr (η j) = lam_KLE j • η j) (r : ℕ) :
    let ψ_KLE := kleCMBasis C_pr (fun j : Fin r ↦ lam_KLE j) (fun j : Fin r ↦ η j)
    let H_A := expectedPPGNH (priorMeasure C_pr) C_pr C_n_inv DG
    ((1 - paramProjCM ψ_KLE) ∘L H_A ∘L (1 - paramProjCM ψ_KLE)).operatorTrace ≤
      c_G ^ 2 * ∑' j : ℕ, lam_KLE (r + j) := by
  intro ψ_KLE H_A
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  set μ := priorMeasure C_pr
  let b := kleHilbertBasis hC η hKLE_pos hKLE_eig
  have hb_apply (j : ℕ) : b j = (√(lam_KLE j))⁻¹ • C_pr.energyEmbedding (η j) := by
    simp [b, kleHilbertBasis]
  have hb_emb (j : ℕ) : cmEmbedding C_pr (b j) = √(lam_KLE j) • η j := by
    rw [hb_apply j, map_smul, cmEmbedding_energyEmbedding hC, hKLE_eig j, smul_smul]
    congr 1
    have hs : √(lam_KLE j) ≠ 0 := (Real.sqrt_pos.mpr (hKLE_pos j)).ne'
    field_simp [hs]; exact (Real.sq_sqrt (hKLE_pos j).le).symm
  have hdiag_le (j : ℕ) : ⟪b j, H_A (b j)⟫_ℝ ≤ c_G ^ 2 * lam_KLE j := by
    rw [real_inner_comm, inner_expectedPPGNH_eq_integral μ C_pr hCn
      (hG.integrable_obsHSNormSq hCn hInv) (hG.integrable_obsWeightedInner_deriv hCn hInv)]
    have hnorm_emb : ‖cmEmbedding C_pr (b j)‖ = √(lam_KLE j) := by
      rw [hb_emb j, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hKLE_pos j)),
        η.orthonormal.1 j, mul_one]
    have hle_ae : ∀ᵐ m ∂μ, obsWeightedInner C_n_inv (DG m (b j)) (DG m (b j)) ≤
        c_G ^ 2 * lam_KLE j := by
      filter_upwards [norm_stochDeriv_le_lipschitz hCn hG.hasStochDeriv hLip (b j)] with m hm
      rw [hnorm_emb] at hm
      rw [← obsWeightedNormSq_def, ← sq_obsWeightedNorm hCn]
      have hsq := pow_le_pow_left₀ (obsWeightedNorm_nonneg _ _) hm 2
      rwa [mul_pow, Real.sq_sqrt (hKLE_pos j).le] at hsq
    exact (integral_mono_ae (hG.integrable_obsWeightedInner_deriv hCn hInv (b j) (b j))
      (integrable_const _) hle_ae).trans_eq (by simp)
  have hψ_orth : Orthonormal ℝ ψ_KLE :=
    orthonormal_kleCMBasis hC (η.orthonormal.comp (f := Fin.val) Fin.val_injective)
      (fun j ↦ hKLE_pos j.val) (fun j ↦ hKLE_eig j.val)
  have hHA_tc := expectedPPGNH_mem_traceClass μ C_pr C_n_inv DG
  have hKLE_sum := summable_eig_of_mem_traceClass htc η hKLE_eig
  have hHA_sum := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hHA_tc b
  have hsum_r : ∑ i : Fin r, ⟪ψ_KLE i, H_A (ψ_KLE i)⟫_ℝ =
      ∑ j ∈ Finset.range r, ⟪b j, H_A (b j)⟫_ℝ := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have heq : ψ_KLE i = b i.val := by dsimp only [ψ_KLE]; rw [kleCMBasis_def, hb_apply i.val]
      rw [heq]
  rw [operatorTrace_one_sub_paramProjCM_comp hψ_orth hHA_tc,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hHA_tc b, hsum_r,
    ← hHA_sum.sum_add_tsum_nat_add r, add_sub_cancel_left, ← tsum_mul_left]
  simp_rw [Nat.add_comm _ r]
  exact (hHA_sum.comp_injective (add_right_injective r)).tsum_le_tsum (fun j ↦ hdiag_le (r + j))
    ((hKLE_sum.comp_injective (add_right_injective r)).mul_left (c_G ^ 2))

/-- **Proposition 8, part 1 (`prop:kle_error`, `sec_04.tex:243-256`, repaired)**: decomposed
`L²_μ(M; Y)` approximation error bound for a KLE reduced-basis DINO surrogate with the sharp
prior eigenvalue tail `∑' j, lam_KLE (r + j)`. -/
theorem kle_l2_approximation_error {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv)
    {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v)
    {G : M → Y_obs} {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hG : MemGaussianH1 C_pr C_n_inv G DG)
    {c_G : ℝ} (hcG : 0 ≤ c_G)
    (hLip : ∀ m₁ m₂ : M, obsWeightedNorm C_n_inv (G m₁ - G m₂) ≤ c_G * ‖m₁ - m₂‖)
    (η : HilbertBasis ℕ ℝ M) {lam_KLE : ℕ → ℝ} (hKLE_pos : ∀ j, 0 < lam_KLE j)
    (hKLE_eig : ∀ j, C_pr (η j) = lam_KLE j • η j) {r : ℕ}
    {fNN : EuclideanSpace ℝ (Fin r) → Y_obs}
    (hfNN : MemLp (fNN ∘ kleEncoderM (fun j : Fin r ↦ lam_KLE j) (fun j : Fin r ↦ η j)) 2
      (priorMeasure C_pr)) :
    let μ := priorMeasure C_pr
    let ψ_KLE := kleCMBasis C_pr (fun j : Fin r ↦ lam_KLE j) (fun j : Fin r ↦ η j)
    let E_KLE := kleEncoderM (fun j : Fin r ↦ lam_KLE j) (fun j : Fin r ↦ η j)
    let G_r := optimalReducedMap μ (reducedProj C_pr ψ_KLE E_KLE) G
    l2PriorNorm μ C_n_inv (fun m ↦ G m - rbDINO v fNN E_KLE m) ≤
      Real.sqrt (∫ z, ‖fNN z - obsBasisAdjoint C_n_inv v
          (G_r (paramDecoderM C_pr ψ_KLE z))‖ ^ 2
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r)))) +
      c_G * Real.sqrt (∑' j : ℕ, lam_KLE (r + j)) := by
  intro μ ψ_KLE E_KLE G_r
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  have hψ : Orthonormal ℝ ψ_KLE :=
    orthonormal_kleCMBasis hC (η.orthonormal.comp (f := Fin.val) Fin.val_injective)
      (fun j ↦ hKLE_pos j.val) (fun j ↦ hKLE_eig j.val)
  have hExt : E_KLE ∘L cmEmbedding C_pr = paramEncoderCM ψ_KLE :=
    kleEncoderM_comp_cmEmbedding C_pr _ _
  have htrunc : l2PriorNorm μ C_n_inv (fun m ↦ G m - G_r m) ≤
      c_G * Real.sqrt (∑' j : ℕ, lam_KLE (r + j)) := by
    rw [l2PriorNorm_def]
    have hsq := (optimalReducedMap_l2_le_trace_compl hPos htc hCn hInv hG hψ hExt).trans
      (trace_compl_kle_le hPos htc hCn hInv hG hLip η hKLE_pos hKLE_eig r)
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg c_G), Real.sqrt_sq hcG])
  exact (l2PriorNorm_sub_rbDINO_le hPos htc hCn hv (hG.memLp_val hCn hInv) hψ hExt hfNN).trans
    (add_le_add le_rfl htrunc)

/-- **Proposition 8, part 2 (`prop:kle_error`, `sec_04.tex:258`, repaired)**: the DIS tail
eigenvalue sum is bounded above by `c_G ^ 2` times the KLE prior eigenvalue tail. -/
theorem dis_tail_le_kle_tail {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv)
    {G : M → Y_obs} {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hG : MemGaussianH1 C_pr C_n_inv G DG)
    {c_G : ℝ} (hLip : ∀ m₁ m₂ : M, obsWeightedNorm C_n_inv (G m₁ - G m₂) ≤ c_G * ‖m₁ - m₂‖)
    (η : HilbertBasis ℕ ℝ M) {lam_KLE : ℕ → ℝ} (hKLE_pos : ∀ j, 0 < lam_KLE j)
    (hKLE_eig : ∀ j, C_pr (η j) = lam_KLE j • η j)
    (b_DIS : HilbertBasis ℕ ℝ (CMParamSpace C_pr)) {lam_DIS : ℕ → ℝ}
    (hDIS_anti : Antitone lam_DIS)
    (hDIS_eig : ∀ j : ℕ, expectedPPGNH (priorMeasure C_pr) C_pr C_n_inv DG (b_DIS j) =
      lam_DIS j • b_DIS j)
    (r : ℕ) :
    ∑' j : ℕ, lam_DIS (r + j) ≤ c_G ^ 2 * ∑' j : ℕ, lam_KLE (r + j) := by
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  set μ := priorMeasure C_pr
  set H_A := expectedPPGNH μ C_pr C_n_inv DG
  let ψ_KLE := kleCMBasis C_pr (fun j : Fin r ↦ lam_KLE j) (fun j : Fin r ↦ η j)
  have hψ_orth : Orthonormal ℝ ψ_KLE :=
    orthonormal_kleCMBasis hC (η.orthonormal.comp (f := Fin.val) Fin.val_injective)
      (fun j ↦ hKLE_pos j.val) (fun j ↦ hKLE_eig j.val)
  have hHA_tc := expectedPPGNH_mem_traceClass μ C_pr C_n_inv DG
  have hky := sum_inner_le_sum_top_eigenvalues H_A b_DIS hDIS_anti hDIS_eig hψ_orth
  calc ∑' j : ℕ, lam_DIS (r + j)
      = H_A.operatorTrace - ∑ j ∈ Finset.range r, lam_DIS j :=
        (operatorTrace_sub_sum_range_eigenvalues H_A b_DIS
          (nonneg_eig_of_isPositive (isPositive_expectedPPGNH μ C_pr C_n_inv DG) b_DIS hDIS_eig)
          (summable_eig_of_mem_traceClass hHA_tc b_DIS hDIS_eig) hDIS_eig r).symm
    _ ≤ H_A.operatorTrace - ∑ i : Fin r, ⟪ψ_KLE i, H_A (ψ_KLE i)⟫_ℝ := by linarith
    _ = ((1 - paramProjCM ψ_KLE) ∘L H_A ∘L (1 - paramProjCM ψ_KLE)).operatorTrace :=
        (operatorTrace_one_sub_paramProjCM_comp hψ_orth hHA_tc).symm
    _ ≤ c_G ^ 2 * ∑' j : ℕ, lam_KLE (r + j) :=
        trace_compl_kle_le hPos htc hCn hInv hG hLip η hKLE_pos hKLE_eig r

end ApproximationPropositions

end Papers.arxiv_2403_08220

end
