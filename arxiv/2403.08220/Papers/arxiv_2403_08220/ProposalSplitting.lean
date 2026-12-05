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

public import Papers.arxiv_2403_08220.SurrogateGeometry

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.OperatorIdeal.Family.Carrier

/-!
# Surrogate Covariance Factorization and Proposal Splitting

Formalization of Section 5.3 and Appendix D (`prop:splitting`) of Cao, O'Leary-Roseberry, and
Ghattas (`arXiv:2403.08220v2`):
1. Surrogate covariance square-root transformation `surrogateCovFactor`, adjoint and intertwining
   identities, exact factorization `surrogateCovFactor_cov_adjoint`, positivity and
   self-adjointness of `surrogateLocalPostCov`.
2. Reduced-space proposal map `surrogateReducedProposalMap`, its Gaussian law
   `map_surrogateReducedProposalMap_stdGaussian`, and Proposition 11
   (`surrogate_mmala_proposal_splitting_of_abs_le_one`, `surrogate_mmala_proposal_splitting`).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped InnerProduct Real RealInnerProductSpace

namespace Papers.arxiv_2403_08220

private lemma clm_one_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    (1 : F →L[ℝ] F) ∘L T = T := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

private lemma clm_comp_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    T ∘L (1 : E →L[ℝ] E) = T := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

private lemma isSelfAdjoint_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : 0 ≤ T) :
    IsSelfAdjoint T := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext x; refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSymmetric y x

/-! ### Covariance Factor and Proposition 11 (Proposal Splitting) -/

section ProposalSplitting
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
variable {r : ℕ}
local notation "R_r" => EuclideanSpace ℝ (Fin r)

/-- Repaired covariance square-root transformation operator (`appendix.tex:170`, exponent `-1/2`):
`\widetilde{\mathcal{T}} = I_M + \widetilde{\Psi_r} diag((√(d_j + 1))⁻¹ - 1)`
`\widetilde{\Psi_r}^*`. -/
def surrogateCovFactor (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (E_r : M →L[ℝ] R_r) : M →L[ℝ] M :=
  1 + posDecoderM C_pr ψ P_r ∘L diagOp (fun j ↦ (√(d j + 1))⁻¹ - 1) ∘L posEncoderM E_r P_r

/-- Definitional unfolding of `surrogateCovFactor`. -/
theorem surrogateCovFactor_def (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (E_r : M →L[ℝ] R_r) :
    surrogateCovFactor C_pr ψ P_r d E_r =
      1 + posDecoderM C_pr ψ P_r ∘L diagOp (fun j ↦ (√(d j + 1))⁻¹ - 1) ∘L posEncoderM E_r P_r :=
  by rfl

/-- Pointwise evaluation of `surrogateCovFactor`. -/
@[simp, grind =] theorem surrogateCovFactor_apply (C_pr : M →L[ℝ] M)
    (ψ : Fin r → CMParamSpace C_pr) (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (E_r : M →L[ℝ] R_r)
    (x : M) :
    surrogateCovFactor C_pr ψ P_r d E_r x =
      x + posDecoderM C_pr ψ P_r
        (diagOp (fun j ↦ (√(d j + 1))⁻¹ - 1) (posEncoderM E_r P_r x)) := by rfl

/-- Explicit `M`-adjoint of `surrogateCovFactor` (`appendix.tex:178`, repaired exponent
`-1/2`). -/
theorem adjoint_surrogateCovFactor {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) :
    (surrogateCovFactor C_pr ψ P_r d E_r)† =
      1 + (posEncoderM E_r P_r)† ∘L diagOp (fun j ↦ (√(d j + 1))⁻¹ - 1) ∘L
        posEncoderM E_r P_r ∘L C_pr := by
  rw [surrogateCovFactor_def, map_add, ContinuousLinearMap.adjoint_one,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_diagOp,
    adjoint_posDecoderM hC hExt, ContinuousLinearMap.comp_assoc]

/-- Covariance intertwining `C_pr ∘L (surrogateCovFactor)† = surrogateCovFactor ∘L C_pr`. -/
theorem cov_comp_adjoint_surrogateCovFactor {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) :
    C_pr ∘L (surrogateCovFactor C_pr ψ P_r d E_r)† =
      surrogateCovFactor C_pr ψ P_r d E_r ∘L C_pr := by
  rw [adjoint_surrogateCovFactor hC hExt, ContinuousLinearMap.comp_add, clm_comp_one,
    ← ContinuousLinearMap.comp_assoc C_pr ((posEncoderM E_r P_r)†),
    cov_comp_adjoint_posEncoderM hC hExt, surrogateCovFactor_def, ContinuousLinearMap.add_comp,
    clm_one_comp]
  simp only [ContinuousLinearMap.comp_assoc]

/-- Covariance factorization `eq:posterior_trasnform` (`appendix.tex:174`):
`surrogateCovFactor ∘L C_pr ∘L (surrogateCovFactor)† = surrogateLocalPostCov`. -/
theorem surrogateCovFactor_cov_adjoint {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {P_r : R_r →L[ℝ] R_r} (hP : P_r† ∘L P_r = 1) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) :
    surrogateCovFactor C_pr ψ P_r d E_r ∘L C_pr ∘L (surrogateCovFactor C_pr ψ P_r d E_r)† =
      surrogateLocalPostCov C_pr ψ P_r d E_r := by
  rw [cov_comp_adjoint_surrogateCovFactor hC hExt, ← ContinuousLinearMap.comp_assoc]
  set A := posDecoderM C_pr ψ P_r
  set B := posEncoderM E_r P_r
  set c : Fin r → ℝ := fun j ↦ (√(d j + 1))⁻¹ - 1
  have hBA : B ∘L A = 1 := posEncoderM_comp_posDecoderM hψ hExt hP
  have hsq_diag : diagOp c + diagOp c + diagOp c ∘L diagOp c =
      -diagOp (fun j ↦ d j / (d j + 1)) := by
    rw [diagOp_comp_diagOp, ← diagOp_add, ← diagOp_add]
    ext x j
    simp only [diagOp_apply_coord, neg_apply, WithLp.ofLp_neg, Pi.neg_apply]
    have hpos : 0 < d j + 1 := by linarith [hd j]
    have hsq : (√(d j + 1)) ^ 2 = d j + 1 := Real.sq_sqrt hpos.le
    have hcoeff : c j + c j + c j * c j = -(d j / (d j + 1)) := by
      dsimp only [c]
      have h1 : ((√(d j + 1))⁻¹ - 1) + ((√(d j + 1))⁻¹ - 1) +
          ((√(d j + 1))⁻¹ - 1) * ((√(d j + 1))⁻¹ - 1) =
          ((√(d j + 1)) ^ 2)⁻¹ - 1 := by ring
      rw [h1, hsq]
      field_simp [hpos.ne']; ring
    rw [hcoeff]; ring
  have hTT : surrogateCovFactor C_pr ψ P_r d E_r ∘L surrogateCovFactor C_pr ψ P_r d E_r =
      1 - A ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L B := by
    change (1 + A ∘L diagOp c ∘L B) ∘L (1 + A ∘L diagOp c ∘L B) = _
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
    simp only [clm_one_comp, clm_comp_one]
    have hcross : (A ∘L diagOp c ∘L B) ∘L (A ∘L diagOp c ∘L B) =
        A ∘L (diagOp c ∘L diagOp c) ∘L B := by
      simp only [ContinuousLinearMap.comp_assoc]
      rw [← ContinuousLinearMap.comp_assoc B A, hBA, clm_one_comp]
    rw [hcross]
    have hcomb : A ∘L diagOp c ∘L B + (A ∘L diagOp c ∘L B + A ∘L (diagOp c ∘L diagOp c) ∘L B) =
        A ∘L (diagOp c + diagOp c + diagOp c ∘L diagOp c) ∘L B := by
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
      abel
    calc (1 + A ∘L diagOp c ∘L B) + (A ∘L diagOp c ∘L B + A ∘L (diagOp c ∘L diagOp c) ∘L B)
        = 1 + (A ∘L diagOp c ∘L B + (A ∘L diagOp c ∘L B + A ∘L (diagOp c ∘L diagOp c) ∘L B)) := by
          abel
      _ = 1 + A ∘L (diagOp c + diagOp c + diagOp c ∘L diagOp c) ∘L B := by rw [hcomb]
      _ = 1 - A ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L B := by
          rw [hsq_diag, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
            sub_eq_add_neg]
  rw [hTT, ContinuousLinearMap.sub_comp, clm_one_comp, surrogateLocalPostCov_def]
  simp only [ContinuousLinearMap.comp_assoc, A, B]

/-- Positivity of `surrogateLocalPostCov` for positive `C_pr` and nonnegative eigenvalues `d`. -/
theorem isPositive_surrogateLocalPostCov {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {P_r : R_r →L[ℝ] R_r}
    (hP : P_r† ∘L P_r = 1) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) :
    (surrogateLocalPostCov C_pr ψ P_r d E_r).IsPositive := by
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  rw [← surrogateCovFactor_cov_adjoint hC hψ hExt hP hd]
  exact hPos.conj_adjoint (surrogateCovFactor C_pr ψ P_r d E_r)

/-- Self-adjointness of `surrogateLocalPostCov` for positive `C_pr` and nonnegative `d`. -/
theorem isSelfAdjoint_surrogateLocalPostCov {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {P_r : R_r →L[ℝ] R_r}
    (hP : P_r† ∘L P_r = 1) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) :
    IsSelfAdjoint (surrogateLocalPostCov C_pr ψ P_r d E_r) :=
  isSelfAdjoint_of_nonneg <| ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (isPositive_surrogateLocalPostCov hPos hψ hExt hP hd)

/-- The `r`-dimensional reduced surrogate mMALA proposal map (`eq:reduced_space_sampling`,
`sec_05.tex:78`). -/
def surrogateReducedProposalMap (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (g_r : R_r) (s : ℝ)
    (m_r ξ : R_r) : R_r :=
  P_r (diagOp (fun j ↦ (d j + s) / (d j + 1)) ((P_r†) m_r)) -
    P_r (diagOp (fun j ↦ (1 - s) / (d j + 1)) ((P_r†) g_r)) +
    P_r (diagOp (fun j ↦ √((1 - s ^ 2) / (d j + 1))) ξ)

/-- Definitional unfolding of `surrogateReducedProposalMap`. -/
theorem surrogateReducedProposalMap_def (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (g_r : R_r)
    (s : ℝ) (m_r : R_r) :
    surrogateReducedProposalMap P_r d g_r s m_r =
      fun ξ ↦
        P_r (diagOp (fun j ↦ (d j + s) / (d j + 1)) ((P_r†) m_r)) -
          P_r (diagOp (fun j ↦ (1 - s) / (d j + 1)) ((P_r†) g_r)) +
          P_r (diagOp (fun j ↦ √((1 - s ^ 2) / (d j + 1))) ξ) := by rfl

/-- Pointwise evaluation of `surrogateReducedProposalMap`. -/
@[simp, grind =] theorem surrogateReducedProposalMap_apply (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ)
    (g_r : R_r) (s : ℝ) (m_r ξ : R_r) :
    surrogateReducedProposalMap P_r d g_r s m_r ξ =
      P_r (diagOp (fun j ↦ (d j + s) / (d j + 1)) ((P_r†) m_r)) -
        P_r (diagOp (fun j ↦ (1 - s) / (d j + 1)) ((P_r†) g_r)) +
        P_r (diagOp (fun j ↦ √((1 - s ^ 2) / (d j + 1))) ξ) := by rfl

/-- Gaussian law of the reduced proposal vector `surrogateReducedProposalMap` under standard
Gaussian noise `ξ ~ N(0, I_r)` (`sec_05.tex:78`). -/
theorem map_surrogateReducedProposalMap_stdGaussian (P_r : R_r →L[ℝ] R_r) {d : Fin r → ℝ}
    (hd : ∀ j, 0 ≤ d j) (g_r : R_r) {s : ℝ} (hs : |s| ≤ 1) (m_r : R_r) :
    (ProbabilityTheory.stdGaussian R_r).map (surrogateReducedProposalMap P_r d g_r s m_r) =
      ProbabilityTheory.hilbertGaussian
        (P_r (diagOp (fun j ↦ (d j + s) / (d j + 1)) ((P_r†) m_r)) -
          P_r (diagOp (fun j ↦ (1 - s) / (d j + 1)) ((P_r†) g_r)))
        ((1 - s ^ 2) • (P_r ∘L diagOp (fun j ↦ (d j + 1)⁻¹) ∘L P_r†)) := by
  have hs_sq : s ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have h1s_nn : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs_sq
  let μ_r : R_r :=
    P_r (diagOp (fun j ↦ (d j + s) / (d j + 1)) ((P_r†) m_r)) -
      P_r (diagOp (fun j ↦ (1 - s) / (d j + 1)) ((P_r†) g_r))
  let D_sqrt : R_r →L[ℝ] R_r := diagOp (fun j ↦ √((1 - s ^ 2) / (d j + 1)))
  let S_r : R_r →L[ℝ] R_r := (1 - s ^ 2) • (P_r ∘L diagOp (fun j ↦ (d j + 1)⁻¹) ∘L P_r†)
  have hPos_r : S_r.IsPositive :=
    ((isPositive_diagOp (fun j ↦ inv_nonneg.mpr (by linarith [hd j]))).conj_adjoint
      P_r).smul_of_nonneg h1s_nn
  have htc_r : S_r ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge R_r R_r).finiteSubmodule :=
    Submodule.smul_mem _ _ <|
      (TauCeti.OperatorIdealFamily.traceClass ℝ).comp_left_mem_finiteSubmodule P_r <|
        (TauCeti.OperatorIdealFamily.traceClass ℝ).comp_right_mem_finiteSubmodule
          (diagOp_mem_traceClass _) (P_r†)
  have hmeas : Measurable (surrogateReducedProposalMap P_r d g_r s m_r) := by
    simp only [surrogateReducedProposalMap_def]; fun_prop
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hpt (ξ : R_r) :
      Complex.exp (⟪surrogateReducedProposalMap P_r d g_r s m_r ξ, t⟫_ℝ * Complex.I) =
        Complex.exp (⟪t, μ_r⟫_ℝ * Complex.I) *
          Complex.exp (⟪ξ, D_sqrt ((P_r†) t)⟫_ℝ * Complex.I) := by
    rw [surrogateReducedProposalMap_apply]
    change Complex.exp (⟪μ_r + P_r (D_sqrt ξ), t⟫_ℝ * Complex.I) = _
    rw [inner_add_left, real_inner_comm μ_r t, ← ContinuousLinearMap.adjoint_inner_right P_r,
      ← ContinuousLinearMap.adjoint_inner_right D_sqrt, adjoint_diagOp, Complex.ofReal_add,
      add_mul, Complex.exp_add]
  simp_rw [hpt]
  rw [integral_const_mul, ← charFun_apply, ProbabilityTheory.charFun_stdGaussian,
    ProbabilityTheory.charFun_hilbertGaussian μ_r hPos_r htc_r t, ← Complex.exp_add]
  congr 1
  have hnorm : ‖D_sqrt ((P_r†) t)‖ ^ 2 = ⟪S_r t, t⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    dsimp only [S_r, D_sqrt]
    rw [smul_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right P_r,
      real_inner_comm ((P_r†) t), inner_diagOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [diagOp_apply_coord, RCLike.inner_apply, conj_trivial]
    have hpos : 0 < d j + 1 := by linarith [hd j]
    have hsq : √((1 - s ^ 2) / (d j + 1)) * √((1 - s ^ 2) / (d j + 1)) =
        (1 - s ^ 2) / (d j + 1) :=
      Real.mul_self_sqrt (div_nonneg h1s_nn hpos.le)
    calc √((1 - s ^ 2) / (d j + 1)) * ((P_r†) t).ofLp j *
            (√((1 - s ^ 2) / (d j + 1)) * ((P_r†) t).ofLp j)
        = (√((1 - s ^ 2) / (d j + 1)) * √((1 - s ^ 2) / (d j + 1))) *
            (((P_r†) t).ofLp j * ((P_r†) t).ofLp j) := by ring
      _ = (1 - s ^ 2) * ((d j + 1)⁻¹ * ((P_r†) t).ofLp j * ((P_r†) t).ofLp j) := by
          rw [hsq, div_eq_mul_inv]; ring
  rw [← Complex.ofReal_pow, hnorm]; ring

/-- General `|s| ≤ 1` form of Proposition 11 (`prop:splitting`, `sec_05.tex:69-85`): splitting a
proposal into a complementary pCN draw and an independent reduced-space Gaussian draw reproduces
the full-space surrogate mMALA Gaussian proposal. -/
theorem surrogate_mmala_proposal_splitting_of_abs_le_one [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {P_r : R_r →L[ℝ] R_r}
    (hP : P_r† ∘L P_r = 1) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) (g_r : R_r)
    {s : ℝ} (hs : |s| ≤ 1) (m : M) :
    ((priorMeasure C_pr).prod (ProbabilityTheory.stdGaussian R_r)).map
        (fun p : M × R_r ↦
          complProj C_pr ψ E_r (s • m + √(1 - s ^ 2) • p.1) +
            paramDecoderM C_pr ψ (surrogateReducedProposalMap P_r d g_r s (E_r m) p.2)) =
      ProbabilityTheory.hilbertGaussian
        (s • m + (1 - s) • surrogateMmalaDrift C_pr ψ P_r d g_r E_r m)
        ((1 - s ^ 2) • surrogateLocalPostCov C_pr ψ P_r d E_r) := by
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  have hs_sq : s ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have h1s_nn : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs_sq
  let Q := complProj C_pr ψ E_r
  let A := posDecoderM C_pr ψ P_r
  let B := posEncoderM E_r P_r
  let D_sqrt : R_r →L[ℝ] R_r := diagOp (fun j ↦ √((1 - s ^ 2) / (d j + 1)))
  let μ_full : M := s • m + (1 - s) • surrogateMmalaDrift C_pr ψ P_r d g_r E_r m
  let S_full : M →L[ℝ] M := (1 - s ^ 2) • surrogateLocalPostCov C_pr ψ P_r d E_r
  have hPos_full : S_full.IsPositive :=
    (isPositive_surrogateLocalPostCov hPos hψ hExt hP hd).smul_of_nonneg h1s_nn
  have htc_full : S_full ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
    Submodule.smul_mem _ _ (surrogateLocalPostCov_mem_traceClass htc ψ P_r d E_r)
  have hmean_eq :
      Q (s • m) + paramDecoderM C_pr ψ
          (P_r (diagOp (fun j ↦ (d j + s) / (d j + 1)) ((P_r†) (E_r m))) -
            P_r (diagOp (fun j ↦ (1 - s) / (d j + 1)) ((P_r†) g_r))) = μ_full := by
    have hsplit_m : s • m = Q (s • m) + A (diagOp (fun _ ↦ s) (B m)) := by
      have hdecomp : reducedProj C_pr ψ E_r m + Q m = m := by
        rw [← add_apply, reducedProj_add_complProj, one_apply_eq_self]
      have hdiag_s : diagOp (fun _ : Fin r ↦ s) (B m) = s • B m := by
        rw [show (fun _ : Fin r ↦ s) = fun _ ↦ s * (1 : ℝ) from funext fun _ ↦ (mul_one s).symm,
          diagOp_smul, diagOp_one, smul_apply, one_apply_eq_self]
      have hAB : A (B m) = reducedProj C_pr ψ E_r m := by
        rw [← ContinuousLinearMap.comp_apply, posDecoderM_comp_posEncoderM C_pr ψ E_r hP]
      rw [hdiag_s, map_smul A, hAB, map_smul Q, ← smul_add, add_comm, hdecomp]
    have hcoeff1 : diagOp (fun j ↦ (d j + s) / (d j + 1)) =
        diagOp (fun _ ↦ s) + (1 - s) • diagOp (fun j ↦ d j / (d j + 1)) := by
      rw [← diagOp_smul, ← diagOp_add]
      congr 1; funext j
      have hpos : d j + 1 ≠ 0 := by linarith [hd j]
      field_simp [hpos]; ring
    have hcoeff2 : diagOp (fun j ↦ (1 - s) / (d j + 1)) =
        (1 - s) • diagOp (fun j ↦ (d j + 1)⁻¹) := by
      rw [← diagOp_smul]
      exact congrArg diagOp (funext fun j ↦ div_eq_mul_inv _ _)
    rw [map_sub, ← posDecoderM_apply C_pr ψ P_r, ← posDecoderM_apply C_pr ψ P_r,
      ← posEncoderM_apply E_r P_r m]
    change Q (s • m) + (A (diagOp (fun j ↦ (d j + s) / (d j + 1)) (B m)) -
      A (diagOp (fun j ↦ (1 - s) / (d j + 1)) ((P_r†) g_r))) = μ_full
    rw [hcoeff1, hcoeff2, add_apply, smul_apply, smul_apply, map_add A, map_smul A, map_smul A]
    dsimp only [μ_full]
    rw [surrogateMmalaDrift_apply, smul_sub]
    conv_rhs => rw [hsplit_m]
    dsimp only [A, B]
    abel
  have hmeas : Measurable (fun p : M × R_r ↦
      Q (s • m + √(1 - s ^ 2) • p.1) +
        paramDecoderM C_pr ψ (surrogateReducedProposalMap P_r d g_r s (E_r m) p.2)) := by
    simp only [surrogateReducedProposalMap_apply]; fun_prop
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hpt (p : M × R_r) :
      Complex.exp
          (⟪Q (s • m + √(1 - s ^ 2) • p.1) +
              paramDecoderM C_pr ψ (surrogateReducedProposalMap P_r d g_r s (E_r m) p.2), t⟫_ℝ *
            Complex.I) =
        Complex.exp (⟪t, μ_full⟫_ℝ * Complex.I) *
          (Complex.exp (⟪p.1, √(1 - s ^ 2) • (Q†) t⟫_ℝ * Complex.I) *
            Complex.exp (⟪p.2, D_sqrt ((A†) t)⟫_ℝ * Complex.I)) := by
    have hlin : Q (s • m + √(1 - s ^ 2) • p.1) +
        paramDecoderM C_pr ψ (surrogateReducedProposalMap P_r d g_r s (E_r m) p.2) =
        μ_full + √(1 - s ^ 2) • Q p.1 + A (D_sqrt p.2) := by
      rw [surrogateReducedProposalMap_apply, map_add Q (s • m), map_smul Q (√(1 - s ^ 2)) p.1,
        map_add (paramDecoderM C_pr ψ), ← hmean_eq]
      dsimp only [A, D_sqrt]
      rw [posDecoderM_apply]
      abel
    rw [hlin, inner_add_left, inner_add_left, real_inner_comm μ_full t, real_inner_smul_left,
      ← ContinuousLinearMap.adjoint_inner_right Q p.1 t, ← real_inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_right A (D_sqrt p.2) t,
      ← ContinuousLinearMap.adjoint_inner_right D_sqrt p.2 ((A†) t), adjoint_diagOp,
      Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      mul_assoc]
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_prod_mul (f := fun x : M ↦ Complex.exp (⟪x, √(1 - s ^ 2) • (Q†) t⟫_ℝ * Complex.I))
      (g := fun ξ : R_r ↦ Complex.exp (⟪ξ, D_sqrt ((A†) t)⟫_ℝ * Complex.I)),
    ← charFun_apply, ← charFun_apply, priorMeasure_def,
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc (√(1 - s ^ 2) • (Q†) t),
    ProbabilityTheory.charFun_stdGaussian,
    ProbabilityTheory.charFun_hilbertGaussian μ_full hPos_full htc_full t,
    ← Complex.exp_add, ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  have hQ_quad : ⟪C_pr (√(1 - s ^ 2) • (Q†) t), √(1 - s ^ 2) • (Q†) t⟫_ℝ =
      (1 - s ^ 2) * (⟪C_pr t, t⟫_ℝ - ⟪reducedProj C_pr ψ E_r (C_pr t), t⟫_ℝ) := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt h1s_nn, ContinuousLinearMap.adjoint_inner_right Q (C_pr ((Q†) t)) t,
      ← ContinuousLinearMap.comp_apply C_pr, ← ContinuousLinearMap.comp_apply Q,
      complProj_comp_cov_comp_adjoint_self hC hψ hExt, ContinuousLinearMap.comp_apply,
      complProj_apply, inner_sub_left]
  have hA_quad : ‖D_sqrt ((A†) t)‖ ^ 2 =
      (1 - s ^ 2) * ⟪A (diagOp (fun j ↦ (d j + 1)⁻¹) (B (C_pr t))), t⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      ← ContinuousLinearMap.adjoint_inner_right A, adjoint_posDecoderM hC hExt,
      ContinuousLinearMap.comp_apply, real_inner_comm (B (C_pr t)),
      inner_diagOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [D_sqrt, diagOp_apply_coord, RCLike.inner_apply, conj_trivial]
    have hpos : 0 < d j + 1 := by linarith [hd j]
    have hsq : √((1 - s ^ 2) / (d j + 1)) * √((1 - s ^ 2) / (d j + 1)) =
        (1 - s ^ 2) / (d j + 1) :=
      Real.mul_self_sqrt (div_nonneg h1s_nn hpos.le)
    calc √((1 - s ^ 2) / (d j + 1)) * (B (C_pr t)).ofLp j *
            (√((1 - s ^ 2) / (d j + 1)) * (B (C_pr t)).ofLp j)
        = (√((1 - s ^ 2) / (d j + 1)) * √((1 - s ^ 2) / (d j + 1))) *
            ((B (C_pr t)).ofLp j * (B (C_pr t)).ofLp j) := by ring
      _ = (1 - s ^ 2) * ((d j + 1)⁻¹ * (B (C_pr t)).ofLp j * (B (C_pr t)).ofLp j) := by
          rw [hsq, div_eq_mul_inv]; ring
  have hdiff_op : reducedProj C_pr ψ E_r (C_pr t) -
      A (diagOp (fun j ↦ (d j + 1)⁻¹) (B (C_pr t))) =
      A (diagOp (fun j ↦ d j / (d j + 1)) (B (C_pr t))) := by
    have hred : reducedProj C_pr ψ E_r (C_pr t) = A (diagOp (fun _ ↦ (1 : ℝ)) (B (C_pr t))) := by
      rw [diagOp_one, one_apply_eq_self, ← ContinuousLinearMap.comp_apply A B,
        posDecoderM_comp_posEncoderM C_pr ψ E_r hP]
    rw [hred, ← map_sub, ← sub_apply, ← diagOp_sub]
    congr 3; funext j
    have hpos : d j + 1 ≠ 0 := by linarith [hd j]
    field_simp [hpos]; ring
  have hsum_quad :
      ⟪C_pr (√(1 - s ^ 2) • (Q†) t), √(1 - s ^ 2) • (Q†) t⟫_ℝ + ‖D_sqrt ((A†) t)‖ ^ 2 =
        ⟪S_full t, t⟫_ℝ := by
    rw [hQ_quad, hA_quad, ← mul_add]
    dsimp only [S_full]
    rw [smul_apply, real_inner_smul_left, surrogateLocalPostCov_apply,
      inner_sub_left, ← hdiff_op, inner_sub_left]
    ring
  rw [← Complex.ofReal_pow, ← hsum_quad]; push_cast; ring

/-- **Proposition 11 (`prop:splitting`, `sec_05.tex:69-85`)**: for any strictly positive step
size `dt > 0` with `s = pcnStepSize dt`, combining a complementary pCN draw with an independent
reduced surrogate draw reproduces the full-space surrogate mMALA Gaussian proposal. -/
theorem surrogate_mmala_proposal_splitting [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {P_r : R_r →L[ℝ] R_r}
    (hP : P_r† ∘L P_r = 1) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) (g_r : R_r)
    {dt : ℝ} (hdt : 0 < dt) (m : M) :
    ((priorMeasure C_pr).prod (ProbabilityTheory.stdGaussian R_r)).map
        (fun p : M × R_r ↦
          complProj C_pr ψ E_r (pcnStepSize dt • m + √(1 - pcnStepSize dt ^ 2) • p.1) +
            paramDecoderM C_pr ψ
              (surrogateReducedProposalMap P_r d g_r (pcnStepSize dt) (E_r m) p.2)) =
      ProbabilityTheory.hilbertGaussian
        (pcnStepSize dt • m +
          (1 - pcnStepSize dt) • surrogateMmalaDrift C_pr ψ P_r d g_r E_r m)
        ((1 - pcnStepSize dt ^ 2) • surrogateLocalPostCov C_pr ψ P_r d E_r) :=
  surrogate_mmala_proposal_splitting_of_abs_le_one hPos htc hψ hExt hP hd g_r
    (abs_pcnStepSize_lt_one hdt).le m

end ProposalSplitting

end Papers.arxiv_2403_08220

end
