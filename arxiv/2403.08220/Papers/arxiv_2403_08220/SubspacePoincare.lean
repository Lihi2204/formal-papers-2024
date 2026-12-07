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

public import Papers.arxiv_2403_08220.SubspaceApproximation

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.OperatorIdeal.Family.Carrier
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Subspace Gaussian Poincaré Inequality, Expected ppGNH `H_A`, and Trace Bound

Formalization of the subspace Gaussian Poincaré inequality, the expected prior-preconditioned
Gauss–Newton Hessian `H_A`, and the complementary-projection trace bound from Section 4.5
(`subsec:error`) and Appendix C (`app:proof_error`, `appendix.tex:67-94`) of Cao,
O'Leary-Roseberry, and Ghattas (`arXiv:2403.08220v2`):
1. Scalar subspace Gaussian Poincaré inequality (`subspace_poincare_scalar`).
2. Expected prior-preconditioned Gauss–Newton Hessian `expectedPPGNHBilin` / `expectedPPGNH`,
   Riesz integral identity, positivity, self-adjointness, trace-class membership, exact trace
   identity (`operatorTrace_expectedPPGNH`), `MemGaussianH1.integrable_obsWeightedInner_deriv`,
   and right-composition conjugation (`expectedPPGNH_comp_right`).
3. Complementary-projection `L²_μ` trace upper bound (`optimalReducedMap_l2_le_trace_compl`,
   `eq:orm_upper_bound`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProduct NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2403_08220

section LocalHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma adjoint_eq_of_isSelfAdjoint' {T : E →L[ℝ] E} (h : IsSelfAdjoint T) :
    ContinuousLinearMap.adjoint T = T := ContinuousLinearMap.star_eq_adjoint T ▸ h

private def cfcSqrtCLM' (T : E →L[ℝ] E) : E →L[ℝ] E := CFC.sqrt T

private lemma isPositive_cfcSqrtCLM' (T : E →L[ℝ] E) : (cfcSqrtCLM' T).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)

private lemma cfcSqrtCLM'_comp_self {T : E →L[ℝ] E} (hT : T.IsPositive) :
    cfcSqrtCLM' T ∘L cfcSqrtCLM' T = T := by
  rw [cfcSqrtCLM', ← ContinuousLinearMap.mul_def]
  exact CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)

variable {d_y : ℕ}
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

private lemma norm_cfcSqrtCLM'_eq_obsWeightedNorm {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (y : Y_obs) :
    ‖cfcSqrtCLM' C_n_inv y‖ = obsWeightedNorm C_n_inv y := by
  have hsq : ‖cfcSqrtCLM' C_n_inv y‖ ^ 2 = obsWeightedNormSq C_n_inv y := by
    rw [← real_inner_self_eq_norm_sq, (isPositive_cfcSqrtCLM' C_n_inv).inner_left_eq_inner_right,
      ← ContinuousLinearMap.comp_apply, cfcSqrtCLM'_comp_self hCn, obsWeightedNormSq_apply]
  rw [obsWeightedNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

end LocalHelpers

/-! ### Subspace Gaussian Poincaré Inequality (`appendix.tex:67-79`) -/

section SubspacePoincare

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private lemma sqrt_integral_norm_sq_add_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {u v : α → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Real.sqrt (∫ x, ‖u x + v x‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
  have hmul : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ := hu.norm.integrable_mul hv.norm
  have hcs : ∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤
      Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu.norm hv.norm
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hint : ∫ x, ‖u x + v x‖ ^ 2 ∂μ ≤
      ∫ x, (‖u x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2) ∂μ :=
    integral_mono (hu.add hv).norm.integrable_sq
      ((hu.norm.integrable_sq.add (hmul.const_mul 2)).add hv.norm.integrable_sq) fun x ↦ by
        have htr := norm_add_le (u x) (v x)
        nlinarith [norm_nonneg (u x + v x), norm_nonneg (u x), norm_nonneg (v x)]
  rw [integral_add (f := fun x ↦ ‖u x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖))
      (hu.norm.integrable_sq.add (hmul.const_mul 2)) hv.norm.integrable_sq,
    integral_add (f := fun x ↦ ‖u x‖ ^ 2) hu.norm.integrable_sq (hmul.const_mul 2),
    integral_const_mul] at hint
  have hsq : (Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)) ^ 2 =
      (∫ x, ‖u x‖ ^ 2 ∂μ) + 2 * (Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)) +
        ∫ x, ‖v x‖ ^ 2 ∂μ := by
    have h1 := Real.sq_sqrt (integral_nonneg (μ := μ) fun x : α ↦ sq_nonneg ‖u x‖)
    have h2 := Real.sq_sqrt (integral_nonneg (μ := μ) fun x : α ↦ sq_nonneg ‖v x‖)
    nlinarith
  linarith

private lemma tendsto_integral_norm_sq_of_approx {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : ℕ → α → E} {g : α → E} {eps : ℕ → ℝ}
    (heps_nn : ∀ k, 0 ≤ eps k) (heps_lim : Tendsto eps atTop (𝓝 0))
    (hg : MemLp g 2 μ) (hf : ∀ k, MemLp (f k) 2 μ)
    (hdiff : ∀ k, ∫ m, ‖g m - f k m‖ ^ 2 ∂μ ≤ eps k ^ 2) :
    Tendsto (fun k ↦ ∫ m, ‖f k m‖ ^ 2 ∂μ) atTop (𝓝 (∫ m, ‖g m‖ ^ 2 ∂μ)) := by
  have habs (k : ℕ) :
      |Real.sqrt (∫ m, ‖g m‖ ^ 2 ∂μ) - Real.sqrt (∫ m, ‖f k m‖ ^ 2 ∂μ)| ≤
        Real.sqrt (∫ m, ‖g m - f k m‖ ^ 2 ∂μ) := by
    have h1 : Real.sqrt (∫ m, ‖g m‖ ^ 2 ∂μ) ≤
        Real.sqrt (∫ m, ‖f k m‖ ^ 2 ∂μ) + Real.sqrt (∫ m, ‖g m - f k m‖ ^ 2 ∂μ) := by
      simpa only [Pi.sub_apply, add_sub_cancel] using
        sqrt_integral_norm_sq_add_le (hf k) (hg.sub (hf k))
    have h2 : Real.sqrt (∫ m, ‖f k m‖ ^ 2 ∂μ) ≤
        Real.sqrt (∫ m, ‖g m‖ ^ 2 ∂μ) + Real.sqrt (∫ m, ‖g m - f k m‖ ^ 2 ∂μ) := by
      have hsym : ∫ m, ‖f k m - g m‖ ^ 2 ∂μ = ∫ m, ‖g m - f k m‖ ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ fun m ↦ by dsimp only; rw [norm_sub_rev])
      rw [← hsym]
      simpa only [Pi.sub_apply, add_sub_cancel] using
        sqrt_integral_norm_sq_add_le hg ((hf k).sub hg)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (∫ m, ‖f k m‖ ^ 2 ∂μ)) atTop
      (𝓝 (Real.sqrt (∫ m, ‖g m‖ ^ 2 ∂μ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heps_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (habs k).trans ((Real.sqrt_le_sqrt (hdiff k)).trans_eq (Real.sqrt_sq (heps_nn k)))
  simpa only [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] using hsqrt.pow 2

open scoped ContDiff in
private lemma cylindrical_subspace_poincare {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {n : ℕ} (L : M →L[ℝ] EuclideanSpace ℝ (Fin n)) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hB : ∃ B, ∀ z, |φ z| ≤ B) (hB₁ : ∃ B₁, ∀ z, ‖fderiv ℝ φ z‖ ≤ B₁) :
    ∫ m, (φ (L m) - optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r)
          (fun x ↦ φ (L x)) m) ^ 2 ∂(priorMeasure C_pr) ≤
      ∫ m, ‖(1 - paramProjCM ψ) (cylindricalGrad C_pr L φ m)‖ ^ 2 ∂(priorMeasure C_pr) := by
  obtain ⟨B, hB⟩ := hB; obtain ⟨B₁, hB₁⟩ := hB₁
  set μ := priorMeasure C_pr
  set P := reducedProj C_pr ψ E_r
  set Q := complProj C_pr ψ E_r
  let g : M → ℝ := fun m ↦ φ (L m)
  let split : M × M → M := fun p ↦ P p.1 + Q p.2
  have hmap : (μ.prod μ).map split = μ := map_splitSum_prod_priorMeasure hPos htc hψ hExt
  have hP_idem : P ∘L P = P := reducedProj_comp_self hψ hExt
  have hGr_split (p : M × M) :
      optimalReducedMap μ P g (split p) = optimalReducedMap μ P g p.1 := by
    have hPs : P (split p) = P p.1 := by
      dsimp only [split, Q]; rw [complProj_def]; exact reducedProj_split hψ hExt p.1 p.2
    rw [← optimalReducedMap_comp_proj μ hP_idem g (split p), hPs,
      optimalReducedMap_comp_proj μ hP_idem g p.1]
  have hpt_poin (m' : M) :
      ∫ m, (g (split (m', m)) - optimalReducedMap μ P g m') ^ 2 ∂μ ≤
        ∫ m, ‖(1 - paramProjCM ψ) (cylindricalGrad C_pr L φ (split (m', m)))‖ ^ 2 ∂μ := by
    let L' : M →L[ℝ] EuclideanSpace ℝ (Fin n) := L ∘L Q
    let φ' : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (L (P m') + z)
    have hφ' : ContDiff ℝ ∞ φ' := hφ.comp (contDiff_const.add contDiff_id)
    have hfd (z : EuclideanSpace ℝ (Fin n)) : fderiv ℝ φ' z = fderiv ℝ φ (L (P m') + z) := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) z).const_add (L (P m'))
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
        ((hφ.differentiable (by simp) _).hasFDerivAt.comp z h1).fderiv
    have hgrad (m : M) : cylindricalGrad C_pr L' φ' m =
        (1 - paramProjCM ψ) (cylindricalGrad C_pr L φ (split (m', m))) := by
      refine ext_inner_right ℝ fun δm ↦ ?_
      rw [inner_cylindricalGrad, hfd, ← ContinuousLinearMap.adjoint_inner_right, map_sub,
        ContinuousLinearMap.adjoint_one,
        adjoint_eq_of_isSelfAdjoint' (isSelfAdjoint_paramProjCM ψ), inner_cylindricalGrad]
      simp only [L', split, ContinuousLinearMap.comp_apply, map_add]
      rw [← ContinuousLinearMap.comp_apply Q (cmEmbedding C_pr), complProj_comp_cmEmbedding hExt,
        ContinuousLinearMap.comp_apply]
    have hp := cylindrical_poincare hPos htc L' hφ'
      ⟨B, fun z ↦ hB _⟩ ⟨B₁, fun z ↦ by rw [hfd]; exact hB₁ _⟩
    have hval (m : M) : φ' (L' m) = g (split (m', m)) := by
      simp only [φ', L', g, split, ContinuousLinearMap.comp_apply, map_add]
    simp_rw [hval, hgrad] at hp
    have hmean : ∫ x, g (split (m', x)) ∂μ = optimalReducedMap μ P g m' := by
      rw [optimalReducedMap_apply]
      exact integral_congr_ae (ae_of_all μ fun x ↦ by dsimp only [g, split, Q]; rw [complProj_def])
    rwa [hmean] at hp
  have hg_lp : MemLp g 2 μ :=
    MemLp.of_bound (hφ.continuous.comp L.continuous).aestronglyMeasurable
      B (ae_of_all _ fun m ↦ by simpa [Real.norm_eq_abs] using hB (L m))
  have hlhs_int : Integrable (fun m ↦ (g m - optimalReducedMap μ P g m) ^ 2) μ :=
    (hg_lp.sub (optimalReducedMap_memLp hPos htc hψ hExt hg_lp)).integrable_sq
  have hrhs_int :
      Integrable (fun m ↦ ‖(1 - paramProjCM ψ) (cylindricalGrad C_pr L φ m)‖ ^ 2) μ :=
    ((1 - paramProjCM ψ).comp_memLp'
      (memGaussianH1Scalar_of_cylindrical C_pr L hφ ⟨B, hB⟩ ⟨B₁, hB₁⟩).memLp_deriv
    ).norm.integrable_sq
  have hlhs_map :
      Integrable (fun m ↦ (g m - optimalReducedMap μ P g m) ^ 2) ((μ.prod μ).map split) := by
    rw [hmap]; exact hlhs_int
  have hrhs_map : Integrable (fun m ↦ ‖(1 - paramProjCM ψ) (cylindricalGrad C_pr L φ m)‖ ^ 2)
      ((μ.prod μ).map split) := by rw [hmap]; exact hrhs_int
  have hlhs_prod : Integrable (fun p : M × M ↦ (g (split p) - optimalReducedMap μ P g p.1) ^ 2)
      (μ.prod μ) :=
    ((integrable_map_measure hlhs_map.aestronglyMeasurable (by fun_prop)).mp hlhs_map).congr
      (ae_of_all _ fun p ↦ by dsimp only [Function.comp_apply]; rw [hGr_split p])
  have hrhs_prod : Integrable
      (fun p : M × M ↦ ‖(1 - paramProjCM ψ) (cylindricalGrad C_pr L φ (split p))‖ ^ 2)
      (μ.prod μ) :=
    (integrable_map_measure hrhs_map.aestronglyMeasurable (by fun_prop)).mp hrhs_map
  calc ∫ m, (g m - optimalReducedMap μ P g m) ^ 2 ∂μ
      = ∫ m, (g m - optimalReducedMap μ P g m) ^ 2 ∂((μ.prod μ).map split) := by rw [hmap]
    _ = ∫ p, (g (split p) - optimalReducedMap μ P g (split p)) ^ 2 ∂(μ.prod μ) :=
        integral_map (by fun_prop) hlhs_map.aestronglyMeasurable
    _ = ∫ p, (g (split p) - optimalReducedMap μ P g p.1) ^ 2 ∂(μ.prod μ) :=
        integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [hGr_split p])
    _ = ∫ m', (∫ m, (g (split (m', m)) - optimalReducedMap μ P g m') ^ 2 ∂μ) ∂μ :=
        integral_prod _ hlhs_prod
    _ ≤ ∫ m', (∫ m, ‖(1 - paramProjCM ψ) (cylindricalGrad C_pr L φ (split (m', m)))‖ ^ 2 ∂μ)
          ∂μ :=
        integral_mono hlhs_prod.integral_prod_left hrhs_prod.integral_prod_left hpt_poin
    _ = ∫ p, ‖(1 - paramProjCM ψ) (cylindricalGrad C_pr L φ (split p))‖ ^ 2 ∂(μ.prod μ) :=
        (integral_prod _ hrhs_prod).symm
    _ = ∫ m, ‖(1 - paramProjCM ψ) (cylindricalGrad C_pr L φ m)‖ ^ 2 ∂((μ.prod μ).map split) :=
        (integral_map (by fun_prop) hrhs_map.aestronglyMeasurable).symm
    _ = ∫ m, ‖(1 - paramProjCM ψ) (cylindricalGrad C_pr L φ m)‖ ^ 2 ∂μ := by rw [hmap]

/-- **Scalar subspace Gaussian Poincaré inequality (`appendix.tex:67-79`)**:
for positive trace-class `C_pr`, orthonormal `ψ : Fin r → CMParamSpace C_pr`, extended encoder
`E_r`, and `S ∈ H¹_μ(M; ℝ)` with Cameron–Martin gradient `DS`,
`‖S - S_r‖²_{L²_μ} ≤ ‖(I - Ψ_r Ψ_r^*) DS‖²_{L²_μ(H_μ)}`. -/
theorem subspace_poincare_scalar {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {S : M → ℝ} {DS : M → CMParamSpace C_pr} (hS : MemGaussianH1Scalar C_pr S DS) :
    ∫ m, (S m - optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r) S m) ^ 2
        ∂(priorMeasure C_pr) ≤
      ∫ m, ‖(1 - paramProjCM ψ) (DS m)‖ ^ 2 ∂(priorMeasure C_pr) := by
  set μ := priorMeasure C_pr
  set P := reducedProj C_pr ψ E_r
  let Q_H := (1 : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) - paramProjCM ψ
  let eps : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹) ^ (k + 1)
  have heps_nn (k : ℕ) : 0 ≤ eps k := by dsimp [eps]; positivity
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hchoose (k : ℕ) := hS.approx_cyl (eps k) (by dsimp [eps]; positivity)
  let L_k (k : ℕ) := (hchoose k).choose_spec.choose
  let φ_k (k : ℕ) := (hchoose k).choose_spec.choose_spec.choose
  have hspec (k : ℕ) := (hchoose k).choose_spec.choose_spec.choose_spec
  let f (k : ℕ) : M → ℝ := fun m ↦ φ_k k (L_k k m)
  let Df (k : ℕ) : M → CMParamSpace C_pr := cylindricalGrad C_pr (L_k k) (φ_k k)
  have hf_mem (k : ℕ) : MemGaussianH1Scalar C_pr (f k) (Df k) :=
    memGaussianH1Scalar_of_cylindrical C_pr (L_k k) (hspec k).1 (hspec k).2.1 (hspec k).2.2.1
  have hSf_sq (k : ℕ) : ∫ m, (S m - f k m) ^ 2 ∂μ ≤ eps k ^ 2 := (hspec k).2.2.2.1.le
  have hopt_diff (k : ℕ) :
      ∫ m, (optimalReducedMap μ P S m - optimalReducedMap μ P (f k) m) ^ 2 ∂μ ≤ eps k ^ 2 := by
    have hsub : ∀ᵐ m ∂μ, optimalReducedMap μ P S m - optimalReducedMap μ P (f k) m =
        optimalReducedMap μ P (fun x ↦ S x - f k x) m := by
      filter_upwards [optimalReducedMap_ae_integrable hPos htc hψ hExt hS.memLp_val,
        optimalReducedMap_ae_integrable hPos htc hψ hExt (hf_mem k).memLp_val] with m hm1 hm2
      simp only [optimalReducedMap_apply]
      exact (integral_sub hm1 hm2).symm
    have heq : ∫ m, (optimalReducedMap μ P S m - optimalReducedMap μ P (f k) m) ^ 2 ∂μ =
        ∫ m, (optimalReducedMap μ P (fun x ↦ S x - f k x) m) ^ 2 ∂μ :=
      integral_congr_ae (hsub.mono fun m hm ↦ by dsimp only; rw [hm])
    rw [heq]
    exact (optimalReducedMap_l2_contraction hPos htc hψ hExt
      (hS.memLp_val.sub (hf_mem k).memLp_val)).trans (hSf_sq k)
  have hlhs_diff (k : ℕ) :
      ∫ m, ‖(S m - optimalReducedMap μ P S m) - (f k m - optimalReducedMap μ P (f k) m)‖ ^ 2 ∂μ ≤
        (2 * eps k) ^ 2 := by
    have htri := sqrt_integral_norm_sq_add_le (hS.memLp_val.sub (hf_mem k).memLp_val)
      ((optimalReducedMap_memLp hPos htc hψ hExt (hf_mem k).memLp_val).sub
        (optimalReducedMap_memLp hPos htc hψ hExt hS.memLp_val))
    have h1 : Real.sqrt (∫ m, ‖(S - f k) m‖ ^ 2 ∂μ) ≤ eps k :=
      (Real.sqrt_le_sqrt (by simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hSf_sq k)
        ).trans_eq (Real.sqrt_sq (heps_nn k))
    have h2 :
        Real.sqrt (∫ m, ‖(optimalReducedMap μ P (f k) - optimalReducedMap μ P S) m‖ ^ 2 ∂μ) ≤
          eps k := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (heps_nn k))
      have hsym : (fun m ↦ ‖(optimalReducedMap μ P (f k) - optimalReducedMap μ P S) m‖ ^ 2) =
          fun m ↦ (optimalReducedMap μ P S m - optimalReducedMap μ P (f k) m) ^ 2 :=
        funext fun m ↦ by simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]; ring
      rw [hsym]; exact hopt_diff k
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (htri.trans (add_le_add h1 h2)) 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    have hrew : (fun m ↦ ‖(S m - optimalReducedMap μ P S m) -
        (f k m - optimalReducedMap μ P (f k) m)‖ ^ 2) =
        fun m ↦ ‖(S - f k) m + (optimalReducedMap μ P (f k) - optimalReducedMap μ P S) m‖ ^ 2 :=
      funext fun m ↦ by simp only [Pi.sub_apply]; congr 2; ring
    rw [hrew]; exact hsq.trans_eq (by ring)
  have hlhs_lim : Tendsto (fun k ↦ ∫ m, (f k m - optimalReducedMap μ P (f k) m) ^ 2 ∂μ) atTop
      (𝓝 (∫ m, (S m - optimalReducedMap μ P S m) ^ 2 ∂μ)) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      tendsto_integral_norm_sq_of_approx (eps := fun k ↦ 2 * eps k)
        (fun k ↦ by positivity) (by simpa using heps_lim.const_mul 2)
        (hS.memLp_val.sub (optimalReducedMap_memLp hPos htc hψ hExt hS.memLp_val))
        (fun k ↦ (hf_mem k).memLp_val.sub
          (optimalReducedMap_memLp hPos htc hψ hExt (hf_mem k).memLp_val))
        hlhs_diff
  have hrhs_diff (k : ℕ) : ∫ m, ‖Q_H (DS m) - Q_H (Df k m)‖ ^ 2 ∂μ ≤ (‖Q_H‖ * eps k) ^ 2 := by
    calc ∫ m, ‖Q_H (DS m) - Q_H (Df k m)‖ ^ 2 ∂μ
        ≤ ∫ m, ‖Q_H‖ ^ 2 * ‖DS m - Df k m‖ ^ 2 ∂μ :=
          integral_mono ((Q_H.comp_memLp' hS.memLp_deriv).sub
            (Q_H.comp_memLp' (hf_mem k).memLp_deriv)).norm.integrable_sq
            ((hS.memLp_deriv.sub (hf_mem k).memLp_deriv).norm.integrable_sq.const_mul _) fun m ↦ by
              rw [← map_sub, ← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (Q_H.le_opNorm _) 2
      _ = ‖Q_H‖ ^ 2 * ∫ m, ‖DS m - Df k m‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ ‖Q_H‖ ^ 2 * eps k ^ 2 := mul_le_mul_of_nonneg_left (hspec k).2.2.2.2.le (sq_nonneg _)
      _ = (‖Q_H‖ * eps k) ^ 2 := by ring
  have hrhs_lim : Tendsto (fun k ↦ ∫ m, ‖Q_H (Df k m)‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ m, ‖Q_H (DS m)‖ ^ 2 ∂μ)) :=
    tendsto_integral_norm_sq_of_approx (eps := fun k ↦ ‖Q_H‖ * eps k)
      (fun k ↦ mul_nonneg (norm_nonneg Q_H) (heps_nn k))
      (by simpa using heps_lim.const_mul ‖Q_H‖)
      (Q_H.comp_memLp' hS.memLp_deriv) (fun k ↦ Q_H.comp_memLp' (hf_mem k).memLp_deriv) hrhs_diff
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun k ↦
    cylindrical_subspace_poincare hPos htc hψ hExt (L_k k) (hspec k).1 (hspec k).2.1
      (hspec k).2.2.1)

end SubspacePoincare

/-! ### Expected Prior-Preconditioned Gauss–Newton Hessian `H_A` and Trace Bound -/

section ExpectedPPGNH

variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

private lemma obsHSNormSq_eq_sum_adjoint_basisFun (C_pr : M →L[ℝ] M)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (L : CMParamSpace C_pr →L[ℝ] Y_obs) :
    obsHSNormSq C_pr C_n_inv L =
      ∑ j : Fin d_y, ‖((cfcSqrtCLM' C_n_inv ∘L L)†) (EuclideanSpace.basisFun (Fin d_y) ℝ j)‖ ^ 2 :=
  by
  let e := EuclideanSpace.basisFun (Fin d_y) ℝ
  have hS : ((cfcSqrtCLM' C_n_inv ∘L L)†).IsHilbertSchmidt :=
    ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _
  rw [obsHSNormSq_def, obsHSNorm_def]
  change (cfcSqrtCLM' C_n_inv ∘L L).hilbertSchmidtNorm ^ 2 = _
  rw [← ContinuousLinearMap.hilbertSchmidtNorm_adjoint, ← hS.tsum_norm_sq_apply e.toHilbertBasis,
    tsum_fintype]
  simp only [OrthonormalBasis.coe_toHilbertBasis, e]

private lemma summable_obsWeightedNormSq_onb (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (L : CMParamSpace C_pr →L[ℝ] Y_obs) {ι : Type*}
    (b : HilbertBasis ι ℝ (CMParamSpace C_pr)) :
    Summable fun i ↦ obsWeightedNormSq C_n_inv (L (b i)) := by
  have hhs : (cfcSqrtCLM' C_n_inv ∘L L).IsHilbertSchmidt := by
    rw [← ContinuousLinearMap.isHilbertSchmidt_adjoint_iff]
    exact ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _
  exact (hhs.summable_norm_sq_apply b).congr fun i ↦ by
    rw [ContinuousLinearMap.comp_apply, norm_cfcSqrtCLM'_eq_obsWeightedNorm hCn,
      sq_obsWeightedNorm hCn]

private lemma obsWeightedNormSq_le_obsHSNormSq_mul_norm_sq (C_pr : M →L[ℝ] M)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) (u : CMParamSpace C_pr) :
    obsWeightedNormSq C_n_inv (L u) ≤ obsHSNormSq C_pr C_n_inv L * ‖u‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d_y) ℝ
  let A := cfcSqrtCLM' C_n_inv ∘L L
  rw [← sq_obsWeightedNorm hCn, ← norm_cfcSqrtCLM'_eq_obsWeightedNorm hCn,
    ← ContinuousLinearMap.comp_apply (cfcSqrtCLM' C_n_inv) L u, ← e.sum_sq_inner_right (A u),
    obsHSNormSq_eq_sum_adjoint_basisFun C_pr L, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left A u (e j), ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ((A†) (e j)) u) 2

private lemma abs_obsWeightedInner_deriv_le (C_pr : M →L[ℝ] M)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) (u v : CMParamSpace C_pr) :
    |obsWeightedInner C_n_inv (L u) (L v)| ≤ obsHSNormSq C_pr C_n_inv L * ‖u‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity [obsHSNormSq_nonneg C_pr C_n_inv L])
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_obsWeightedInner_le hCn (L u) (L v)) 2
  rw [mul_pow, sq_obsWeightedNorm hCn, sq_obsWeightedNorm hCn] at h1
  have h2 := mul_le_mul (obsWeightedNormSq_le_obsHSNormSq_mul_norm_sq C_pr hCn L u)
    (obsWeightedNormSq_le_obsHSNormSq_mul_norm_sq C_pr hCn L v) (obsWeightedNormSq_nonneg hCn _)
    (mul_nonneg (obsHSNormSq_nonneg _ _ _) (sq_nonneg _))
  exact h1.trans (h2.trans_eq (by ring))

private lemma sum_obsWeightedNormSq_le_obsHSNormSq (C_pr : M →L[ℝ] M)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) {k : ℕ} {u : Fin k → CMParamSpace C_pr}
    (hu : Orthonormal ℝ u) :
    ∑ i : Fin k, obsWeightedNormSq C_n_inv (L (u i)) ≤ obsHSNormSq C_pr C_n_inv L := by
  let e := EuclideanSpace.basisFun (Fin d_y) ℝ
  let A := cfcSqrtCLM' C_n_inv ∘L L
  have hterm (i : Fin k) : obsWeightedNormSq C_n_inv (L (u i)) =
      ∑ j : Fin d_y, ‖⟪u i, (A†) (e j)⟫_ℝ‖ ^ 2 := by
    rw [← sq_obsWeightedNorm hCn, ← norm_cfcSqrtCLM'_eq_obsWeightedNorm hCn,
      ← ContinuousLinearMap.comp_apply (cfcSqrtCLM' C_n_inv) L (u i),
      ← e.sum_sq_inner_right (A (u i))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left A (u i) (e j), real_inner_comm,
        Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [Finset.sum_comm, obsHSNormSq_eq_sum_adjoint_basisFun C_pr L]
  exact Finset.sum_le_sum fun j _ ↦ hu.sum_inner_products_le (s := Finset.univ) ((A†) (e j))

private def expectedPPGNHReady [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) : Prop :=
  C_n_inv.IsPositive ∧
    Integrable (fun m ↦ obsHSNormSq C_pr C_n_inv (DG m)) μ ∧
    ∀ u v : CMParamSpace C_pr,
      Integrable (fun m ↦ obsWeightedInner C_n_inv (DG m u) (DG m v)) μ

/-- Continuous symmetric bilinear form `(u, v) ↦ ∫ ⟪DG(m) u, C_n⁻¹ DG(m) v⟫ dμ` defining the
expected prior-preconditioned Gauss–Newton Hessian `H_A` (`eq:jtj_eigenvalue`), totalizing to `0`
outside the integrable positive regime. -/
def expectedPPGNHBilin [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr →L[ℝ] ℝ :=
  @dite _ (expectedPPGNHReady μ C_pr C_n_inv DG) (Classical.propDecidable _)
    (fun h ↦ LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun u v ↦ ∫ m, obsWeightedInner C_n_inv (DG m u) (DG m v) ∂μ)
        (fun u₁ u₂ v ↦ by
          simp_rw [map_add, obsWeightedInner_add_left]
          exact integral_add (h.2.2 u₁ v) (h.2.2 u₂ v))
        (fun c u v ↦ by
          simp_rw [map_smul, obsWeightedInner_smul_left, smul_eq_mul]
          exact integral_const_mul c _)
        (fun u v₁ v₂ ↦ by
          simp_rw [map_add, obsWeightedInner_add_right]
          exact integral_add (h.2.2 u v₁) (h.2.2 u v₂))
        (fun c u v ↦ by
          simp_rw [map_smul, obsWeightedInner_smul_right, smul_eq_mul]
          exact integral_const_mul c _))
      (∫ m, obsHSNormSq C_pr C_n_inv (DG m) ∂μ) fun u v ↦ by
        simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]
        calc |∫ m, obsWeightedInner C_n_inv (DG m u) (DG m v) ∂μ|
            ≤ ∫ m, |obsWeightedInner C_n_inv (DG m u) (DG m v)| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ m, obsHSNormSq C_pr C_n_inv (DG m) * ‖u‖ * ‖v‖ ∂μ :=
              integral_mono (h.2.2 u v).abs ((h.2.1.mul_const ‖u‖).mul_const ‖v‖)
                fun m ↦ abs_obsWeightedInner_deriv_le C_pr h.1 (DG m) u v
          _ = (∫ m, obsHSNormSq C_pr C_n_inv (DG m) ∂μ) * ‖u‖ * ‖v‖ := by
              rw [integral_mul_const, integral_mul_const])
    (fun _ ↦ 0)

/-- Evaluation of `expectedPPGNHBilin` in the positive integrable regime. -/
theorem expectedPPGNHBilin_apply [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hInt : Integrable (fun m ↦ obsHSNormSq C_pr C_n_inv (DG m)) μ)
    (hInt_uv : ∀ u v : CMParamSpace C_pr,
      Integrable (fun m ↦ obsWeightedInner C_n_inv (DG m u) (DG m v)) μ)
    (u v : CMParamSpace C_pr) :
    expectedPPGNHBilin μ C_pr C_n_inv DG u v =
      ∫ m, obsWeightedInner C_n_inv (DG m u) (DG m v) ∂μ := by
  have h : expectedPPGNHReady μ C_pr C_n_inv DG := ⟨hCn, hInt, hInt_uv⟩
  simp [expectedPPGNHBilin, h]

/-- The expected prior-preconditioned Gauss–Newton Hessian
`H_A = E_{M ~ μ}[H(M)] : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr` (`eq:jtj_eigenvalue`),
constructed via Riesz representation of `expectedPPGNHBilin`. -/
def expectedPPGNH [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr :=
  InnerProductSpace.continuousLinearMapOfBilin (expectedPPGNHBilin μ C_pr C_n_inv DG)

/-- Definitional unfolding of `expectedPPGNH`. -/
theorem expectedPPGNH_def [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    expectedPPGNH μ C_pr C_n_inv DG =
      InnerProductSpace.continuousLinearMapOfBilin (expectedPPGNHBilin μ C_pr C_n_inv DG) := by rfl

/-- Riesz integral identity `⟪H_A u, v⟫_{H_μ} = ∫ ⟪DG(m) u, C_n⁻¹ DG(m) v⟫ dμ`. -/
theorem inner_expectedPPGNH_eq_integral [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hInt : Integrable (fun m ↦ obsHSNormSq C_pr C_n_inv (DG m)) μ)
    (hInt_uv : ∀ u v : CMParamSpace C_pr,
      Integrable (fun m ↦ obsWeightedInner C_n_inv (DG m u) (DG m v)) μ)
    (u v : CMParamSpace C_pr) :
    ⟪expectedPPGNH μ C_pr C_n_inv DG u, v⟫_ℝ =
      ∫ m, obsWeightedInner C_n_inv (DG m u) (DG m v) ∂μ := by
  rw [expectedPPGNH_def, InnerProductSpace.continuousLinearMapOfBilin_apply,
    expectedPPGNHBilin_apply μ C_pr hCn hInt hInt_uv]

/-- Positivity of `expectedPPGNH`. -/
theorem isPositive_expectedPPGNH [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    (expectedPPGNH μ C_pr C_n_inv DG).IsPositive := by
  by_cases h : expectedPPGNHReady μ C_pr C_n_inv DG
  · rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe]
      rw [inner_expectedPPGNH_eq_integral μ C_pr h.1 h.2.1 h.2.2, real_inner_comm,
        inner_expectedPPGNH_eq_integral μ C_pr h.1 h.2.1 h.2.2]
      exact integral_congr_ae (ae_of_all μ fun m ↦ obsWeightedInner_comm h.1.isSelfAdjoint _ _)
    · rw [inner_expectedPPGNH_eq_integral μ C_pr h.1 h.2.1 h.2.2]
      exact integral_nonneg fun m ↦ obsWeightedNormSq_nonneg h.1 (DG m u)
  · rw [show expectedPPGNH μ C_pr C_n_inv DG = 0 by simp [expectedPPGNH_def, expectedPPGNHBilin, h]]
    exact ContinuousLinearMap.isPositive_zero

/-- Self-adjointness of `expectedPPGNH`. -/
theorem isSelfAdjoint_expectedPPGNH [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    IsSelfAdjoint (expectedPPGNH μ C_pr C_n_inv DG) :=
  (isPositive_expectedPPGNH μ C_pr C_n_inv DG).isSelfAdjoint

/-- Trace-class membership of `expectedPPGNH`. -/
theorem expectedPPGNH_mem_traceClass [MeasurableSpace M] (μ : Measure M) (C_pr : M →L[ℝ] M)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) :
    expectedPPGNH μ C_pr C_n_inv DG ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (CMParamSpace C_pr) (CMParamSpace C_pr)).finiteSubmodule := by
  by_cases h : expectedPPGNHReady μ C_pr C_n_inv DG
  · rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    refine lt_of_le_of_lt ?_ ENNReal.ofReal_lt_top
      (b := ENNReal.ofReal (h1DerivNormSq μ C_pr C_n_inv DG))
    rw [ContinuousLinearMap.nuclearENorm_eq_iSup_kyFanGauge]; refine iSup_le fun k ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal
      (((isPositive_expectedPPGNH μ C_pr C_n_inv DG).kyFanGauge_le_iff).2 fun m _ u hu ↦ ?_)
    have hterm (i : Fin m) : RCLike.re ⟪u i, expectedPPGNH μ C_pr C_n_inv DG (u i)⟫_ℝ =
        ∫ x, obsWeightedInner C_n_inv (DG x (u i)) (DG x (u i)) ∂μ := by
      rw [RCLike.re_to_real, real_inner_comm,
        inner_expectedPPGNH_eq_integral μ C_pr h.1 h.2.1 h.2.2]
    simp_rw [hterm]
    rw [← integral_finsetSum _ fun i _ ↦ h.2.2 (u i) (u i), h1DerivNormSq_def]
    exact integral_mono (integrable_finsetSum _ fun i _ ↦ h.2.2 (u i) (u i)) h.2.1
      fun x ↦ sum_obsWeightedNormSq_le_obsHSNormSq C_pr h.1 (DG x) hu
  · rw [show expectedPPGNH μ C_pr C_n_inv DG = 0 by simp [expectedPPGNH_def, expectedPPGNHBilin, h]]
    exact Submodule.zero_mem _

private lemma countable_of_hilbertBasis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] (b : HilbertBasis ι ℝ H) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (2⁻¹ : ℝ))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℝ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

/-- Exact trace identity `(expectedPPGNH μ C_pr C_n_inv DG).operatorTrace =
h1DerivNormSq μ C_pr C_n_inv DG` on any second-countable Hilbert space `M`. -/
theorem operatorTrace_expectedPPGNH [SecondCountableTopology M] [MeasurableSpace M]
    (μ : Measure M) (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hInt : Integrable (fun m ↦ obsHSNormSq C_pr C_n_inv (DG m)) μ)
    (hInt_uv : ∀ u v : CMParamSpace C_pr,
      Integrable (fun m ↦ obsWeightedInner C_n_inv (DG m u) (DG m v)) μ) :
    (expectedPPGNH μ C_pr C_n_inv DG).operatorTrace = h1DerivNormSq μ C_pr C_n_inv DG := by
  let b := (exists_hilbertBasis ℝ (CMParamSpace C_pr)).choose_spec.choose
  have := countable_of_hilbertBasis b
  have htc_H := expectedPPGNH_mem_traceClass μ C_pr C_n_inv DG
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc_H b,
    h1DerivNormSq_def]
  have hnn (i) : 0 ≤ ⟪b i, expectedPPGNH μ C_pr C_n_inv DG (b i)⟫_ℝ := by
    rw [real_inner_comm, inner_expectedPPGNH_eq_integral μ C_pr hCn hInt hInt_uv]
    exact integral_nonneg fun m ↦ obsWeightedNormSq_nonneg hCn (DG m (b i))
  have hsum := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htc_H b
  have henn : (∑' i, ENNReal.ofReal ⟪b i, expectedPPGNH μ C_pr C_n_inv DG (b i)⟫_ℝ) =
      ENNReal.ofReal (∫ m, obsHSNormSq C_pr C_n_inv (DG m) ∂μ) := by
    have hterm (i) : ENNReal.ofReal ⟪b i, expectedPPGNH μ C_pr C_n_inv DG (b i)⟫_ℝ =
        ∫⁻ m, ENNReal.ofReal (obsWeightedNormSq C_n_inv (DG m (b i))) ∂μ := by
      rw [real_inner_comm, inner_expectedPPGNH_eq_integral μ C_pr hCn hInt hInt_uv,
        ofReal_integral_eq_lintegral_ofReal (hInt_uv (b i) (b i))
          (ae_of_all μ fun m ↦ obsWeightedNormSq_nonneg hCn (DG m (b i)))]
      rfl
    simp_rw [hterm]
    have hmeas (i) :
        AEMeasurable (fun m ↦ ENNReal.ofReal (obsWeightedNormSq C_n_inv (DG m (b i)))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hInt_uv (b i) (b i)).aemeasurable
    rw [← lintegral_tsum hmeas,
      ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all μ fun m ↦ obsHSNormSq_nonneg _ _ _)]
    refine lintegral_congr fun m ↦ ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ obsWeightedNormSq_nonneg hCn _)
        (summable_obsWeightedNormSq_onb C_pr hCn (DG m) b),
      obsHSNormSq_eq_tsum_onb C_pr hCn (DG m) b]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at henn
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn)
    (integral_nonneg fun m ↦ obsHSNormSq_nonneg _ _ _)).mp henn

/-- For positive invertible `C_n_inv`, `MemGaussianH1` implies integrability of every bilinear
derivative pairing `m ↦ obsWeightedInner C_n_inv (DG m u) (DG m v)`. -/
theorem MemGaussianH1.integrable_obsWeightedInner_deriv [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {C_pr : M →L[ℝ] M}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv)
    {G : M → Y_obs} {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hG : MemGaussianH1 C_pr C_n_inv G DG) (u v : CMParamSpace C_pr) :
    Integrable (fun m ↦ obsWeightedInner C_n_inv (DG m u) (DG m v)) (priorMeasure C_pr) := by
  obtain ⟨e_obs, he_obs⟩ := exists_isObsONB hCn hInv
  have hpt (m : M) : obsWeightedInner C_n_inv (DG m u) (DG m v) =
      ∑ j : Fin d_y, ⟪stochasticAdjoint C_pr C_n_inv (DG m) (e_obs j), u⟫_ℝ *
        ⟪stochasticAdjoint C_pr C_n_inv (DG m) (e_obs j), v⟫_ℝ := by
    rw [obsWeightedInner_eq_inner_obsBasisAdjoint he_obs, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, obsBasisAdjoint_apply_coord, obsBasisAdjoint_apply_coord,
      obsWeightedInner_comm hCn.isSelfAdjoint (e_obs j) (DG m u),
      obsWeightedInner_comm hCn.isSelfAdjoint (e_obs j) (DG m v),
      ← inner_stochasticAdjoint C_pr hCn.isSelfAdjoint,
      ← inner_stochasticAdjoint C_pr hCn.isSelfAdjoint, mul_comm]
  simp_rw [hpt]
  refine integrable_finsetSum _ fun j _ ↦ ?_
  have hu : MemLp (fun m ↦ ⟪stochasticAdjoint C_pr C_n_inv (DG m) (e_obs j), u⟫_ℝ) 2
      (priorMeasure C_pr) :=
    ((innerSL ℝ u).comp_memLp' (hG.coord_mem (e_obs j)).memLp_deriv).ae_eq
      (ae_of_all _ fun m ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
  have hv : MemLp (fun m ↦ ⟪stochasticAdjoint C_pr C_n_inv (DG m) (e_obs j), v⟫_ℝ) 2
      (priorMeasure C_pr) :=
    ((innerSL ℝ v).comp_memLp' (hG.coord_mem (e_obs j)).memLp_deriv).ae_eq
      (ae_of_all _ fun m ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
  exact hu.integrable_mul hv

private lemma integrable_obsHSNormSq_comp_right [SecondCountableTopology M] [MeasurableSpace M]
    (μ : Measure M) (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hInt : Integrable (fun m ↦ obsHSNormSq C_pr C_n_inv (DG m)) μ)
    (hInt_uv : ∀ u v : CMParamSpace C_pr,
      Integrable (fun m ↦ obsWeightedInner C_n_inv (DG m u) (DG m v)) μ)
    (Q : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) :
    Integrable (fun m ↦ obsHSNormSq C_pr C_n_inv (DG m ∘L Q)) μ := by
  let b := (exists_hilbertBasis ℝ (CMParamSpace C_pr)).choose_spec.choose
  have := countable_of_hilbertBasis b
  have hasm : AEStronglyMeasurable (fun m ↦ obsHSNormSq C_pr C_n_inv (DG m ∘L Q)) μ := by
    have hmeas : AEMeasurable (fun m ↦ ∑' i,
        ENNReal.ofReal (obsWeightedNormSq C_n_inv (DG m (Q (b i))))) μ :=
      AEMeasurable.tsum fun i ↦
        ENNReal.measurable_ofReal.comp_aemeasurable (hInt_uv (Q (b i)) (Q (b i))).aemeasurable
    refine (ENNReal.measurable_toReal.comp_aemeasurable hmeas).aestronglyMeasurable.congr
      (ae_of_all μ fun m ↦ ?_)
    dsimp only [Function.comp_apply]
    simp_rw [← ContinuousLinearMap.comp_apply (DG m) Q (b _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ obsWeightedNormSq_nonneg hCn _)
        (summable_obsWeightedNormSq_onb C_pr hCn (DG m ∘L Q) b),
      ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ obsWeightedNormSq_nonneg hCn _),
      obsHSNormSq_eq_tsum_onb C_pr hCn (DG m ∘L Q) b]
  refine (hInt.const_mul (‖Q‖ ^ 2)).mono' hasm (ae_of_all μ fun m ↦ ?_)
  rw [Real.norm_of_nonneg (obsHSNormSq_nonneg _ _ _),
    obsHSNormSq_eq_sum_adjoint_basisFun C_pr (DG m ∘L Q),
    obsHSNormSq_eq_sum_adjoint_basisFun C_pr (DG m), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((Q†).le_opNorm _ |>.trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])) 2

/-- Right-composition conjugation identity `expectedPPGNH (DG ∘L Q) = Q† ∘L expectedPPGNH DG ∘L Q`.
-/
theorem expectedPPGNH_comp_right [SecondCountableTopology M] [MeasurableSpace M]
    (μ : Measure M) (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hInt : Integrable (fun m ↦ obsHSNormSq C_pr C_n_inv (DG m)) μ)
    (hInt_uv : ∀ u v : CMParamSpace C_pr,
      Integrable (fun m ↦ obsWeightedInner C_n_inv (DG m u) (DG m v)) μ)
    (Q : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) :
    expectedPPGNH μ C_pr C_n_inv (fun m ↦ DG m ∘L Q) =
      Q† ∘L expectedPPGNH μ C_pr C_n_inv DG ∘L Q := by
  have hIntQ := integrable_obsHSNormSq_comp_right μ C_pr hCn hInt hInt_uv Q
  apply ContinuousLinearMap.ext; intro u; refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_expectedPPGNH_eq_integral μ C_pr hCn hIntQ (fun u v ↦ hInt_uv (Q u) (Q v)),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left,
    inner_expectedPPGNH_eq_integral μ C_pr hCn hInt hInt_uv]
  rfl

/-- **Complementary-projection trace bound (`eq:orm_upper_bound`, `appendix.tex:80-94`)**:
`‖G - G_r‖²_{L²_μ(M; Y)} ≤ Tr_{H_μ}((I - Ψ_r Ψ_r^*) H_A (I - Ψ_r Ψ_r^*))`. -/
theorem optimalReducedMap_l2_le_trace_compl [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive) (hInv : IsUnit C_n_inv)
    {G : M → Y_obs} {DG : M → CMParamSpace C_pr →L[ℝ] Y_obs}
    (hG : MemGaussianH1 C_pr C_n_inv G DG)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    l2PriorNormSq (priorMeasure C_pr) C_n_inv
        (fun m ↦ G m - optimalReducedMap (priorMeasure C_pr) (reducedProj C_pr ψ E_r) G m) ≤
      ((1 - paramProjCM ψ) ∘L expectedPPGNH (priorMeasure C_pr) C_pr C_n_inv DG ∘L
        (1 - paramProjCM ψ)).operatorTrace := by
  set μ := priorMeasure C_pr
  set P := reducedProj C_pr ψ E_r
  set Q_H := (1 : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) - paramProjCM ψ
  obtain ⟨v, hv⟩ := exists_obsOrthonormalBasis hCn hInv
  have hQ_adj : Q_H† = Q_H := by
    rw [map_sub, ContinuousLinearMap.adjoint_one,
      adjoint_eq_of_isSelfAdjoint' (isSelfAdjoint_paramProjCM ψ)]
  have hlhs : l2PriorNormSq μ C_n_inv (fun m ↦ G m - optimalReducedMap μ P G m) =
      ∑ j : Fin d_y, ∫ m, (obsWeightedInner C_n_inv (v j) (G m) -
        optimalReducedMap μ P (fun x ↦ obsWeightedInner C_n_inv (v j) (G x)) m) ^ 2 ∂μ := by
    rw [l2PriorNormSq_def]
    have hae : ∀ᵐ m ∂μ, obsWeightedNormSq C_n_inv (G m - optimalReducedMap μ P G m) =
        ∑ j : Fin d_y, (obsWeightedInner C_n_inv (v j) (G m) -
          optimalReducedMap μ P (fun x ↦ obsWeightedInner C_n_inv (v j) (G x)) m) ^ 2 := by
      filter_upwards [optimalReducedMap_ae_integrable hPos htc hψ hExt (hG.memLp_val hCn hInv)]
        with m hm
      rw [obsWeightedNormSq_eq_sum_yONB hCn hv]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [obsWeightedInner_apply, map_sub, inner_sub_right, ← obsWeightedInner_apply,
          ← obsWeightedInner_apply, optimalReducedMap_obsWeightedInner μ P C_n_inv G (v j) m hm]
    rw [integral_congr_ae hae]
    exact integral_finsetSum _ fun j _ ↦
      ((hG.coord_mem (v j)).memLp_val.sub
        (optimalReducedMap_memLp hPos htc hψ hExt (hG.coord_mem (v j)).memLp_val)).integrable_sq
  have hrhs_eq : ∑ j : Fin d_y, ∫ m, ‖Q_H (stochasticAdjoint C_pr C_n_inv (DG m) (v j))‖ ^ 2 ∂μ =
      h1DerivNormSq μ C_pr C_n_inv (fun m ↦ DG m ∘L Q_H) := by
    have hmem (j : Fin d_y) :
        Integrable (fun m ↦ ‖Q_H (stochasticAdjoint C_pr C_n_inv (DG m) (v j))‖ ^ 2) μ :=
      (Q_H.comp_memLp' (hG.coord_mem (v j)).memLp_deriv).norm.integrable_sq
    rw [h1DerivNormSq_def, ← integral_finsetSum _ fun j _ ↦ hmem j]
    refine integral_congr_ae (ae_of_all μ fun m ↦ ?_)
    dsimp only; rw [obsHSNormSq_eq_sum_yONB C_pr hCn _ hv]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [stochasticAdjoint_apply, stochasticAdjoint_apply, ContinuousLinearMap.adjoint_comp,
        hQ_adj, ContinuousLinearMap.comp_apply]
  have hInt := hG.integrable_obsHSNormSq hCn hInv
  have hInt_uv := hG.integrable_obsWeightedInner_deriv hCn hInv
  have htr : (Q_H ∘L expectedPPGNH μ C_pr C_n_inv DG ∘L Q_H).operatorTrace =
      h1DerivNormSq μ C_pr C_n_inv (fun m ↦ DG m ∘L Q_H) := by
    have hconj := expectedPPGNH_comp_right μ C_pr hCn hInt hInt_uv Q_H
    rw [hQ_adj] at hconj; rw [← hconj]
    exact operatorTrace_expectedPPGNH μ C_pr hCn
      (integrable_obsHSNormSq_comp_right μ C_pr hCn hInt hInt_uv Q_H)
      fun u v ↦ hInt_uv (Q_H u) (Q_H v)
  rw [hlhs, htr, ← hrhs_eq]
  exact Finset.sum_le_sum fun j _ ↦ subspace_poincare_scalar hPos htc hψ hExt (hG.coord_mem (v j))

end ExpectedPPGNH

end Papers.arxiv_2403_08220

end
