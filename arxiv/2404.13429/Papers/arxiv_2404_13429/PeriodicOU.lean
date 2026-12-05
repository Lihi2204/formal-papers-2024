module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Papers.arxiv_2404_13429.PeriodicAdjoint

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.MultiIto
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Phase-Transversal OU Expansion, Matrix Itô Integrals, and Covariance Evolution

Phase-transversal SDE first-order expansion, multidimensional Brownian Itô stochastic integrals,
variation-of-constants Ornstein–Uhlenbeck process, Itô cross-covariance identities, and
deterministic rescaled covariance evolution along hyperbolic periodic orbits (Ahsan, Dankowicz,
and Kuehn, `arXiv:2404.13429v1`, first part of Section 2.1.2) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.fderiv_phase_at_orbit`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.fderiv_phase_at_orbit_tangent`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.fderiv_transversal_at_orbit`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.exists_firstOrder_ou_expansion`:
  Proposition 2.11 (`\label{eq:OUprocess}`).
* `Papers.«arxiv-2404.13429».PeriodicOrbit.noiseG`,
  `Papers.«arxiv-2404.13429».PeriodicOrbit.periodNoiseGram`,
  `Papers.«arxiv-2404.13429».PeriodicOrbit.fundMat_mul_integral_noiseG_succ`: back-propagated
  diffusion matrix and shifted Gramian identities `(475)`.
* `Papers.«arxiv-2404.13429».detMatrixIto`,
  `Papers.«arxiv-2404.13429».memLp_detMatrixIto_coord`,
  `Papers.«arxiv-2404.13429».integral_detMatrixIto_eq_zero`,
  `Papers.«arxiv-2404.13429».integral_vecMulVec_detMatrixIto`,
  `Papers.«arxiv-2404.13429».detMatrixIto_const_mul_indist`: matrix Itô calculus and
  stochastic equalities `\label{stoch_equality_1}`, `\label{stoch_equality_2}`.
* `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.ouTransversalProcessRaw`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.ouTransversalProcess`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.ouTransversalProcessRaw_indist`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.covEvol`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.rescaledCov_ouTransversalProcess`:
  Brownian OU variation-of-constants processes `(432)–(435)` and rescaled covariance formula
  `\label{eq:cov_def}` / `\label{eq:Ctr_integral}`.

## Source correspondence

- `arXiv:2404.13429v1`, Section 2.1.2 (lines 404–475 of `AhsanDankowiczKuehn.tex`):
  `\label{eq:sde_first}`, `\label{eq:OUprocess}`, `(432)–(435)`, `\label{eq:cov_def}`,
  `\label{eq:Ctr_integral}`, `\label{stoch_equality_1}`, `\label{stoch_equality_2}`.

## Formalization notes

None in the slice formalized in this module; see `Papers/arxiv-2404.13429/PeriodicCovariance.lean`
and `README.md#formalization-notes` for `(498)` and Corollary 2.16.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory intervalIntegral TauCeti TauCeti.Probability
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2404_13429

section MatrixHelpers

private noncomputable def matrixPiCLE (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def matrixEntryCLM (a b : ℕ) (i : Fin a) (j : Fin b) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a ↦ Fin b → ℝ) i)).comp
    (matrixPiCLE a b).toContinuousLinearMap

private theorem continuous_matrix_iff {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} : Continuous M ↔ ∀ i j, Continuous (fun x ↦ M x i j) :=
  ⟨fun hM i j ↦ (matrixEntryCLM a b i j).continuous.comp hM,
    fun h ↦ (matrixPiCLE a b).symm.continuous.comp (continuous_pi fun i ↦ continuous_pi (h i))⟩

private theorem continuous_matrix_mul {X : Type*} [TopologicalSpace X] {a b c : ℕ}
    {A : X → Matrix (Fin a) (Fin b) ℝ} {B : X → Matrix (Fin b) (Fin c) ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x ↦ A x * B x) := by
  rw [continuous_matrix_iff]; intro i k; simp only [Matrix.mul_apply]
  have := fun j : Fin b ↦ (continuous_matrix_iff.mp hA i j).mul (continuous_matrix_iff.mp hB j k)
  fun_prop

private theorem continuous_matrix_transpose {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {A : X → Matrix (Fin a) (Fin b) ℝ} (hA : Continuous A) : Continuous (fun x ↦ (A x)ᵀ) :=
  continuous_matrix_iff.mpr fun i j ↦ continuous_matrix_iff.mp hA j i

private noncomputable def rectMatToCLMCLE (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] (EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)
          map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
          map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }
      map_add' := fun _ _ ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun _ _ ↦ by ext v i; simp [Matrix.smul_mulVec] }

private noncomputable def toEuclideanCLE_cov (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private theorem integral_matrix_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a b : ℕ} {φ : Ω → Matrix (Fin a) (Fin b) ℝ}
    (hφ : ∀ i k, Integrable (fun ω ↦ φ ω i k) P) (i : Fin a) (k : Fin b) :
    (∫ ω, φ ω ∂P) i k = ∫ ω, φ ω i k ∂P :=
  have hpi := integrable_pi_iff.mpr fun r ↦ integrable_pi_iff.mpr (hφ r)
  ((matrixEntryCLM a b i k).integral_comp_comm
    ((matrixPiCLE a b).symm.integrable_comp_iff.mpr hpi)).symm

private theorem intervalIntegral_matrix_apply {a b : ℕ} {φ : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hφ : Continuous φ) (u v : ℝ) (i : Fin a) (k : Fin b) :
    (∫ s in u..v, φ s) i k = ∫ s in u..v, φ s i k :=
  ((matrixEntryCLM a b i k).intervalIntegral_comp_comm (hφ.intervalIntegrable u v)).symm

end MatrixHelpers

/-! ### Part 1: Proposition 2.11 — First-Order Phase-Transversal Expansion -/

namespace HyperbolicPeriodicOrbit

variable {n m : ℕ} (o : HyperbolicPeriodicOrbit n)

private theorem fderiv_phase_mul_denom {U : Set (EuclideanSpace ℝ (Fin n))}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hx : x ∈ U)
    (hτ_diff : DifferentiableAt ℝ τ x) (horth : ∀ y ∈ U, ⟪o.adjointSol (τ y), y - o.γ (τ y)⟫ = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ τ x v * (o.T + ⟪o.adjointSol (τ x),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (τ x)) (x - o.γ (τ x))⟫) =
      ⟪o.adjointSol (τ x), v⟫ := by
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + s • v
  have hc0 : c 0 = x := by simp [c]
  have hc_d : HasDerivAt c v 0 := by
    simpa [c, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hτ_s : HasDerivAt (fun s ↦ τ (c s)) (fderiv ℝ τ x v) 0 := by
    have hd := hτ_diff; rw [← hc0] at hd
    simpa [Function.comp_def, hc0] using hd.hasFDerivAt.comp_hasDerivAt 0 hc_d
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ⟪o.adjointSol (τ (c s)), c s - o.γ (τ (c s))⟫ = 0 := by
    filter_upwards [hc_d.continuousAt.preimage_mem_nhds (hc0.symm ▸ hU.mem_nhds hx)] with s hs
    exact horth (c s) hs
  have hadj_s : HasDerivAt (fun s ↦ o.adjointSol (τ (c s))) (-(fderiv ℝ τ x v •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (τ x))ᵀ (o.adjointSol (τ x)))) 0 := by
    simpa [Function.comp_def, hc0, smul_neg] using (o.hasDerivAt_adjointSol (τ (c 0))).scomp 0 hτ_s
  have htr_s : HasDerivAt (fun s ↦ c s - o.γ (τ (c s)))
      (v - (fderiv ℝ τ x v * o.T) • o.f (o.γ (τ x))) 0 := by
    simpa only [hc0] using (o.hasDerivAt_transversal_and_proj_eq hc_d hτ_s hev).1
  have heq := (HasDerivAt.inner ℝ hadj_s htr_s).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun _ hs ↦ hs))
  rw [hc0, inner_sub_right, inner_smul_right, o.inner_adjointSol_f (τ x), inner_neg_left,
    inner_smul_left, RCLike.conj_to_real, inner_toEuclideanCLM_transpose] at heq; linarith

/-- Fréchet derivative of a local phase map $\tau$ at $\gamma(t_0)$:
$\mathrm{D}\tau(\gamma(t_0)) v = T^{-1} \langle \lambda(t_0), v\rangle$. -/
theorem fderiv_phase_at_orbit {U : Set (EuclideanSpace ℝ (Fin n))}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {t₀ : ℝ} (hU : IsOpen U) (hγ : o.γ t₀ ∈ U)
    (hτ_diff : DifferentiableAt ℝ τ (o.γ t₀)) (hτ0 : τ (o.γ t₀) = t₀)
    (horth : ∀ y ∈ U, ⟪o.adjointSol (τ y), y - o.γ (τ y)⟫ = 0) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ τ (o.γ t₀) v = o.T⁻¹ * ⟪o.adjointSol t₀, v⟫ := by
  have h := o.fderiv_phase_mul_denom hU hγ hτ_diff horth v
  rw [hτ0, sub_self, map_zero, inner_zero_right, add_zero] at h
  exact (eq_inv_mul_iff_mul_eq₀ o.hT.ne').mpr (by linarith)

/-- Zeroth-order phase rate along the orbit (`(421)–(423)`):
$\mathrm{D}\tau(\gamma(t_0)) (T f(\gamma(t_0))) = 1$. -/
theorem fderiv_phase_at_orbit_tangent {U : Set (EuclideanSpace ℝ (Fin n))}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {t₀ : ℝ} (hU : IsOpen U) (hγ : o.γ t₀ ∈ U)
    (hτ_diff : DifferentiableAt ℝ τ (o.γ t₀)) (hτ0 : τ (o.γ t₀) = t₀)
    (horth : ∀ y ∈ U, ⟪o.adjointSol (τ y), y - o.γ (τ y)⟫ = 0) :
    fderiv ℝ τ (o.γ t₀) (o.T • o.f (o.γ t₀)) = 1 := by
  rw [o.fderiv_phase_at_orbit hU hγ hτ_diff hτ0 horth, inner_smul_right,
    o.inner_adjointSol_f t₀, mul_one, inv_mul_cancel₀ o.hT.ne']

/-- Fréchet derivative of $x_{\mathrm{tr}}(y) = y - \gamma(\tau(y))$ at $\gamma(t_0)$ equals
$Q(t_0)$. -/
theorem fderiv_transversal_at_orbit {U : Set (EuclideanSpace ℝ (Fin n))}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {t₀ : ℝ} (hU : IsOpen U) (hγ : o.γ t₀ ∈ U)
    (hτ_diff : DifferentiableAt ℝ τ (o.γ t₀)) (hτ0 : τ (o.γ t₀) = t₀)
    (horth : ∀ y ∈ U, ⟪o.adjointSol (τ y), y - o.γ (τ y)⟫ = 0) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ y - o.γ (τ y)) (o.γ t₀) v = Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t₀) v := by
  have hγτ : HasFDerivAt (fun y ↦ o.γ (τ y))
      ((fderiv ℝ τ (o.γ t₀)).smulRight (o.T • o.f (o.γ t₀))) (o.γ t₀) :=
    ((o.hγ_ode (τ (o.γ t₀))).hasFDerivAt.comp (o.γ t₀) hτ_diff.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by simp [hτ0, smul_smul, mul_comm])
  have hsub : HasFDerivAt (fun y ↦ y - o.γ (τ y)) (ContinuousLinearMap.id ℝ _ -
      (fderiv ℝ τ (o.γ t₀)).smulRight (o.T • o.f (o.γ t₀))) (o.γ t₀) :=
    (hasFDerivAt_id (o.γ t₀)).sub hγτ
  rw [hsub.fderiv, o.toEuclideanCLM_proj_apply]
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, o.fderiv_phase_at_orbit hU hγ hτ_diff hτ0 horth, smul_smul]
  rw [show o.T⁻¹ * ⟪o.adjointSol t₀, v⟫ * o.T = ⟪o.adjointSol t₀, v⟫ by
    have := o.hT.ne'; field_simp]

private theorem exists_periodic_norm_bound {E : Type*} [SeminormedAddCommGroup E] {g : ℝ → E}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖g t‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun t ↦ ?_⟩
  have h1 := hB₀ (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h2 : g (Int.fract t) = g t := by
    simpa [Int.fract_add_floor, add_comm] using (hg_per.int_mul ⌊t⌋ (Int.fract t)).symm
  exact (h2 ▸ h1).trans (le_max_left _ _)

private theorem exists_quad_remainder_bound_closedBall (t₀ : ℝ) :
    ∃ L₂ : ℝ, 0 ≤ L₂ ∧ ∀ y ∈ Metric.closedBall (o.γ t₀) 1,
      ∀ x ∈ Metric.closedBall (o.γ t₀) 1,
        ‖o.f x - o.f y - fderiv ℝ o.f y (x - y)‖ ≤ L₂ * ‖x - y‖ ^ 2 := by
  let K := Metric.closedBall (o.γ t₀) 1
  have hf1 :
      ContDiff ℝ 1 (fun x ↦ matrixPiCLE n n ((toEuclideanCLE_cov n).symm (fderiv ℝ o.f x))) :=
    (matrixPiCLE n n).contDiff.comp
      ((toEuclideanCLE_cov n).symm.contDiff.comp (o.hf.fderiv_right (m := 1) (by norm_num)))
  obtain ⟨K₂, hK₂⟩ := hf1.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (o.γ t₀) 1)
  let E_df := (toEuclideanCLE_cov n).toContinuousLinearMap.comp
    (matrixPiCLE n n).symm.toContinuousLinearMap
  have hE_nn := ContinuousLinearMap.opNorm_nonneg E_df
  refine ⟨‖E_df‖ * (K₂ : ℝ), mul_nonneg hE_nn K₂.coe_nonneg, fun y hy x hx ↦ ?_⟩
  have hlip (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ K) :
      ‖fderiv ℝ o.f u - fderiv ℝ o.f y‖ ≤ (‖E_df‖ * (K₂ : ℝ)) * ‖u - y‖ := by
    rw [show fderiv ℝ o.f u - fderiv ℝ o.f y =
        E_df (matrixPiCLE n n ((toEuclideanCLE_cov n).symm (fderiv ℝ o.f u)) -
          matrixPiCLE n n ((toEuclideanCLE_cov n).symm (fderiv ℝ o.f y))) by simp [E_df, map_sub]]
    exact (E_df.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hK₂.norm_sub_le hu hy) hE_nn).trans_eq (by ring))
  let g (u : EuclideanSpace ℝ (Fin n)) := o.f u - fderiv ℝ o.f y u + fderiv ℝ o.f y y
  have hg_fd (u) : HasFDerivAt g (fderiv ℝ o.f u - fderiv ℝ o.f y) u :=
    (((o.hf.differentiable (by norm_num) u).hasFDerivAt).sub
      ((fderiv ℝ o.f y).hasFDerivAt (x := u))).add_const (fderiv ℝ o.f y y)
  have hseg : ∀ u ∈ segment ℝ y x, ‖fderiv ℝ g u‖ ≤ (‖E_df‖ * (K₂ : ℝ)) * ‖x - y‖ := fun u hu ↦ by
    rw [(hg_fd u).fderiv]
    refine (hlip u ((convex_closedBall (o.γ t₀) 1).segment_subset hy hx hu)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases hu with ⟨a, b, _, hb, hab, rfl⟩
    rw [show a • y + b • x - y = b • (x - y) by
      calc a • y + b • x - y = a • y + b • x - (a + b) • y := by rw [hab, one_smul]
        _ = b • (x - y) := by rw [add_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hmv := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ ↦ (hg_fd u).differentiableAt) hseg (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  rw [show g x - g y = o.f x - o.f y - fderiv ℝ o.f y (x - y) by
    dsimp [g]; rw [map_sub]; abel] at hmv
  simpa [sq, mul_assoc] using hmv

private theorem exists_lip_rectMat_closedBall (t₀ : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : ContDiff ℝ 1 F) :
    ∃ L_F : ℝ, 0 ≤ L_F ∧ ∀ y ∈ Metric.closedBall (o.γ t₀) 1,
      ∀ x ∈ Metric.closedBall (o.γ t₀) 1,
        ‖rectMatToCLMCLE n m (F x) - rectMatToCLMCLE n m (F y)‖ ≤ L_F * ‖x - y‖ := by
  obtain ⟨K_F, hKF⟩ := ((matrixPiCLE n m).contDiff.comp
    hF).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (o.γ t₀) 1)
  let E_F := (rectMatToCLMCLE n m).comp (matrixPiCLE n m).symm.toContinuousLinearMap
  have hE_nn := ContinuousLinearMap.opNorm_nonneg E_F
  refine ⟨‖E_F‖ * (K_F : ℝ), mul_nonneg hE_nn K_F.coe_nonneg, fun y hy x hx ↦ ?_⟩
  rw [show rectMatToCLMCLE n m (F x) - rectMatToCLMCLE n m (F y) =
      E_F (matrixPiCLE n m (F x) - matrixPiCLE n m (F y)) by simp [E_F, map_sub]]
  exact (E_F.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hKF.norm_sub_le hx hy) hE_nn).trans_eq (by ring))

private noncomputable def ouExpansionConst (T B : ℝ) : ℝ :=
  1 + 2 * B ^ 2 + (2 * T * B ^ 3 + T * B) + √T * (B ^ 2 + (6 / T) * B ^ 5)

private theorem firstOrder_ou_bound_at {U : Set (EuclideanSpace ℝ (Fin n))}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {B : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hB : 0 ≤ B) (hU : IsOpen U) (hxU : x ∈ U)
    (hτ_diff_x : DifferentiableAt ℝ τ x)
    (horth_all : ∀ y ∈ U, ⟪o.adjointSol (τ y), y - o.γ (τ y)⟫ = 0) (hz_le_two : ‖x - o.γ (τ x)‖ ≤ 2)
    (hdenom_ge : o.T / 2 ≤ o.T + ⟪o.adjointSol (τ x),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (τ x)) (x - o.γ (τ x))⟫)
    (hf_quad_x : ‖o.f x - o.f (o.γ (τ x)) - fderiv ℝ o.f (o.γ (τ x)) (x - o.γ (τ x))‖ ≤
      B * ‖x - o.γ (τ x)‖ ^ 2)
    (hF_lip_x : ‖rectMatToCLMCLE n m (F x) - rectMatToCLMCLE n m (F (o.γ (τ x)))‖ ≤
      B * ‖x - o.γ (τ x)‖)
    (hnorm_lam : ‖o.adjointSol (τ x)‖ ≤ B)
    (hnorm_A : ‖toEuclideanCLE_cov n (o.varCoeff (τ x))‖ ≤ B)
    (hnorm_Q : ‖toEuclideanCLE_cov n (o.proj (τ x))‖ ≤ B) (hnorm_f : ‖o.f (o.γ (τ x))‖ ≤ B)
    (hnorm_Fg : ‖rectMatToCLMCLE n m (F (o.γ (τ x)))‖ ≤ B) :
    0 < ouExpansionConst o.T B ∧
      |fderiv ℝ τ x (o.T • o.f x) - 1| ≤ ouExpansionConst o.T B * ‖x - o.γ (τ x)‖ ^ 2 ∧
      ∀ (σ : ℝ) (u : EuclideanSpace ℝ (Fin m)),
        ‖fderiv ℝ (fun y ↦ y - o.γ (τ y)) x
            (o.T • o.f x + (σ * √o.T) • WithLp.toLp 2 (F x *ᵥ u.ofLp)) -
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (τ x)) (x - o.γ (τ x)) +
            (σ * √o.T) • WithLp.toLp 2 ((o.proj (τ x) * F (o.γ (τ x))) *ᵥ u.ofLp))‖ ≤
          ouExpansionConst o.T B * (‖x - o.γ (τ x)‖ ^ 2 + |σ| * ‖x - o.γ (τ x)‖ * ‖u‖) := by
  have hT0 := o.hT.le; set C_τ := 2 * B ^ 2; set C_dr := 2 * o.T * B ^ 3 + o.T * B
  set C_df := √o.T * (B ^ 2 + (6 / o.T) * B ^ 5); set C := ouExpansionConst o.T B
  have hC_pos : 0 < C := by dsimp [C, ouExpansionConst]; positivity
  set t := τ x; set z := x - o.γ t
  set ψx := ⟪o.adjointSol t, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t) z⟫
  let Rf := o.T • (o.f x - o.f (o.γ t) - fderiv ℝ o.f (o.γ t) z)
  have hRf_eq : o.T • o.f x =
      o.T • o.f (o.γ t) + Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t) z + Rf := by
    rw [o.toEuclideanCLM_varCoeff t, smul_apply]; dsimp only [Rf]; rw [smul_sub, smul_sub]; abel
  have hRf_norm : ‖Rf‖ ≤ (o.T * B) * ‖z‖ ^ 2 := by
    dsimp only [Rf]; rw [norm_smul, Real.norm_of_nonneg hT0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hf_quad_x hT0
  have hdτ_f : (fderiv ℝ τ x (o.T • o.f x) - 1) * (o.T + ψx) = ⟪o.adjointSol t, Rf⟫ := by
    have hm := o.fderiv_phase_mul_denom hU hxU hτ_diff_x horth_all (o.T • o.f x)
    have hi : ⟪o.adjointSol t, o.T • o.f x⟫ = o.T + ψx + ⟪o.adjointSol t, Rf⟫ := by
      dsimp only [ψx]; rw [hRf_eq, inner_add_right, inner_add_right, inner_smul_right,
        o.inner_adjointSol_f t, mul_one]
    change fderiv ℝ τ x (o.T • o.f x) * (o.T + ψx) = _ at hm; linarith
  have hdτ_bd : |fderiv ℝ τ x (o.T • o.f x) - 1| ≤ C_τ * ‖z‖ ^ 2 := by
    have h1 : |fderiv ℝ τ x (o.T • o.f x) - 1| * (o.T / 2) ≤ B * ((o.T * B) * ‖z‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left (hdenom_ge.trans (le_abs_self _)) (abs_nonneg _)).trans
        ((by rw [← abs_mul, hdτ_f] : _ = |⟪o.adjointSol t, Rf⟫|).le.trans
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul hnorm_lam hRf_norm (norm_nonneg _) hB)))
    have hTne := o.hT.ne'
    exact ((le_div_iff₀ (half_pos o.hT)).mpr h1).trans_eq (by dsimp only [C_τ]; field_simp [hTne])
  refine ⟨hC_pos, hdτ_bd.trans (mul_le_mul_of_nonneg_right (by
    dsimp only [C, ouExpansionConst, C_τ]
    have h1 : 0 ≤ C_dr := by positivity
    have h2 : 0 ≤ C_df := by positivity
    linarith) (sq_nonneg _)), fun σ u ↦ ?_⟩
  have hxtr_fd (v : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun y ↦ y - o.γ (τ y)) x v = v - (fderiv ℝ τ x v * o.T) • o.f (o.γ t) := by
    have h0 := (o.hγ_ode t).hasFDerivAt.comp x hτ_diff_x.hasFDerivAt; rw [Function.comp_def] at h0
    have hsub : HasFDerivAt (fun y ↦ y - o.γ (τ y)) (ContinuousLinearMap.id ℝ _ -
        (fderiv ℝ τ x).smulRight (o.T • o.f (o.γ t))) x := (hasFDerivAt_id x).sub
      (h0.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [smul_smul, mul_comm]))
    rw [hsub.fderiv, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      smul_smul]
  have hdr_bd : ‖fderiv ℝ (fun y ↦ y - o.γ (τ y)) x (o.T • o.f x) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t) z‖ ≤ C_dr * ‖z‖ ^ 2 := by
    rw [hxtr_fd, show o.T • o.f x - (fderiv ℝ τ x (o.T • o.f x) * o.T) • o.f (o.γ t) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t) z =
        ((1 - fderiv ℝ τ x (o.T • o.f x)) * o.T) • o.f (o.γ t) + Rf by
      rw [hRf_eq, sub_mul, one_mul, sub_smul]; abel]
    have h1 : ‖((1 - fderiv ℝ τ x (o.T • o.f x)) * o.T) • o.f (o.γ t)‖ ≤
        (2 * o.T * B ^ 3) * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hT0, abs_sub_comm]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hdτ_bd hT0) hnorm_f (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [C_τ]; ring)
    exact (norm_add_le _ _).trans ((add_le_add h1 hRf_norm).trans_eq (by dsimp only [C_dr]; ring))
  let w_x := rectMatToCLMCLE n m (F x) u; let w_0 := rectMatToCLMCLE n m (F (o.γ t)) u
  have hw_sub : ‖w_x - w_0‖ ≤ B * ‖z‖ * ‖u‖ :=
    ((rectMatToCLMCLE n m (F x) - rectMatToCLMCLE n m (F (o.γ t))).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hF_lip_x (norm_nonneg _))
  have hw_x_bd : ‖w_x‖ ≤ (3 * B) * ‖u‖ := (norm_le_norm_sub_add w_x w_0).trans
    ((add_le_add hw_sub (ContinuousLinearMap.le_opNorm _ _)).trans ((add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le_two hB) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hnorm_Fg (norm_nonneg _))).trans_eq (by ring)))
  have hdτ_wx : |fderiv ℝ τ x w_x * o.T - ⟪o.adjointSol t, w_x⟫| ≤
      ((6 / o.T) * B ^ 4) * ‖z‖ * ‖u‖ := by
    have hm := o.fderiv_phase_mul_denom hU hxU hτ_diff_x horth_all w_x
    change fderiv ℝ τ x w_x * (o.T + ψx) = ⟪o.adjointSol t, w_x⟫ at hm
    have h1 : |fderiv ℝ τ x w_x| * (o.T / 2) ≤ B * ‖w_x‖ :=
      (mul_le_mul_of_nonneg_left (hdenom_ge.trans (le_abs_self _)) (abs_nonneg _)).trans
        ((by rw [← abs_mul, hm] : _ = |⟪o.adjointSol t, w_x⟫|).le.trans
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm_lam
            (norm_nonneg _))))
    have hdτ_le' : |fderiv ℝ τ x w_x| ≤ (2 / o.T) * B * ((3 * B) * ‖u‖) :=
      (((le_div_iff₀ (half_pos o.hT)).mpr h1).trans_eq (by field_simp)).trans
        (mul_le_mul_of_nonneg_left hw_x_bd (by positivity))
    have hψ_le : |ψx| ≤ B * (B * ‖z‖) := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hnorm_lam ((toEuclideanCLE_cov n (o.varCoeff t)).le_opNorm z |>.trans
        (mul_le_mul_of_nonneg_right hnorm_A (norm_nonneg _))) (norm_nonneg _) hB)
    rw [show fderiv ℝ τ x w_x * o.T - ⟪o.adjointSol t, w_x⟫ = -(fderiv ℝ τ x w_x * ψx) by linarith,
      abs_neg, abs_mul]
    exact (mul_le_mul hdτ_le' hψ_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hdf_unit : ‖fderiv ℝ (fun y ↦ y - o.γ (τ y)) x w_x -
      WithLp.toLp 2 ((o.proj t * F (o.γ t)) *ᵥ u.ofLp)‖ ≤ (B ^ 2 + (6 / o.T) * B ^ 5) * ‖z‖ *
        ‖u‖ := by
    rw [show WithLp.toLp 2 ((o.proj t * F (o.γ t)) *ᵥ u.ofLp) = Matrix.toEuclideanCLM (𝕜 := ℝ)
        (o.proj t) w_0 by ext i; simp [w_0, rectMatToCLMCLE, Matrix.mulVec_mulVec],
      show fderiv ℝ (fun y ↦ y - o.γ (τ y)) x w_x - Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) w_0 =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) (w_x - w_0) +
          (⟪o.adjointSol t, w_x⟫ - fderiv ℝ τ x w_x * o.T) • o.f (o.γ t) by
      rw [hxtr_fd, map_sub, o.toEuclideanCLM_proj_apply t w_x, sub_smul]; abel]
    have hq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t) (w_x - w_0)‖ ≤ B ^ 2 * ‖z‖ * ‖u‖ :=
      ((toEuclideanCLE_cov n (o.proj t)).le_opNorm _).trans
        ((mul_le_mul hnorm_Q hw_sub (norm_nonneg _) hB).trans_eq (by ring))
    have hf : ‖(⟪o.adjointSol t, w_x⟫ - fderiv ℝ τ x w_x * o.T) • o.f (o.γ t)‖ ≤
        ((6 / o.T) * B ^ 5) * ‖z‖ * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact (mul_le_mul hdτ_wx hnorm_f (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hq hf).trans_eq (by ring))
  have hdf_sc : ‖fderiv ℝ (fun y ↦ y - o.γ (τ y)) x ((σ * √o.T) • w_x) -
      (σ * √o.T) • WithLp.toLp 2 ((o.proj t * F (o.γ t)) *ᵥ u.ofLp)‖ ≤
      C_df * (|σ| * ‖z‖ * ‖u‖) := by
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hdf_unit (by positivity)).trans_eq (by dsimp only [C_df]; ring)
  have hwx_def : w_x = WithLp.toLp 2 (F x *ᵥ u.ofLp) := rfl
  have hCdr : C_dr ≤ C := by
    dsimp only [C, ouExpansionConst, C_dr]
    have h0 : 0 ≤ 1 + 2 * B ^ 2 := by positivity
    have h1 : 0 ≤ C_df := by positivity
    linarith
  have hCdf : C_df ≤ C := by
    dsimp only [C, ouExpansionConst, C_df]
    have h0 : 0 ≤ 1 + 2 * B ^ 2 := by positivity
    have h1 : 0 ≤ C_dr := by positivity
    linarith
  rw [← hwx_def, map_add, add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add hdr_bd hdf_sc)).trans
    ((add_le_add (mul_le_mul_of_nonneg_right hCdr (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hCdf (by positivity))).trans_eq (by ring))

/-- **Proposition 2.11** (`\label{eq:OUprocess}`): first-order phase rate and transversal
drift-diffusion expansion around $\gamma(t_0)$. -/
theorem exists_firstOrder_ou_expansion (t₀ : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : ContDiff ℝ 1 F) :
    ∃ (U₀ : Set (EuclideanSpace ℝ (Fin n))) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ),
      IsOpen U₀ ∧ o.γ t₀ ∈ U₀ ∧ ContDiffOn ℝ 1 τ U₀ ∧ τ (o.γ t₀) = t₀ ∧ 0 < C ∧
        ∀ x ∈ U₀,
          ⟪o.adjointSol (τ x), x - o.γ (τ x)⟫ = 0 ∧
          |fderiv ℝ τ x (o.T • o.f x) - 1| ≤ C * ‖x - o.γ (τ x)‖ ^ 2 ∧
          ∀ (σ : ℝ) (u : EuclideanSpace ℝ (Fin m)),
            ‖fderiv ℝ (fun y ↦ y - o.γ (τ y)) x
                (o.T • o.f x + (σ * √o.T) • WithLp.toLp 2 (F x *ᵥ u.ofLp)) -
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (τ x)) (x - o.γ (τ x)) +
                (σ * √o.T) • WithLp.toLp 2 ((o.proj (τ x) * F (o.γ (τ x))) *ᵥ u.ofLp))‖ ≤
              C * (‖x - o.γ (τ x)‖ ^ 2 + |σ| * ‖x - o.γ (τ x)‖ * ‖u‖) := by
  obtain ⟨U, _, τ, hU, hγU, _, _, hτ_cd, hτ0, hU_spec⟩ := o.exists_local_phase_decomposition t₀
  obtain ⟨L₂, _, hf_quad⟩ := o.exists_quad_remainder_bound_closedBall t₀
  obtain ⟨L_F, _, hF_lip⟩ := o.exists_lip_rectMat_closedBall t₀ hF
  obtain ⟨M_lam, _, hlam⟩ :=
    exists_periodic_norm_bound o.contDiff_adjointSol.continuous o.adjointSol_periodic
  obtain ⟨M_A, _, hA⟩ := exists_periodic_norm_bound
    ((toEuclideanCLE_cov n).continuous.comp o.continuous_varCoeff)
    (fun t ↦ congrArg (toEuclideanCLE_cov n) (o.varCoeff_periodic t))
  obtain ⟨M_Q, _, hQ⟩ := exists_periodic_norm_bound
    ((toEuclideanCLE_cov n).continuous.comp o.contDiff_proj.continuous)
    (fun t ↦ congrArg (toEuclideanCLE_cov n) (o.isPeriodic_proj t))
  obtain ⟨M_f, _, hf⟩ := exists_periodic_norm_bound
    (o.hf.continuous.comp o.contDiff_γ.continuous) (fun t ↦ congrArg o.f (o.hγ_per t))
  obtain ⟨M_Fg, _, hFg⟩ := exists_periodic_norm_bound
    ((rectMatToCLMCLE n m).continuous.comp (hF.continuous.comp o.contDiff_γ.continuous))
    (fun t ↦ congrArg (fun p ↦ rectMatToCLMCLE n m (F p)) (o.hγ_per t))
  let B := L₂ + L_F + M_lam + M_A + M_Q + M_f + M_Fg; have hB : 0 ≤ B := by positivity
  have hγτ_c : ContinuousOn (fun x ↦ o.γ (τ x)) U :=
    o.contDiff_γ.continuous.comp_continuousOn hτ_cd.continuousOn
  let ψ (x : EuclideanSpace ℝ (Fin n)) :=
    ⟪o.adjointSol (τ x), Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (τ x)) (x - o.γ (τ x))⟫
  have hψ_c : ContinuousOn ψ U :=
    ContinuousOn.inner (o.contDiff_adjointSol.continuous.comp_continuousOn hτ_cd.continuousOn)
      ((((toEuclideanCLE_cov n).continuous.comp o.continuous_varCoeff).comp_continuousOn
        hτ_cd.continuousOn).clm_apply (continuousOn_id.sub hγτ_c))
  let U₂ := U ∩ Metric.ball (o.γ t₀) 1 ∩ (fun x ↦ o.γ (τ x)) ⁻¹' Metric.ball (o.γ t₀) 1
  have hU₀ : IsOpen (U₂ ∩ ψ ⁻¹' Metric.ball (0 : ℝ) (o.T / 2)) :=
    (hψ_c.mono (Set.inter_subset_left.trans Set.inter_subset_left)).isOpen_inter_preimage
      ((hγτ_c.mono Set.inter_subset_left).isOpen_inter_preimage
        (hU.inter Metric.isOpen_ball) Metric.isOpen_ball) Metric.isOpen_ball
  have hT_pos := o.hT
  refine ⟨_, τ, ouExpansionConst o.T B, hU₀, ⟨⟨⟨hγU, Metric.mem_ball_self zero_lt_one⟩,
      by simp [hτ0]⟩, by simp [ψ, hτ0, half_pos o.hT]⟩, hτ_cd.mono (fun _ hx ↦ hx.1.1.1), hτ0,
    by dsimp [ouExpansionConst]; positivity, ?_⟩
  rintro x ⟨⟨⟨hxU, hx_ball⟩, hγx_ball⟩, hψ_ball⟩
  have horth_all : ∀ y ∈ U, ⟪o.adjointSol (τ y), y - o.γ (τ y)⟫ = 0 := fun y hy ↦ (hU_spec y hy).2.1
  have hz_le_two : ‖x - o.γ (τ x)‖ ≤ 2 := by
    have h1 : ‖x - o.γ t₀‖ < 1 := by simpa [dist_eq_norm] using hx_ball
    have h2 : ‖o.γ (τ x) - o.γ t₀‖ < 1 := by simpa [dist_eq_norm] using hγx_ball
    rw [show x - o.γ (τ x) = (x - o.γ t₀) - (o.γ (τ x) - o.γ t₀) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hdenom_ge : o.T / 2 ≤ o.T + ψ x := by
    have hmem : ψ x ∈ Metric.ball (0 : ℝ) (o.T / 2) := hψ_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem; linarith [neg_lt_of_abs_lt hmem]
  have hbound := o.firstOrder_ou_bound_at hB hU hxU
    ((hτ_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero) horth_all hz_le_two
    hdenom_ge ((hf_quad _ (Metric.ball_subset_closedBall hγx_ball) x
      (Metric.ball_subset_closedBall hx_ball)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _)))
    ((hF_lip _ (Metric.ball_subset_closedBall hγx_ball) x
      (Metric.ball_subset_closedBall hx_ball)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)))
    ((hlam _).trans (by dsimp [B]; linarith)) ((hA _).trans (by dsimp [B]; linarith))
    ((hQ _).trans (by dsimp [B]; linarith)) ((hf _).trans (by dsimp [B]; linarith))
    ((hFg _).trans (by dsimp [B]; linarith))
  exact ⟨horth_all x hxU, hbound.2.1, hbound.2.2⟩

end HyperbolicPeriodicOrbit

/-! ### Part 2: Multidimensional Brownian OU Process & Rescaled Covariance -/

namespace PeriodicOrbit

variable {n m : ℕ} (o : PeriodicOrbit n)

/-- Back-propagated diffusion matrix $G(s) = X^{-1}(s) F(\gamma(s))$ along the periodic orbit. -/
noncomputable def noiseG (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (s : ℝ) : Matrix (Fin n) (Fin m) ℝ := o.fundMatInv s * F (o.γ s)

/-- Explicit definition of `PeriodicOrbit.noiseG`. -/
theorem noiseG_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (s : ℝ) :
    o.noiseG F s = o.fundMatInv s * F (o.γ s) := by rfl

/-- Continuity of `o.noiseG F` when `F` is continuous. -/
theorem continuous_noiseG {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hF : Continuous F) : Continuous (o.noiseG F) :=
  continuous_matrix_mul o.contDiff_fundMatInv.continuous (hF.comp o.contDiff_γ.continuous)

/-- Multi-period shift identity $G(s + k) = X^{-1}(k) G(s)$ for $k \in \mathbb{N}$. -/
theorem noiseG_add_natCast (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (s : ℝ) (k : ℕ) : o.noiseG F (s + k) = o.fundMatInv k * o.noiseG F s := by
  have hγk : o.γ (s + k) = o.γ s := by simpa using o.hγ_per.nat_mul k s
  rw [noiseG_def, o.fundMatInv_add_natCast, hγk, Matrix.mul_assoc, ← noiseG_def]

/-- Single-period shift identity $G(s + 1) = X^{-1}(1) G(s)$. -/
theorem noiseG_add_one (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (s : ℝ) :
    o.noiseG F (s + 1) = o.fundMatInv 1 * o.noiseG F s := by simpa using o.noiseG_add_natCast F s 1

/-- Single-period noise Gramian $\mathcal{I} = \int_0^1 G(s) G(s)^{\mathsf{T}}\,\mathrm{d}s$. -/
noncomputable def periodNoiseGram
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ s in (0 : ℝ)..1, o.noiseG F s * (o.noiseG F s)ᵀ

/-- Explicit definition of `PeriodicOrbit.periodNoiseGram`. -/
theorem periodNoiseGram_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) :
    o.periodNoiseGram F = ∫ s in (0 : ℝ)..1, o.noiseG F s * (o.noiseG F s)ᵀ := by rfl

/-- Multi-period shifted Gramian identity over an arbitrary interval $[a, b]$. -/
theorem fundMat_mul_integral_noiseG_add
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hF : Continuous F) (k : ℕ) (a b : ℝ) :
    o.fundMat k * (∫ s in (a + k)..(b + k), o.noiseG F s * (o.noiseG F s)ᵀ) * (o.fundMat k)ᵀ =
      ∫ s in a..b, o.noiseG F s * (o.noiseG F s)ᵀ := by
  let g (s : ℝ) := o.noiseG F s * (o.noiseG F s)ᵀ
  have hg : Continuous g := continuous_matrix_mul (o.continuous_noiseG hF)
    (continuous_matrix_transpose (o.continuous_noiseG hF))
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ o.fundMat k * M * (o.fundMat k)ᵀ
        map_add' := fun _ _ ↦ by simp [mul_add, add_mul], map_smul' := fun _ _ ↦ by simp }
  change L (∫ s in (a + k)..(b + k), g s) = ∫ s in a..b, g s
  have hcomm : L (∫ s in a..b, g (s + k)) = ∫ s in a..b, L (g (s + k)) :=
    (L.intervalIntegral_comp_comm
      ((hg.comp (continuous_id.add continuous_const)).intervalIntegrable a b)).symm
  rw [← intervalIntegral.integral_comp_add_right g (k : ℝ), hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change o.fundMat k * (o.noiseG F (s + k) * (o.noiseG F (s + k))ᵀ) * (o.fundMat k)ᵀ = g s
  rw [o.noiseG_add_natCast]
  calc o.fundMat k * ((o.fundMatInv k * o.noiseG F s) * (o.fundMatInv k * o.noiseG F s)ᵀ) *
        (o.fundMat k)ᵀ
      = (o.fundMat k * o.fundMatInv k) * g s * (o.fundMat k * o.fundMatInv k)ᵀ := by
        simp only [g, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = g s := by simp [o.fundMat_mul_inv]

/-- Multi-period shifted Gramian identity `(475)`. -/
theorem fundMat_mul_integral_noiseG_succ
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : Continuous F) (k : ℕ) :
    o.fundMat k * (∫ s in (k : ℝ)..((k : ℝ) + 1), o.noiseG F s * (o.noiseG F s)ᵀ) *
        (o.fundMat k)ᵀ = o.periodNoiseGram F := by
  rw [periodNoiseGram_def]
  simpa [zero_add, add_comm (1 : ℝ)] using o.fundMat_mul_integral_noiseG_add hF k 0 1

end PeriodicOrbit

section StochasticHelpers

private theorem brownianIntegrable_of_continuous_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {f : ℝ → ℝ} (hf : Continuous f) :
    BrownianIntegrable ℱ P (fun (t : ℝ≥0) (_ : Ω) ↦ f t) := by
  refine ProbabilityTheory.brownianIntegrable_of_local_bound
    (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hf.comp continuous_subtype_val)) fun T ↦ ?_
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun t ht _ ↦ by simpa [Real.norm_eq_abs] using hM t ⟨t.coe_nonneg, ht⟩⟩

private theorem integral_timeMeasure_prod_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (t : ℝ≥0) {f : ℝ → ℝ} :
    ∫ p, f (p.1 : ℝ) ∂((timeMeasure t).prod P) = ∫ s in (0 : ℝ)..(t : ℝ), f s := by
  rw [show (fun p : ℝ≥0 × Ω ↦ f (p.1 : ℝ)) = fun p ↦ f (p.1 : ℝ) * (1 : ℝ) from
      funext fun _ ↦ (mul_one _).symm,
    MeasureTheory.integral_prod_mul (μ := timeMeasure t) (ν := P)
      (fun s : ℝ≥0 ↦ f (s : ℝ)) (fun _ ↦ (1 : ℝ))]
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul, mul_one]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]

end StochasticHelpers

section MatrixIto

variable {p q m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Vector-valued Brownian Itô stochastic integral $\int_0^\tau Y(s)\,\mathrm{d}W_s(\omega)$ of
a deterministic matrix integrand $Y : \mathbb{R} \to \mathbb{R}^{p \times m}$. -/
noncomputable def detMatrixIto (hW : IsFilteredIndepPreBrownian ℱ W P)
    (Y : ℝ → Matrix (Fin p) (Fin m) ℝ) (τ : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin m, (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s _ ↦ Y (s : ℝ) i j) τ ω

/-- Explicit definition of `detMatrixIto`. -/
theorem detMatrixIto_def (hW : IsFilteredIndepPreBrownian ℱ W P)
    (Y : ℝ → Matrix (Fin p) (Fin m) ℝ) (τ : ℝ≥0) (ω : Ω) :
    detMatrixIto hW Y τ ω = WithLp.toLp 2 fun i ↦
      ∑ j : Fin m, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s _ ↦ Y (s : ℝ) i j) τ ω := by rfl

/-- Coordinatewise `MemLp 2 P` integrability of `detMatrixIto`. -/
theorem memLp_detMatrixIto_coord (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {Y : ℝ → Matrix (Fin p) (Fin m) ℝ} (hY : Continuous Y) (τ : ℝ≥0) (i : Fin p) :
    MemLp (fun ω ↦ (detMatrixIto hW Y τ ω).ofLp i) 2 P := by
  have := hW.isProbabilityMeasure
  exact memLp_finsetSum Finset.univ fun j _ ↦
    (hW.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j)
      (brownianIntegrable_of_continuous_det (continuous_matrix_iff.mp hY i j)) τ

/-- **Stochastic equality `(stoch_equality_1)`**:
$\mathbb{E}\left[\int_0^\tau Y(s)\,\mathrm{d}W_s\right] = 0$. -/
theorem integral_detMatrixIto_eq_zero (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {Y : ℝ → Matrix (Fin p) (Fin m) ℝ} (hY : Continuous Y) (τ : ℝ≥0) :
    ∫ ω, detMatrixIto hW Y τ ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hcoord (i : Fin p) : ∫ ω, (detMatrixIto hW Y τ ω).ofLp i ∂P = 0 := by
    simp only [detMatrixIto_def, WithLp.ofLp_toLp]
    have hbi (j) := brownianIntegrable_of_continuous_det (ℱ := ℱ) (P := P)
      (continuous_matrix_iff.mp hY i j)
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((hW.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j) (hbi j) τ).integrable
        one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦
      (hW.coord_isFilteredPreBrownianReal j).integral_itoIntegral_eq_zero (hc j) (hbi j) τ
  have hint : Integrable (fun ω ↦ detMatrixIto hW Y τ ω) P := by
    rw [show (fun ω ↦ detMatrixIto hW Y τ ω) = fun ω ↦ ∑ r : Fin p,
        ((detMatrixIto hW Y τ ω).ofLp r) • EuclideanSpace.single r (1 : ℝ) by
      ext ω r; simp [Finset.sum_apply, Pi.single_apply]]
    exact integrable_finsetSum _ fun r _ ↦
      ((memLp_detMatrixIto_coord hW hc hY τ r).integrable one_le_two).smul_const _
  ext i
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p ↦ ℝ) i).integral_comp_comm hint).symm.trans (hcoord i)

/-- **Stochastic equality `(stoch_equality_2)`**:
$\mathbb{E}\left[\left(\int_0^\tau Y(s)\,\mathrm{d}W_s\right)
\left(\int_0^\tau Z(s)\,\mathrm{d}W_s\right)^{\mathsf{T}}\right] =
\int_0^\tau Y(s) Z(s)^{\mathsf{T}}\,\mathrm{d}s$. -/
theorem integral_vecMulVec_detMatrixIto (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {Y : ℝ → Matrix (Fin p) (Fin m) ℝ} {Z : ℝ → Matrix (Fin q) (Fin m) ℝ}
    (hY : Continuous Y) (hZ : Continuous Z) (τ : ℝ≥0) :
    (∫ ω, Matrix.vecMulVec (detMatrixIto hW Y τ ω).ofLp (detMatrixIto hW Z τ ω).ofLp ∂P) =
      ∫ s in (0 : ℝ)..(τ : ℝ), Y s * (Z s)ᵀ := by
  have := hW.isProbabilityMeasure; ext i k
  rw [integral_matrix_apply (φ := fun ω ↦ Matrix.vecMulVec (detMatrixIto hW Y τ ω).ofLp
        (detMatrixIto hW Z τ ω).ofLp)
      (fun r l ↦ (memLp_detMatrixIto_coord hW hc hY τ r).integrable_mul
        (memLp_detMatrixIto_coord hW hc hZ τ l)),
    intervalIntegral_matrix_apply (continuous_matrix_mul hY (continuous_matrix_transpose hZ))]
  simp only [Matrix.vecMulVec_apply, detMatrixIto_def, WithLp.ofLp_toLp]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hbiY (j) := brownianIntegrable_of_continuous_det (ℱ := ℱ) (P := P)
    (continuous_matrix_iff.mp hY i j)
  have hbiZ (l) := brownianIntegrable_of_continuous_det (ℱ := ℱ) (P := P)
    (continuous_matrix_iff.mp hZ k l)
  have hterm (j l : Fin m) : Integrable (fun ω ↦
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s _ ↦ Y (s : ℝ) i j) τ ω *
        (hW.coord_isFilteredPreBrownianReal l).itoIntegral (fun s _ ↦ Z (s : ℝ) k l) τ ω) P :=
    ((hW.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j) (hbiY j) τ).integrable_mul
      ((hW.coord_isFilteredPreBrownianReal l).memLp_itoIntegral (hc l) (hbiZ l) τ)
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hterm j l]
  have hinner (j : Fin m) : (∫ ω, ∑ l : Fin m,
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s _ ↦ Y (s : ℝ) i j) τ ω *
        (hW.coord_isFilteredPreBrownianReal l).itoIntegral (fun s _ ↦ Z (s : ℝ) k l) τ ω ∂P) =
      ∫ s in (0 : ℝ)..(τ : ℝ), Y s i j * Z s k j := by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hterm j l, Finset.sum_eq_single j]
    · rw [(hW.coord_isFilteredPreBrownianReal j).integral_mul_itoIntegral (hc j) (hbiY j)
        (hbiZ j) τ]
      exact integral_timeMeasure_prod_det τ (f := fun s ↦ Y s i j * Z s k j)
    · exact fun l _ hlj ↦
        hW.integral_itoIntegral_mul_of_ne hlj.symm (hc j) (hc l) (hbiY j) (hbiZ l) τ
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  simp_rw [hinner]
  exact (intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun j s ↦ Y s i j * Z s k j) fun j _ ↦ ((continuous_matrix_iff.mp hY i j).mul
      (continuous_matrix_iff.mp hZ k j)).intervalIntegrable 0 τ).symm.trans
    (by simp [Matrix.mul_apply, Matrix.transpose_apply])

/-- Constant left-matrix linearity of `detMatrixIto` up to indistinguishability. -/
theorem detMatrixIto_const_mul_indist (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (A : Matrix (Fin q) (Fin p) ℝ) {Y : ℝ → Matrix (Fin p) (Fin m) ℝ} (hY : Continuous Y) :
    (fun τ ω ↦ detMatrixIto hW (fun s ↦ A * Y s) τ ω) ≡ᵐ[P]
      fun τ ω ↦ WithLp.toLp 2 (A *ᵥ (detMatrixIto hW Y τ ω).ofLp) := by
  have := hW.isProbabilityMeasure
  have hsum_ito (j : Fin m) (i : Fin q) (S : Finset (Fin p)) :
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s _ ↦ ∑ r ∈ S, A i r * Y (s : ℝ) r j) ≡ᵐ[P]
        fun τ ω ↦ ∑ r ∈ S, A i r *
          (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s _ ↦ Y (s : ℝ) r j) τ ω := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (hW.coord_isFilteredPreBrownianReal j).itoIntegral_zero_indist (hc j)
    | @insert r S hr ih =>
      have hbi_r := (brownianIntegrable_of_continuous_det (ℱ := ℱ) (P := P)
        (continuous_matrix_iff.mp hY r j)).const_mul (A i r)
      have hbi_S : BrownianIntegrable ℱ P (fun s _ ↦ ∑ l ∈ S, A i l * Y (s : ℝ) l j) :=
        brownianIntegrable_of_continuous_det (continuous_finsetSum S fun l _ ↦
          continuous_const.mul (continuous_matrix_iff.mp hY l j))
      rw [show (fun (s : ℝ≥0) (_ : Ω) ↦ ∑ l ∈ insert r S, A i l * Y (s : ℝ) l j) =
          (fun (s : ℝ≥0) (_ : Ω) ↦ A i r * Y (s : ℝ) r j) +
            (fun (s : ℝ≥0) (_ : Ω) ↦ ∑ l ∈ S, A i l * Y (s : ℝ) l j) by
        ext s ω; simp [Finset.sum_insert hr]]
      filter_upwards
        [(hW.coord_isFilteredPreBrownianReal j).itoIntegral_add_indist (hc j) hbi_r hbi_S,
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral_const_mul_indist (hc j)
          (brownianIntegrable_of_continuous_det (continuous_matrix_iff.mp hY r j)) (A i r), ih]
        with ω h1 h2 h3 τ
      simp only [Finset.sum_insert hr]; exact (h1 τ).trans (congrArg₂ (· + ·) (h2 τ) (h3 τ))
  filter_upwards [eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hsum_ito j i Finset.univ]
    with ω hω τ
  ext i; simp only [detMatrixIto_def, WithLp.ofLp_toLp, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp_rw [hω i, Finset.mul_sum]; exact Finset.sum_comm

private theorem integral_vecMulVec_toEuclideanCLM {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (U : Ω → EuclideanSpace ℝ (Fin n))
    (hU : ∀ r, MemLp (fun ω ↦ (U ω).ofLp r) 2 P) (i k : Fin n) :
    (∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) M (U ω)).ofLp i *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M (U ω)).ofLp k ∂P) =
      (M * (∫ ω, Matrix.vecMulVec (U ω).ofLp (U ω).ofLp ∂P) * Mᵀ) i k := by
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  have hint_lr (l r : Fin n) :
      Integrable (fun ω ↦ M i l * (U ω).ofLp l * (M k r * (U ω).ofLp r)) P :=
    (((hU l).integrable_mul (hU r)).const_mul (M i l * M k r)).congr
      (.of_forall fun ω ↦ by dsimp; ring)
  rw [integral_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
    hint_lr l r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_lr l r]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_matrix_apply (φ := fun ω ↦ Matrix.vecMulVec (U ω).ofLp (U ω).ofLp)
      (fun a b ↦ (hU a).integrable_mul (hU b)),
    show (fun ω ↦ M i l * (U ω).ofLp l * (M k r * (U ω).ofLp r)) =
      fun ω ↦ (M i l * M k r) * ((U ω).ofLp l * (U ω).ofLp r) by ext ω; ring,
    MeasureTheory.integral_const_mul]
  simp only [Matrix.vecMulVec_apply]; ring

end MatrixIto

namespace HyperbolicPeriodicOrbit

variable {n m : ℕ} (o : HyperbolicPeriodicOrbit n)

section OUProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Raw variation-of-constants Ornstein–Uhlenbeck process `(432)`. -/
noncomputable def ouTransversalProcessRaw (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (σ : ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (τ : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ) (x₀ ω) +
    (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ)
      (detMatrixIto hW (fun s ↦ o.fundMatInv s * o.proj s * F (o.γ s)) τ ω)

/-- Explicit definition of `HyperbolicPeriodicOrbit.ouTransversalProcessRaw`. -/
theorem ouTransversalProcessRaw_def (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (σ : ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (τ : ℝ≥0) (ω : Ω) :
    o.ouTransversalProcessRaw hW F σ x₀ τ ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ) (x₀ ω) +
        (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ)
          (detMatrixIto hW (fun s ↦ o.fundMatInv s * o.proj s * F (o.γ s)) τ ω) := by rfl

/-- Projected variation-of-constants Ornstein–Uhlenbeck process `(433)`. -/
noncomputable def ouTransversalProcess (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (σ : ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (τ : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ) (x₀ ω) +
    (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj τ * o.fundMat τ)
      (detMatrixIto hW (o.noiseG F) τ ω)

/-- Explicit definition of `HyperbolicPeriodicOrbit.ouTransversalProcess`. -/
theorem ouTransversalProcess_def (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (σ : ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (τ : ℝ≥0) (ω : Ω) :
    o.ouTransversalProcess hW F σ x₀ τ ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ) (x₀ ω) +
        (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj τ * o.fundMat τ)
          (detMatrixIto hW (o.noiseG F) τ ω) := by rfl

/-- Equivalence of `(432)` and `(433)` up to indistinguishability. -/
theorem ouTransversalProcessRaw_indist (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : Continuous F)
    (σ : ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin n)) :
    o.ouTransversalProcessRaw hW F σ x₀ ≡ᵐ[P] o.ouTransversalProcess hW F σ x₀ := by
  have hint_eq : (fun s ↦ o.fundMatInv s * o.proj s * F (o.γ s)) =
      fun s ↦ o.proj0 * o.noiseG F s := by
    ext s i j; rw [o.fundMatInv_mul_proj s, Matrix.mul_assoc, ← o.noiseG_def]
  rw [show o.ouTransversalProcessRaw hW F σ x₀ = fun (τ : ℝ≥0) ω ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ) (x₀ ω) +
        (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ)
          (detMatrixIto hW (fun s ↦ o.proj0 * o.noiseG F s) τ ω) by
    ext τ ω i; rw [ouTransversalProcessRaw_def, hint_eq]]
  filter_upwards [detMatrixIto_const_mul_indist hW hc o.proj0 (o.continuous_noiseG hF)] with ω hω τ
  rw [ouTransversalProcess_def, hω τ, ← o.fundMat_mul_proj0 τ, map_mul, mul_apply_eq_comp]; rfl

/-- Adjoint inner-product conservation $\langle \lambda(\tau), x_{\mathrm{tr}}(\tau)\rangle =
\langle w, x_0\rangle$ (line 435). -/
theorem inner_adjointSol_ouTransversalProcess (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (σ : ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (τ : ℝ≥0) (ω : Ω) :
    ⟪o.adjointSol τ, o.ouTransversalProcess hW F σ x₀ τ ω⟫ = ⟪o.w, x₀ ω⟫ := by
  rw [ouTransversalProcess_def, inner_add_right, inner_smul_right, map_mul, mul_apply_eq_comp,
    o.inner_adjointSol_proj, mul_zero, add_zero, ← inner_toEuclideanCLM_transpose,
    o.adjointSol_eq_toEuclideanCLM, ← mul_apply_eq_comp, ← map_mul, ← Matrix.transpose_mul,
    o.inv_mul_fundMat, Matrix.transpose_one, map_one, one_apply_eq_self]

/-- Pointwise transversality equivalence (line 435). -/
theorem inner_adjointSol_ouTransversalProcess_eq_zero_iff (hW : IsFilteredIndepPreBrownian ℱ W P)
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (σ : ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (τ : ℝ≥0) (ω : Ω) :
    ⟪o.adjointSol τ, o.ouTransversalProcess hW F σ x₀ τ ω⟫ = 0 ↔ ⟪o.w, x₀ ω⟫ = 0 := by
  rw [o.inner_adjointSol_ouTransversalProcess]

end OUProcess

/-- Deterministic covariance evolution operator `(eq:Ctr_integral)` (line 443). -/
noncomputable def covEvol (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (C₀ : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  o.fundMat τ * C₀ * (o.fundMat τ)ᵀ + o.T • (o.proj τ * o.fundMat τ *
    (∫ s in (0 : ℝ)..τ, o.noiseG F s * (o.noiseG F s)ᵀ) * (o.fundMat τ)ᵀ * (o.proj τ)ᵀ)

/-- Explicit definition of `HyperbolicPeriodicOrbit.covEvol`. -/
theorem covEvol_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (C₀ : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    o.covEvol F C₀ τ = o.fundMat τ * C₀ * (o.fundMat τ)ᵀ + o.T • (o.proj τ * o.fundMat τ *
      (∫ s in (0 : ℝ)..τ, o.noiseG F s * (o.noiseG F s)ᵀ) * (o.fundMat τ)ᵀ * (o.proj τ)ᵀ) := by rfl

/-- Initial value $C(0) = C_0$. -/
@[simp] theorem covEvol_zero (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (C₀ : Matrix (Fin n) (Fin n) ℝ) : o.covEvol F C₀ 0 = C₀ := by simp [covEvol_def]

/-- Adjoint quadratic form conservation $\lambda^{\mathsf{T}}(\tau) C(\tau) \lambda(\tau) =
w^{\mathsf{T}} C_0 w$ (line 455). -/
theorem inner_adjointSol_covEvol (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (C₀ : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    ⟪o.adjointSol τ, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.covEvol F C₀ τ) (o.adjointSol τ)⟫ =
      ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) C₀ o.w⟫ := by
  have hXt : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ)ᵀ (o.adjointSol τ) = o.w := by
    rw [o.adjointSol_eq_toEuclideanCLM, ← mul_apply_eq_comp, ← map_mul, ← Matrix.transpose_mul,
      o.inv_mul_fundMat, Matrix.transpose_one, map_one, one_apply_eq_self]
  have hQt : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj τ)ᵀ (o.adjointSol τ) = 0 :=
    WithLp.ofLp_injective 2 (o.proj_transpose_mulVec_adjointSol τ)
  rw [covEvol_def, map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply,
    inner_add_right, inner_smul_right, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hXt,
    ← inner_toEuclideanCLM_transpose, hXt, map_mul, mul_apply_eq_comp, hQt, map_zero,
    inner_zero_right, mul_zero, add_zero]

/-- Vanishing equivalence $\lambda^{\mathsf{T}}(\tau) C(\tau) \lambda(\tau) = 0 \iff
w^{\mathsf{T}} C_0 w = 0$ (line 455). -/
theorem inner_adjointSol_covEvol_eq_zero_iff
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (C₀ : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    ⟪o.adjointSol τ, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.covEvol F C₀ τ) (o.adjointSol τ)⟫ = 0 ↔
      ⟪o.w, Matrix.toEuclideanCLM (𝕜 := ℝ) C₀ o.w⟫ = 0 := by rw [o.inner_adjointSol_covEvol]

/-- **Rescaled OU covariance formula** (`\label{eq:cov_def}` = `\label{eq:Ctr_integral}`). -/
theorem rescaledCov_ouTransversalProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} (hF : Continuous F)
    {σ : ℝ} (hσ : σ ≠ 0) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_lp : MemLp x₀ 2 P) (τ : ℝ≥0) :
    (1 / σ ^ 2) • (∫ ω, Matrix.vecMulVec (o.ouTransversalProcess hW F σ x₀ τ ω).ofLp
        (o.ouTransversalProcess hW F σ x₀ τ ω).ofLp ∂P) =
      o.covEvol F ((1 / σ ^ 2) • ∫ ω, Matrix.vecMulVec (x₀ ω).ofLp (x₀ ω).ofLp ∂P) τ := by
  have := hW.isProbabilityMeasure
  let A_ω (ω : Ω) := Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ) (x₀ ω)
  let I_ω (ω : Ω) := detMatrixIto hW (o.noiseG F) τ ω
  let B_ω (ω : Ω) := (σ * √o.T) • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj τ * o.fundMat τ) (I_ω ω)
  have hx₀_c (r : Fin n) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) r).comp_memLp' hx₀_lp
  have hA_sm (i : Fin n) : StronglyMeasurable[ℱ 0] (fun ω ↦ (A_ω ω).ofLp i) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ))).continuous.comp_stronglyMeasurable hx₀_meas
  have hA_lp (i : Fin n) : MemLp (fun ω ↦ (A_ω ω).ofLp i) 2 P :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat τ))).comp_memLp' hx₀_lp
  have hI_c (r : Fin n) := memLp_detMatrixIto_coord hW hc (o.continuous_noiseG hF) τ r
  have hB_lp (i : Fin n) : MemLp (fun ω ↦ (B_ω ω).ofLp i) 2 P := by
    have hI_lp : MemLp I_ω 2 P := by
      rw [show I_ω = fun ω ↦ ∑ r : Fin n, ((I_ω ω).ofLp r) • EuclideanSpace.single r (1 : ℝ) by
        ext ω r; simp [I_ω, Finset.sum_apply, Pi.single_apply]]
      exact memLp_finsetSum Finset.univ fun r _ ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single r (1 : ℝ))).comp_memLp' (hI_c r)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).comp ((σ * √o.T) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj τ * o.fundMat τ))).comp_memLp' hI_lp
  have hcross_ito (ξ : Ω → ℝ) (hξ_sm : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
      (r : Fin n) : ∫ ω, ξ ω * (I_ω ω).ofLp r ∂P = 0 := by
    simp only [I_ω, detMatrixIto_def, WithLp.ofLp_toLp, Finset.mul_sum]
    have hbi (j) := brownianIntegrable_of_continuous_det (ℱ := ℱ) (P := P)
      (continuous_matrix_iff.mp (o.continuous_noiseG hF) r j)
    let J (j : Fin m) : Ω → ℝ :=
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s _ ↦ o.noiseG F s r j) τ
    have hterm (j) : Integrable (fun ω ↦ ξ ω * J j ω) P :=
      hξ_lp.integrable_mul
        ((hW.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j) (hbi j) τ)
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmart := (hW.coord_isFilteredPreBrownianReal j).martingale_itoIntegral (hc j) (hbi j)
    have hae0 : P[ξ * J j | ℱ 0] =ᵐ[P] 0 := by
      filter_upwards [MeasureTheory.condExp_mul_of_stronglyMeasurable_left (m := ℱ 0) hξ_sm
          (hterm j) (hmart.integrable τ), hmart.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ τ),
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral_zero_ae_eq (hc j) (hbi j)]
        with ω h1 h2 h3
      have h3' : (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s _ ↦ o.noiseG F (s : ℝ) r j) 0 ω = 0 := h3
      rw [h1, Pi.mul_apply, h2, h3', mul_zero]; rfl
    change ∫ ω, (ξ * J j) ω ∂P = 0
    rw [← integral_condExp (ℱ.le 0), MeasureTheory.integral_congr_ae hae0]; simp
  have hcross_AB (i k : Fin n) : ∫ ω, (A_ω ω).ofLp i * (B_ω ω).ofLp k ∂P = 0 := by
    let c_r (r : Fin n) := (σ * √o.T) * (o.proj τ * o.fundMat τ) k r
    let T_r (r : Fin n) (ω : Ω) := c_r r * ((A_ω ω).ofLp i * (I_ω ω).ofLp r)
    have hsum_eq : (fun ω ↦ (A_ω ω).ofLp i * (B_ω ω).ofLp k) = fun ω ↦ ∑ r : Fin n, T_r r ω := by
      ext ω
      simp only [B_ω, T_r, c_r, WithLp.ofLp_smul, Pi.smul_apply, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_eq, integral_finsetSum (s := Finset.univ) (f := T_r) fun r _ ↦
      ((hA_lp i).integrable_mul (hI_c r)).const_mul (c_r r)]
    exact Finset.sum_eq_zero fun r _ ↦ by
      change (∫ ω, c_r r * ((A_ω ω).ofLp i * (I_ω ω).ofLp r) ∂P) = 0
      rw [MeasureTheory.integral_const_mul, hcross_ito _ (hA_sm i) (hA_lp i) r, mul_zero]
  have hsq : (σ * √o.T) * (σ * √o.T) = σ ^ 2 * o.T := by
    rw [show (σ * √o.T) * (σ * √o.T) = σ ^ 2 * (√o.T ^ 2) by ring, Real.sq_sqrt o.hT.le]
  have hterm_lp (r : Fin n) := (hA_lp r).add (hB_lp r)
  ext i k
  rw [Matrix.smul_apply, smul_eq_mul, integral_matrix_apply (φ := fun ω ↦ Matrix.vecMulVec
      (o.ouTransversalProcess hW F σ x₀ τ ω).ofLp (o.ouTransversalProcess hW F σ x₀ τ ω).ofLp)
      (fun r l ↦ (hterm_lp r).integrable_mul (hterm_lp l))]
  have hsum4 : (∫ ω, Matrix.vecMulVec (o.ouTransversalProcess hW F σ x₀ τ ω).ofLp
      (o.ouTransversalProcess hW F σ x₀ τ ω).ofLp i k ∂P) =
      (∫ ω, (A_ω ω).ofLp i * (A_ω ω).ofLp k ∂P) + (∫ ω, (B_ω ω).ofLp i * (B_ω ω).ofLp k ∂P) := by
    let fAA : Ω → ℝ := fun ω ↦ (A_ω ω).ofLp i * (A_ω ω).ofLp k
    let fAB : Ω → ℝ := fun ω ↦ (A_ω ω).ofLp i * (B_ω ω).ofLp k
    let fBA : Ω → ℝ := fun ω ↦ (B_ω ω).ofLp i * (A_ω ω).ofLp k
    let fBB : Ω → ℝ := fun ω ↦ (B_ω ω).ofLp i * (B_ω ω).ofLp k
    have hAA : Integrable fAA P := (hA_lp i).integrable_mul (hA_lp k)
    have hAB : Integrable fAB P := (hA_lp i).integrable_mul (hB_lp k)
    have hBA : Integrable fBA P := (hB_lp i).integrable_mul (hA_lp k)
    have hBB : Integrable fBB P := (hB_lp i).integrable_mul (hB_lp k)
    have hadd1 := integral_add (hAA.add hAB) (hBA.add hBB)
    have hadd2 : (∫ a, (fAA + fAB) a ∂P) = (∫ a, fAA a ∂P) + ∫ a, fAB a ∂P :=
      integral_add hAA hAB
    have hadd3 : (∫ a, (fBA + fBB) a ∂P) = (∫ a, fBA a ∂P) + ∫ a, fBB a ∂P :=
      integral_add hBA hBB
    have hsp : (∫ ω, Matrix.vecMulVec (o.ouTransversalProcess hW F σ x₀ τ ω).ofLp
        (o.ouTransversalProcess hW F σ x₀ τ ω).ofLp i k ∂P) =
        ∫ ω, (fAA + fAB) ω + (fBA + fBB) ω ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by
        simp only [ouTransversalProcess_def, Matrix.vecMulVec_apply, WithLp.ofLp_add, Pi.add_apply,
          fAA, fAB, fBA, fBB]
        change ((A_ω ω).ofLp i + (B_ω ω).ofLp i) * ((A_ω ω).ofLp k + (B_ω ω).ofLp k) = _; ring)
    rw [hsp, hadd1, hadd2, hadd3]
    change (∫ ω, fAA ω ∂P) + (∫ ω, fAB ω ∂P) + ((∫ ω, fBA ω ∂P) + (∫ ω, fBB ω ∂P)) = _
    rw [show (∫ ω, fAB ω ∂P) = 0 from hcross_AB i k,
      show (∫ ω, fBA ω ∂P) = 0 by simpa [fBA, mul_comm] using hcross_AB k i,
      add_zero, zero_add]
  have hAA_ik := integral_vecMulVec_toEuclideanCLM (o.fundMat τ) x₀ hx₀_c i k
  have hBB_ik : (∫ ω, (B_ω ω).ofLp i * (B_ω ω).ofLp k ∂P) =
      (σ ^ 2 * o.T) * (o.proj τ * o.fundMat τ *
        (∫ s in (0 : ℝ)..(τ : ℝ), o.noiseG F s * (o.noiseG F s)ᵀ) *
        (o.fundMat τ)ᵀ * (o.proj τ)ᵀ) i k := by
    simp_rw [show ∀ ω, (B_ω ω).ofLp i * (B_ω ω).ofLp k =
        (σ ^ 2 * o.T) * ((Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj τ * o.fundMat τ)
          (I_ω ω)).ofLp i * (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj τ * o.fundMat τ)
          (I_ω ω)).ofLp k) from fun ω ↦ by
      simp only [B_ω, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; rw [← hsq]; ring]
    rw [MeasureTheory.integral_const_mul,
      integral_vecMulVec_toEuclideanCLM (o.proj τ * o.fundMat τ) I_ω hI_c i k,
      integral_vecMulVec_detMatrixIto hW hc (o.continuous_noiseG hF) (o.continuous_noiseG hF) τ]
    simp only [Matrix.transpose_mul, mul_assoc]
  rw [hsum4, hAA_ik, hBB_ik, covEvol_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_add,
    ← mul_assoc (1 / σ ^ 2) (σ ^ 2 * o.T), show (1 / σ ^ 2) * (σ ^ 2 * o.T) = o.T by
      field_simp [hσ]]

end HyperbolicPeriodicOrbit

end Papers.arxiv_2404_13429
