module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v1),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.OptimalTransportAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Diagonal Positivity of the Optimal-Transport Asymptotic Covariance Matrix

Strict positivity of the diagonal entries of `otAsympCov P X Y G π β ε` (`arXiv:2403.00140v1`):
`otAsympCov_castSucc_pos` (regression coordinates under `0 < Var[ε; P]`) and
`otAsympCov_last_pos_of_exists_sq_var_pos` (`Fin.last (d + 1)` under `hSq`).
Source: `Vivo_LR_11-24.tex` (`\label{prop:ot_asympt_norm}`, lines 272-282, 332-339, 660-762,
815-893). For two-point errors with zero
within-group covariate variation along $\boldsymbol{\beta}_{-0}$, $(Y - \mu_Y^k)^2$ is a.s.
constant in every group, so `hSq` is sharp for `Fin.last (d + 1)`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder

private lemma otGrad_eq_sum_vectors' {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    otGrad π μX μY σY ΓX θ = ∑ k : Fin K, π k •
      ((-2 * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ)) •
          otMeanJacVec (μX k) +
        (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) •
          otVarGradVec (ΓX k) (slopeVec (paramBeta θ))) := by
  ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.lastCases (by simp [otGrad_apply_last]) (fun r ↦ Fin.cases ?_ (fun j ↦ ?_) r) i
  · simp only [Fin.castSucc_zero, otGrad_apply_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      otMeanJacVec_zero, mul_one, otVarGradVec_zero, mul_zero, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [Fin.castSucc_succ, otGrad_apply_castSucc_succ, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, otMeanJacVec_castSucc_succ, otVarGradVec_castSucc_succ]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma inner_otMeanJacVec' {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + 2)))
    (μX : EuclideanSpace ℝ (Fin d)) :
    ⟪w, otMeanJacVec μX⟫_ℝ = (paramBeta w) 0 + ⟪slopeVec (paramBeta w), μX⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ, PiLp.inner_apply]
  simp only [otMeanJacVec_last, RCLike.inner_apply, conj_trivial, zero_mul, add_zero,
    Fin.castSucc_zero, otMeanJacVec_zero, one_mul, Fin.castSucc_succ, otMeanJacVec_castSucc_succ,
    paramBeta_apply, slopeVec_apply]

private lemma inner_otVarGradVec' {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + 2)))
    (ΓX : Matrix (Fin d) (Fin d) ℝ) (γSlope : EuclideanSpace ℝ (Fin d)) :
    ⟪w, otVarGradVec ΓX γSlope⟫_ℝ =
      2 * ⟪slopeVec (paramBeta w), Matrix.toEuclideanCLM (𝕜 := ℝ) ΓX γSlope⟫_ℝ +
        paramSigmaSq w := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ, PiLp.inner_apply]
  simp only [otVarGradVec_last, RCLike.inner_apply, conj_trivial, one_mul, Fin.castSucc_zero,
    otVarGradVec_zero, zero_mul, zero_add, Fin.castSucc_succ, otVarGradVec_castSucc_succ,
    paramSigmaSq_apply, slopeVec_apply, paramBeta_apply, Matrix.toEuclideanCLM_apply_apply,
    Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec, dotProduct]; ring

private lemma quadFormSymm_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : quadFormSymm A v = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma mulVec_eq_zero_of_quadForm_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {v : EuclideanSpace ℝ (Fin d)} (hq : quadFormSymm A v = 0) :
    A *ᵥ v.ofLp = 0 :=
  hA.dotProduct_mulVec_zero_iff.mp (by rwa [star_trivial, ← quadFormSymm_eq_dotProduct])

private lemma otVarGradVec_castSucc_of_mulVec_eq_zero {d : ℕ} {ΓX : Matrix (Fin d) (Fin d) ℝ}
    {γSlope : EuclideanSpace ℝ (Fin d)} (h0 : ΓX *ᵥ γSlope.ofLp = 0) (j : Fin (d + 1)) :
    otVarGradVec ΓX γSlope j.castSucc = 0 := by
  refine Fin.cases (by simp [Fin.castSucc_zero]) (fun r ↦ ?_) j
  rw [Fin.castSucc_succ, otVarGradVec_castSucc_succ, h0, Pi.zero_apply, mul_zero]

private lemma inner_otVarGradVec_of_mulVec_eq_zero {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + 2)))
    {ΓX : Matrix (Fin d) (Fin d) ℝ} {γSlope : EuclideanSpace ℝ (Fin d)}
    (h0 : ΓX *ᵥ γSlope.ofLp = 0) : ⟪w, otVarGradVec ΓX γSlope⟫_ℝ = w (Fin.last (d + 1)) := by
  rw [inner_otVarGradVec', paramSigmaSq_apply, show Matrix.toEuclideanCLM (𝕜 := ℝ) ΓX γSlope = 0
    by ext r; rw [Matrix.toEuclideanCLM_apply_apply, PiLp.zero_apply]; exact congrFun h0 r,
    inner_zero_right, mul_zero, zero_add]

section PopHessianHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
  {β : EuclideanSpace ℝ (Fin (d + 1))}

private lemma condVarY_pos_of_var_eps_pos (h : IsGroupedLinearModel P X Y G ε β)
    (hX : MemLp X 2 P) (hVar : 0 < Var[ε; P]) (k : Fin K) : 0 < condVarY P Y G k := by
  have := quadFormSymm_nonneg_of_posSemidef_matrix (posSemidef_condCovX_of_memLp h hX k)
    (slopeVec β)
  rw [condVarY_eq h hX k]; linarith

private lemma mulVec_otPopHessian_apply (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ) (v : Fin (d + 2) → ℝ) (i : Fin (d + 2)) :
    (euclidHessianMatrix (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
        (condCovX P X G)) (joinParam β (Var[ε; P])) *ᵥ v) i =
      ∑ k : Fin K, π k *
        (2 * ⟪WithLp.toLp 2 v, otMeanJacVec (condMeanX P X G k)⟫_ℝ *
            otMeanJacVec (condMeanX P X G k) i +
          (2 * condVarY P Y G k)⁻¹ *
            ⟪WithLp.toLp 2 v, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ *
            otVarGradVec (condCovX P X G k) (slopeVec β) i) := by
  let σY := condStdY P Y G; let ΓX := condCovX P X G; let θ₀ := joinParam β (Var[ε; P])
  have hPos (k : Fin K) : (ΓX k).PosSemidef := posSemidef_condCovX_of_memLp h hX k
  rw [euclidHessianMatrix_otLoss_eq π (condMeanX P X G) (condMeanY P Y G) σY ΓX
    (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hPos k).isHermitian)
    (quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β hVar hPos
      (Metric.mem_closedBall_self (by positivity))), Matrix.mulVec, dotProduct]
  simp_rw [otHessianMatrix_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hv_pos := condVarY_pos_of_var_eps_pos h hX hVar k
  have hsn : √(condVarY P Y G k) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hinner (z : EuclideanSpace ℝ (Fin (d + 2))) :
      ∑ m : Fin (d + 2), z m * v m = ⟪WithLp.toLp 2 v, z⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial]
  rw [show quadFormSymm (ΓX k) (slopeVec (paramBeta θ₀)) + paramSigmaSq θ₀ = condVarY P Y G k by
      dsimp [θ₀, ΓX]
      rw [condVarY_eq h hX k, paramBeta_joinParam, paramSigmaSq_joinParam, add_comm],
    show 1 - σY k / √(condVarY P Y G k) = 0 by
      dsimp [σY]; rw [condStdY_apply, div_self hsn, sub_self],
    show (1 / 2 : ℝ) * σY k * (condVarY P Y G k * √(condVarY P Y G k))⁻¹ =
      (2 * condVarY P Y G k)⁻¹ by dsimp [σY]; rw [condStdY_apply]; field_simp [hsn, hv_pos.ne'],
    paramBeta_joinParam]
  simp_rw [mul_zero, zero_mul, add_zero, mul_add, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, hinner]; ring

private lemma dotProduct_mulVec_otPopHessian_eq_zero_of_inner_eq_zero
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (hVar : 0 < Var[ε; P])
    (π : Fin K → ℝ) {w : EuclideanSpace ℝ (Fin (d + 2))}
    (hu : ∀ k : Fin K, ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ = 0)
    (hc : ∀ k : Fin K, ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ = 0) :
    w.ofLp ⬝ᵥ (euclidHessianMatrix (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
        (condCovX P X G)) (joinParam β (Var[ε; P])) *ᵥ w.ofLp) = 0 := by
  rw [dotProduct_mulVec_otPopHessian_eq h hX hVar π w.ofLp]
  refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun k _ ↦ ?_)
  have huk := hu k; have hck := hc k
  rw [inner_otMeanJacVec', paramBeta_apply, Fin.castSucc_zero] at huk
  rw [inner_otVarGradVec'] at hck
  rw [show WithLp.toLp 2 w.ofLp = w from rfl, huk, hck]; ring

end PopHessianHelpers

private lemma not_ae_eq_const_of_variance_id_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hVar : 0 < Var[id; ν]) (c : ℝ) : ¬ ∀ᵐ x ∂ν, x = c := fun hae ↦ by
  have h0 : Var[id; ν] = 0 := by
    rw [variance_congr (show (id : ℝ → ℝ) =ᵐ[ν] fun _ ↦ c from hae),
      variance_eq_integral aemeasurable_const]; simp [integral_const, probReal_univ]
  linarith

private lemma eq_zero_of_variance_linear_add_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L ε : Ω → ℝ} (hL_meas : Measurable L)
    (hε_meas : Measurable ε) (hL4 : MemLp L 4 μ) (hε4 : MemLp ε 4 μ)
    (hind : IndepFun L ε μ) (hVarL : 0 < Var[L; μ]) (hVarε : 0 < Var[ε; μ]) {α γ : ℝ}
    (hVar0 : Var[fun ω ↦ α * (L ω + ε ω) + γ * (L ω + ε ω) ^ 2; μ] = 0) :
    α = 0 ∧ γ = 0 := by
  let f : ℝ × ℝ → ℝ := fun p ↦ α * (p.1 + p.2) + γ * (p.1 + p.2) ^ 2
  have hSum4 : MemLp (fun ω ↦ L ω + ε ω) 4 μ := hL4.add hε4
  have hHolder : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
      mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]⟩
  have hZ2 : MemLp (fun ω ↦ f (L ω, ε ω)) 2 μ :=
    ((hSum4.mono_exponent (by norm_num)).const_mul α).add
      ((by simpa only [sq, Pi.mul_def] using hSum4.mul hSum4 :
        MemLp (fun ω ↦ (L ω + ε ω) ^ 2) 2 μ).const_mul γ)
  let C : ℝ := ∫ ω, f (L ω, ε ω) ∂μ; let νL := μ.map L; let νε := μ.map ε
  have hνL : IsProbabilityMeasure νL :=
    (Measure.isProbabilityMeasure_map_iff hL_meas.aemeasurable).mpr inferInstance
  have hνε : IsProbabilityMeasure νε :=
    (Measure.isProbabilityMeasure_map_iff hε_meas.aemeasurable).mpr inferInstance
  have hf_cont : Continuous f := (continuous_const.mul (continuous_fst.add continuous_snd)).add
    (continuous_const.mul ((continuous_fst.add continuous_snd).pow 2))
  have hae_prod : ∀ᵐ p ∂(νL.prod νε), f p = C := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hL_meas.aemeasurable hε_meas.aemeasurable).mp hind,
      ae_map_iff (hL_meas.prodMk hε_meas).aemeasurable
        (measurableSet_eq_fun hf_cont.measurable measurable_const)]
    exact ae_eq_integral_of_variance_eq_zero hZ2 hVar0
  have hA : ∀ᵐ l ∂νL, ∀ᵐ e ∂νε, f (l, e) = C := Measure.ae_ae_of_ae_prod hae_prod
  obtain ⟨l₁, hl₁⟩ := hA.exists
  obtain ⟨l₂, hl₂, hne⟩ : ∃ l₂, (∀ᵐ e ∂νε, f (l₂, e) = C) ∧ l₂ ≠ l₁ := by
    by_contra hcon; push Not at hcon
    exact not_ae_eq_const_of_variance_id_pos (by rwa [variance_id_map hL_meas.aemeasurable]) l₁
      (hA.mono hcon)
  have hlin : ∀ᵐ e ∂νε, 2 * γ * e = -(α + γ * (l₁ + l₂)) :=
    (hl₁.and hl₂).mono fun e ⟨he₁, he₂⟩ ↦ by
      have heq : (l₂ - l₁) * (α + γ * (l₁ + l₂) + 2 * γ * e) = 0 := by
        dsimp only [f] at he₁ he₂; linarith
      linarith [(mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hne)]
  have hγ : γ = 0 := by_contra fun hγ_ne ↦ not_ae_eq_const_of_variance_id_pos
    (by rwa [variance_id_map hε_meas.aemeasurable]) (-(α + γ * (l₁ + l₂)) / (2 * γ))
    (hlin.mono fun e he ↦ by field_simp [mul_ne_zero two_ne_zero hγ_ne]; linarith)
  have hα : α = 0 := by_contra fun hα_ne ↦ not_ae_eq_const_of_variance_id_pos
    (by rwa [variance_id_map hε_meas.aemeasurable]) ((C - α * l₁) / α) (hl₁.mono fun e he ↦ by
      have hf1 : α * (l₁ + e) = C := by simpa only [f, hγ, zero_mul, add_zero] using he
      field_simp [hα_ne]; linarith)
  exact ⟨hα, hγ⟩

private lemma hasDerivAt_one_sub_sqrt_div {v₀ g₀ : ℝ} (hv : 0 < v₀)
    {g : ℝ → ℝ} (hg : HasDerivAt g g₀ 0) (hg0 : g 0 = v₀) :
    HasDerivAt (fun t ↦ 1 - √(g t) / √v₀) (-g₀ / (2 * v₀)) 0 := by
  have hsn : √v₀ ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hsqrt : HasDerivAt (fun t ↦ √(g t)) (g₀ / (2 * √v₀)) 0 := by
    simpa only [hg0] using hg.sqrt (by rw [hg0]; exact hv.ne')
  convert (hasDerivAt_const (0 : ℝ) 1).fun_sub (hsqrt.div_const √v₀) using 1
  field_simp [hsn, hv.ne']; rw [Real.sq_sqrt hv.le]; ring

private lemma otScoreJacobian_transpose_mulVec_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d K : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ)
    (G : Ω → Fin K) (π : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2)))
    (v : Fin (d + 2) → ℝ) (s : OtMomentIdx d K) :
    ((otScoreJacobian P X Y G π θ)ᵀ *ᵥ v) s = ⟪WithLp.toLp 2 v,
      (otScoreJacobian P X Y G π θ).toEuclideanLin (EuclideanSpace.single s 1)⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, show
    ((otScoreJacobian P X Y G π θ).toEuclideanLin (EuclideanSpace.single s 1)) i =
      otScoreJacobian P X Y G π θ i s by
    change (otScoreJacobian P X Y G π θ *ᵥ (EuclideanSpace.single s (1 : ℝ)).ofLp) i = _
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]]

private lemma variance_inner_eq_dotProduct_covMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin m)}
    (hZ_meas : Measurable Z) (hZ2 : MemLp Z 2 μ) (ξ : EuclideanSpace ℝ (Fin m)) :
    Var[fun ω ↦ ⟪ξ, Z ω⟫_ℝ; μ] = ξ.ofLp ⬝ᵥ (TauCeti.covMatrix (μ.map Z) *ᵥ ξ.ofLp) := by
  have hZ_map : MemLp id 2 (μ.map Z) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZ_meas.aemeasurable).mpr hZ2
  have hl : Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪ξ, z⟫_ℝ) :=
    (innerSL ℝ ξ).continuous.measurable
  rw [show (fun ω ↦ ⟪ξ, Z ω⟫_ℝ) = (fun z ↦ ⟪ξ, z⟫_ℝ) ∘ Z from rfl,
    ← variance_map hl.aemeasurable hZ_meas.aemeasurable, ← covarianceBilin_self hZ_map ξ,
    TauCeti.covarianceBilin_eq_covMatrix (μ.map Z) hZ_map ξ ξ, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
    Matrix.toEuclideanCLM_apply_apply, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

section ModelHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
  {β : EuclideanSpace ℝ (Fin (d + 1))}

private lemma otScoreMap_ray_inr (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P)
    (hY4 : MemLp Y 4 P) (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ) (k : Fin K) (j : OtYIdx)
    (t : ℝ) :
    otScoreMap π (joinParam β (Var[ε; P]))
        (popOtMoments P X Y G + t • EuclideanSpace.single (Sum.inr ⟨k, j⟩) 1) =
      π k • ((if j = 0 then (-2) * t else 0) • otMeanJacVec (condMeanX P X G k) +
        (1 - √(condVarY P Y G k +
            if j = 0 then -2 * condMeanY P Y G k * t - t ^ 2 else t) /
            condStdY P Y G k) •
          otVarGradVec (condCovX P X G k) (slopeVec β)) := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num); let z₀ := popOtMoments P X Y G
  let e : EuclideanSpace ℝ (OtMomentIdx d K) := EuclideanSpace.single (Sum.inr ⟨k, j⟩) 1
  let zt := z₀ + t • e; let θ₀ := joinParam β (Var[ε; P])
  have hs_inl (k' : Fin K) (a : OtXIdx d) : e (Sum.inl ⟨k', a⟩) = 0 := by
    simp only [e, EuclideanSpace.single, PiLp.single_apply, reduceCtorEq, ↓reduceIte]
  have hμX (k' : Fin K) : otStackMeanX zt k' = condMeanX P X G k' := by
    ext r; rw [otStackMeanX_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs_inl, mul_zero,
      add_zero, ← otStackMeanX_apply z₀ k' r, otStackMeanX_popOtMoments h hX4 k']
  have hΓX (k' : Fin K) : otStackCovX zt k' = condCovX P X G k' := by
    ext r c; rw [otStackCovX_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hμX k', hs_inl,
      mul_zero, add_zero, ← otStackMeanX_popOtMoments h hX4 k',
      ← otStackCovX_apply z₀ k' r c, otStackCovX_popOtMoments h hX4 k']
  have hrad (k' : Fin K) :
      √(quadFormSymm (otStackCovX zt k') (slopeVec (paramBeta θ₀)) + paramSigmaSq θ₀) =
        condStdY P Y G k' := by
    dsimp only [θ₀]; rw [hΓX k', paramBeta_joinParam, paramSigmaSq_joinParam,
      add_comm _ (Var[ε; P]), ← condVarY_eq h hX2 k', ← condStdY_apply]
  have hz₁ (k' : Fin K) : z₀ (Sum.inr ⟨k', 1⟩) = condVarY P Y G k' + condMeanY P Y G k' ^ 2 := by
    rw [← otStackVarY_popOtMoments h hY4 k', otStackVarY_apply, otStackMeanY_popOtMoments h hY4 k']
    ring
  rw [otScoreMap_def, otGradJoint_def, otGrad_eq_sum_vectors']
  refine (Finset.sum_eq_single k (fun k' _ hk' ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · have he_ne (j' : OtYIdx) : e (Sum.inr ⟨k', j'⟩) = 0 := by simp [e, EuclideanSpace.single, hk']
    have hμYk' : otStackMeanY zt k' = condMeanY P Y G k' := by
      rw [otStackMeanY_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he_ne, mul_zero,
        add_zero, ← otStackMeanY_apply z₀ k', otStackMeanY_popOtMoments h hY4 k']
    have hstd_ne : condStdY P Y G k' ≠ 0 := by
      rw [condStdY_apply]; exact (Real.sqrt_pos.mpr (condVarY_pos_of_var_eps_pos h hX2 hVar k')).ne'
    dsimp only [θ₀]; rw [hμX k', hμYk', hrad k', show otStackStdY zt k' = condStdY P Y G k' by
        rw [otStackStdY_apply, otStackVarY_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hμYk', he_ne, hz₁ k', condStdY_apply]; apply congrArg; ring,
      div_self hstd_ne, sub_self, paramBeta_joinParam,
      condMeanY_eq h (hX2.integrable one_le_two) k']
    simp only [add_sub_cancel_left, sub_self, mul_zero, zero_smul, add_zero, smul_zero]
  · have hμYk : otStackMeanY zt k = condMeanY P Y G k + if j = 0 then t else 0 := by
      rw [otStackMeanY_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ← otStackMeanY_apply z₀ k, otStackMeanY_popOtMoments h hY4 k]
      fin_cases j <;> simp [e, EuclideanSpace.single]
    have hvYk : otStackVarY zt k =
        condVarY P Y G k + if j = 0 then -2 * condMeanY P Y G k * t - t ^ 2 else t := by
      rw [otStackVarY_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hμYk, hz₁ k]
      fin_cases j <;> simp [e, EuclideanSpace.single] <;> ring
    dsimp only [θ₀] at hrad ⊢
    rw [show -2 * (otStackMeanY zt k - (paramBeta θ₀) 0 -
        ⟪slopeVec (paramBeta θ₀), otStackMeanX zt k⟫_ℝ) = if j = 0 then (-2) * t else 0 by
        dsimp only [θ₀]; rw [hμX k, hμYk, paramBeta_joinParam,
          condMeanY_eq h (hX2.integrable one_le_two) k]; split_ifs <;> ring,
      hrad k, show otStackStdY zt k = √(condVarY P Y G k +
        if j = 0 then -2 * condMeanY P Y G k * t - t ^ 2 else t) by rw [otStackStdY_apply, hvYk],
      hμX k, hΓX k, paramBeta_joinParam]

private lemma otScoreJacobian_transpose_mulVec_inr (h : IsGroupedLinearModel P X Y G ε β)
    (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ)
    (v : Fin (d + 2) → ℝ) (k : Fin K) :
    ((otScoreJacobian P X Y G π (joinParam β (Var[ε; P])))ᵀ *ᵥ v) (Sum.inr ⟨k, 0⟩) =
      π k * (-2 * ⟪WithLp.toLp 2 v, otMeanJacVec (condMeanX P X G k)⟫_ℝ +
        (condMeanY P Y G k / condVarY P Y G k) *
          ⟪WithLp.toLp 2 v, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ) ∧
    ((otScoreJacobian P X Y G π (joinParam β (Var[ε; P])))ᵀ *ᵥ v) (Sum.inr ⟨k, 1⟩) =
      π k * (-(1 / (2 * condVarY P Y G k)) *
        ⟪WithLp.toLp 2 v, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ) := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  let u_k := otMeanJacVec (condMeanX P X G k)
  let c_k := otVarGradVec (condCovX P X G k) (slopeVec β)
  let v_k := condVarY P Y G k; let μ_k := condMeanY P Y G k; let θ₀ := joinParam β (Var[ε; P])
  have hv_pos := condVarY_pos_of_var_eps_pos h hX2 hVar k
  have hstep (j : OtYIdx) (a g₀ : ℝ) {g : ℝ → ℝ} (hg : HasDerivAt g g₀ 0) (hg0 : g 0 = v_k)
      (hray : ∀ t : ℝ, otScoreMap π θ₀
          (popOtMoments P X Y G + t • EuclideanSpace.single (Sum.inr ⟨k, j⟩) 1) =
        π k • ((a * t) • u_k + (1 - √(g t) / condStdY P Y G k) • c_k)) :
      ((otScoreJacobian P X Y G π θ₀)ᵀ *ᵥ v) (Sum.inr ⟨k, j⟩) =
        π k * (a * ⟪WithLp.toLp 2 v, u_k⟫_ℝ + (-g₀ / (2 * v_k)) * ⟪WithLp.toLp 2 v, c_k⟫_ℝ) := by
    let e : EuclideanSpace ℝ (OtMomentIdx d K) := EuclideanSpace.single (Sum.inr ⟨k, j⟩) (1 : ℝ)
    have hf := hasFDerivAt_otScoreMap h hX4 hY4 hVar π
    rw [show popOtMoments P X Y G = popOtMoments P X Y G + (0 : ℝ) • e by simp] at hf
    have hray_d : HasDerivAt (fun t : ℝ ↦ popOtMoments P X Y G + t • e) e 0 := by
      convert (hasDerivAt_const (0 : ℝ) (popOtMoments P X Y G)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).smul_const e) using 1; simp
    have hcomp : HasDerivAt (fun t : ℝ ↦ otScoreMap π θ₀ (popOtMoments P X Y G + t • e))
        ((otScoreJacobian P X Y G π θ₀).toEuclideanLin e) 0 := by
      simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap'] using
        hf.comp_hasDerivAt (0 : ℝ) hray_d
    have hcoeff := hasDerivAt_one_sub_sqrt_div hv_pos hg hg0
    rw [show √v_k = condStdY P Y G k by dsimp [v_k]; rw [condStdY_apply]] at hcoeff
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a 0 := by
      convert (hasDerivAt_id' (0 : ℝ)).const_mul a using 1; ring
    have hexpl : HasDerivAt (fun t : ℝ ↦ otScoreMap π θ₀ (popOtMoments P X Y G + t • e))
        (π k • (a • u_k + (-g₀ / (2 * v_k)) • c_k)) 0 :=
      (((hlin.smul_const u_k).add (hcoeff.smul_const c_k)).const_smul (π k)).congr_of_eventuallyEq
        (Eventually.of_forall hray)
    rw [otScoreJacobian_transpose_mulVec_apply, hcomp.unique hexpl, real_inner_smul_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
  refine ⟨?_, ?_⟩
  · have hg : HasDerivAt (fun t : ℝ ↦ v_k - 2 * μ_k * t - t ^ 2) (-2 * μ_k) 0 := by
      convert ((hasDerivAt_const (0 : ℝ) v_k).fun_sub
        ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * μ_k))).fun_sub
        ((hasDerivAt_id' (0 : ℝ)).fun_pow 2) using 1; norm_num
    have h0 := hstep 0 (-2) (-2 * μ_k) hg (by ring) fun t ↦ by
      rw [otScoreMap_ray_inr h hX4 hY4 hVar π k 0 t]
      simp only [↓reduceIte, v_k, μ_k, u_k, c_k]
      rw [show condVarY P Y G k + (-2 * condMeanY P Y G k * t - t ^ 2) =
        condVarY P Y G k - 2 * condMeanY P Y G k * t - t ^ 2 by ring]
    rwa [show -(-2 * μ_k) / (2 * v_k) = μ_k / v_k by ring] at h0
  · have hg : HasDerivAt (fun t : ℝ ↦ v_k + t) 1 0 := by
      convert (hasDerivAt_const (0 : ℝ) v_k).fun_add (hasDerivAt_id' (0 : ℝ)) using 1; norm_num
    have h1 := hstep 1 0 1 hg (add_zero _) fun t ↦ by
      rw [otScoreMap_ray_inr h hX4 hY4 hVar π k 1 t]
      simp only [(by decide : (1 : OtYIdx) ≠ 0), ↓reduceIte, zero_mul, v_k, u_k, c_k]
    simpa only [zero_mul, zero_add, neg_div] using h1

private lemma otAsympCov_diag_eq_zero_out_kernel (h : IsGroupedLinearModel P X Y G ε β)
    (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    (hVar : 0 < Var[ε; P]) {w : EuclideanSpace ℝ (Fin (d + 2))} (k : Fin K)
    (hVar_cent : Var[fun ω ↦
      (-2 * π k * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ) * (Y ω - condMeanY P Y G k) +
      (-(π k / (2 * condVarY P Y G k)) *
        ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ) *
        (Y ω - condMeanY P Y G k) ^ 2; P[|G ⁻¹' {k}]] = 0)
    (hq_ne : quadFormSymm (condCovX P X G k) (slopeVec β) ≠ 0) :
    ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ = 0 ∧
    ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ = 0 := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hModel := isGroupedLinearModel_iff.mp h; let μk := P[|G ⁻¹' {k}]
  have hprob := isProbabilityMeasure_cond_group h k
  let Lk : Ω → ℝ := fun ω ↦ ⟪slopeVec β, X ω - condMeanX P X G k⟫_ℝ
  have hl_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪slopeVec β, z⟫_ℝ) :=
    (innerSL ℝ (slopeVec β)).continuous.measurable
  have hX_in : Measurable (fun ω ↦ ⟪slopeVec β, X ω⟫_ℝ) := hl_meas.comp hModel.1
  have hVarL : 0 < Var[Lk; μk] := by
    have hq_pos := lt_of_le_of_ne
      (quadFormSymm_nonneg_of_posSemidef_matrix (posSemidef_condCovX_of_memLp h hX2 k) (slopeVec β))
      (Ne.symm hq_ne)
    rw [show Lk = fun ω ↦ ⟪slopeVec β, X ω⟫_ℝ - ⟪slopeVec β, condMeanX P X G k⟫_ℝ by
        ext ω; simp [Lk, inner_sub_right],
      variance_sub_const hX_in.aestronglyMeasurable _,
      variance_inner_eq_dotProduct_covMatrix hModel.1 (memLp_X_cond h hX2 k) (slopeVec β),
      ← condCovX_apply, ← quadFormSymm_eq_dotProduct]
    exact hq_pos
  simp_rw [fun ω ↦ show Y ω - condMeanY P Y G k = Lk ω + ε ω by
    rw [hModel.2.2.2.2.2.2.2.2 ω, condMeanY_eq h (hX2.integrable one_le_two) k]
    simp only [Lk, inner_sub_right]; ring] at hVar_cent
  obtain ⟨hα0, hγ0⟩ := eq_zero_of_variance_linear_add_sq_eq_zero
    (hl_meas.comp (hModel.1.sub_const _)) hModel.2.2.2.1
    ((innerSL ℝ (slopeVec β)).comp_memLp' ((memLp_X_cond_four h hX4 k).sub (memLp_const _)))
    ((((memLp_Y_four_iff_memLp_eps_four h hX4).mp hY4).restrict (G ⁻¹' {k})).smul_measure
      (ENNReal.inv_ne_top.mpr (hModel.2.2.2.2.2.2.2.1 k)))
    ((indepFun_eps_X_cond h k).comp measurable_id
      (hl_meas.comp (measurable_id.sub_const (condMeanX P X G k)))).symm
    hVarL (by rwa [variance_eps_cond_eq h k]) hVar_cent
  exact ⟨(mul_eq_zero.mp hα0).resolve_left (mul_ne_zero (by norm_num) (hπ k).ne'),
    (mul_eq_zero.mp hγ0).resolve_left (neg_ne_zero.mpr (div_ne_zero (hπ k).ne'
      (mul_ne_zero two_ne_zero (condVarY_pos_of_var_eps_pos h hX2 hVar k).ne')))⟩

private lemma otAsympCov_diag_le_zero_implies (h : IsGroupedLinearModel P X Y G ε β)
    (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) (hRank : HasFullDesignRank (condMeanX P X G))
    {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k) (hVar : 0 < Var[ε; P]) (idx : Fin (d + 2))
    {w : EuclideanSpace ℝ (Fin (d + 2))}
    (hw : w.ofLp = (euclidHessianMatrix
      (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
      (joinParam β (Var[ε; P])))⁻¹ *ᵥ Pi.single idx 1)
    (hzero : otAsympCov P X Y G π β ε idx idx ≤ 0) :
    (euclidHessianMatrix (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
        (condCovX P X G)) (joinParam β (Var[ε; P])) *ᵥ w.ofLp = Pi.single idx 1) ∧
    (0 < w.ofLp ⬝ᵥ (euclidHessianMatrix
        (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
        (joinParam β (Var[ε; P])) *ᵥ w.ofLp)) ∧
    (∀ k : Fin K, Var[fun ω ↦
        (-2 * π k * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ) * (Y ω - condMeanY P Y G k) +
        (-(π k / (2 * condVarY P Y G k)) *
          ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ) *
          (Y ω - condMeanY P Y G k) ^ 2; P[|G ⁻¹' {k}]] = 0) ∧
    (∀ k : Fin K, quadFormSymm (condCovX P X G k) (slopeVec β) ≠ 0 →
      ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ = 0 ∧
      ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ = 0) := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hModel := isGroupedLinearModel_iff.mp h; let θ₀ := joinParam β (Var[ε; P])
  let H₀ := euclidHessianMatrix
    (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G)) θ₀
  let D := otScoreJacobian P X Y G π θ₀; let M := otMomentInputCov P X Y G
  have hHv : H₀ *ᵥ w.ofLp = Pi.single idx 1 := by
    rw [hw, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H₀ (isUnit_det_otPopHessian h hX2 hRank hπ hVar), Matrix.one_mulVec]
  have hwHw : 0 < w.ofLp ⬝ᵥ (H₀ *ᵥ w.ofLp) := by
    have hw_ne : w.ofLp ≠ 0 := fun hw0 ↦ by
      have h0 : H₀ *ᵥ w.ofLp = 0 := by rw [hw0, Matrix.mulVec_zero]
      rw [hHv] at h0; exact absurd (congrFun h0 idx) (by simp)
    simpa only [star_trivial] using
      (posDef_otPopHessian h hX2 hRank hπ hVar).dotProduct_mulVec_pos hw_ne
  let u : OtMomentIdx d K → ℝ := Dᵀ *ᵥ w.ofLp
  have hu_dot : u ⬝ᵥ (M *ᵥ u) = 0 := by
    have hinv_symm : H₀⁻¹ᵀ = H₀⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, (isSymm_otPopHessian h hX2 hRank hπ hVar).eq]
    have hdiag_nn : 0 ≤ otAsympCov P X Y G π β ε idx idx := by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
        (posSemidef_otAsympCov h hX4 hY4 hVar π).dotProduct_mulVec_nonneg (Pi.single idx (1 : ℝ))
    have he : otAsympCov P X Y G π β ε idx idx =
        Pi.single idx (1 : ℝ) ⬝ᵥ (otAsympCov P X Y G π β ε *ᵥ Pi.single idx 1) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [he, otAsympCov_def, otScoreCov_def] at hdiag_nn hzero
    have hquad : Pi.single idx (1 : ℝ) ⬝ᵥ
        ((H₀⁻¹ * (D * M * Dᵀ) * H₀⁻¹) *ᵥ Pi.single idx 1) = u ⬝ᵥ (M *ᵥ u) := by
      rw [Matrix.mul_assoc H₀⁻¹, ← Matrix.mulVec_mulVec _ H₀⁻¹ _, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hinv_symm, ← hw, ← Matrix.mulVec_mulVec _ (D * M * Dᵀ) H₀⁻¹,
        ← hw, ← Matrix.mulVec_mulVec w.ofLp (D * M) Dᵀ, ← Matrix.mulVec_mulVec _ D M,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    linarith
  let uX : (Σ _ : Fin K, OtXIdx d) → ℝ := fun p ↦ u (Sum.inl p)
  let uY : (Σ _ : Fin K, OtYIdx) → ℝ := fun q ↦ u (Sum.inr q)
  let covXMat (k : Fin K) := TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ otXFeat (X ω))
  let covYMat (k : Fin K) := TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ otYFeat (Y ω))
  have hsplit : u ⬝ᵥ (M *ᵥ u) = uX ⬝ᵥ (Matrix.blockDiagonal' covXMat *ᵥ uX) +
      ∑ k : Fin K, (fun j ↦ uY ⟨k, j⟩) ⬝ᵥ (covYMat k *ᵥ (fun j ↦ uY ⟨k, j⟩)) := by
    rw [show u = Sum.elim uX uY by ext (p | q) <;> rfl]
    simp only [M, otMomentInputCov_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
      zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    congr 1; rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun j' _ ↦ by
      simp [Ne.symm hk']) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceDIte, cast_eq]; rfl
  have hX_nn : 0 ≤ uX ⬝ᵥ (Matrix.blockDiagonal' covXMat *ᵥ uX) := by
    simpa only [star_trivial] using (posSemidef_blockDiagonal' fun k ↦ by
      have := isProbabilityMeasure_cond_group h k
      exact posSemidef_covMatrix_map (memLp_otXFeat_cond h hX4 k)).dotProduct_mulVec_nonneg uX
  have hY_nn (k : Fin K) : 0 ≤ (fun j ↦ uY ⟨k, j⟩) ⬝ᵥ (covYMat k *ᵥ (fun j ↦ uY ⟨k, j⟩)) := by
    have := isProbabilityMeasure_cond_group h k
    simpa only [star_trivial] using
      (posSemidef_covMatrix_map (memLp_otYFeat_cond h hY4 k)).dotProduct_mulVec_nonneg _
  have hsum_Y0 : ∑ k : Fin K, (fun j ↦ uY ⟨k, j⟩) ⬝ᵥ (covYMat k *ᵥ (fun j ↦ uY ⟨k, j⟩)) = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hY_nn k; linarith [hu_dot, hsplit]
  have hVar_cent (k : Fin K) : Var[fun ω ↦
      (-2 * π k * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ) * (Y ω - condMeanY P Y G k) +
      (-(π k / (2 * condVarY P Y G k)) *
        ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ) *
        (Y ω - condMeanY P Y G k) ^ 2; P[|G ⁻¹' {k}]] = 0 := by
    let μk := P[|G ⁻¹' {k}]; have hprob := isProbabilityMeasure_cond_group h k
    let uYk : OtYIdx → ℝ := fun j ↦ uY ⟨k, j⟩; let ξ := WithLp.toLp 2 uYk
    have hvar_eq : Var[fun ω ↦ uYk 0 * Y ω + uYk 1 * Y ω ^ 2; μk] = uYk ⬝ᵥ (covYMat k *ᵥ uYk) := by
      rw [show (fun ω ↦ uYk 0 * Y ω + uYk 1 * Y ω ^ 2) = fun ω ↦ ⟪ξ, otYFeat (Y ω)⟫_ℝ by
        ext ω; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ξ, otYFeat_zero, otYFeat_one]; ring]
      exact variance_inner_eq_dotProduct_covMatrix (measurable_otYFeat.comp hModel.2.1)
        (memLp_otYFeat_cond h hY4 k) ξ
    obtain ⟨he0, he1⟩ := otScoreJacobian_transpose_mulVec_inr h hX4 hY4 hVar π w.ofLp k
    let αk := -2 * π k * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ
    let γk := -(π k / (2 * condVarY P Y G k)) * ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ
    have hrew : (fun ω ↦ uYk 0 * Y ω + uYk 1 * Y ω ^ 2) = fun ω ↦
        (αk * (Y ω - condMeanY P Y G k) + γk * (Y ω - condMeanY P Y G k) ^ 2) +
          (αk * condMeanY P Y G k - γk * condMeanY P Y G k ^ 2) := by
      ext ω; rw [show uYk 0 = _ from he0, show uYk 1 = _ from he1]; dsimp only [αk, γk]
      field_simp [(condVarY_pos_of_var_eps_pos h hX2 hVar k).ne']; ring
    have haesm : AEStronglyMeasurable (fun ω ↦
        αk * (Y ω - condMeanY P Y G k) + γk * (Y ω - condMeanY P Y G k) ^ 2) μk :=
      (((hModel.2.1.sub_const _).const_mul αk).add
        (((hModel.2.1.sub_const _).pow_const 2).const_mul γk)).aestronglyMeasurable
    rw [← variance_add_const haesm (αk * condMeanY P Y G k - γk * condMeanY P Y G k ^ 2),
      ← hrew, hvar_eq]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hY_nn k').mp hsum_Y0 k (Finset.mem_univ k)
  exact ⟨hHv, hwHw, hVar_cent, fun k hq_ne ↦
    otAsympCov_diag_eq_zero_out_kernel h hX4 hY4 hπ hVar k (hVar_cent k) hq_ne⟩

private lemma mulVec_otPopHessian_filter_zero (h : IsGroupedLinearModel P X Y G ε β)
    (hX2 : MemLp X 2 P) (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ)
    {w : EuclideanSpace ℝ (Fin (d + 2))}
    (h_out : ∀ k, quadFormSymm (condCovX P X G k) (slopeVec β) ≠ 0 →
      ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ = 0 ∧
      ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ = 0)
    (i : Fin (d + 2)) :
    (euclidHessianMatrix (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
        (condCovX P X G)) (joinParam β (Var[ε; P])) *ᵥ w.ofLp) i =
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin K ↦ quadFormSymm (condCovX P X G k) (slopeVec β) = 0),
        π k * (2 * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ * otMeanJacVec (condMeanX P X G k) i +
          (2 * condVarY P Y G k)⁻¹ * ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ *
            otVarGradVec (condCovX P X G k) (slopeVec β) i) := by
  rw [mulVec_otPopHessian_apply h hX2 hVar π w.ofLp i,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin K ↦ quadFormSymm (condCovX P X G k) (slopeVec β) = 0)]
  convert add_zero _ using 2
  exact Finset.sum_eq_zero fun k hk ↦ by
    obtain ⟨hu0, hc0⟩ := h_out k (Finset.mem_filter.mp hk).2; rw [hu0, hc0]; ring

end ModelHelpers

/-- Strict positivity of the diagonal entries of `otAsympCov P X Y G π β ε` corresponding to the
regression parameter coordinates `i.castSucc` (`β_0, …, β_d`) whenever `0 < Var[ε; P]`. -/
theorem otAsympCov_castSucc_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    (hVar : 0 < Var[ε; P]) (i : Fin (d + 1)) :
    0 < otAsympCov P X Y G π β ε i.castSucc i.castSucc := by
  by_contra hle; push Not at hle
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hY_meas := (isGroupedLinearModel_iff.mp h).2.1
  let H₀ := euclidHessianMatrix
    (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
    (joinParam β (Var[ε; P]))
  let w : EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 (H₀⁻¹ *ᵥ Pi.single i.castSucc 1)
  obtain ⟨hHv, hwHw, hVar_cent, h_out⟩ :=
    otAsympCov_diag_le_zero_implies h hX4 hY4 hRank hπ hVar i.castSucc (w := w) rfl hle
  let S : Finset (Fin K) :=
    Finset.univ.filter fun k : Fin K ↦ quadFormSymm (condCovX P X G k) (slopeVec β) = 0
  have hS_c (k : Fin K) (hk : k ∈ S) :
      ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ = w (Fin.last (d + 1)) :=
    inner_otVarGradVec_of_mulVec_eq_zero w
      (mulVec_eq_zero_of_quadForm_eq_zero (posSemidef_condCovX_of_memLp h hX2 k)
        (Finset.mem_filter.mp hk).2)
  have hlast_eq : 0 = (∑ k ∈ S, π k / (2 * Var[ε; P])) * w (Fin.last (d + 1)) := by
    have h0 : (H₀ *ᵥ w.ofLp) (Fin.last (d + 1)) = 0 := by
      rw [hHv]; simp [(Fin.castSucc_ne_last i).symm]
    rw [← h0, mulVec_otPopHessian_filter_zero h hX2 hVar π h_out (Fin.last (d + 1)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hvk : condVarY P Y G k = Var[ε; P] := by
      rw [condVarY_eq h hX2 k, (Finset.mem_filter.mp hk).2, add_zero]
    simp only [otMeanJacVec_last, mul_zero, zero_add, otVarGradVec_last, mul_one]
    rw [hvk, hS_c k hk, div_eq_mul_inv]; ring
  have hw_last : w (Fin.last (d + 1)) = 0 := by
    by_contra hne
    have hS_empty (k : Fin K) : k ∉ S := fun hk ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
        div_nonneg (hπ k').le (mul_nonneg zero_le_two hVar.le)).mp
        ((mul_eq_zero.mp hlast_eq.symm).resolve_right hne) k hk
      linarith [div_pos (hπ k) (mul_pos two_pos hVar)]
    linarith [dotProduct_mulVec_otPopHessian_eq_zero_of_inner_eq_zero h hX2 hVar π
      (fun k ↦ (h_out k fun hq ↦ hS_empty k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hq⟩)).1)
      (fun k ↦ (h_out k fun hq ↦ hS_empty k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hq⟩)).2)]
  have hall (k : Fin K) : ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ = 0 ∧
      ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ = 0 := by
    by_cases hq0 : quadFormSymm (condCovX P X G k) (slopeVec β) = 0
    · have hc0 : ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ = 0 := by
        rw [hS_c k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hq0⟩), hw_last]
      have hvar0 : Var[fun ω ↦ (-2 * π k * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ) *
          (Y ω - condMeanY P Y G k); P[|G ⁻¹' {k}]] = 0 := by
        simpa only [hc0, mul_zero, zero_mul, add_zero] using hVar_cent k
      have := isProbabilityMeasure_cond_group h k
      rw [variance_const_mul, variance_sub_const hY_meas.aestronglyMeasurable, ← condVarY_apply]
        at hvar0
      exact ⟨(mul_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hvar0).resolve_right
        (condVarY_pos_of_var_eps_pos h hX2 hVar k).ne'))).resolve_left
        (mul_ne_zero (by norm_num) (hπ k).ne'), hc0⟩
    · exact h_out k hq0
  linarith [dotProduct_mulVec_otPopHessian_eq_zero_of_inner_eq_zero h hX2 hVar π
    (fun k ↦ (hall k).1) (fun k ↦ (hall k).2)]

/-- Strict positivity of the diagonal entry of `otAsympCov P X Y G π β ε` corresponding to the
residual-variance coordinate `Fin.last (d + 1)` whenever `0 < Var[ε; P]` and some group `k₀` has
non-degenerate conditional fourth-moment variation `0 < Var[(Y - μ_Y^{k₀})^2 | G = k₀]`. -/
theorem otAsympCov_last_pos_of_exists_sq_var_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    (hVar : 0 < Var[ε; P])
    (hSq : ∃ k₀ : Fin K,
      0 < Var[fun ω ↦ (Y ω - condMeanY P Y G k₀) ^ 2; P[|G ⁻¹' {k₀}]]) :
    0 < otAsympCov P X Y G π β ε (Fin.last (d + 1)) (Fin.last (d + 1)) := by
  by_contra hle; push Not at hle
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  let H₀ := euclidHessianMatrix
    (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
    (joinParam β (Var[ε; P]))
  let w : EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 (H₀⁻¹ *ᵥ Pi.single (Fin.last (d + 1)) 1)
  obtain ⟨hHv, -, hVar_cent, h_out⟩ :=
    otAsympCov_diag_le_zero_implies h hX4 hY4 hRank hπ hVar (Fin.last (d + 1)) (w := w) rfl hle
  let S : Finset (Fin K) :=
    Finset.univ.filter fun k : Fin K ↦ quadFormSymm (condCovX P X G k) (slopeVec β) = 0
  have hcast_eq (j : Fin (d + 1)) : (H₀ *ᵥ w.ofLp) j.castSucc =
      ∑ k ∈ S, 2 * π k * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ *
        otMeanJacVec (condMeanX P X G k) j.castSucc := by
    rw [mulVec_otPopHessian_filter_zero h hX2 hVar π h_out j.castSucc]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmul0 := mulVec_eq_zero_of_quadForm_eq_zero
      (posSemidef_condCovX_of_memLp h hX2 k) (Finset.mem_filter.mp hk).2
    rw [otVarGradVec_castSucc_of_mulVec_eq_zero hmul0 j]; ring
  have hsum_sq0 : ∑ k ∈ S, 2 * π k * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ ^ 2 = 0 := by
    have hdot0 : ∑ j : Fin (d + 1), (paramBeta w) j * (H₀ *ᵥ w.ofLp) j.castSucc = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hHv, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), mul_zero]
    simp_rw [hcast_eq, Finset.mul_sum] at hdot0; rw [Finset.sum_comm] at hdot0; rw [← hdot0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ =
        ∑ j : Fin (d + 1), (paramBeta w) j * otMeanJacVec (condMeanX P X G k) j.castSucc := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc, otMeanJacVec_last, RCLike.inner_apply,
        conj_trivial, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [paramBeta_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [show 2 * π k * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ ^ 2 =
        (2 * π k * ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ) *
          ∑ j : Fin (d + 1), (paramBeta w) j * otMeanJacVec (condMeanX P X G k) j.castSucc by
        rw [← hinner, sq]; ring, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hall_u (k : Fin K) : ⟪w, otMeanJacVec (condMeanX P X G k)⟫_ℝ = 0 := by
    by_cases hq0 : quadFormSymm (condCovX P X G k) (slopeVec β) = 0
    · have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
        mul_nonneg (mul_nonneg two_pos.le (hπ k').le) (sq_nonneg _)).mp hsum_sq0 k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hq0⟩)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left
        (mul_ne_zero two_ne_zero (hπ k).ne'))
    · exact (h_out k hq0).1
  have hbeta0 : paramBeta w = 0 := by
    have hmul : augDesignMatrix (condMeanX P X G) *ᵥ (paramBeta w).ofLp = 0 := by
      ext k; rw [augDesignMatrix_mulVec_ofLp_apply, Pi.zero_apply, ← inner_otMeanJacVec' w]
      exact hall_u k
    ext j; exact congrFun ((hasFullDesignRank_iff_injective.mp hRank)
      (hmul.trans (Matrix.mulVec_zero (augDesignMatrix (condMeanX P X G))).symm)) j
  have hall_c (k : Fin K) :
      ⟪w, otVarGradVec (condCovX P X G k) (slopeVec β)⟫_ℝ = w (Fin.last (d + 1)) := by
    rw [inner_otVarGradVec', hbeta0, show slopeVec (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 by
      ext j; simp [slopeVec_apply], inner_zero_left, mul_zero, zero_add, paramSigmaSq_apply]
  have hw_last_ne : w (Fin.last (d + 1)) ≠ 0 := fun hw0 ↦ by
    have h1 : (H₀ *ᵥ w.ofLp) (Fin.last (d + 1)) = 1 := by rw [hHv]; simp
    have h0 : (H₀ *ᵥ w.ofLp) (Fin.last (d + 1)) = 0 := by
      rw [mulVec_otPopHessian_apply h hX2 hVar π w.ofLp (Fin.last (d + 1))]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hall_u k, hall_c k, hw0]; ring
    linarith
  obtain ⟨k₀, hk₀_var⟩ := hSq
  have hvar0 : Var[fun ω ↦
      (-(π k₀ / (2 * condVarY P Y G k₀)) * w (Fin.last (d + 1))) *
        (Y ω - condMeanY P Y G k₀) ^ 2; P[|G ⁻¹' {k₀}]] = 0 := by
    simpa only [hall_u k₀, hall_c k₀, mul_zero, zero_mul, zero_add] using hVar_cent k₀
  rw [variance_const_mul] at hvar0
  have hcoeff_ne : -(π k₀ / (2 * condVarY P Y G k₀)) * w (Fin.last (d + 1)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hπ k₀).ne'
      (mul_ne_zero two_ne_zero (condVarY_pos_of_var_eps_pos h hX2 hVar k₀).ne'))) hw_last_ne
  linarith [mul_pos (sq_pos_of_ne_zero hcoeff_ne) hk₀_var]

end Papers.arxiv_2403_00140
