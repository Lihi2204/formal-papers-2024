module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.ModelPosterior

import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Section 4.1 Score and Hessian of the Neural Network Posterior

Formalizes `ContDiff ℝ 2` regularity of `neuralNetEval` and `sqLoss` together with the exact
first and second Fréchet derivatives of `-β * ℓ(w)` and `log p(w)` on `interior (S^d_1)^K` in
Section 4.1 of `arXiv:2411.17667` (`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`,
lines 320--349).

## Main declarations

- `Papers.«arxiv-2411.17667».contDiff_neuralNetEval`,
  `Papers.«arxiv-2411.17667».contDiff_sqLoss`.
- `Papers.«arxiv-2411.17667».fderiv_neg_mul_sqLoss_apply`,
  `Papers.«arxiv-2411.17667».fderiv_fderiv_neg_mul_sqLoss_apply`.
- `Papers.«arxiv-2411.17667».fderiv_log_posteriorDensity_eq`,
  `Papers.«arxiv-2411.17667».fderiv_log_posteriorDensity_apply`,
  `Papers.«arxiv-2411.17667».fderiv_fderiv_log_posteriorDensity_eq`,
  `Papers.«arxiv-2411.17667».fderiv_fderiv_log_posteriorDensity_apply`.

## Source correspondence

- Section 4.1 (`eqs. 324--331, 338--339`): posterior log-density derivatives.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-! ### 4. Section 4.1 Score and Hessian of Posterior -/

section ScoreAndHessian

theorem contDiff_neuralNetEval {K d : ℕ} {n : WithTop ℕ∞} (c : Fin K → ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ n ψ) (z : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun w ↦ neuralNetEval c ψ w z) := by
  simp_rw [neuralNetEval_def]
  refine ContDiff.sum fun k _ ↦ contDiff_const.mul (hψ.comp ?_)
  rw [show (fun w ↦ ⟪neuronBlock k w, z⟫) = (innerSL ℝ z).comp (neuronBlock k) from
    funext fun w ↦ real_inner_comm _ _]
  exact ((innerSL ℝ z).comp (neuronBlock k)).contDiff

theorem contDiff_residual {N K d : ℕ} {n : WithTop ℕ∞}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ n ψ) (i : Fin N) :
    ContDiff ℝ n (fun w ↦ residual x y c ψ w i) := by
  simp_rw [residual_def]; exact contDiff_const.sub (contDiff_neuralNetEval c hψ (x i))

theorem contDiff_sqLoss {N K d : ℕ} {n : WithTop ℕ∞}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ n ψ) : ContDiff ℝ n (sqLoss x y c ψ) := by
  rw [show sqLoss x y c ψ = fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin N, residual x y c ψ w i ^ 2 from
    funext (sqLoss_def x y c ψ)]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ (contDiff_residual x y c hψ i).pow 2)

theorem hasFDerivAt_neuralNetEval {K d : ℕ} (c : Fin K → ℝ) {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (w : EuclideanSpace ℝ (Fin K × Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ neuralNetEval c ψ y z) (∑ k : Fin K,
      (c k * deriv ψ ⟪neuronBlock k w, z⟫) • ((innerSL ℝ z).comp (neuronBlock k))) w := by
  have heq : (fun y ↦ neuralNetEval c ψ y z) =
      fun y ↦ ∑ k : Fin K, c k * ψ (((innerSL ℝ z).comp (neuronBlock k)) y) := by
    ext y; simp [neuralNetEval_def, real_inner_comm]
  rw [heq]
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  have hd : HasDerivAt ψ (deriv ψ ⟪neuronBlock k w, z⟫)
      (((innerSL ℝ z).comp (neuronBlock k)) w) := by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    exact (hψ _).hasDerivAt
  refine ((hd.comp_hasFDerivAt w ((innerSL ℝ z).comp (neuronBlock k)).hasFDerivAt).const_mul
    (c k)).congr_fderiv ?_
  ext u; simp [smul_smul]

theorem fderiv_neuralNetEval_apply {K d : ℕ} (c : Fin K → ℝ) {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (w u : EuclideanSpace ℝ (Fin K × Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ neuralNetEval c ψ y z) w u =
      ∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k w, z⟫ * ⟪neuronBlock k u, z⟫ := by
  rw [(hasFDerivAt_neuralNetEval c hψ w z).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_comm z, mul_assoc]

theorem hasFDerivAt_neg_mul_sqLoss {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    HasFDerivAt (fun v ↦ -β * sqLoss x y c ψ v)
      (β • ∑ i : Fin N, residual x y c ψ w i • ∑ k : Fin K,
        (c k * deriv ψ ⟪neuronBlock k w, x i⟫) • ((innerSL ℝ (x i)).comp (neuronBlock k))) w := by
  have heq : (fun v ↦ -β * sqLoss x y c ψ v) =
      fun v ↦ (-β * (1 / 2 : ℝ)) * ∑ i : Fin N, residual x y c ψ v i ^ 2 := by
    ext v; rw [sqLoss_def]; ring
  rw [heq]
  have hsum : HasFDerivAt (fun v ↦ ∑ i : Fin N, residual x y c ψ v i ^ 2)
      (∑ i : Fin N, (-(2 * residual x y c ψ w i)) •
        ∑ k : Fin K, (c k * deriv ψ ⟪neuronBlock k w, x i⟫) •
          ((innerSL ℝ (x i)).comp (neuronBlock k))) w := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hres := (hasFDerivAt_neuralNetEval c hψ w (x i)).const_sub (y i)
    refine (hres.pow 2).congr_fderiv ?_
    ext u
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, smul_neg, neg_smul,
      neg_apply, smul_apply, smul_eq_mul, residual_def]
  refine (hsum.const_mul (-β * (1 / 2 : ℝ))).congr_fderiv ?_
  ext u
  rw [smul_apply, smul_apply, sum_apply, sum_apply, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- First-derivative score formula for `-β * ℓ(w)` (eq. 325). -/
theorem fderiv_neg_mul_sqLoss_apply {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (β : ℝ)
    (w u : EuclideanSpace ℝ (Fin K × Fin d)) :
    fderiv ℝ (fun v ↦ -β * sqLoss x y c ψ v) w u =
      β * ∑ i : Fin N, residual x y c ψ w i *
        ∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫ := by
  rw [(hasFDerivAt_neg_mul_sqLoss x y c hψ β w).fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_comm (x _), mul_assoc]

/-- Second-derivative quadratic form of `-β * ℓ(w)` (eqs. 328--331). -/
theorem fderiv_fderiv_neg_mul_sqLoss_apply {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (β : ℝ)
    (w u : EuclideanSpace ℝ (Fin K × Fin d)) :
    fderiv ℝ (fderiv ℝ (fun v ↦ -β * sqLoss x y c ψ v)) w u u =
      -β * ∑ i : Fin N,
          (∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫) ^ 2 +
        β * ∑ i : Fin N, residual x y c ψ w i *
          ∑ k : Fin K, c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ *
            ⟪neuronBlock k u, x i⟫ ^ 2 := by
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hψ2 : Differentiable ℝ (deriv ψ) := (hψ.deriv' (n := 1)).differentiable one_ne_zero
  have hg_c2 : ContDiff ℝ 2 (fun v ↦ -β * sqLoss x y c ψ v) :=
    contDiff_const.mul (contDiff_sqLoss x y c hψ)
  have hd_left : HasFDerivAt (fun v ↦ fderiv ℝ (fun z ↦ -β * sqLoss x y c ψ z) v u)
      ((fderiv ℝ (fderiv ℝ (fun z ↦ -β * sqLoss x y c ψ z)) w).flip u) w :=
    hg_c2.contDiffAt.hasFDerivAt_fderiv_apply le_rfl u
  have heq : (fun v ↦ fderiv ℝ (fun z ↦ -β * sqLoss x y c ψ z) v u) =
      fun v ↦ β * ∑ i : Fin N, residual x y c ψ v i *
        ∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k v, x i⟫ * ⟪neuronBlock k u, x i⟫ :=
    funext fun v ↦ fderiv_neg_mul_sqLoss_apply x y c hψ1 β v u
  let S₁ (i : Fin N) (v : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
    ∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k v, x i⟫ * ⟪neuronBlock k u, x i⟫
  let L₁ (i : Fin N) : EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ :=
    ∑ k : Fin K, (c k * deriv ψ ⟪neuronBlock k w, x i⟫) • ((innerSL ℝ (x i)).comp (neuronBlock k))
  let L₂ (i : Fin N) : EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ :=
    ∑ k : Fin K, (c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫) •
      ((innerSL ℝ (x i)).comp (neuronBlock k))
  have hS₁ (i : Fin N) : HasFDerivAt (S₁ i) (L₂ i) w := by
    have hS₁_eq : S₁ i = fun v ↦ ∑ k : Fin K, (c k * ⟪neuronBlock k u, x i⟫) *
        deriv ψ (((innerSL ℝ (x i)).comp (neuronBlock k)) v) := by
      ext v; simp only [S₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hS₁_eq]; refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hd : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ (((innerSL ℝ (x i)).comp (neuronBlock k)) w))
        (((innerSL ℝ (x i)).comp (neuronBlock k)) w) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hψ2 _).hasDerivAt
    have hc1 := hd.comp_hasFDerivAt w ((innerSL ℝ (x i)).comp (neuronBlock k)).hasFDerivAt
    refine (hc1.const_mul (c k * ⟪neuronBlock k u, x i⟫)).congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm (x i)]
    ring
  have hres (i : Fin N) : HasFDerivAt (fun v ↦ residual x y c ψ v i) (-L₁ i) w :=
    (hasFDerivAt_neuralNetEval c hψ1 w (x i)).const_sub (y i)
  have hprod : HasFDerivAt (fun v ↦ β * ∑ i : Fin N, residual x y c ψ v i * S₁ i v)
      (β • ∑ i : Fin N, (residual x y c ψ w i • L₂ i + S₁ i w • (-L₁ i))) w :=
    (HasFDerivAt.fun_sum fun i _ ↦ (hres i).mul (hS₁ i)).const_mul β
  rw [heq] at hd_left
  have huniq := congrArg (fun L : EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ ↦ L u)
    (hd_left.unique hprod)
  have hL₁ (i : Fin N) : L₁ i u = S₁ i w := by
    simp [L₁, S₁, real_inner_comm (x i), mul_assoc]
  have hL₂ (i : Fin N) : L₂ i u =
      ∑ k : Fin K, c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫ ^ 2 := by
    simp only [L₂, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_comm (x i)]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hfin : (β • ∑ i : Fin N, (residual x y c ψ w i • L₂ i + S₁ i w • -L₁ i)) u =
      -β * ∑ i : Fin N, S₁ i w ^ 2 + β * ∑ i : Fin N, residual x y c ψ w i *
        ∑ k : Fin K, c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ *
          ⟪neuronBlock k u, x i⟫ ^ 2 := by
    have hsq : (∑ i : Fin N, S₁ i w * -S₁ i w) = -(∑ i : Fin N, S₁ i w ^ 2) := by
      simp_rw [mul_neg, ← sq, Finset.sum_neg_distrib]
    simp only [smul_apply, sum_apply, add_apply, neg_apply, smul_eq_mul, hL₁, hL₂,
      Finset.sum_add_distrib, hsq]
    ring
  simpa only [ContinuousLinearMap.flip_apply] using huniq.trans hfin

/-- Inside `(S^d_1)^K`, `log p(w) = -β * ℓ(w) + B` (eq. 324). -/
theorem log_posteriorDensity_eq_on_productL1Ball {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {w : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ productL1Ball K d) :
    Real.log (posteriorDensity x y c ψ β w) =
      -β * sqLoss x y c ψ w +
        Real.log ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) := by
  have hC : 0 < (volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β :=
    div_pos (inv_pos.mpr (volume_real_pos_productL1Ball K d)) (posteriorNormConst_pos x y c hψ β)
  rw [posteriorDensity_of_mem x y c ψ β hw, Real.log_mul hC.ne' (Real.exp_pos _).ne',
    Real.log_exp, add_comm]

private theorem log_posteriorDensity_eventuallyEq_on_interior {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {w : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ interior (productL1Ball K d)) :
    (Real.log ∘ posteriorDensity x y c ψ β) =ᶠ[𝓝 w]
      fun v ↦ -β * sqLoss x y c ψ v +
        Real.log ((volume.real (productL1Ball K d))⁻¹ / posteriorNormConst x y c ψ β) :=
  Filter.eventually_of_mem (isOpen_interior.mem_nhds hw) fun _ hv ↦
    log_posteriorDensity_eq_on_productL1Ball x y c hψ β (interior_subset hv)

theorem fderiv_log_posteriorDensity_eq {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {w : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ interior (productL1Ball K d)) :
    fderiv ℝ (Real.log ∘ posteriorDensity x y c ψ β) w =
      fderiv ℝ (fun v ↦ -β * sqLoss x y c ψ v) w := by
  rw [(log_posteriorDensity_eventuallyEq_on_interior x y c hψ β hw).fderiv_eq, fderiv_add_const]

theorem fderiv_log_posteriorDensity_apply {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (β : ℝ) {w : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ interior (productL1Ball K d)) (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    fderiv ℝ (Real.log ∘ posteriorDensity x y c ψ β) w u =
      β * ∑ i : Fin N, residual x y c ψ w i *
        ∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫ := by
  rw [fderiv_log_posteriorDensity_eq x y c hψ.continuous β hw,
    fderiv_neg_mul_sqLoss_apply x y c hψ β w u]

theorem fderiv_fderiv_log_posteriorDensity_eq {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {w : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ interior (productL1Ball K d)) :
    fderiv ℝ (fderiv ℝ (Real.log ∘ posteriorDensity x y c ψ β)) w =
      fderiv ℝ (fderiv ℝ (fun v ↦ -β * sqLoss x y c ψ v)) w := by
  have hev : fderiv ℝ (Real.log ∘ posteriorDensity x y c ψ β) =ᶠ[𝓝 w]
      fderiv ℝ (fun v ↦ -β * sqLoss x y c ψ v) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hw) fun _ hv ↦
      fderiv_log_posteriorDensity_eq x y c hψ β hv
  exact hev.fderiv_eq

theorem fderiv_fderiv_log_posteriorDensity_apply {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (β : ℝ) {w : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ interior (productL1Ball K d)) (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    fderiv ℝ (fderiv ℝ (Real.log ∘ posteriorDensity x y c ψ β)) w u u =
      -β * ∑ i : Fin N,
          (∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫) ^ 2 +
        β * ∑ i : Fin N, residual x y c ψ w i *
          ∑ k : Fin K, c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ *
            ⟪neuronBlock k u, x i⟫ ^ 2 := by
  rw [fderiv_fderiv_log_posteriorDensity_eq x y c hψ.continuous β hw,
    fderiv_fderiv_neg_mul_sqLoss_apply x y c hψ β w u]

end ScoreAndHessian

end Papers.arxiv_2411_17667

end
