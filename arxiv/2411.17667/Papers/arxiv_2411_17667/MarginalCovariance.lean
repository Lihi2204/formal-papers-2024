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

public import Papers.arxiv_2411_17667.MarginalScore

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Marginal Hessian Covariance Identity and Variance Criterion (Lemma 3 & Corollary 2)

Formalizes the second-order Fréchet Hessian identity for `log p*(ξ)` and **Corollary 2
(`\label{variance_cor}`, eq. 573)** reducing weak (`≤ 1`) and strict (`< 1`) log-concavity of
`p*(ξ)` on `B` to `ρ * Var_{p*}[⟪u, X w⟫ | ξ]` in Section 4.3 of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 520--587).

## Main declarations

- `Papers.«arxiv-2411.17667».fderiv_fderiv_log_constrainedMarginalDensity_apply` and
  `Papers.«arxiv-2411.17667».fderiv_fderiv_log_constrainedMarginalDensity_single`:
  **Lemma 3 (`eq. 523`)**.
- `Papers.«arxiv-2411.17667».isLogConcaveDensity_constrainedMarginalDensity_of_variance_le` and
  `Papers.«arxiv-2411.17667».strictConcaveOn_log_constrainedMarginalDensity_of_variance_lt`:
  **Corollary 2 (`\label{variance_cor}`, eq. 573)**.

## Source correspondence

- Section 4.3, Lemma 3 (`eq. 523`) and Corollary 2 (`\label{variance_cor}`, eq. 573).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

private noncomputable def innerDualCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ innerSL ℝ x
      map_add' := fun x y ↦ map_add (innerSL ℝ) x y
      map_smul' := fun c x ↦ by
        ext z
        simp only [innerSL_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial,
          RingHom.id_apply, smul_apply, smul_eq_mul] }
    1 fun x ↦ by
      change ‖innerSL ℝ x‖ ≤ 1 * ‖x‖
      rw [one_mul, innerSL_apply_norm]

private lemma innerDualCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : innerDualCLM E x = innerSL ℝ x := rfl

private lemma hasFDerivAt_marginalScore {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ρ : ℝ) (φ : E → ℝ) (D₁ : E → E →L[ℝ] ℝ) (D₂ : E →L[ℝ] (E →L[ℝ] ℝ)) (ξ : E)
    (hφ_ne : φ ξ ≠ 0) (hD1 : HasFDerivAt φ (D₁ ξ) ξ) (hD2 : HasFDerivAt D₁ D₂ ξ) :
    HasFDerivAt (fun ζ ↦ (-ρ) • innerSL ℝ ζ + (φ ζ)⁻¹ • D₁ ζ)
      ((-ρ) • innerDualCLM E +
        ((φ ξ)⁻¹ • D₂ + ((-(φ ξ ^ 2)⁻¹) • D₁ ξ).smulRight (D₁ ξ))) ξ := by
  have hd_quad1 : HasFDerivAt (fun ζ : E ↦ (-ρ) • innerSL ℝ ζ)
      ((-ρ) • innerDualCLM E) ξ :=
    (innerDualCLM E).hasFDerivAt.const_smul (-ρ)
  have hd_inv : HasFDerivAt (fun ζ ↦ (φ ζ)⁻¹) ((-(φ ξ ^ 2)⁻¹) • D₁ ξ) ξ :=
    (hasDerivAt_inv hφ_ne).comp_hasFDerivAt ξ hD1
  have hd_tilt : HasFDerivAt (fun ζ ↦ (φ ζ)⁻¹ • D₁ ζ)
      ((φ ξ)⁻¹ • D₂ + ((-(φ ξ ^ 2)⁻¹) • D₁ ξ).smulRight (D₁ ξ)) ξ :=
    hd_inv.smul hD2
  exact hd_quad1.add hd_tilt

private lemma eventuallyEq_fderiv_log_constrainedMarginalDensity {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ interior (constraintSetB x ρ δ)) :
    let A := dataLinearMap (K := K) x
    let P := continuousPriorMeasure K d
    let h := marginalTiltPot x y c ψ β ρ δ
    let φ : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
      fun ζ ↦ ∫ w, Real.exp (h w + ρ * ⟪ζ, A w⟫) ∂P
    let D₁ : EuclideanSpace ℝ (Fin N × Fin K) →
        EuclideanSpace ℝ (Fin N × Fin K) →L[ℝ] ℝ :=
      fun ζ ↦ ∫ w, (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w) ∂P
    fderiv ℝ (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ) =ᶠ[𝓝 ξ]
      fun ζ ↦ (-ρ) • innerSL ℝ ζ + (φ ζ)⁻¹ • D₁ ζ := by
  filter_upwards [isOpen_interior.mem_nhds hξ] with ζ hζ
  obtain ⟨hφζ_pos, hD1ζ, _, _⟩ :=
    hasFDerivAt_marginalExp_derivs hN hK h₁ x y c hψ β hρ hδ0 hδ1 ζ
  let φ_ext : EuclideanSpace ℝ (Fin N × Fin K) → ℝ := fun η ↦
    -(ρ / 2) * ‖η‖ ^ 2 + marginalCGF x y c ψ β ρ δ η +
      (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
      Real.log (posteriorNormConst x y c ψ β)
  have hevζ : (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ) =ᶠ[𝓝 ζ] φ_ext := by
    filter_upwards [isOpen_interior.mem_nhds hζ] with η hη
    exact log_constrainedMarginalDensity_eq hN hK h₁ x y c hψ β hρ hδ0 hδ1 (interior_subset hη)
  have hquadζ : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin N × Fin K) ↦ -(ρ / 2) * ‖η‖ ^ 2)
      ((-ρ) • innerSL ℝ ζ) ζ := by
    refine (((hasFDerivAt_id ζ).norm_sq).const_mul (-(ρ / 2))).congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      id_eq, innerSL_apply_apply, smul_eq_mul]
    ring
  have hextζ : HasFDerivAt φ_ext ((-ρ) • innerSL ℝ ζ +
      (∫ w, Real.exp (marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ζ, dataLinearMap x w⟫)
        ∂continuousPriorMeasure K d)⁻¹ •
      ∫ w, (ρ * Real.exp (marginalTiltPot x y c ψ β ρ δ w + ρ * ⟪ζ, dataLinearMap x w⟫)) •
        innerSL ℝ (dataLinearMap x w) ∂continuousPriorMeasure K d) ζ := by
    have hphi : φ_ext = fun η ↦
        (-(ρ / 2) * ‖η‖ ^ 2 + marginalCGF x y c ψ β ρ δ η) +
          ((((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
            Real.log (posteriorNormConst x y c ψ β)) := by
      ext η; simp only [φ_ext]; ring
    rw [hphi]
    exact (hquadζ.add (hD1ζ.log hφζ_pos.ne')).add_const _
  exact (hextζ.congr_of_eventuallyEq hevζ).fderiv

/-- **Lemma 3 (`\label{hess_exp}`, eq. 523)**: Bilinear Hessian quadratic form of `log p*(ξ)` on
`interior B`: `D² (log p*)(ξ) u₁ u₂ = -ρ ⟪u₁, u₂⟫ + ρ² cov[⟪u₁, X w⟫, ⟪u₂, X w⟫; p*(· | ξ)]`. -/
theorem fderiv_fderiv_log_constrainedMarginalDensity_apply {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ interior (constraintSetB x ρ δ))
    (u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin K)) :
    fderiv ℝ (fderiv ℝ (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ)) ξ u₁ u₂ =
      -ρ * ⟪u₁, u₂⟫ +
        ρ ^ 2 * cov[fun w ↦ ⟪u₁, dataLinearMap x w⟫, fun w ↦ ⟪u₂, dataLinearMap x w⟫;
          constrainedReverseMeasure x y c ψ β ρ δ ξ] := by
  let A := dataLinearMap (K := K) x
  let P := continuousPriorMeasure K d
  let h := marginalTiltPot x y c ψ β ρ δ
  have := isProbabilityMeasure_continuousPriorMeasure K d
  obtain ⟨hφ_pos, hD1, hD2, h_int1⟩ :=
    hasFDerivAt_marginalExp_derivs hN hK h₁ x y c hψ β hρ hδ0 hδ1 ξ
  have hev_fderiv :=
    eventuallyEq_fderiv_log_constrainedMarginalDensity hN hK h₁ x y c hψ β hρ hδ0 hδ1 hξ
  have hd_score := hasFDerivAt_marginalScore ρ
    (fun ζ ↦ ∫ w, Real.exp (h w + ρ * ⟪ζ, A w⟫) ∂P)
    (fun ζ ↦ ∫ w, (ρ * Real.exp (h w + ρ * ⟪ζ, A w⟫)) • innerSL ℝ (A w) ∂P)
    (∫ w, ((ρ ^ 2 * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w)).smulRight
      (innerSL ℝ (A w)) ∂P)
    ξ hφ_pos.ne' hD1 hD2
  have hd_tot := hd_score.congr_of_eventuallyEq hev_fderiv
  rw [hd_tot.fderiv]
  have hD2_eval := fderiv_marginalExp_D2_apply hN hK h₁ x y c hψ β hρ hδ0 hδ1 ξ u₁ u₂
  have hD1_eval (v : EuclideanSpace ℝ (Fin N × Fin K)) :
      (∫ w, (ρ * Real.exp (h w + ρ * ⟪ξ, A w⟫)) • innerSL ℝ (A w) ∂P) v =
        ρ * ∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) * ⟪v, A w⟫ ∂P := by
    rw [ContinuousLinearMap.integral_apply h_int1 v, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [h, A, P]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    conv_lhs => rhs; rw [real_inner_comm]
    ring
  have hrev_eq := constrainedReverseMeasure_eq_tilted_marginal x y c hψ β ρ δ ξ
  have h_ae_rev : ∀ᵐ w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ, w ∈ productL1Ball K d := by
    rw [hrev_eq]
    exact (tilted_absolutelyContinuous P _).ae_le
      (ae_mem_productL1Ball_continuousPriorMeasure K d)
  have hprob_rev := isProbabilityMeasure_constrainedReverseMeasure hN hK h₁ x y c hψ β hρ hδ0 hδ1 ξ
  obtain ⟨M_A, hM_A⟩ :=
    (isCompact_productL1Ball K d).exists_bound_of_continuousOn A.continuous.continuousOn
  have hmem2 (v : EuclideanSpace ℝ (Fin N × Fin K)) :
      MemLp (fun w ↦ ⟪v, A w⟫) 2 (constrainedReverseMeasure x y c ψ β ρ δ ξ) :=
    MemLp.of_bound (((innerSL ℝ v).continuous.comp A.continuous).aestronglyMeasurable)
      (‖v‖ * M_A) (h_ae_rev.mono fun w hw ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hM_A w hw) (norm_nonneg _)))
  rw [covariance_eq_sub (hmem2 u₁) (hmem2 u₂), hrev_eq, integral_tilted, integral_tilted,
    integral_tilted]
  set Zφ : ℝ := ∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) ∂P
  set I₁ : ℝ := ∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) * ⟪u₁, A w⟫ ∂P
  set I₂ : ℝ := ∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) * ⟪u₂, A w⟫ ∂P
  set I₁₂ : ℝ := ∫ w, Real.exp (h w + ρ * ⟪ξ, A w⟫) * ⟪u₁, A w⟫ * ⟪u₂, A w⟫ ∂P
  have hmul_int : (∫ w, (Real.exp (h w + ρ * ⟪ξ, A w⟫) / Zφ) * (⟪u₁, A w⟫ * ⟪u₂, A w⟫) ∂P) =
      Zφ⁻¹ * I₁₂ := by
    dsimp only [I₁₂]; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp only; ring)
  have hlin_int1 : (∫ w, (Real.exp (h w + ρ * ⟪ξ, A w⟫) / Zφ) * ⟪u₁, A w⟫ ∂P) = Zφ⁻¹ * I₁ := by
    dsimp only [I₁]; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp only; ring)
  have hlin_int2 : (∫ w, (Real.exp (h w + ρ * ⟪ξ, A w⟫) / Zφ) * ⟪u₂, A w⟫ ∂P) = Zφ⁻¹ * I₂ := by
    dsimp only [I₂]; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp only; ring)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerDualCLM_apply,
    innerSL_apply_apply, smul_eq_mul, Pi.mul_apply, hD1_eval u₁, hD1_eval u₂]
  dsimp only [h, A, P] at hmul_int hlin_int1 hlin_int2 ⊢
  rw [hD2_eval, hmul_int, hlin_int1, hlin_int2]
  dsimp only [I₁, I₂, I₁₂, h, A, P]
  ring

/-- **Lemma 3 (`eqs. 513--514`)**: Coordinate Hessian entry
`∂_{ξ_{i₁,k₁}, ξ_{i₂,k₂}} log p*(ξ) = -ρ 1{(i₁,k₁)=(i₂,k₂)} +`
`ρ² Cov_{p*}[w_{k₁}·x_{i₁}, w_{k₂}·x_{i₂} | ξ]` for `ξ ∈ interior B`. -/
theorem fderiv_fderiv_log_constrainedMarginalDensity_single {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ interior (constraintSetB x ρ δ))
    (p₁ p₂ : Fin N × Fin K) :
    fderiv ℝ (fderiv ℝ (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ)) ξ
        (EuclideanSpace.single p₁ 1) (EuclideanSpace.single p₂ 1) =
      (if p₁ = p₂ then -ρ else 0) +
        ρ ^ 2 * cov[fun w ↦ ⟪neuronBlock p₁.2 w, x p₁.1⟫,
          fun w ↦ ⟪neuronBlock p₂.2 w, x p₂.1⟫;
          constrainedReverseMeasure x y c ψ β ρ δ ξ] := by
  rw [fderiv_fderiv_log_constrainedMarginalDensity_apply hN hK h₁ x y c hψ β hρ hδ0 hδ1 hξ]
  have h12 : ⟪EuclideanSpace.single p₁ (1 : ℝ), EuclideanSpace.single p₂ (1 : ℝ)⟫ =
      if p₁ = p₂ then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      PiLp.single_apply]
  have ha1 : (fun w ↦ ⟪EuclideanSpace.single p₁ (1 : ℝ), dataLinearMap x w⟫) =
      fun w ↦ ⟪neuronBlock p₁.2 w, x p₁.1⟫ := by
    ext w
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      dataLinearMap_apply]
  have ha2 : (fun w ↦ ⟪EuclideanSpace.single p₂ (1 : ℝ), dataLinearMap x w⟫) =
      fun w ↦ ⟪neuronBlock p₂.2 w, x p₂.1⟫ := by
    ext w
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      dataLinearMap_apply]
  rw [h12, ha1, ha2]
  split_ifs <;> ring

/-- **Corollary 2 (`\label{variance_cor}`, eq. 573)**: If `ρ * Var_{p*}[⟪u, X w⟫ | ξ] ≤ 1` for
every unit vector `u ∈ ℝ^{NK}` and `ξ ∈ interior B`, then `p*(ξ)` is log-concave on `B` (and
strictly log-concave on `interior B` when the inequality is strict). -/
theorem isLogConcaveDensity_constrainedMarginalDensity_of_variance_le {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hvar : ∀ ξ ∈ interior (constraintSetB x ρ δ),
      ∀ u : EuclideanSpace ℝ (Fin N × Fin K), ‖u‖ = 1 →
        ρ * variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
          (constrainedReverseMeasure x y c ψ β ρ δ ξ) ≤ 1) :
    IsLogConcaveDensity (constrainedMarginalDensity x y c ψ β ρ δ) := by
  let B := constraintSetB (K := K) x ρ δ
  have hB_conv : Convex ℝ B := convex_constraintSetB x ρ δ
  have hm_pos {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ B) :
      0 < constrainedMarginalDensity x y c ψ β ρ δ ξ :=
    constrainedMarginalDensity_pos hN hK h₁ x y c hψ β hρ hδ0 hδ1 hξ
  have hm_zero {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∉ B) :
      constrainedMarginalDensity x y c ψ β ρ δ ξ = 0 :=
    constrainedMarginalDensity_eq_zero_of_notMem x y c ψ β ρ δ hξ
  have hm_cont_B : ContinuousOn (constrainedMarginalDensity x y c ψ β ρ δ) B :=
    continuousOn_constrainedMarginalDensity hN hK h₁ x y c hψ β hρ hδ0 hδ1
  have hprob_dens : InformationTheory.IsProbabilityDensity
      (constrainedMarginalDensity x y c ψ β ρ δ) :=
    isProbabilityDensity_constrainedMarginalDensity hN hK h₁ x y c hψ β hρ hδ0 hδ1
  rw [isLogConcaveDensity_iff_concaveOn_log]
  have hsupp : Function.support (constrainedMarginalDensity x y c ψ β ρ δ) = B := by
    ext ξ
    rw [Function.mem_support]
    by_cases hξ : ξ ∈ B
    · simp [hξ, (hm_pos hξ).ne']
    · simp [hξ, hm_zero hξ]
  refine ⟨hprob_dens, hsupp ▸ hB_conv, ?_⟩
  rw [hsupp]
  have hlog_cont : ContinuousOn (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ) B :=
    ContinuousOn.comp Real.continuousOn_log hm_cont_B fun ξ hξ ↦ (hm_pos hξ).ne'
  have hlog_int_conc : ConcaveOn ℝ (interior B)
      (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ) := by
    refine ⟨hB_conv.interior, fun ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab ↦ ?_⟩
    rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
    rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    let v := ξ₂ - ξ₁
    let γ : ℝ → EuclideanSpace ℝ (Fin N × Fin K) := fun t ↦ ξ₁ + t • v
    have hγ_eq (t : ℝ) : γ t = (1 - t) • ξ₁ + t • ξ₂ := by dsimp [γ, v]; module
    have hγ_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ interior B := by
      rw [hγ_eq]; exact hB_conv.interior hξ₁ hξ₂ (by linarith [ht.2]) ht.1 (by ring)
    let φ_line : ℝ → ℝ := fun t ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (γ t))
    have hφ_d2_nonpos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : deriv (deriv φ_line) t ≤ 0 := by
      have hshift (s : ℝ) : γ (t + s) = γ t + s • v := by dsimp [γ]; module
      have hshift_fn : (fun s : ℝ ↦ φ_line (t + s)) =
          fun s ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (γ t + s • v)) :=
        funext fun s ↦ by simp [φ_line, hshift s]
      have hd1_shift : deriv (fun s : ℝ ↦ φ_line (t + s)) =
          fun s ↦ deriv φ_line (t + s) := by
        ext s; exact deriv_comp_const_add φ_line t s
      have hd2_shift : deriv (deriv φ_line) t =
          deriv (deriv (fun s : ℝ ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (γ t +
            s • v)))) 0 := by
        rw [← hshift_fn, hd1_shift]
        simpa using (deriv_comp_const_add (deriv φ_line) t 0).symm
      rw [hd2_shift, (deriv2_log_constrainedMarginalDensity_line hN hK h₁ x y c hψ β hρ hδ0 hδ1
        (hγ_mem (Set.Ioo_subset_Icc_self ht)) v).2.2.2]
      rcases eq_or_ne ‖v‖ 0 with hv0 | hv_ne
      · have hv_zero : v = 0 := norm_eq_zero.mp hv0
        rw [hv_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
        simp only [inner_zero_left]
        rw [show (fun _ : EuclideanSpace ℝ (Fin K × Fin d) ↦ (0 : ℝ)) = 0 from rfl,
          variance_zero, mul_zero]
      · let u₀ : EuclideanSpace ℝ (Fin N × Fin K) := (‖v‖)⁻¹ • v
        have hu₀_norm : ‖u₀‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ hv_ne]
        have hv_eq : v = ‖v‖ • u₀ := by
          dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ hv_ne, one_smul]
        have hvar_scale : variance (fun w ↦ ⟪v, dataLinearMap x w⟫)
            (constrainedReverseMeasure x y c ψ β ρ δ (γ t)) =
            ‖v‖ ^ 2 * variance (fun w ↦ ⟪u₀, dataLinearMap x w⟫)
              (constrainedReverseMeasure x y c ψ β ρ δ (γ t)) := by
          have hfn : (fun w ↦ ⟪v, dataLinearMap x w⟫) =
              fun w ↦ ‖v‖ * ⟪u₀, dataLinearMap x w⟫ := by
            ext w
            calc ⟪v, dataLinearMap x w⟫ = ⟪‖v‖ • u₀, dataLinearMap x w⟫ := by
                  conv_lhs => rw [hv_eq]
              _ = ‖v‖ * ⟪u₀, dataLinearMap x w⟫ := by
                rw [inner_smul_left, starRingEnd_apply, star_trivial]
          rw [hfn, variance_const_mul]
        rw [hvar_scale]
        have hv_bound := hvar (γ t) (hγ_mem (Set.Ioo_subset_Icc_self ht)) u₀ hu₀_norm
        linarith [mul_le_mul_of_nonneg_left hv_bound (mul_nonneg hρ.le (sq_nonneg ‖v‖))]
    have hcont_line : ContinuousOn φ_line (Set.Icc 0 1) :=
      hlog_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun t ht ↦ interior_subset (hγ_mem ht)
    have hdiff1_line : DifferentiableOn ℝ φ_line (Set.Ioo 0 1) := by
      intro t ht
      have hshift_fn : (fun s : ℝ ↦ φ_line (t + s)) =
          fun s ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (γ t + s • v)) :=
        funext fun s ↦ by simp [φ_line, show γ (t + s) = γ t + s • v by dsimp [γ]; module]
      have hd_shift : DifferentiableAt ℝ (fun s : ℝ ↦ φ_line (t + s)) (t - t) := by
        rw [sub_self, hshift_fn]
        exact (deriv2_log_constrainedMarginalDensity_line hN hK h₁ x y c hψ β hρ hδ0 hδ1
          (hγ_mem (Set.Ioo_subset_Icc_self ht)) v).1
      exact ((DifferentiableAt.comp (f := fun s : ℝ ↦ s - t) t hd_shift
        ((hasDerivAt_id' t).sub_const t).differentiableAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp)).differentiableWithinAt
    have hdiff2_line : DifferentiableOn ℝ (deriv φ_line) (Set.Ioo 0 1) := by
      intro t ht
      have hshift_fn : (fun s : ℝ ↦ φ_line (t + s)) =
          fun s ↦ Real.log (constrainedMarginalDensity x y c ψ β ρ δ (γ t + s • v)) :=
        funext fun s ↦ by simp [φ_line, show γ (t + s) = γ t + s • v by dsimp [γ]; module]
      have hd1_shift : deriv (fun s : ℝ ↦ φ_line (t + s)) = fun s ↦ deriv φ_line (t + s) :=
        funext fun s ↦ deriv_comp_const_add φ_line t s
      have hd2_shift : DifferentiableAt ℝ (fun s : ℝ ↦ deriv φ_line (t + s)) (t - t) := by
        rw [sub_self, ← hd1_shift, hshift_fn]
        exact (deriv2_log_constrainedMarginalDensity_line hN hK h₁ x y c hψ β hρ hδ0 hδ1
          (hγ_mem (Set.Ioo_subset_Icc_self ht)) v).2.1
      exact ((DifferentiableAt.comp (f := fun s : ℝ ↦ s - t) t hd2_shift
        ((hasDerivAt_id' t).sub_const t).differentiableAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp)).differentiableWithinAt
    have hconc_line : ConcaveOn ℝ (Set.Icc 0 1) φ_line :=
      concaveOn_of_deriv2_nonpos (convex_Icc 0 1) hcont_line
        (by simpa [interior_Icc] using hdiff1_line)
        (by simpa [interior_Icc] using hdiff2_line)
        (by simpa [interior_Icc] using fun t ht ↦ hφ_d2_nonpos ht)
    have hconc_eval := hconc_line.2 (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) (by linarith) hb (by ring)
    have hγ0 : γ 0 = ξ₁ := by dsimp [γ]; simp
    have hγ1 : γ 1 = ξ₂ := by dsimp [γ, v]; simp
    have harg : a • (0 : ℝ) + (1 - a) • (1 : ℝ) = 1 - a := by simp
    have hγb : γ (a • (0 : ℝ) + (1 - a) • (1 : ℝ)) = a • ξ₁ + (1 - a) • ξ₂ := by
      rw [harg, hγ_eq]; simp
    simpa only [φ_line, hγ0, hγ1, hγb, Function.comp_apply] using hconc_eval
  exact concaveOn_of_interior hB_conv ⟨0, zero_mem_interior_constraintSetB hN hK h₁ x hρ hδ0 hδ1.le⟩
    hlog_cont hlog_int_conc

/-- **Corollary 2 (strict case, `\label{variance_cor}`, eq. 573 & line 708)**: If
`ρ * Var_{p*}[⟪u, X w⟫ | ξ] < 1` for every unit vector `u ∈ ℝ^{NK}` and `ξ ∈ interior B` (or all
`ξ ∈ B`), then `log ∘ p*(ξ)` is strictly concave on `interior B` (and on all of `B` when the
strict inequality holds on all of `B`). -/
theorem strictConcaveOn_log_constrainedMarginalDensity_of_variance_lt {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hvar : ∀ ξ ∈ constraintSetB x ρ δ,
      ∀ u : EuclideanSpace ℝ (Fin N × Fin K), ‖u‖ = 1 →
        ρ * variance (fun w ↦ ⟪u, dataLinearMap x w⟫)
          (constrainedReverseMeasure x y c ψ β ρ δ ξ) < 1) :
    StrictConcaveOn ℝ (constraintSetB x ρ δ)
      (Real.log ∘ constrainedMarginalDensity x y c ψ β ρ δ) := by
  let B := constraintSetB (K := K) x ρ δ
  have hB_conv : Convex ℝ B := convex_constraintSetB x ρ δ
  let φ_ext : EuclideanSpace ℝ (Fin N × Fin K) → ℝ := fun ξ ↦
    -(ρ / 2) * ‖ξ‖ ^ 2 + marginalCGF x y c ψ β ρ δ ξ +
      (((N * K : ℕ) : ℝ) / 2) * Real.log (ρ / (2 * π)) -
      Real.log (posteriorNormConst x y c ψ β)
  have hlog_eq_ext : ∀ ξ ∈ B,
      Real.log (constrainedMarginalDensity x y c ψ β ρ δ ξ) = φ_ext ξ :=
    fun ξ hξ ↦ log_constrainedMarginalDensity_eq hN hK h₁ x y c hψ β hρ hδ0 hδ1 hξ
  refine ⟨hB_conv, fun ξ₁ hξ₁ ξ₂ hξ₂ hne a b ha hb hab ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin N × Fin K) := ξ₂ - ξ₁
  let γ : ℝ → EuclideanSpace ℝ (Fin N × Fin K) := fun t ↦ ξ₁ + t • v
  have hγ_eq (t : ℝ) : γ t = (1 - t) • ξ₁ + t • ξ₂ := by dsimp [γ, v]; module
  have hγ_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ B := by
    rw [hγ_eq]; exact hB_conv hξ₁ hξ₂ (by linarith [ht.2]) ht.1 (by ring)
  let φ_line : ℝ → ℝ := fun t ↦ φ_ext (γ t)
  have hφ_line_eq : ∀ t : ℝ, φ_line t = φ_ext (ξ₁ + t • v) := fun t ↦ rfl
  have hcont_line : ContinuousOn φ_line (Set.Icc 0 1) := by
    intro t _
    have hshift : (fun s : ℝ ↦ φ_line (t + s)) = fun s ↦ φ_ext (γ t + s • v) := by
      ext s; dsimp only [φ_line, γ]; rw [add_smul, add_assoc]
    have hd0 : DifferentiableAt ℝ (fun s : ℝ ↦ φ_ext (γ t + s • v)) 0 :=
      (deriv2_marginalExt_line hN hK h₁ x y c hψ β hρ hδ0 hδ1 (γ t) v).1
    have hdt : ContinuousAt φ_line t := by
      have hd_t : DifferentiableAt ℝ φ_line t := by
        rw [← hshift] at hd0
        have hd0' : DifferentiableAt ℝ (fun s : ℝ ↦ φ_line (t + s)) (t - t) := by
          simpa only [sub_self] using hd0
        have hsub : DifferentiableAt ℝ (fun s : ℝ ↦ s - t) t :=
          ((hasDerivAt_id' t).sub_const t).differentiableAt
        exact (DifferentiableAt.comp (f := fun s : ℝ ↦ s - t) t hd0'
          hsub).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)
      exact hd_t.continuousAt
    exact hdt.continuousWithinAt
  have hφ_d2_neg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : deriv (deriv φ_line) t < 0 := by
    have hshift (s : ℝ) : γ (t + s) = γ t + s • v := by dsimp [γ]; module
    have hshift_fn : (fun s : ℝ ↦ φ_line (t + s)) = fun s ↦ φ_ext (γ t + s • v) :=
      funext fun s ↦ by simp [φ_line, hshift s]
    have hd1_shift : deriv (fun s : ℝ ↦ φ_line (t + s)) = fun s ↦ deriv φ_line (t + s) := by
      ext s; exact deriv_comp_const_add φ_line t s
    have hd2_shift : deriv (deriv φ_line) t =
        deriv (deriv (fun s : ℝ ↦ φ_ext (γ t + s • v))) 0 := by
      rw [← hshift_fn, hd1_shift]
      simpa using (deriv_comp_const_add (deriv φ_line) t 0).symm
    rw [hd2_shift, (deriv2_marginalExt_line hN hK h₁ x y c hψ β hρ hδ0 hδ1 (γ t) v).2.2.2]
    have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
    let u₀ : EuclideanSpace ℝ (Fin N × Fin K) := (‖v‖)⁻¹ • v
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hv_ne]
    have hv_eq : v = ‖v‖ • u₀ := by
      dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ hv_ne, one_smul]
    have hvar_scale : variance (fun w ↦ ⟪v, dataLinearMap x w⟫)
        (constrainedReverseMeasure x y c ψ β ρ δ (γ t)) =
        ‖v‖ ^ 2 * variance (fun w ↦ ⟪u₀, dataLinearMap x w⟫)
          (constrainedReverseMeasure x y c ψ β ρ δ (γ t)) := by
      have hfn : (fun w ↦ ⟪v, dataLinearMap x w⟫) = fun w ↦ ‖v‖ * ⟪u₀, dataLinearMap x w⟫ := by
        ext w
        calc ⟪v, dataLinearMap x w⟫ = ⟪‖v‖ • u₀, dataLinearMap x w⟫ := by conv_lhs => rw [hv_eq]
          _ = ‖v‖ * ⟪u₀, dataLinearMap x w⟫ := by
            rw [inner_smul_left, starRingEnd_apply, star_trivial]
      rw [hfn, variance_const_mul]
    rw [hvar_scale]
    have hv_bound := hvar (γ t) (hγ_mem ht) u₀ hu₀_norm
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnorm_pos
    have hprod : ρ * ‖v‖ ^ 2 *
        (ρ * variance (fun w ↦ ⟪u₀, dataLinearMap x w⟫)
          (constrainedReverseMeasure x y c ψ β ρ δ (γ t))) < ρ * ‖v‖ ^ 2 * 1 :=
      mul_lt_mul_of_pos_left hv_bound (mul_pos hρ hsq_pos)
    linarith
  have hconc_line : StrictConcaveOn ℝ (Set.Icc 0 1) φ_line := by
    refine strictConcaveOn_of_deriv2_neg' (convex_Icc 0 1) hcont_line fun t ht ↦ ?_
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
      hφ_d2_neg ht
  have hconc_eval := hconc_line.2 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) (by norm_num) ha hb hab
  simp only [smul_eq_mul] at hconc_eval
  have hγ0 : γ 0 = ξ₁ := by dsimp [γ]; simp
  have hγ1 : γ 1 = ξ₂ := by dsimp [γ, v]; simp
  have hγb : γ (a * 0 + b * 1) = a • ξ₁ + b • ξ₂ := by
    rw [mul_zero, mul_one, zero_add, hγ_eq b, show 1 - b = a by linarith]
  simp only [Function.comp_apply, hlog_eq_ext ξ₁ hξ₁, hlog_eq_ext ξ₂ hξ₂,
    hlog_eq_ext (a • ξ₁ + b • ξ₂) (hB_conv hξ₁ hξ₂ ha.le hb.le hab)]
  simpa only [φ_line, hγ0, hγ1, hγb, smul_eq_mul] using hconc_eval

end Papers.arxiv_2411_17667

end
