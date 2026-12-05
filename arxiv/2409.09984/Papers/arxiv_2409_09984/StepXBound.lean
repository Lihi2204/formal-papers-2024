module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hinata Harada, Hideaki Iiduka, "Convergence
   of Sharpness-Aware Minimization Algorithms using Increasing Batch Size and Decaying Learning
   Rate", arXiv:2409.09984 (v3), https://arxiv.org/abs/2409.09984v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09984.Defs
public import Papers.arxiv_2409_09984.StepRefutations

import Papers.arxiv_2409_09984.NoiseBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Descent Term Bound `X_t` (`prop:x_t`) and Joint Feasibility Condition (`eq:joint`)

Formalization of Proposition B.2 and the Appendix C.2 joint feasibility
condition from `arXiv:2409.09984v3` under the without-replacement mini-batch
assumption `IsWithoutReplacementAssumption` and uniform gradient bounds `G, Gperp > 0`.

## Main declarations

- `prop_xt`: establishes a batch-uniform constant `B > 0` such that for all `t : ℕ`, the
  iterate-conditioned mini-batch variance satisfies `σ_t² ≤ σ² / b_t` and
  `𝔼[X_t] ≤ -𝔼[‖∇ f̂_{S,ρ}^{SAM}(x_t)‖²] + G √(4ρ²(b_t⁻² + n⁻²)(∑ L_i)² + 2σ_t²) +
  (G + |α| Gperp)(ρ B σ / (n √b_t)) ∑ L_i`.
- `eta2_endpoints_pos`: positivity of both endpoints of the learning-rate interval `(\ref{eta_2})`
  when the standing parameters are positive.
- `eta2_interval_nonempty_iff`: algebraic equivalence between nonemptiness of the learning-rate
  interval `(\ref{eta_2})` and the joint condition `(\ref{eq:joint})` on `ε` and `ρ`.

## Source correspondence

- `acml26_submission_template.tex:1195-1335` (`Proposition B.2`): `prop_xt`,
  decomposed into `‖∇ f̂_{S,ρ}^{SAM}(x_t) - ∇ f̂_{S_t,ρ}^{SAM}(x_t)‖` (bounded in `L²` by
  `hatOmega_L2_bound_step`) and the residual term handled across `ρ = 0`, `∑ L_i = 0`, `σ = 0`,
  and `0 < ρ, ∑ L_i, σ`.
- `acml26_submission_template.tex:2046-2054` (`Appendix C.2`):
  `eta2_endpoints_pos`, `eta2_interval_nonempty_iff`.
-/

public section

namespace Papers.arxiv_2409_09984

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

section PropXT

private theorem sq_integral_le_integral_sq_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → ℝ}
    (hφ : Integrable φ P) (hφ2 : Integrable (fun ω ↦ φ ω ^ 2) P) :
    (∫ ω, φ ω ∂P) ^ 2 ≤ ∫ ω, φ ω ^ 2 ∂P := by
  set m := ∫ ω, φ ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (φ ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  simp_rw [show ∀ ω, (φ ω - m) ^ 2 = (φ ω ^ 2 - 2 * m * φ ω) + m ^ 2
    from fun ω ↦ by ring] at hnonneg
  have h1 : Integrable (fun ω ↦ φ ω ^ 2 - 2 * m * φ ω) P := hφ2.sub (hφ.const_mul (2 * m))
  rw [integral_add h1 (integrable_const (m ^ 2)), integral_sub hφ2 (hφ.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ ω, φ ω ^ 2 ∂P) - 2 * m * m + m ^ 2 at hnonneg
  linarith

private theorem integrable_of_gsam_step {n d : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ → ℕ)
    {ξ : (t : ℕ) → Ω → Fin (b t) → Fin n} (hξ : ∀ t i, Measurable (fun ω ↦ ξ t ω i))
    (η : ℕ → ℝ) (α : ℝ) (t : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → (Fin (b t) → Fin n) → E) :
    Integrable (fun ω ↦ F (gsamIterate f ρ u x₀ b ξ η α t ω) (ξ t ω)) P := by
  have hmeas_full : Measurable (fun ω (s : Fin (t + 1)) ↦ ξ s.1 ω) :=
    Measurable.of_eval fun s : Fin (t + 1) ↦ Measurable.of_eval fun i ↦ hξ s.1 i
  let G : ((s : Fin (t + 1)) → Fin (b s.1) → Fin n) → E := fun hist ↦
    let xt := gsamIterateDet f ρ u x₀ b η α t (fun s ↦ hist ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
    F xt (hist ⟨t, Nat.lt_succ_self t⟩)
  have hdet : (fun ω ↦ F (gsamIterate f ρ u x₀ b ξ η α t ω) (ξ t ω)) =
      fun ω ↦ G (fun s : Fin (t + 1) ↦ ξ s.1 ω) := by
    ext ω
    dsimp [G]
    rw [gsamIterate_eq_det]
  rw [hdet]
  exact integrable_of_finite_factor hmeas_full G

private def stepXTHatOmega {n d : ℕ} {Ω : Type*}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ → ℕ)
    (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n) (η : ℕ → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  let xt := gsamIterate f ρ u x₀ b ξ η α t ω
  ‖approxSamGrad (empiricalLoss f) ρ u xt -
    approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u xt‖

private def stepXTResidual {n d : ℕ} {Ω : Type*}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ → ℕ)
    (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n) (η : ℕ → ℝ) (α G : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  let xt := gsamIterate f ρ u x₀ b ξ η α t ω
  let epsSt := hatEpsilon (miniBatchGrad f (ξ t ω) xt) ρ u
  let gS := gradient (empiricalLoss f) (xt + epsSt)
  let gradSamS := approxSamGrad (empiricalLoss f) ρ u xt
  let gradSamMb := approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u xt
  let orth := orthGrad (miniBatchGrad f (ξ t ω) xt) gradSamMb
  G * ‖gS - gradSamS‖ + α * ⟪gS, orth⟫

private theorem stepXT_pointwise_le {n d : ℕ} {Ω : Type*}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u x₀ : EuclideanSpace ℝ (Fin d)) (b : ℕ → ℕ)
    (ξ : (t : ℕ) → Ω → Fin (b t) → Fin n) (η : ℕ → ℝ) (α G : ℝ) (t : ℕ) (ω : Ω)
    (hGradMb : ‖approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u
      (gsamIterate f ρ u x₀ b ξ η α t ω)‖ ≤ G)
    (hGradS : ‖approxSamGrad (empiricalLoss f) ρ u
      (gsamIterate f ρ u x₀ b ξ η α t ω)‖ ≤ G) :
    stepXT f ρ u α ξ (gsamIterate f ρ u x₀ b ξ η α) t ω ≤
      -‖approxSamGrad (empiricalLoss f) ρ u (gsamIterate f ρ u x₀ b ξ η α t ω)‖ ^ 2 +
        G * stepXTHatOmega f ρ u x₀ b ξ η α t ω +
        stepXTResidual f ρ u x₀ b ξ η α G t ω := by
  set xt := gsamIterate f ρ u x₀ b ξ η α t ω
  set epsSt := hatEpsilon (miniBatchGrad f (ξ t ω) xt) ρ u
  set gS := gradient (empiricalLoss f) (xt + epsSt)
  set gradSamS := approxSamGrad (empiricalLoss f) ρ u xt
  set gradSamMb := approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u xt
  set orth := orthGrad (miniBatchGrad f (ξ t ω) xt) gradSamMb
  have hstep : stepXT f ρ u α ξ (gsamIterate f ρ u x₀ b ξ η α) t ω =
      -⟪gS, gradSamMb⟫ + α * ⟪gS, orth⟫ := by
    rw [stepXT_def, gsamDirection_def]
    change ⟪gS, -(gradSamMb - α • orth)⟫ = _
    rw [inner_neg_right, inner_sub_right, real_inner_smul_right]
    ring
  have hsplit : -⟪gS, gradSamMb⟫ =
      -‖gradSamS‖ ^ 2 + ⟪gradSamS, gradSamS - gradSamMb⟫ + ⟪-(gS - gradSamS), gradSamMb⟫ := by
    have h1 : ⟪gS, gradSamMb⟫ = ⟪gradSamS, gradSamMb⟫ + ⟪gS - gradSamS, gradSamMb⟫ := by
      rw [← inner_add_left, add_sub_cancel]
    have h2 : ⟪gradSamS, gradSamMb⟫ = ‖gradSamS‖ ^ 2 - ⟪gradSamS, gradSamS - gradSamMb⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_right, sub_sub_cancel]
    rw [h1, h2, inner_neg_left]; ring
  have h1 : ⟪gradSamS, gradSamS - gradSamMb⟫ ≤ G * ‖gradSamS - gradSamMb‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hGradS (norm_nonneg _))
  have h2 : ⟪-(gS - gradSamS), gradSamMb⟫ ≤ G * ‖gS - gradSamS‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right hGradMb (norm_nonneg (gS - gradSamS))
  rw [hstep, hsplit]
  dsimp [stepXTHatOmega, stepXTResidual]
  linarith

private theorem integral_residual_eq_zero_of_rho_zero {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin n → ℝ} {σ : ℝ}
    {ζ : Ω → Fin n} {b : ℕ → ℕ} {ξ : (t : ℕ) → Ω → Fin (b t) → Fin n}
    (h : IsWithoutReplacementAssumption P f L σ ζ b ξ) {ρ : ℝ}
    (hρ0 : ρ = 0) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ closedBall 0 ρ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α G : ℝ) (t : ℕ) :
    ∫ ω, stepXTResidual f ρ u x₀ b ξ η α G t ω ∂P = 0 := by
  subst hρ0
  have hu0 : u = 0 := by simpa [mem_closedBall_zero_iff] using hu
  subst hu0
  obtain ⟨_, hSmooth, _, _, _, _, hb, _⟩ :=
    (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have hSmooth' := (isSmoothLossFamily_iff f L).mp hSmooth
  have hb_pos : 0 < b t := (hb t).1
  have hLip := fun i ↦ (hSmooth' i).2
  have hfn : (fun ω ↦ stepXTResidual f 0 0 x₀ b ξ η α G t ω) = fun _ ↦ (0 : ℝ) := by
    ext ω
    dsimp [stepXTResidual]
    have hgrad_mb := gradient_miniBatchLoss hb_pos f L hLip (ξ t ω)
      (gsamIterate f 0 0 x₀ b ξ η α t ω)
    simp [approxSamGrad_zero_radius, hgrad_mb]
  rw [hfn, integral_zero]

private theorem integral_residual_eq_zero_of_sum_L_zero {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin n → ℝ} {σ : ℝ}
    {ζ : Ω → Fin n} {b : ℕ → ℕ} {ξ : (t : ℕ) → Ω → Fin (b t) → Fin n}
    (h : IsWithoutReplacementAssumption P f L σ ζ b ξ)
    (hL0 : ∑ i : Fin n, L i = 0) (ρ : ℝ) (u x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (α G : ℝ) (t : ℕ) :
    ∫ ω, stepXTResidual f ρ u x₀ b ξ η α G t ω ∂P = 0 := by
  obtain ⟨hn, hSmooth, _, _, _, _, hb, _⟩ :=
    (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have hSmooth' := (isSmoothLossFamily_iff f L).mp hSmooth
  have hb_pos : 0 < b t := (hb t).1
  have hLip := fun i ↦ (hSmooth' i).2
  have hL_each : ∀ i : Fin n, L i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hLip j).nonneg).mp hL0 i (Finset.mem_univ i)
  have hempL := hasLipschitzGrad_empiricalLoss hn f L hLip
  have hemp_const : ∀ y z, gradient (empiricalLoss f) y = gradient (empiricalLoss f) z := by
    intro y z
    have hle := hempL.lipschitz y z
    rw [hL0, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  have hfn : (fun ω ↦ stepXTResidual f ρ u x₀ b ξ η α G t ω) = fun _ ↦ (0 : ℝ) := by
    ext ω
    dsimp [stepXTResidual]
    set xt := gsamIterate f ρ u x₀ b ξ η α t ω
    have hmbL := hasLipschitzGrad_miniBatchLoss hb_pos f L hLip (ξ t ω)
    have hmb_sum0 : ∑ i : Fin (b t), L (ξ t ω i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hL_each (ξ t ω i)
    have hmb_const : ∀ y z, miniBatchGrad f (ξ t ω) y = miniBatchGrad f (ξ t ω) z := by
      intro y z
      have hle := hmbL.lipschitz y z
      rw [hmb_sum0, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
      exact hle
    have hgrad_emp :
        gradient (empiricalLoss f) (xt + hatEpsilon (miniBatchGrad f (ξ t ω) xt) ρ u) =
        approxSamGrad (empiricalLoss f) ρ u xt := by
      rw [approxSamGrad_def]; exact hemp_const _ _
    have hgrad_sam_mb : approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u xt =
        miniBatchGrad f (ξ t ω) xt := by
      rw [approxSamGrad_def, gradient_miniBatchLoss hb_pos f L hLip (ξ t ω)]; exact hmb_const _ _
    rw [hgrad_emp, sub_self, norm_zero, mul_zero, zero_add, hgrad_sam_mb, orthGrad_self,
      inner_zero_right, mul_zero]
  rw [hfn, integral_zero]

private theorem integral_residual_eq_zero_of_sigma_zero {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin n → ℝ} {σ : ℝ}
    {ζ : Ω → Fin n} {b : ℕ → ℕ} {ξ : (t : ℕ) → Ω → Fin (b t) → Fin n}
    (h : IsWithoutReplacementAssumption P f L σ ζ b ξ)
    (hσ0 : σ = 0) (ρ : ℝ) (u x₀ : EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (α G : ℝ) (t : ℕ) :
    ∫ ω, stepXTResidual f ρ u x₀ b ξ η α G t ω ∂P = 0 := by
  obtain ⟨_, hSmooth, _, _, _, _, hb, hmeas_ξ, hindep_t, _⟩ :=
    (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have hSmooth' := (isSmoothLossFamily_iff f L).mp hSmooth
  have : IsProbabilityMeasure P := hindep_t.isProbabilityMeasure
  have hb_pos : 0 < b t := (hb t).1
  have hLip := fun i ↦ (hSmooth' i).2
  have hmeas_t : Measurable (ξ t) := Measurable.of_eval fun i ↦ hmeas_ξ t i
  have hae_pt : ∀ y : EuclideanSpace ℝ (Fin d),
      ∀ᵐ ω ∂P, miniBatchGrad f (ξ t ω) y = gradient (empiricalLoss f) y := by
    intro y
    have hvar : ∫ ω, ‖miniBatchGrad f (ξ t ω) y - gradient (empiricalLoss f) y‖ ^ 2 ∂P ≤ 0 := by
      have hv := prop1_wor_variance_miniBatchGrad_le h t y
      rwa [hσ0, zero_pow two_ne_zero, zero_div] at hv
    have hint : Integrable (fun ω ↦
        ‖miniBatchGrad f (ξ t ω) y - gradient (empiricalLoss f) y‖ ^ 2) P :=
      integrable_of_finite_factor hmeas_t
        (fun idx ↦ ‖miniBatchGrad f idx y - gradient (empiricalLoss f) y‖ ^ 2)
    have hnonneg : 0 ≤ᶠ[ae P] fun ω ↦
        ‖miniBatchGrad f (ξ t ω) y - gradient (empiricalLoss f) y‖ ^ 2 :=
      Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    have heq0 := le_antisymm hvar (integral_nonneg fun _ ↦ sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp heq0] with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  let Hist := (s : Fin t) → Fin (b s.1) → Fin n
  let xDet : Hist → EuclideanSpace ℝ (Fin d) := gsamIterateDet f ρ u x₀ b η α t
  let yDet : Hist → EuclideanSpace ℝ (Fin d) := fun hist ↦
    xDet hist + hatEpsilon (gradient (empiricalLoss f) (xDet hist)) ρ u
  have hae_all : ∀ᵐ ω ∂P, ∀ hist : Hist,
      miniBatchGrad f (ξ t ω) (xDet hist) = gradient (empiricalLoss f) (xDet hist) ∧
      miniBatchGrad f (ξ t ω) (yDet hist) = gradient (empiricalLoss f) (yDet hist) := by
    rw [Filter.eventually_all]
    exact fun hist ↦ (hae_pt (xDet hist)).and (hae_pt (yDet hist))
  have hae_res : (fun ω ↦ stepXTResidual f ρ u x₀ b ξ η α G t ω) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae_all] with ω hω
    let histω : Hist := fun s ↦ ξ s.1 ω
    set xt := gsamIterate f ρ u x₀ b ξ η α t ω
    have hx_eq : xt = xDet histω := gsamIterate_eq_det f ρ u x₀ b ξ η α t ω
    obtain ⟨hx_grad, hy_grad⟩ := hω histω
    rw [← hx_eq] at hx_grad
    have heps_eq : hatEpsilon (miniBatchGrad f (ξ t ω) xt) ρ u =
        hatEpsilon (gradient (empiricalLoss f) xt) ρ u := by rw [hx_grad]
    have hy_eq : xt + hatEpsilon (gradient (empiricalLoss f) xt) ρ u = yDet histω := by
      dsimp [yDet]; rw [hx_eq]
    have hgrad_sam_mb : approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u xt =
        approxSamGrad (empiricalLoss f) ρ u xt := by
      rw [approxSamGrad_def, approxSamGrad_def]
      simp_rw [gradient_miniBatchLoss hb_pos f L hLip (ξ t ω)]
      rw [hx_grad, hy_eq, hy_grad]
    dsimp [stepXTResidual]
    rw [hgrad_sam_mb, heps_eq, ← approxSamGrad_def, sub_self, norm_zero, mul_zero, zero_add,
      inner_right_orthGrad, mul_zero]
  rw [integral_congr_ae hae_res, integral_zero]

private theorem exists_B_residual_bound {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin n → ℝ} {σ : ℝ}
    {ζ : Ω → Fin n} {b : ℕ → ℕ} {ξ : (t : ℕ) → Ω → Fin (b t) → Fin n}
    (h : IsWithoutReplacementAssumption P f L σ ζ b ξ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ closedBall 0 ρ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α G Gperp : ℝ)
    (hG : 0 < G) (hGp : 0 < Gperp)
    (hGradS : ∀ t ω, ‖approxSamGrad (empiricalLoss f) ρ u
      (gsamIterate f ρ u x₀ b ξ η α t ω)‖ ≤ G)
    (hGperp : ∀ t ω, ‖orthGrad
      (miniBatchGrad f (ξ t ω) (gsamIterate f ρ u x₀ b ξ η α t ω))
      (approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u
        (gsamIterate f ρ u x₀ b ξ η α t ω))‖ ≤ Gperp) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ,
      ∫ ω, stepXTResidual f ρ u x₀ b ξ η α G t ω ∂P ≤
        (G + |α| * Gperp) * (ρ * B * σ / ((n : ℝ) * Real.sqrt (b t : ℝ)) *
          ∑ i : Fin n, L i) := by
  obtain ⟨hn, hSmooth, hσ_nonneg, _, _, _, hb, hmeas_ξ, hindep_t, _⟩ :=
    (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have hSmooth' := (isSmoothLossFamily_iff f L).mp hSmooth
  have : IsProbabilityMeasure P := hindep_t.isProbabilityMeasure
  have hLip := fun i ↦ (hSmooth' i).2
  have hL_nonneg : 0 ≤ ∑ i : Fin n, L i := Finset.sum_nonneg fun i _ ↦ (hLip i).nonneg
  by_cases hρ0 : ρ = 0
  · refine ⟨1, one_pos, fun t ↦ ?_⟩
    rw [integral_residual_eq_zero_of_rho_zero h hρ0 hu x₀ η α G t, hρ0]; simp
  by_cases hL0 : ∑ i : Fin n, L i = 0
  · refine ⟨1, one_pos, fun t ↦ ?_⟩
    rw [integral_residual_eq_zero_of_sum_L_zero h hL0 ρ u x₀ η α G t, hL0]; simp
  by_cases hσ0 : σ = 0
  · refine ⟨1, one_pos, fun t ↦ ?_⟩
    rw [integral_residual_eq_zero_of_sigma_zero h hσ0 ρ u x₀ η α G t, hσ0]; simp
  have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
  have hL_pos : 0 < ∑ i : Fin n, L i := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nonneg (Ne.symm hσ0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let δ : ℝ := 2 * ρ * (∑ i : Fin n, L i) / (n : ℝ)
  let M₀ : ℝ := G * δ + |α| * ((G + δ) * Gperp)
  let denom : ℝ := (G + |α| * Gperp) * (ρ * σ / ((n : ℝ) * Real.sqrt (n : ℝ)) * ∑ i : Fin n, L i)
  have hcoeff_pos : 0 < G + |α| * Gperp :=
    add_pos_of_pos_of_nonneg hG (mul_nonneg (abs_nonneg α) hGp.le)
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let B : ℝ := max 1 (M₀ / denom)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 _)
  refine ⟨B, hB_pos, fun t ↦ ?_⟩
  have hu' : ‖u‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hu
  have hempL := hasLipschitzGrad_empiricalLoss hn f L hLip
  have hpt : ∀ ω, stepXTResidual f ρ u x₀ b ξ η α G t ω ≤ M₀ := by
    intro ω
    set xt := gsamIterate f ρ u x₀ b ξ η α t ω
    set epsSt := hatEpsilon (miniBatchGrad f (ξ t ω) xt) ρ u
    set epsS := hatEpsilon (gradient (empiricalLoss f) xt) ρ u
    set gS := gradient (empiricalLoss f) (xt + epsSt)
    set gradSamS := approxSamGrad (empiricalLoss f) ρ u xt
    set orth := orthGrad (miniBatchGrad f (ξ t ω) xt)
      (approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u xt)
    have hgdiff : ‖gS - gradSamS‖ ≤ δ := by
      have h1 := hempL.lipschitz (xt + epsSt) (xt + epsS)
      rw [add_sub_add_left_eq_sub] at h1
      have heps : ‖epsSt - epsS‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by
        linarith [norm_hatEpsilon_le hρ hu' (g := miniBatchGrad f (ξ t ω) xt),
          norm_hatEpsilon_le hρ hu' (g := gradient (empiricalLoss f) xt)])
      dsimp [gradSamS]
      rw [approxSamGrad_def]
      refine h1.trans ((mul_le_mul_of_nonneg_left heps hempL.nonneg).trans_eq ?_)
      dsimp [δ]
      ring
    have hgS_norm : ‖gS‖ ≤ G + δ :=
      (norm_add_le gradSamS (gS - gradSamS)).trans' (by rw [add_sub_cancel]) |>.trans
        (add_le_add (hGradS t ω) hgdiff)
    have horth_term : α * ⟪gS, orth⟫ ≤ |α| * ((G + δ) * Gperp) := by
      calc α * ⟪gS, orth⟫ ≤ |α| * |⟪gS, orth⟫| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ |α| * (‖gS‖ * ‖orth‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm gS orth) (abs_nonneg α)
        _ ≤ |α| * ((G + δ) * Gperp) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hgS_norm (hGperp t ω) (norm_nonneg _) (by positivity)) (abs_nonneg α)
    dsimp [stepXTResidual, M₀]
    change G * ‖gS - gradSamS‖ + α * ⟪gS, orth⟫ ≤ G * δ + |α| * ((G + δ) * Gperp)
    linarith [mul_le_mul_of_nonneg_left hgdiff hG.le]
  have hint_res : Integrable (stepXTResidual f ρ u x₀ b ξ η α G t) P :=
    integrable_of_gsam_step f ρ u x₀ b hmeas_ξ η α t fun xt idx ↦
      G * ‖gradient (empiricalLoss f) (xt + hatEpsilon (miniBatchGrad f idx xt) ρ u) -
          approxSamGrad (empiricalLoss f) ρ u xt‖ +
        α * ⟪gradient (empiricalLoss f) (xt + hatEpsilon (miniBatchGrad f idx xt) ρ u),
          orthGrad (miniBatchGrad f idx xt) (approxSamGrad (miniBatchLoss f idx) ρ u xt)⟫
  have hint_le : ∫ ω, stepXTResidual f ρ u x₀ b ξ η α G t ω ∂P ≤ M₀ := by
    simpa [integral_const, probReal_univ] using integral_mono hint_res (integrable_const M₀) hpt
  have hB_ge : M₀ ≤ B * denom := (div_le_iff₀ hdenom_pos).mp (le_max_right 1 _)
  have hb_pos : (0 : ℝ) < b t := Nat.cast_pos.mpr (hb t).1
  have hsqrt_le := Real.sqrt_le_sqrt ((Nat.cast_le (α := ℝ)).mpr (hb t).2)
  have hdiv_le : ρ * B * σ / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
      ρ * B * σ / ((n : ℝ) * Real.sqrt (b t : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hn_pos (Real.sqrt_pos.mpr hb_pos))
      (mul_le_mul_of_nonneg_left hsqrt_le hn_pos.le)
  have hfinal : B * denom ≤ (G + |α| * Gperp) *
      (ρ * B * σ / ((n : ℝ) * Real.sqrt (b t : ℝ)) * ∑ i : Fin n, L i) := by
    rw [show B * denom = (G + |α| * Gperp) *
        (ρ * B * σ / ((n : ℝ) * Real.sqrt (n : ℝ)) * ∑ i : Fin n, L i) by dsimp [denom]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv_le hL_nonneg) hcoeff_pos.le
  exact hint_le.trans (hB_ge.trans hfinal)

/-- Expectation upper bound on `𝔼[X_t]` along mini-batch GSAM iterates under uniform
without-replacement sampling (`IsWithoutReplacementAssumption`) and uniform gradient bounds
`G, Gperp > 0`, establishing a batch-uniform constant `B > 0` and iterate-conditioned variance
bound `σ_t² ≤ σ² / b_t`. -/
theorem prop_xt {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin n → ℝ} {σ : ℝ}
    {ζ : Ω → Fin n} {b : ℕ → ℕ} {ξ : (t : ℕ) → Ω → Fin (b t) → Fin n}
    (h : IsWithoutReplacementAssumption P f L σ ζ b ξ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ closedBall 0 ρ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α G Gperp : ℝ)
    (hG : 0 < G) (hGp : 0 < Gperp)
    (hGradMb : ∀ t ω, ‖approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u
      (gsamIterate f ρ u x₀ b ξ η α t ω)‖ ≤ G)
    (hGradS : ∀ t ω, ‖approxSamGrad (empiricalLoss f) ρ u
      (gsamIterate f ρ u x₀ b ξ η α t ω)‖ ≤ G)
    (hGperp : ∀ t ω, ‖orthGrad
      (miniBatchGrad f (ξ t ω) (gsamIterate f ρ u x₀ b ξ η α t ω))
      (approxSamGrad (miniBatchLoss f (ξ t ω)) ρ u
        (gsamIterate f ρ u x₀ b ξ η α t ω))‖ ≤ Gperp) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ,
      let x := gsamIterate f ρ u x₀ b ξ η α
      let σsq := ∫ ω, ‖miniBatchGrad f (ξ t ω) (x t ω) -
        gradient (empiricalLoss f) (x t ω)‖ ^ 2 ∂P
      σsq ≤ σ ^ 2 / (b t : ℝ) ∧
      ∫ ω, stepXT f ρ u α ξ x t ω ∂P ≤
        -(∫ ω, ‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ^ 2 ∂P) +
          G * Real.sqrt (4 * ρ ^ 2 * ((b t : ℝ)⁻¹ ^ 2 + (n : ℝ)⁻¹ ^ 2) *
            (∑ i : Fin n, L i) ^ 2 + 2 * σsq) +
          (G + |α| * Gperp) * (ρ * B * σ / ((n : ℝ) * Real.sqrt (b t : ℝ)) *
            ∑ i : Fin n, L i) := by
  obtain ⟨_, _, _, _, _, _, _, hmeas_ξ, hindep_t, _⟩ :=
    (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have : IsProbabilityMeasure P := hindep_t.isProbabilityMeasure
  obtain ⟨B, hB_pos, hB_res⟩ :=
    exists_B_residual_bound h hρ hu x₀ η α G Gperp hG hGp hGradS hGperp
  refine ⟨B, hB_pos, fun t ↦ ⟨wor_miniBatchGrad_iterate_variance_le h ρ u x₀ η α t, ?_⟩⟩
  let x := gsamIterate f ρ u x₀ b ξ η α
  let σsq := ∫ ω, ‖miniBatchGrad f (ξ t ω) (x t ω) -
    gradient (empiricalLoss f) (x t ω)‖ ^ 2 ∂P
  have hint_xt : Integrable (fun ω ↦ stepXT f ρ u α ξ x t ω) P := by
    simp_rw [stepXT_def]
    exact integrable_of_gsam_step f ρ u x₀ b hmeas_ξ η α t fun xt idx ↦
      ⟪gradient (empiricalLoss f) (xt + hatEpsilon (miniBatchGrad f idx xt) ρ u),
        gsamDirection f ρ u α idx xt⟫
  have hint_gradSamS2 :
      Integrable (fun ω ↦ ‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ^ 2) P :=
    integrable_of_gsam_step f ρ u x₀ b hmeas_ξ η α t fun xt _ ↦
      ‖approxSamGrad (empiricalLoss f) ρ u xt‖ ^ 2
  have hint_hat : Integrable (stepXTHatOmega f ρ u x₀ b ξ η α t) P :=
    integrable_of_gsam_step f ρ u x₀ b hmeas_ξ η α t fun xt idx ↦
      ‖approxSamGrad (empiricalLoss f) ρ u xt - approxSamGrad (miniBatchLoss f idx) ρ u xt‖
  have hint_hat2 : Integrable (fun ω ↦ stepXTHatOmega f ρ u x₀ b ξ η α t ω ^ 2) P :=
    integrable_of_gsam_step f ρ u x₀ b hmeas_ξ η α t fun xt idx ↦
      ‖approxSamGrad (empiricalLoss f) ρ u xt - approxSamGrad (miniBatchLoss f idx) ρ u xt‖ ^ 2
  have hint_res : Integrable (stepXTResidual f ρ u x₀ b ξ η α G t) P :=
    integrable_of_gsam_step f ρ u x₀ b hmeas_ξ η α t fun xt idx ↦
      G * ‖gradient (empiricalLoss f) (xt + hatEpsilon (miniBatchGrad f idx xt) ρ u) -
          approxSamGrad (empiricalLoss f) ρ u xt‖ +
        α * ⟪gradient (empiricalLoss f) (xt + hatEpsilon (miniBatchGrad f idx xt) ρ u),
          orthGrad (miniBatchGrad f idx xt) (approxSamGrad (miniBatchLoss f idx) ρ u xt)⟫
  have hint_mono :
      ∫ ω, stepXT f ρ u α ξ x t ω ∂P ≤
        -(∫ ω, ‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ^ 2 ∂P) +
          G * (∫ ω, stepXTHatOmega f ρ u x₀ b ξ η α t ω ∂P) +
          ∫ ω, stepXTResidual f ρ u x₀ b ξ η α G t ω ∂P := by
    have hpt : ∀ ω, stepXT f ρ u α ξ x t ω ≤
        -‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ^ 2 +
          G * stepXTHatOmega f ρ u x₀ b ξ η α t ω +
          stepXTResidual f ρ u x₀ b ξ η α G t ω := fun ω ↦
      stepXT_pointwise_le f ρ u x₀ b ξ η α G t ω (hGradMb t ω) (hGradS t ω)
    have hneg : Integrable (fun ω ↦ -‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ^ 2) P :=
      hint_gradSamS2.neg
    have hadd1 : Integrable (fun ω ↦ -‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ^ 2 +
        G * stepXTHatOmega f ρ u x₀ b ξ η α t ω) P := hneg.add (hint_hat.const_mul G)
    have htot : Integrable (fun ω ↦ -‖approxSamGrad (empiricalLoss f) ρ u (x t ω)‖ ^ 2 +
        G * stepXTHatOmega f ρ u x₀ b ξ η α t ω +
        stepXTResidual f ρ u x₀ b ξ η α G t ω) P := hadd1.add hint_res
    have hle := integral_mono hint_xt htot hpt
    rw [integral_add hadd1 hint_res, integral_add hneg (hint_hat.const_mul G), integral_neg,
      integral_const_mul] at hle
    exact hle
  have hhat_sq : (∫ ω, stepXTHatOmega f ρ u x₀ b ξ η α t ω ∂P) ^ 2 ≤
      4 * ρ ^ 2 * ((b t : ℝ)⁻¹ ^ 2 + (n : ℝ)⁻¹ ^ 2) * (∑ i : Fin n, L i) ^ 2 + 2 * σsq :=
    (sq_integral_le_integral_sq_prob hint_hat hint_hat2).trans
      (hatOmega_L2_bound_step h hρ hu x₀ η α t)
  have hhat_nonneg : 0 ≤ ∫ ω, stepXTHatOmega f ρ u x₀ b ξ η α t ω ∂P :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hhat_sqrt : ∫ ω, stepXTHatOmega f ρ u x₀ b ξ η α t ω ∂P ≤
      Real.sqrt (4 * ρ ^ 2 * ((b t : ℝ)⁻¹ ^ 2 + (n : ℝ)⁻¹ ^ 2) * (∑ i : Fin n, L i) ^ 2 +
        2 * σsq) := by
    rw [← Real.sqrt_sq hhat_nonneg]
    exact Real.sqrt_le_sqrt hhat_sq
  have hG_hat := mul_le_mul_of_nonneg_left hhat_sqrt hG.le
  linarith [hB_res t]

end PropXT

section JointCondition

/-- Both endpoints of the learning-rate interval `(\ref{eta_2})` are strictly positive when
the standing parameters are positive (`Appendix C.2`, `acml26_submission_template.tex:2046`). -/
theorem eta2_endpoints_pos {n b₀ : ℕ} {α G σ ρ C Lsum ε : ℝ}
    (hn : 0 < n) (hb₀ : 0 < b₀) (hG : 0 < G) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hC : 0 < C) (hL : 0 < Lsum) (hε : 0 < ε) :
    0 < (12 * σ * ρ * C / ε ^ 2) *
        (G / Real.sqrt (b₀ : ℝ) + 3 * σ * ρ * C / ((n : ℝ) * (b₀ : ℝ)) * Lsum) ∧
    0 < ((|α| + 1) ^ 2)⁻¹ * (n : ℝ) ^ 3 * ε ^ 2 /
        (6 * G ^ 2 * Lsum * ((n : ℝ) ^ 2 + 4 * ρ ^ 2 * C ^ 2 * Lsum ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr hb₀
  exact ⟨by positivity, by positivity⟩

/-- Algebraic feasibility equivalence `(\ref{eq:joint})` (`Appendix C.2`):
the learning-rate interval `(\ref{eta_2})` is nonempty if and only if the joint condition on
`ε` and `ρ` holds. -/
theorem eta2_interval_nonempty_iff {n b₀ : ℕ} {α G σ ρ C Lsum ε : ℝ}
    (hn : 0 < n) (hG : 0 < G) (hL : 0 < Lsum) (hε : 0 < ε) :
    (12 * σ * ρ * C / ε ^ 2) *
        (G / Real.sqrt (b₀ : ℝ) + 3 * σ * ρ * C / ((n : ℝ) * (b₀ : ℝ)) * Lsum) ≤
      ((|α| + 1) ^ 2)⁻¹ * (n : ℝ) ^ 3 * ε ^ 2 /
        (6 * G ^ 2 * Lsum * ((n : ℝ) ^ 2 + 4 * ρ ^ 2 * C ^ 2 * Lsum ^ 2)) ↔
    72 * (|α| + 1) ^ 2 * G ^ 2 * σ * ρ * C * Lsum *
        (G / Real.sqrt (b₀ : ℝ) + 3 * σ * ρ * C / ((n : ℝ) * (b₀ : ℝ)) * Lsum) *
        ((n : ℝ) ^ 2 + 4 * ρ ^ 2 * C ^ 2 * Lsum ^ 2) ≤
      (n : ℝ) ^ 3 * ε ^ 4 := by
  set T : ℝ := G / Real.sqrt (b₀ : ℝ) + 3 * σ * ρ * C / ((n : ℝ) * (b₀ : ℝ)) * Lsum
  set D : ℝ := 6 * G ^ 2 * Lsum * ((n : ℝ) ^ 2 + 4 * ρ ^ 2 * C ^ 2 * Lsum ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hK_pos : 0 < (|α| + 1) ^ 2 * ε ^ 2 * D := by positivity
  have hε_ne : ε ≠ 0 := hε.ne'
  have hα_ne : |α| + 1 ≠ 0 := by positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  rw [← mul_le_mul_iff_right₀ hK_pos]
  have hlhs : ((|α| + 1) ^ 2 * ε ^ 2 * D) * ((12 * σ * ρ * C / ε ^ 2) * T) =
      72 * (|α| + 1) ^ 2 * G ^ 2 * σ * ρ * C * Lsum * T *
        ((n : ℝ) ^ 2 + 4 * ρ ^ 2 * C ^ 2 * Lsum ^ 2) := by
    dsimp [D]
    field_simp
    ring
  have hrhs : ((|α| + 1) ^ 2 * ε ^ 2 * D) * (((|α| + 1) ^ 2)⁻¹ * (n : ℝ) ^ 3 * ε ^ 2 / D) =
      (n : ℝ) ^ 3 * ε ^ 4 := by
    field_simp
  rw [hlhs, hrhs]

end JointCondition

end

end Papers.arxiv_2409_09984
