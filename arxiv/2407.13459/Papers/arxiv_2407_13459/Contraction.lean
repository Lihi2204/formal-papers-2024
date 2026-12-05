module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tameem Almani, Kundan Kumar, "Fixed stress
   splitting approach for contact problems in a porous medium", arXiv:2407.13459,
   https://arxiv.org/abs/2407.13459v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13459.SplittingScheme

/-!
# Contraction Analysis of the Fixed-Stress Splitting Scheme

Formalization of Section 2.3 (`\label{thm:nf_contraction_fs_sr}`, equations `(15)`–`(23)`, and
Remark 1) of Tameem Almani and Kundan Kumar, *"Fixed stress splitting approach for contact
problems in a porous medium"* (`arXiv:2407.13459`):

1. **Step (1) — Flow difference equations and energy estimate**:
   - `flow_pressure_diff_identity`: subtracted pressure equation tested with `δp_h^{n+1,k}`.
   - `flow_pressure_diff_bound`: Young's inequality estimate with
     `ε² = β`.
   - `flow_flux_diff_identity`: subtracted Darcy flux equation
     tested with `δz_h^{n+1,k}` and `K^{-1/2}` norm identity.
   - `flow_combined_diff_bound`: combined flow dissipation bound.
2. **Step (2) — Elasticity variational inequality difference estimate**:
   - `mechanics_diff_bound`: two-iterate Signorini variational
     inequality monotonicity bound.
   - `mechanics_scaled_diff_bound`: `2 λ β`-scaled elasticity bound.
3. **Theorem 1**:
   - `fixedStress_contraction`: contraction of the composite volumetric stress increment
     `‖δσ_v^{n+1,k}‖²` with simultaneous dissipation control on `‖K^{-1/2} δz_h^{n+1,k}‖²`,
     `‖ε(δu_h^{n+1,k})‖²`, and `‖∇ · δu_h^{n+1,k}‖²`, and strict contraction factor
     `(1 / (λ β))² < 1`.
   - `fixedStress_general_stabilization_bound`: Remark 1 energy bound for a general stabilization
     parameter `L > α² / (2 λ)`.

## Main declarations

* `Papers.arxiv_2407_13459.flow_pressure_diff_identity`
* `Papers.arxiv_2407_13459.flow_pressure_diff_bound`
* `Papers.arxiv_2407_13459.flow_flux_diff_identity`
* `Papers.arxiv_2407_13459.flow_combined_diff_bound`
* `Papers.arxiv_2407_13459.mechanics_diff_bound`
* `Papers.arxiv_2407_13459.mechanics_scaled_diff_bound`
* `Papers.arxiv_2407_13459.fixedStress_contraction`
* `Papers.arxiv_2407_13459.fixedStress_general_stabilization_bound`
-/

public section

noncomputable section

namespace Papers.arxiv_2407_13459

open MeasureTheory Set TopologicalSpace TauCeti.PDE
open PaperLib.PDE PaperLib.VariationalInequality
open scoped ENNReal InnerProductSpace

/-! ### Section 1: Step (1) Flow Difference Identities and Bounds -/

section FlowStepEstimates

/-- Subtracted pressure identity for two consecutive fixed-stress flow steps (`arXiv:2407.13459`,
Section 2.3, Step (1)):
`((α² β) / Δt) ‖δp_{n+1}‖² + (1 / μ_f) ⟪∇ · δz_{n+1}, δp_{n+1}⟫`
`  = -(α / (λ Δt)) ⟪δσ_n, δp_{n+1}⟫`. -/
theorem flow_pressure_diff_identity {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α lam μ_f Δt : ℝ} (hM : 0 < M) (hα : α ≠ 0) (hlam : 0 < lam) (hΔt : 0 < Δt)
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p₀ p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z₁ z₂ : HDiv Ω} {u₀ u₁ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hflow₁ : IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₀ u₀ p₁ z₁)
    (hflow₂ : IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₁ u₁ p₂ z₂) :
    ((α ^ 2 * fixedStressBeta M c_f φ_0 α lam) / Δt) * ‖p₂ - p₁‖ ^ 2 +
        (1 / μ_f) * ⟪HDiv.div (z₂ - z₁), p₂ - p₁⟫_ℝ =
      -(α / (lam * Δt)) *
        ⟪deltaVolumetricStress lam α
          ((u₁ : SobolevH1Vec Ω) - (u₀ : SobolevH1Vec Ω)) (p₁ - p₀), p₂ - p₁⟫_ℝ := by
  let β := fixedStressBeta M c_f φ_0 α lam
  let δp_curr := p₁ - p₀
  let δu_curr : SobolevH1Vec Ω := (u₁ : SobolevH1Vec Ω) - (u₀ : SobolevH1Vec Ω)
  let δσ_curr := deltaVolumetricStress lam α δu_curr δp_curr
  let δp_next := p₂ - p₁
  let δz_next := z₂ - z₁
  change ((α ^ 2 * β) / Δt) * ‖δp_next‖ ^ 2 + (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ =
    -(α / (lam * Δt)) * ⟪δσ_curr, δp_next⟫_ℝ
  rcases hflow₁ with ⟨hp₁, _, hmass₁, _⟩
  rcases hflow₂ with ⟨hp₂, _, hmass₂, _⟩
  have hdp_mem : δp_next ∈ Q_h := Q_h.sub_mem hp₂ hp₁
  have hm₂ := hmass₂ δp_next hdp_mem
  have hm₁ := hmass₁ δp_next hdp_mem
  have hp_sub : (p₂ - p_prev) - (p₁ - p_prev) = δp_next := by dsimp [δp_next]; abel
  have hp0_sub : (p₁ - p_prev) - (p₀ - p_prev) = δp_curr := by dsimp [δp_curr]; abel
  have hu0_sub : ((u₁ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)) -
      ((u₀ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)) = δu_curr := by
    dsimp [δu_curr]; abel
  have hlhs_sub :
      ((1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p₂ - p_prev, δp_next⟫_ℝ) +
        (1 / μ_f) * ⟪HDiv.div z₂, δp_next⟫_ℝ) -
      ((1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p₁ - p_prev, δp_next⟫_ℝ) +
        (1 / μ_f) * ⟪HDiv.div z₁, δp_next⟫_ℝ) =
      ((α ^ 2 * β) / Δt) * ‖δp_next‖ ^ 2 + (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ := by
    have h1 : ⟪p₂ - p_prev, δp_next⟫_ℝ - ⟪p₁ - p_prev, δp_next⟫_ℝ = ‖δp_next‖ ^ 2 := by
      rw [← inner_sub_left, hp_sub, real_inner_self_eq_norm_sq]
    have h2 :
        ⟪HDiv.div z₂, δp_next⟫_ℝ - ⟪HDiv.div z₁, δp_next⟫_ℝ = ⟪HDiv.div δz_next, δp_next⟫_ℝ := by
      rw [← inner_sub_left, ← HDiv.div_sub]
    have hcoeff :
        (1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt) = (α ^ 2 * β) / Δt := by
      dsimp only [β]
      rw [fixedStressBeta_def]
      have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
      field_simp [hM.ne', hα2, hlam.ne', hΔt.ne']
    calc
      ((1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p₂ - p_prev, δp_next⟫_ℝ) +
          (1 / μ_f) * ⟪HDiv.div z₂, δp_next⟫_ℝ) -
        ((1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p₁ - p_prev, δp_next⟫_ℝ) +
          (1 / μ_f) * ⟪HDiv.div z₁, δp_next⟫_ℝ)
          = ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) *
              (⟪p₂ - p_prev, δp_next⟫_ℝ - ⟪p₁ - p_prev, δp_next⟫_ℝ) +
            (1 / μ_f) * (⟪HDiv.div z₂, δp_next⟫_ℝ - ⟪HDiv.div z₁, δp_next⟫_ℝ) := by ring
      _ = ((α ^ 2 * β) / Δt) * ‖δp_next‖ ^ 2 + (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ := by
          rw [h1, h2, hcoeff]
  have hrhs_sub :
      ((-α / lam) * (-α * ((1 / Δt) * ⟪p₁ - p_prev, δp_next⟫_ℝ) +
        lam * ((1 / Δt) * ⟪sobolevDivL ((u₁ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
          δp_next⟫_ℝ)) + ⟪q_h, δp_next⟫_ℝ) -
      ((-α / lam) * (-α * ((1 / Δt) * ⟪p₀ - p_prev, δp_next⟫_ℝ) +
        lam * ((1 / Δt) * ⟪sobolevDivL ((u₀ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
          δp_next⟫_ℝ)) + ⟪q_h, δp_next⟫_ℝ) =
      -(α / (lam * Δt)) * ⟪δσ_curr, δp_next⟫_ℝ := by
    have h1 : ⟪p₁ - p_prev, δp_next⟫_ℝ - ⟪p₀ - p_prev, δp_next⟫_ℝ = ⟪δp_curr, δp_next⟫_ℝ := by
      rw [← inner_sub_left, hp0_sub]
    have h2 :
        ⟪sobolevDivL ((u₁ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), δp_next⟫_ℝ -
          ⟪sobolevDivL ((u₀ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), δp_next⟫_ℝ =
          ⟪sobolevDivL δu_curr, δp_next⟫_ℝ := by
      rw [← inner_sub_left, ← map_sub, hu0_sub]
    have hσ_inn : ⟪δσ_curr, δp_next⟫_ℝ =
        lam * ⟪sobolevDivL δu_curr, δp_next⟫_ℝ - α * ⟪δp_curr, δp_next⟫_ℝ := by
      dsimp only [δσ_curr]
      rw [deltaVolumetricStress_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    rw [hσ_inn]
    calc
      ((-α / lam) * (-α * ((1 / Δt) * ⟪p₁ - p_prev, δp_next⟫_ℝ) +
          lam * ((1 / Δt) * ⟪sobolevDivL ((u₁ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
            δp_next⟫_ℝ)) + ⟪q_h, δp_next⟫_ℝ) -
        ((-α / lam) * (-α * ((1 / Δt) * ⟪p₀ - p_prev, δp_next⟫_ℝ) +
          lam * ((1 / Δt) * ⟪sobolevDivL ((u₀ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
            δp_next⟫_ℝ)) + ⟪q_h, δp_next⟫_ℝ)
          = (-α / lam) * (-α * ((1 / Δt) * (⟪p₁ - p_prev, δp_next⟫_ℝ - ⟪p₀ - p_prev, δp_next⟫_ℝ)) +
              lam * ((1 / Δt) *
                (⟪sobolevDivL ((u₁ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), δp_next⟫_ℝ -
                  ⟪sobolevDivL ((u₀ : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
                    δp_next⟫_ℝ))) := by
            ring
      _ = (-α / lam) * (-α * ((1 / Δt) * ⟪δp_curr, δp_next⟫_ℝ) +
            lam * ((1 / Δt) * ⟪sobolevDivL δu_curr, δp_next⟫_ℝ)) := by rw [h1, h2]
      _ = -(α / (lam * Δt)) *
            (lam * ⟪sobolevDivL δu_curr, δp_next⟫_ℝ - α * ⟪δp_curr, δp_next⟫_ℝ) := by
            field_simp [hlam.ne', hΔt.ne']; ring
  linarith only [hm₂, hm₁, hlhs_sub, hrhs_sub]

/-- Equation `\label{eq:nf_eq10_fs_sr}` (`arXiv:2407.13459`, p. 7):
`β ‖α δp_h^{n+1,k}‖² + (2 Δt / μ_f) ⟪∇ · δz_h^{n+1,k}, δp_h^{n+1,k}⟫`
`  ≤ (1 / (β λ²)) ‖δσ_v^{n,k}‖²`. -/
theorem flow_pressure_diff_bound {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hlam : 0 < lam) (hΔt : 0 < Δt)
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p₀ p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z₁ z₂ : HDiv Ω} {u₀ u₁ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hflow₁ : IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₀ u₀ p₁ z₁)
    (hflow₂ : IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₁ u₁ p₂ z₂) :
    fixedStressBeta M c_f φ_0 α lam * ‖α • (p₂ - p₁)‖ ^ 2 +
        (2 * Δt / μ_f) * ⟪HDiv.div (z₂ - z₁), p₂ - p₁⟫_ℝ ≤
      (1 / (fixedStressBeta M c_f φ_0 α lam * lam ^ 2)) *
        ‖deltaVolumetricStress lam α
          ((u₁ : SobolevH1Vec Ω) - (u₀ : SobolevH1Vec Ω)) (p₁ - p₀)‖ ^ 2 := by
  let β := fixedStressBeta M c_f φ_0 α lam
  let δσ_curr := deltaVolumetricStress lam α
    ((u₁ : SobolevH1Vec Ω) - (u₀ : SobolevH1Vec Ω)) (p₁ - p₀)
  let δp_next := p₂ - p₁
  let δz_next := z₂ - z₁
  change β * ‖α • δp_next‖ ^ 2 + (2 * Δt / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ ≤
    (1 / (β * lam ^ 2)) * ‖δσ_curr‖ ^ 2
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have hid : ((α ^ 2 * β) / Δt) * ‖δp_next‖ ^ 2 + (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ =
      -(α / (lam * Δt)) * ⟪δσ_curr, δp_next⟫_ℝ :=
    flow_pressure_diff_identity hd hΩ hK hM hα hlam hΔt hflow₁ hflow₂
  have hcs : -(α / (lam * Δt)) * ⟪δσ_curr, δp_next⟫_ℝ ≤
      (1 / Δt) * ((β / 2) * ‖α • δp_next‖ ^ 2 + (1 / (2 * β * lam ^ 2)) * ‖δσ_curr‖ ^ 2) := by
    have hnorm_α : ‖α • δp_next‖ = |α| * ‖δp_next‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have hinner_le : |⟪δσ_curr, δp_next⟫_ℝ| ≤ ‖δσ_curr‖ * ‖δp_next‖ :=
      abs_real_inner_le_norm _ _
    have hprod : -(α / (lam * Δt)) * ⟪δσ_curr, δp_next⟫_ℝ ≤
        (|α| / (lam * Δt)) * (‖δσ_curr‖ * ‖δp_next‖) := by
      have habs : -(α / (lam * Δt)) * ⟪δσ_curr, δp_next⟫_ℝ ≤
          |-(α / (lam * Δt)) * ⟪δσ_curr, δp_next⟫_ℝ| := le_abs_self _
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (mul_pos hlam hΔt)] at habs
      exact habs.trans (mul_le_mul_of_nonneg_left hinner_le (by positivity))
    have hyoung : 0 ≤ (Real.sqrt β * (|α| * ‖δp_next‖) -
        (1 / (Real.sqrt β * lam)) * ‖δσ_curr‖) ^ 2 := sq_nonneg _
    have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
    have hsq_exp :
        (|α| / lam) * (‖δσ_curr‖ * ‖δp_next‖) ≤
          (β / 2) * ‖α • δp_next‖ ^ 2 + (1 / (2 * β * lam ^ 2)) * ‖δσ_curr‖ ^ 2 := by
      rw [hnorm_α]
      have hrt : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
      have h1 :
          (Real.sqrt β * (|α| * ‖δp_next‖) - (1 / (Real.sqrt β * lam)) * ‖δσ_curr‖) ^ 2 =
            Real.sqrt β ^ 2 * (|α| * ‖δp_next‖) ^ 2 +
              (1 / (Real.sqrt β ^ 2 * lam ^ 2)) * ‖δσ_curr‖ ^ 2 -
              2 * (|α| / lam) * (‖δσ_curr‖ * ‖δp_next‖) := by
        field_simp [hrt, hlam.ne']; ring
      rw [h1, hsqβ] at hyoung
      have h2 :
          (β / 2) * (|α| * ‖δp_next‖) ^ 2 + (1 / (2 * β * lam ^ 2)) * ‖δσ_curr‖ ^ 2 =
            (β * (|α| * ‖δp_next‖) ^ 2 + (1 / (β * lam ^ 2)) * ‖δσ_curr‖ ^ 2) / 2 := by
        field_simp [hβ.ne', hlam.ne']
      linarith only [hyoung, h2]
    calc -(α / (lam * Δt)) * ⟪δσ_curr, δp_next⟫_ℝ
        ≤ (|α| / (lam * Δt)) * (‖δσ_curr‖ * ‖δp_next‖) := hprod
      _ = (1 / Δt) * ((|α| / lam) * (‖δσ_curr‖ * ‖δp_next‖)) := by ring
      _ ≤ (1 / Δt) * ((β / 2) * ‖α • δp_next‖ ^ 2 + (1 / (2 * β * lam ^ 2)) * ‖δσ_curr‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_exp (by positivity)
  have hnorm_α2 : ‖α • δp_next‖ ^ 2 = α ^ 2 * ‖δp_next‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hstep :
      (β / (2 * Δt)) * ‖α • δp_next‖ ^ 2 + (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ ≤
        (1 / (2 * Δt * β * lam ^ 2)) * ‖δσ_curr‖ ^ 2 := by
    have hlhs_eq :
        ((α ^ 2 * β) / Δt) * ‖δp_next‖ ^ 2 = (β / Δt) * ‖α • δp_next‖ ^ 2 := by
      rw [hnorm_α2]; ring
    rw [hlhs_eq] at hid
    have hmul :
        (1 / Δt) * ((β / 2) * ‖α • δp_next‖ ^ 2 + (1 / (2 * β * lam ^ 2)) * ‖δσ_curr‖ ^ 2) =
          (β / (2 * Δt)) * ‖α • δp_next‖ ^ 2 + (1 / (2 * Δt * β * lam ^ 2)) * ‖δσ_curr‖ ^ 2 := by
      field_simp [hΔt.ne', hβ.ne', hlam.ne']
    rw [hmul] at hcs
    have hβ_pos_term : 0 ≤ (β / (2 * Δt)) * ‖α • δp_next‖ ^ 2 := by positivity
    have hsplit : (β / Δt) * ‖α • δp_next‖ ^ 2 =
        (β / (2 * Δt)) * ‖α • δp_next‖ ^ 2 + (β / (2 * Δt)) * ‖α • δp_next‖ ^ 2 := by ring
    linarith only [hid, hcs, hβ_pos_term, hsplit]
  have hmul2 := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 * Δt)
  have hleft :
      (2 * Δt) * ((β / (2 * Δt)) * ‖α • δp_next‖ ^ 2 + (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ) =
        β * ‖α • δp_next‖ ^ 2 + (2 * Δt / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ := by
    field_simp [hΔt.ne']
  have hright :
      (2 * Δt) * ((1 / (2 * Δt * β * lam ^ 2)) * ‖δσ_curr‖ ^ 2) =
        (1 / (β * lam ^ 2)) * ‖δσ_curr‖ ^ 2 := by
    field_simp [hΔt.ne', hβ.ne', hlam.ne']
  rwa [hleft, hright] at hmul2

/-- Subtracted Darcy flux identity (`\label{eq:nf_eq11_fs_sr}`, `arXiv:2407.13459`, p. 7):
`⟪K^{-1} δz_h^{n+1,k}, δz_h^{n+1,k}⟫ = ‖K^{-1/2} δz_h^{n+1,k}‖²`
`  = ⟪δp_h^{n+1,k}, ∇ · δz_h^{n+1,k}⟫`. -/
theorem flow_flux_diff_identity {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (M c_f φ_0 α lam μ_f Δt : ℝ)
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p₀ p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z₁ z₂ : HDiv Ω} {u₀ u₁ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hflow₁ : IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₀ u₀ p₁ z₁)
    (hflow₂ : IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₁ u₁ p₂ z₂) :
    let δp_next := p₂ - p₁
    let δz_next := z₂ - z₁
    ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next), HDiv.value δz_next⟫_ℝ =
        ⟪δp_next, HDiv.div δz_next⟫_ℝ ∧
      ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 =
        ⟪δp_next, HDiv.div δz_next⟫_ℝ := by
  intro δp_next δz_next
  rcases hflow₁ with ⟨_, hz₁, _, hdarcy₁⟩
  rcases hflow₂ with ⟨_, hz₂, _, hdarcy₂⟩
  have hdz_mem : δz_next ∈ Z_h := Z_h.sub_mem hz₂ hz₁
  have hd₂ := hdarcy₂ δz_next hdz_mem
  have hd₁ := hdarcy₁ δz_next hdz_mem
  have heq : ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next), HDiv.value δz_next⟫_ℝ =
      ⟪δp_next, HDiv.div δz_next⟫_ℝ := by
    have hlhs : ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z₂), HDiv.value δz_next⟫_ℝ -
        ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z₁), HDiv.value δz_next⟫_ℝ =
        ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next), HDiv.value δz_next⟫_ℝ := by
      rw [← inner_sub_left, ← map_sub, ← HDiv.value_sub]
    have hrhs : ⟪p₂, HDiv.div δz_next⟫_ℝ - ⟪p₁, HDiv.div δz_next⟫_ℝ =
        ⟪δp_next, HDiv.div δz_next⟫_ℝ := by
      rw [← inner_sub_left]
    linarith only [hd₂, hd₁, hlhs, hrhs]
  refine ⟨heq, ?_⟩
  rw [← real_inner_self_eq_norm_sq,
    ← inner_invPermOp_eq_inner_invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)]
  exact heq

/-- Equation `\label{eq:nf_eq12_fs_sr}` (`arXiv:2407.13459`, p. 7):
`β ‖α δp_h^{n+1,k}‖² + (2 Δt / μ_f) ‖K^{-1/2} δz_h^{n+1,k}‖² ≤ (1 / (β λ²)) ‖δσ_v^{n,k}‖²`. -/
theorem flow_combined_diff_bound {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hlam : 0 < lam) (hΔt : 0 < Δt)
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p₀ p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z₁ z₂ : HDiv Ω} {u₀ u₁ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hflow₁ : IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₀ u₀ p₁ z₁)
    (hflow₂ : IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p₁ u₁ p₂ z₂) :
    fixedStressBeta M c_f φ_0 α lam * ‖α • (p₂ - p₁)‖ ^ 2 +
        (2 * Δt / μ_f) *
          ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value (z₂ - z₁))‖ ^ 2 ≤
      (1 / (fixedStressBeta M c_f φ_0 α lam * lam ^ 2)) *
        ‖deltaVolumetricStress lam α
          ((u₁ : SobolevH1Vec Ω) - (u₀ : SobolevH1Vec Ω)) (p₁ - p₀)‖ ^ 2 := by
  have hb := flow_pressure_diff_bound hd hΩ hK hM hcf hφ₀ hα hlam hΔt hflow₁ hflow₂
  have hf := (flow_flux_diff_identity hd hΩ hK M c_f φ_0 α lam μ_f Δt hflow₁ hflow₂).2
  rwa [real_inner_comm, ← hf] at hb

end FlowStepEstimates

/-! ### Section 2: Step (2) Elasticity Variational Inequality Difference Bounds -/

section MechanicsStepEstimates

private lemma clampedElasticBilin_sub_self {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} (G lam : ℝ)
    (u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁) :
    clampedElasticBilin hd hΩ Γ₁ G lam (u₂ - u₁) (u₂ - u₁) =
      2 * G * ‖sobolevSymmStrainL ((u₂ : SobolevH1Vec Ω) - (u₁ : SobolevH1Vec Ω))‖ ^ 2 +
        lam * ‖sobolevDivL ((u₂ : SobolevH1Vec Ω) - (u₁ : SobolevH1Vec Ω))‖ ^ 2 := by
  have hcoe : ((u₂ - u₁ : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω) =
      (u₂ : SobolevH1Vec Ω) - (u₁ : SobolevH1Vec Ω) :=
    Submodule.coe_sub _ u₂ u₁
  rw [clampedElasticBilin_apply, hcoe, isotropicElasticBilin_apply]
  exact congrArg₂ (· + ·)
    (congrArg ((2 * G) * ·) (real_inner_self_eq_norm_sq _))
    (congrArg (lam * ·) (real_inner_self_eq_norm_sq _))

open ContinuousLinearMap InnerProductSpace in
private lemma bilin_sub_le_of_mechStep {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {G lam α : ℝ}
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hmech₁ : IsFixedStressMechStep hd hΩ Γ₁ G lam α V_h ℓ_mech p₁ u₁)
    (hmech₂ : IsFixedStressMechStep hd hΩ Γ₁ G lam α V_h ℓ_mech p₂ u₂) :
    clampedElasticBilin hd hΩ Γ₁ G lam (u₂ - u₁) (u₂ - u₁) ≤
      α * ⟪p₂ - p₁, sobolevDivL ((u₂ : SobolevH1Vec Ω) - (u₁ : SobolevH1Vec Ω))⟫_ℝ := by
  let ℓ₁ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁) :=
    ℓ_mech + α • ((innerSL ℝ p₁).comp (sobolevDivL.comp (Submodule.subtypeL _)))
  let ℓ₂ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁) :=
    ℓ_mech + α • ((innerSL ℝ p₂).comp (sobolevDivL.comp (Submodule.subtypeL _)))
  have hvi₁ : IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam) V_h ℓ₁ u₁ := by
    refine isBilinVISolution_iff.mpr ⟨hmech₁.1, fun v hv ↦ ?_⟩
    have h := hmech₁.2 v hv
    simp only [ℓ₁, add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.coe_sub, smul_eq_mul]
    linarith only [h]
  have hvi₂ : IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam) V_h ℓ₂ u₂ := by
    refine isBilinVISolution_iff.mpr ⟨hmech₂.1, fun v hv ↦ ?_⟩
    have h := hmech₂.2 v hv
    simp only [ℓ₂, add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.coe_sub, smul_eq_mul]
    linarith only [h]
  have hdiff := bilin_sub_le_of_isBilinVISolution hvi₂ hvi₁
  simp only [ℓ₁, ℓ₂, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.coe_sub,
    smul_eq_mul, add_sub_add_left_eq_sub, ← mul_sub, ← inner_sub_left] at hdiff
  exact hdiff

/-- Equation `\label{eq:nf_eq13_fs_sr}` (`arXiv:2407.13459`, p. 8):
`2 G ‖ε(δu_h^{n+1,k})‖² + λ ‖∇ · δu_h^{n+1,k}‖² - α ⟪δp_h^{n+1,k}, ∇ · δu_h^{n+1,k}⟫ ≤ 0`. -/
theorem mechanics_diff_bound {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {G lam α : ℝ}
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hmech₁ : IsFixedStressMechStep hd hΩ Γ₁ G lam α V_h ℓ_mech p₁ u₁)
    (hmech₂ : IsFixedStressMechStep hd hΩ Γ₁ G lam α V_h ℓ_mech p₂ u₂) :
    let δp_next := p₂ - p₁
    let δu_next : SobolevH1Vec Ω := (u₂ : SobolevH1Vec Ω) - (u₁ : SobolevH1Vec Ω)
    2 * G * ‖sobolevSymmStrainL δu_next‖ ^ 2 + lam * ‖sobolevDivL δu_next‖ ^ 2 -
      α * ⟪δp_next, sobolevDivL δu_next⟫_ℝ ≤ 0 := by
  intro δp_next δu_next
  exact sub_nonpos.mpr (le_of_eq_of_le
    (clampedElasticBilin_sub_self hd hΩ G lam u₁ u₂).symm
    (bilin_sub_le_of_mechStep hd hΩ hmech₁ hmech₂))

/-- Equation `\label{eq:nf_eq14_fs_sr}` (`arXiv:2407.13459`, p. 8):
`4 G λ β ‖ε(δu_h^{n+1,k})‖² + 2 λ² β ‖∇ · δu_h^{n+1,k}‖²`
`  ≤ 2 α λ β ⟪δp_h^{n+1,k}, ∇ · δu_h^{n+1,k}⟫`. -/
theorem mechanics_scaled_diff_bound {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {M c_f φ_0 α G lam : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hlam : 0 < lam)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hmech₁ : IsFixedStressMechStep hd hΩ Γ₁ G lam α V_h ℓ_mech p₁ u₁)
    (hmech₂ : IsFixedStressMechStep hd hΩ Γ₁ G lam α V_h ℓ_mech p₂ u₂) :
    let β := fixedStressBeta M c_f φ_0 α lam
    let δp_next := p₂ - p₁
    let δu_next : SobolevH1Vec Ω := (u₂ : SobolevH1Vec Ω) - (u₁ : SobolevH1Vec Ω)
    4 * G * lam * β * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
        2 * lam ^ 2 * β * ‖sobolevDivL δu_next‖ ^ 2 ≤
      2 * α * lam * β * ⟪δp_next, sobolevDivL δu_next⟫_ℝ := by
  intro β δp_next δu_next
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have h13 :
      2 * G * ‖sobolevSymmStrainL δu_next‖ ^ 2 + lam * ‖sobolevDivL δu_next‖ ^ 2 -
        α * ⟪δp_next, sobolevDivL δu_next⟫_ℝ ≤ 0 :=
    mechanics_diff_bound hd hΩ hmech₁ hmech₂
  have hmul := mul_le_mul_of_nonneg_left h13 (by positivity : (0 : ℝ) ≤ 2 * lam * β)
  rw [mul_zero] at hmul
  linarith only [hmul]

end MechanicsStepEstimates

/-! ### Section 3: Main Contraction Theorem and Remark 1 -/

section MainContraction

/-- **Theorem 1 (`\label{thm:nf_contraction_fs_sr}`,
`arXiv:2407.13459`, p. 6–8)**:
Let `β = 1 / (M α²) + (c_f / α²) φ_0 + 1 / λ`. Across two consecutive fixed-stress iterations
`n → n + 1` at fixed time step `k`, the scheme satisfies the strict contraction inequality
`‖δσ_v^{n+1,k}‖_Ω² + (2 Δt / (μ_f β)) ‖K^{-1/2} δz_h^{n+1,k}‖_Ω² + 4 G λ ‖ε(δu_h^{n+1,k})‖_Ω²`
`  + λ² ‖∇ · δu_h^{n+1,k}‖_Ω² ≤ (1 / (λ β))² ‖δσ_v^{n,k}‖_Ω²`
with contraction constant `0 < (1 / (λ β))² < 1`. -/
theorem fixedStress_contraction {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hlam : 0 < lam) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p₀ p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z₀ z₁ z₂ : HDiv Ω} {u₀ u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (hstep₁ : IsFixedStressStep hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p₀ z₀ u₀ p₁ z₁ u₁)
    (hstep₂ : IsFixedStressStep hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p₁ z₁ u₁ p₂ z₂ u₂) :
    let β := fixedStressBeta M c_f φ_0 α lam
    let δp_curr := p₁ - p₀
    let δu_curr : SobolevH1Vec Ω := (u₁ : SobolevH1Vec Ω) - (u₀ : SobolevH1Vec Ω)
    let δσ_curr := deltaVolumetricStress lam α δu_curr δp_curr
    let δp_next := p₂ - p₁
    let δz_next := z₂ - z₁
    let δu_next : SobolevH1Vec Ω := (u₂ : SobolevH1Vec Ω) - (u₁ : SobolevH1Vec Ω)
    let δσ_next := deltaVolumetricStress lam α δu_next δp_next
    ‖δσ_next‖ ^ 2 +
        (2 * Δt / (μ_f * β)) *
          ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 +
        4 * G * lam * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
        lam ^ 2 * ‖sobolevDivL δu_next‖ ^ 2 ≤
      (1 / (lam * β)) ^ 2 * ‖δσ_curr‖ ^ 2 ∧
    0 < (1 / (lam * β)) ^ 2 ∧
    (1 / (lam * β)) ^ 2 < 1 := by
  intro β δp_curr δu_curr δσ_curr δp_next δz_next δu_next δσ_next
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have hflow :
      β * ‖α • δp_next‖ ^ 2 +
          (2 * Δt / μ_f) * ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 ≤
        (1 / (β * lam ^ 2)) * ‖δσ_curr‖ ^ 2 :=
    flow_combined_diff_bound hd hΩ hK hM hcf hφ₀ hα hlam hΔt hstep₁.1 hstep₂.1
  have hmech :
      4 * G * lam * β * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
          2 * lam ^ 2 * β * ‖sobolevDivL δu_next‖ ^ 2 ≤
        2 * α * lam * β * ⟪δp_next, sobolevDivL δu_next⟫_ℝ :=
    mechanics_scaled_diff_bound hd hΩ hM hcf hφ₀ hα hlam hstep₁.2 hstep₂.2
  have hflow_div := mul_le_mul_of_nonneg_left hflow (inv_nonneg.mpr hβ.le)
  have hmech_div := mul_le_mul_of_nonneg_left hmech (inv_nonneg.mpr hβ.le)
  have hflow_simp :
      ‖α • δp_next‖ ^ 2 +
          (2 * Δt / (μ_f * β)) *
            ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 ≤
        (1 / (lam * β)) ^ 2 * ‖δσ_curr‖ ^ 2 := by
    have hl : β⁻¹ * (β * ‖α • δp_next‖ ^ 2 +
        (2 * Δt / μ_f) * ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2) =
        ‖α • δp_next‖ ^ 2 +
          (2 * Δt / (μ_f * β)) *
            ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 := by
      field_simp [hβ.ne']
    have hr : β⁻¹ * ((1 / (β * lam ^ 2)) * ‖δσ_curr‖ ^ 2) =
        (1 / (lam * β)) ^ 2 * ‖δσ_curr‖ ^ 2 := by
      field_simp [hβ.ne', hlam.ne']
    rwa [hl, hr] at hflow_div
  have hmech_simp :
      4 * G * lam * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
          2 * lam ^ 2 * ‖sobolevDivL δu_next‖ ^ 2 ≤
        2 * ⟪α • δp_next, lam • sobolevDivL δu_next⟫_ℝ := by
    have hl : β⁻¹ * (4 * G * lam * β * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
        2 * lam ^ 2 * β * ‖sobolevDivL δu_next‖ ^ 2) =
        4 * G * lam * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
          2 * lam ^ 2 * ‖sobolevDivL δu_next‖ ^ 2 := by
      field_simp [hβ.ne']
    have hr : β⁻¹ * (2 * α * lam * β * ⟪δp_next, sobolevDivL δu_next⟫_ℝ) =
        2 * ⟪α • δp_next, lam • sobolevDivL δu_next⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right]
      field_simp [hβ.ne']
    rwa [hl, hr] at hmech_div
  have hσ_sq : ‖δσ_next‖ ^ 2 =
      ‖α • δp_next‖ ^ 2 - 2 * ⟪α • δp_next, lam • sobolevDivL δu_next⟫_ℝ +
        lam ^ 2 * ‖sobolevDivL δu_next‖ ^ 2 := by
    have hns := norm_sub_sq_real (lam • sobolevDivL δu_next) (α • δp_next)
    have hcomm := real_inner_comm (lam • sobolevDivL δu_next) (α • δp_next)
    have hsm2 : ‖lam • sobolevDivL δu_next‖ ^ 2 = lam ^ 2 * ‖sobolevDivL δu_next‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    have hσ_def : δσ_next = lam • sobolevDivL δu_next - α • δp_next :=
      deltaVolumetricStress_def lam α δu_next δp_next
    rw [hσ_def]
    linarith only [hns, hcomm, hsm2]
  have hfac : 0 < (1 / (lam * β)) ^ 2 ∧ (1 / (lam * β)) ^ 2 < 1 :=
    contractionFactor_lt_one hM hcf hφ₀ hα hlam
  refine ⟨?_, hfac.1, hfac.2⟩
  have hstep1 := congrArg
    (· +
      (2 * Δt / (μ_f * β)) *
        ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 +
      4 * G * lam * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
      lam ^ 2 * ‖sobolevDivL δu_next‖ ^ 2)
    hσ_sq
  have hring :
      (‖α • δp_next‖ ^ 2 - 2 * ⟪α • δp_next, lam • sobolevDivL δu_next⟫_ℝ +
        lam ^ 2 * ‖sobolevDivL δu_next‖ ^ 2) +
      (2 * Δt / (μ_f * β)) *
        ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 +
      4 * G * lam * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
      lam ^ 2 * ‖sobolevDivL δu_next‖ ^ 2 =
      (‖α • δp_next‖ ^ 2 +
        (2 * Δt / (μ_f * β)) *
          ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2) +
      (4 * G * lam * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
        2 * lam ^ 2 * ‖sobolevDivL δu_next‖ ^ 2 -
        2 * ⟪α • δp_next, lam • sobolevDivL δu_next⟫_ℝ) := by ring
  exact (hstep1.trans hring).trans_le
    ((add_le_add hflow_simp (sub_nonpos.mpr hmech_simp)).trans_eq (add_zero _))

/-- **Remark 1 (`arXiv:2407.13459`, p. 7)**: for any stabilization parameter `L > α² / (2 λ)`
(generalizing the canonical choice `L = α² / λ`), letting `β_0 = 1 / (M α²) + (c_f / α²) φ_0 > 0`
and `C_L = α² β_0 + L > 0`, the stabilized residual `r_n = δp_n - (α / L) ∇ · δu_n` satisfies
`L ‖r_{n+1}‖² + (1/M + c_f φ_0) ‖δp_{n+1}‖² + (2 Δt / μ_f) ‖K^{-1/2} δz_{n+1}‖²`
`  + 4 G ‖ε(δu_{n+1})‖² + (2 λ - α² / L) ‖∇ · δu_{n+1}‖² ≤ (L² / C_L) ‖r_n‖²`
with `2 λ - α² / L > 0` and contraction rate `0 < L / C_L < 1`. -/
theorem fixedStress_general_stabilization_bound {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt L : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hlam : 0 < lam) (hΔt : 0 < Δt) (hL : α ^ 2 / (2 * lam) < L)
    (δp_curr δp_next : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (δz_next : HDiv Ω)
    (δu_curr δu_next : SobolevH1Vec Ω)
    (hflow_p : ((1 / M + c_f * φ_0 + L) / Δt) * ‖δp_next‖ ^ 2 +
        (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ =
      (L / Δt) * ⟪δp_curr - (α / L) • sobolevDivL δu_curr, δp_next⟫_ℝ)
    (hflow_z : ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 =
      ⟪δp_next, HDiv.div δz_next⟫_ℝ)
    (hmech : 2 * G * ‖sobolevSymmStrainL δu_next‖ ^ 2 + lam * ‖sobolevDivL δu_next‖ ^ 2 -
      α * ⟪δp_next, sobolevDivL δu_next⟫_ℝ ≤ 0) :
    let C_L := 1 / M + c_f * φ_0 + L
    let r_curr := δp_curr - (α / L) • sobolevDivL δu_curr
    let r_next := δp_next - (α / L) • sobolevDivL δu_next
    L * ‖r_next‖ ^ 2 +
        (1 / M + c_f * φ_0) * ‖δp_next‖ ^ 2 +
        (2 * Δt / μ_f) * ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 +
        4 * G * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
        (2 * lam - α ^ 2 / L) * ‖sobolevDivL δu_next‖ ^ 2 ≤
      (L ^ 2 / C_L) * ‖r_curr‖ ^ 2 ∧
    0 < 2 * lam - α ^ 2 / L ∧
    0 < L ^ 2 / C_L ∧
    L ^ 2 / C_L < L := by
  intro C_L r_curr r_next
  have hL_pos : 0 < L := lt_trans (div_pos (sq_pos_of_ne_zero hα) (by positivity)) hL
  have hβ0_pos : 0 < 1 / M + c_f * φ_0 := by
    linarith only [div_pos zero_lt_one hM, mul_nonneg hcf hφ₀]
  have hCL_eq : C_L = 1 / M + c_f * φ_0 + L := rfl
  have hCL_pos : 0 < C_L := by linarith only [hCL_eq, hβ0_pos, hL_pos]
  have hyoung_flow : 0 ≤ (Real.sqrt C_L * ‖δp_next‖ - (L / Real.sqrt C_L) * ‖r_curr‖) ^ 2 :=
    sq_nonneg _
  have hrtCL : Real.sqrt C_L ≠ 0 := (Real.sqrt_pos.mpr hCL_pos).ne'
  have hsqCL : Real.sqrt C_L ^ 2 = C_L := Real.sq_sqrt hCL_pos.le
  have hcs_flow :
      L * ⟪r_curr, δp_next⟫_ℝ ≤ (C_L / 2) * ‖δp_next‖ ^ 2 + (L ^ 2 / (2 * C_L)) * ‖r_curr‖ ^ 2 := by
    have hinner : L * ⟪r_curr, δp_next⟫_ℝ ≤ L * (‖r_curr‖ * ‖δp_next‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hL_pos.le
    have hexp :
        (Real.sqrt C_L * ‖δp_next‖ - (L / Real.sqrt C_L) * ‖r_curr‖) ^ 2 =
          Real.sqrt C_L ^ 2 * ‖δp_next‖ ^ 2 + (L ^ 2 / Real.sqrt C_L ^ 2) * ‖r_curr‖ ^ 2 -
            2 * L * (‖r_curr‖ * ‖δp_next‖) := by
      field_simp [hrtCL]; ring
    rw [hexp, hsqCL] at hyoung_flow
    have hhalf_eq :
        (C_L / 2) * ‖δp_next‖ ^ 2 + (L ^ 2 / (2 * C_L)) * ‖r_curr‖ ^ 2 =
          (C_L * ‖δp_next‖ ^ 2 + (L ^ 2 / C_L) * ‖r_curr‖ ^ 2) / 2 := by
      field_simp [hCL_pos.ne']
    linarith only [hinner, hyoung_flow, hhalf_eq]
  have hflow_2dt :
      C_L * ‖δp_next‖ ^ 2 +
          (2 * Δt / μ_f) * ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 ≤
        (L ^ 2 / C_L) * ‖r_curr‖ ^ 2 := by
    have h1 : (C_L / Δt) * ‖δp_next‖ ^ 2 +
        (1 / μ_f) * ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 ≤
        (1 / Δt) * ((C_L / 2) * ‖δp_next‖ ^ 2 + (L ^ 2 / (2 * C_L)) * ‖r_curr‖ ^ 2) := by
      rw [hflow_z, real_inner_comm]
      have hmul := mul_le_mul_of_nonneg_left hcs_flow (div_nonneg zero_le_one hΔt.le)
      have hfp : (C_L / Δt) * ‖δp_next‖ ^ 2 + (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ =
          (1 / Δt) * (L * ⟪r_curr, δp_next⟫_ℝ) := by
        calc
          (C_L / Δt) * ‖δp_next‖ ^ 2 + (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ
              = ((1 / M + c_f * φ_0 + L) / Δt) * ‖δp_next‖ ^ 2 +
                  (1 / μ_f) * ⟪HDiv.div δz_next, δp_next⟫_ℝ := by rw [hCL_eq]
          _ = (L / Δt) * ⟪δp_curr - (α / L) • sobolevDivL δu_curr, δp_next⟫_ℝ := hflow_p
          _ = (1 / Δt) * (L * ⟪r_curr, δp_next⟫_ℝ) := by ring
      linarith only [hmul, hfp]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Δt)
    have hl : (2 * Δt) * ((C_L / Δt) * ‖δp_next‖ ^ 2 +
        (1 / μ_f) * ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2) =
        2 * C_L * ‖δp_next‖ ^ 2 +
          (2 * Δt / μ_f) * ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 := by
      field_simp [hΔt.ne']
    have hr : (2 * Δt) * ((1 / Δt) * ((C_L / 2) * ‖δp_next‖ ^ 2 +
        (L ^ 2 / (2 * C_L)) * ‖r_curr‖ ^ 2)) =
        C_L * ‖δp_next‖ ^ 2 + (L ^ 2 / C_L) * ‖r_curr‖ ^ 2 := by
      field_simp [hΔt.ne', hCL_pos.ne']
    rw [hl, hr] at h2
    linarith only [h2]
  have hmech_2 :
      4 * G * ‖sobolevSymmStrainL δu_next‖ ^ 2 + 2 * lam * ‖sobolevDivL δu_next‖ ^ 2 -
        2 * α * ⟪δp_next, sobolevDivL δu_next⟫_ℝ ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hmech (zero_le_two : (0 : ℝ) ≤ 2)
    linarith only [hmul]
  have hr_sq :
      L * ‖r_next‖ ^ 2 =
        L * ‖δp_next‖ ^ 2 - 2 * α * ⟪δp_next, sobolevDivL δu_next⟫_ℝ +
          (α ^ 2 / L) * ‖sobolevDivL δu_next‖ ^ 2 := by
    have hns := norm_sub_sq_real δp_next ((α / L) • sobolevDivL δu_next)
    have hsm_in := real_inner_smul_right δp_next (sobolevDivL δu_next) (α / L)
    have hsm_n := norm_smul (α / L) (sobolevDivL δu_next)
    have hα_sq : ‖α / L‖ ^ 2 = α ^ 2 / L ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, div_pow]
    have hr_def : r_next = δp_next - (α / L) • sobolevDivL δu_next := rfl
    rw [hr_def, hns, hsm_in, hsm_n, mul_pow, hα_sq]
    field_simp [hL_pos.ne']
  have hdiv_pos : 0 < 2 * lam - α ^ 2 / L := by
    rw [sub_pos, div_lt_iff₀ hL_pos]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * lam)).mp hL
    linarith only [h1]
  refine ⟨?_, hdiv_pos, div_pos (sq_pos_of_ne_zero hL_pos.ne') hCL_pos, ?_⟩
  · have hstep1 := congrArg
      (· +
        (1 / M + c_f * φ_0) * ‖δp_next‖ ^ 2 +
        (2 * Δt / μ_f) * ‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2 +
        4 * G * ‖sobolevSymmStrainL δu_next‖ ^ 2 +
        (2 * lam - α ^ 2 / L) * ‖sobolevDivL δu_next‖ ^ 2)
      hr_sq
    have hring_gen : ∀ x1 x2 x3 x4 x5 : ℝ,
        (L * x1 - 2 * α * x5 + (α ^ 2 / L) * x4) +
          (1 / M + c_f * φ_0) * x1 + (2 * Δt / μ_f) * x2 + 4 * G * x3 +
          (2 * lam - α ^ 2 / L) * x4 =
        ((1 / M + c_f * φ_0 + L) * x1 + (2 * Δt / μ_f) * x2) +
          (4 * G * x3 + 2 * lam * x4 - 2 * α * x5) := fun _ _ _ _ _ ↦ by ring
    have hring := hring_gen (‖δp_next‖ ^ 2)
      (‖invSqrtPermOp hK Ω.isOpen.measurableSet (HDiv.value δz_next)‖ ^ 2)
      (‖sobolevSymmStrainL δu_next‖ ^ 2)
      (‖sobolevDivL δu_next‖ ^ 2)
      ⟪δp_next, sobolevDivL δu_next⟫_ℝ
    exact (hstep1.trans hring).trans_le ((add_le_add hflow_2dt hmech_2).trans_eq (add_zero _))
  · rw [div_lt_iff₀ hCL_pos, hCL_eq]
    calc L ^ 2 = L * L := sq L
      _ < L * (1 / M + c_f * φ_0 + L) := mul_lt_mul_of_pos_left (by linarith only [hβ0_pos]) hL_pos

end MainContraction

end Papers.arxiv_2407_13459

end
