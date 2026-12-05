module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09742.CriterionReduction
public import Papers.arxiv_2405_09742.ExponentiatedO2NC
public import Papers.arxiv_2405_09742.OMDAndSGDM

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence Rates and Iteration Complexities of SGDM (`Theorem \ref{thm:sgdm}` and
`Section \ref{sec:sgdm}`)

This module combines the Exponentiated O2NC convergence theorem (`expO2NC_stationarityNorm_le`),
the direct explicit-OGD regret bound (`ogdExplicit_regret_le`), and the stationarity criterion
reductions (`CriterionReduction.lean`) to prove:
1. **`sgdm_stationarityNorm_le` (`Theorem \ref{thm:sgdm}`, `sgdm.tex:48-58`)**: explicit
   non-asymptotic expected `(c, ·)`-stationarity bound with constant `41` for SGDM with
   exponential random scaling (`ogdExplicitOCOStep`).
2. **`sgdm_iteration_complexity` (`sgdm.tex:60`)**:
   `O(max((G + σ)^3 ε⁻³, F* (G + σ)^2 c^{1/2} ε⁻(7/2)))` iteration complexity for
   `𝔼[‖∇F(x̄)‖_c] ≤ ε`.
3. **`sgdm_smooth_gradient_norm_le` (`sgdm.tex:64, 89`)**: automatic
   `O(F* H (G + σ)^2 ε⁻⁴ + (G + σ)^3 ε⁻³)` complexity for `𝔼[‖∇F(x̄)‖] ≤ 2ε` on `H`-smooth
   objectives via `c = H^2 / ε`.
4. **`sgdm_secondOrderSmooth_gradient_norm_le` (`sgdm.tex:64, 94`)**: automatic
   `O(F* √ρ (G + σ)^2 ε⁻(7/2) + (G + σ)^3 ε⁻³)` complexity for `𝔼[‖∇F(x̄)‖] ≤ 2ε` on
   `ρ`-second-order-smooth objectives via `c = ρ / 2`.

## Main declarations

- `sgdm_stationarityNorm_le`
- `sgdmRandomTrace_stationarityNorm_le`
- `sgdm_iteration_complexity`
- `sgdm_smooth_gradient_norm_le`
- `sgdm_secondOrderSmooth_gradient_norm_le`
- `sgdm_convergence_witness`

## Source correspondence

- `sgdm.tex`: `Theorem \ref{thm:sgdm}`, iteration complexity discussion (`sgdm.tex:60-94`).
- `appendix/sgdm_proof.tex`: proof of `Theorem \ref{thm:sgdm}` (`appendix/sgdm_proof.tex:118-160`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### Measurability and `L^2` stability of `ogdExplicitOCOStep` -/

section OGDActionStability

private lemma measurable_ogdExplicitActionSeq_hist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (β : ℝ) (ηSeq μSeq : ℕ → ℝ) (t k : ℕ) :
    Measurable (fun hist : Fin t → E ↦
      ogdExplicitActionSeq ηSeq μSeq
        (fun j ↦ if hj : j < t then β ^ (-(j + 1 : ℤ)) • hist ⟨j, hj⟩ else 0) k) := by
  induction k with
  | zero =>
      simp only [ogdExplicitActionSeq_zero]
      exact measurable_const
  | succ k ih =>
      simp only [ogdExplicitActionSeq_succ, ogdExplicitUpdate_def]
      have hg : Measurable (fun hist : Fin t → E ↦
          if hj : k < t then β ^ (-(k + 1 : ℤ)) • hist ⟨k, hj⟩ else 0) := by
        by_cases hk : k < t
        · simp only [hk, ↓reduceDIte]
          exact (measurable_pi_apply (⟨k, hk⟩ : Fin t)).const_smul _
        · simp only [hk, ↓reduceDIte]
          exact measurable_const
      exact (ih.sub (hg.const_smul _)).const_smul _

private lemma measurable_ogdExplicitOCOStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (β : ℝ) (ηSeq μSeq : ℕ → ℝ) (t : ℕ) :
    Measurable (ogdExplicitOCOStep (E := E) β ηSeq μSeq t) := by
  have heq : ogdExplicitOCOStep (E := E) β ηSeq μSeq t = fun hist : Fin t → E ↦
      ogdExplicitActionSeq ηSeq μSeq
        (fun k ↦ if hk : k < t then β ^ (-(k + 1 : ℤ)) • hist ⟨k, hk⟩ else 0) t :=
    funext fun hist ↦ ogdExplicitOCOStep_def β ηSeq μSeq t hist
  rw [heq]
  exact measurable_ogdExplicitActionSeq_hist β ηSeq μSeq t t

private lemma norm_ogdExplicitActionSeq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ηSeq μSeq : ℕ → ℝ} (hη_pos : ∀ k : ℕ, 0 < ηSeq k)
    (hη_anti : ∀ k : ℕ, ηSeq (k + 1) ≤ ηSeq k) (hμ_nn : ∀ k : ℕ, 0 ≤ μSeq k)
    (gTilde : ℕ → E) (t : ℕ) :
    ‖ogdExplicitActionSeq ηSeq μSeq gTilde t‖ ≤
      ∑ k ∈ Finset.range t, ηSeq k * ‖gTilde k‖ := by
  induction t with
  | zero =>
      simp [ogdExplicitActionSeq_zero]
  | succ t ih =>
      rw [ogdExplicitActionSeq_succ, ogdExplicitUpdate_def, Finset.sum_range_succ]
      have hηt : 0 < ηSeq t := hη_pos t
      have hηt1 : 0 < ηSeq (t + 1) := hη_pos (t + 1)
      have hdiff : 0 ≤ 1 / ηSeq (t + 1) - 1 / ηSeq t :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hηt1 (hη_anti t))
      let c : ℝ := 1 + ηSeq t * μSeq (t + 1) + ηSeq t * (1 / ηSeq (t + 1) - 1 / ηSeq t)
      have hc1 : 1 ≤ c := by
        dsimp only [c]
        have h1 : 0 ≤ ηSeq t * μSeq (t + 1) := mul_nonneg hηt.le (hμ_nn (t + 1))
        have h2 : 0 ≤ ηSeq t * (1 / ηSeq (t + 1) - 1 / ηSeq t) := mul_nonneg hηt.le hdiff
        linarith
      have hc_inv_nn : 0 ≤ c⁻¹ := inv_nonneg.mpr (zero_le_one.trans hc1)
      have hc_inv_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      rw [norm_smul, Real.norm_of_nonneg hc_inv_nn]
      calc c⁻¹ * ‖ogdExplicitActionSeq ηSeq μSeq gTilde t - ηSeq t • gTilde t‖
          ≤ 1 * ‖ogdExplicitActionSeq ηSeq μSeq gTilde t - ηSeq t • gTilde t‖ :=
            mul_le_mul_of_nonneg_right hc_inv_le (norm_nonneg _)
        _ = ‖ogdExplicitActionSeq ηSeq μSeq gTilde t - ηSeq t • gTilde t‖ := one_mul _
        _ ≤ ‖ogdExplicitActionSeq ηSeq μSeq gTilde t‖ + ‖ηSeq t • gTilde t‖ := norm_sub_le _ _
        _ = ‖ogdExplicitActionSeq ηSeq μSeq gTilde t‖ + ηSeq t * ‖gTilde t‖ := by
            rw [norm_smul, Real.norm_of_nonneg hηt.le]
        _ ≤ (∑ k ∈ Finset.range t, ηSeq k * ‖gTilde k‖) + ηSeq t * ‖gTilde t‖ := by
            linarith

private lemma norm_sq_sum_le_card_mul_sum_sq (f : ℕ → ℝ) (t : ℕ) :
    (∑ k ∈ Finset.range t, f k) ^ 2 ≤ (t : ℝ) * ∑ k ∈ Finset.range t, (f k) ^ 2 := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
    set m : ℝ := ∑ k ∈ Finset.range t, f k
    have hvar : 0 ≤ ∑ k ∈ Finset.range t, (f k - m / (t : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ k ∈ Finset.range t, (f k - m / (t : ℝ)) ^ 2 =
        (∑ k ∈ Finset.range t, (f k) ^ 2) - m ^ 2 / (t : ℝ) := by
      have h1 : ∀ k ∈ Finset.range t,
          (f k - m / (t : ℝ)) ^ 2 =
            (f k) ^ 2 - (2 * m / (t : ℝ)) * f k + (m / (t : ℝ)) ^ 2 := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      change (∑ k ∈ Finset.range t, (f k) ^ 2) - (2 * m / (t : ℝ)) * m +
        (t : ℝ) * (m / (t : ℝ)) ^ 2 = _
      field_simp [ht_pos.ne']
      ring
    rw [hexp] at hvar
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hvar) ht_pos.le
    rw [mul_div_cancel₀ _ ht_pos.ne'] at hmul
    exact hmul

private lemma measurable_expO2NC_trajectory
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Z] [Nonempty Z]
    (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E)
    (hoco : ∀ t : ℕ, Measurable (ocoStep t))
    (hgrad : Measurable (Function.uncurry gradEst)) (N : ℕ) :
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    let zExt : (Fin N → Z) → ℕ → Z := fun z k ↦
      if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z
    ∀ t : ℕ,
      Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
        expO2NCIterate ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t) ∧
      Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
        expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t) ∧
      Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
        expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t) := by
  intro sExt zExt t
  exact measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad N t

private lemma sgdm_grad_sq_integrable
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (x₀ : E)
    (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    {N t : ℕ} (htN : t < N) :
    let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
    let μZFin : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ μZ
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    let zExt : (Fin N → Z) → ℕ → Z := fun z k ↦
      if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z
    Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2) (μS.prod μZFin) ∧
    ∫ p : (Fin N → ℝ) × (Fin N → Z),
      ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2 ∂(μS.prod μZFin) ≤
      G ^ 2 + σ ^ 2 := by
  intro μS μZFin sExt zExt
  exact grad_sq_joint_integrable hF hG horacle ocoStep x₀ hoco htN

private lemma sgdm_action_sq_integrable
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ β η μ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η) (hμ : 0 ≤ μ)
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ) (x₀ : E) {N t : ℕ} (htN : t < N) :
    let ηSeq : ℕ → ℝ := fun k ↦ β ^ (k + 1) * η
    let μSeq : ℕ → ℝ := fun k ↦ β ^ (-(k + 1 : ℤ)) * μ
    let ocoStep := ogdExplicitOCOStep β ηSeq μSeq
    let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
    let μZFin : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ μZ
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    let zExt : (Fin N → Z) → ℕ → Z := fun z k ↦
      if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z
    Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2) (μS.prod μZFin) := by
  intro ηSeq μSeq ocoStep μS μZFin sExt zExt
  have hor := horacle
  rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨_, hμZ, hgrad_m, _, _, _, _⟩
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have hoco : ∀ k : ℕ, Measurable (ocoStep k) := measurable_ogdExplicitOCOStep β ηSeq μSeq
  have hj := measurable_expO2NC_trajectory ocoStep gradEst x₀ hoco hgrad_m N
  have hη_pos : ∀ k : ℕ, 0 < ηSeq k := fun k ↦ mul_pos (pow_pos hβ0 _) hη
  have hη_anti : ∀ k : ℕ, ηSeq (k + 1) ≤ ηSeq k := fun k ↦ by
    dsimp only [ηSeq]
    rw [pow_succ β (k + 1)]
    have hnn : 0 ≤ β ^ (k + 1) * η := mul_nonneg (pow_nonneg hβ0.le _) hη.le
    nlinarith [hβ1]
  have hμ_nn : ∀ k : ℕ, 0 ≤ μSeq k := fun k ↦ mul_nonneg (zpow_nonneg hβ0.le _) hμ
  have hdom : ∀ p : (Fin N → ℝ) × (Fin N → Z),
      ‖expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2 ≤
        ((t : ℝ) * η ^ 2) * ∑ k ∈ Finset.range t,
          ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖ ^ 2 := by
    intro p
    rw [expO2NCAction_ogdExplicitOCOStep_eq]
    have hnorm := norm_ogdExplicitActionSeq_le hη_pos hη_anti hμ_nn
      (fun k ↦ β ^ (-(k + 1 : ℤ)) •
        expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k) t
    have hsq1 :
        ‖ogdExplicitActionSeq ηSeq μSeq
            (fun k ↦ β ^ (-(k + 1 : ℤ)) •
              expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k) t‖ ^ 2 ≤
          (∑ k ∈ Finset.range t,
            ηSeq k * ‖β ^ (-(k + 1 : ℤ)) •
              expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (ogdExplicitActionSeq ηSeq μSeq
        (fun k ↦ β ^ (-(k + 1 : ℤ)) •
          expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k) t)]) hnorm
    have hterm_eq : ∀ k : ℕ,
        ηSeq k * ‖β ^ (-(k + 1 : ℤ)) •
          expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖ =
          η * ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖ := fun k ↦ by
      dsimp only [ηSeq]
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg hβ0.le _), zpow_neg,
        ← Nat.cast_add_one, zpow_natCast]
      have hpow_ne : β ^ (k + 1) ≠ 0 := pow_ne_zero _ hβ0.ne'
      have hc : β ^ (k + 1) * η * (β ^ (k + 1))⁻¹ = η := by field_simp [hpow_ne]
      rw [← mul_assoc, hc]
    simp_rw [hterm_eq] at hsq1
    have hcs := norm_sq_sum_le_card_mul_sum_sq
      (fun k ↦ η * ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖) t
    have hsum_eq : (t : ℝ) * ∑ k ∈ Finset.range t,
        (η * ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖) ^ 2 =
        ((t : ℝ) * η ^ 2) * ∑ k ∈ Finset.range t,
          ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖ ^ 2 := by
      have h1 : ∀ k ∈ Finset.range t,
          (η * ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖) ^ 2 =
            η ^ 2 * ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖ ^ 2 := fun _ _ ↦ by
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      ring
    linarith
  have hg_sum_int : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ((t : ℝ) * η ^ 2) * ∑ k ∈ Finset.range t,
        ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) k‖ ^ 2) (μS.prod μZFin) := by
    refine (integrable_finsetSum _ fun k hk ↦ ?_).const_mul _
    exact (sgdm_grad_sq_integrable hF hG horacle ocoStep x₀ hoco
      ((Finset.mem_range.mp hk).trans htN)).1
  refine hg_sum_int.mono' ((hj t).2.1.norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hdom p

end OGDActionStability

/-! ### Regret expectation bound and exponent algebra for `Theorem \ref{thm:sgdm}` -/

section SGDMConvergenceProofs

private lemma sgdm_expected_regret_le
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ D c β : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 < D) (hc : 0 ≤ c) (hGσ : 0 < G + σ)
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ) (x₀ : E) {N m : ℕ} (hmN : m ≤ N) :
    let α : ℝ := 1 - β
    let η : ℝ := 2 * D * Real.sqrt α / (G + σ)
    let μ : ℝ := 24 * c * D / α ^ 2
    let ηSeq : ℕ → ℝ := fun k ↦ β ^ (k + 1) * η
    let μSeq : ℕ → ℝ := fun k ↦ β ^ (-(k + 1 : ℤ)) * μ
    let ocoStep := ogdExplicitOCOStep β ηSeq μSeq
    let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
    let μZFin : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ μZ
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    let zExt : (Fin N → Z) → ℕ → Z := fun z k ↦
      if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z
    ∀ u : (Fin N → ℝ) → (Fin N → Z) → E,
      Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦ u p.1 p.2) →
      (∀ p : (Fin N → ℝ) × (Fin N → Z), ‖u p.1 p.2‖ ≤ D) →
      β ^ (m + 1) * ∫ p, ocoRegret
        (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
        (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2))
        m (u p.1 p.2) ∂(μS.prod μZFin) ≤
        2 * D * (G + σ) / Real.sqrt α + 12 * c * D ^ 3 / α ^ 2 := by
  intro α η μ ηSeq μSeq ocoStep μS μZFin sExt zExt u hu_meas hu
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨hσ_nn, hμZ, hgrad_m, _, _, _, _⟩
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have hα : 0 < α := sub_pos.mpr hβ1
  have hG_nn : 0 ≤ G := hG.nonneg
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hμ_nn : 0 ≤ μ := by dsimp only [μ]; positivity
  have hηSeq_pos : ∀ k : ℕ, 0 < ηSeq k := fun k ↦ mul_pos (pow_pos hβ0 _) hη_pos
  have hηSeq_anti : ∀ k : ℕ, ηSeq (k + 1) ≤ ηSeq k := fun k ↦ by
    dsimp only [ηSeq]; rw [pow_succ β (k + 1)]
    have hnn : 0 ≤ β ^ (k + 1) * η := mul_nonneg (pow_nonneg hβ0.le _) hη_pos.le
    nlinarith [hβ1]
  have hμSeq_nn : ∀ k : ℕ, 0 ≤ μSeq k := fun k ↦ mul_nonneg (zpow_nonneg hβ0.le _) hμ_nn
  have hoco : ∀ k : ℕ, Measurable (ocoStep k) := measurable_ogdExplicitOCOStep β ηSeq μSeq
  have hj := measurable_expO2NC_trajectory ocoStep gradEst x₀ hoco hgrad_m N
  have hact_int : ∀ t < N, Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2) (μS.prod μZFin) :=
    fun t htN ↦ sgdm_action_sq_integrable hβ0 hβ1 hη_pos hμ_nn hF hG horacle x₀ htN
  have hreg_int : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ocoRegret (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
        (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) m (u p.1 p.2))
      (μS.prod μZFin) := by
    simp_rw [ocoRegret_def, expO2NCLoss_def]
    refine integrable_finsetSum _ fun t ht ↦ ?_
    have htN : t < N := (Finset.mem_range.mp ht).trans_le hmN
    have hg_sq := (sgdm_grad_sq_integrable hF hG horacle ocoStep x₀ hoco htN).1
    have ha_sq := hact_int t htN
    have h1 : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
        ⟪β ^ (-(t + 1 : ℤ)) • expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t,
          expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t⟫_ℝ) (μS.prod μZFin) := by
      simp_rw [real_inner_smul_left]
      refine (((hg_sq.add ha_sq).div_const 2).const_mul (β ^ (-(t + 1 : ℤ)))).mono'
        ((measurable_inner_pair (hj t).2.2 (hj t).2.1).const_mul _).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zpow_nonneg hβ0.le _)]
      refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hβ0.le _)
      have hcs := abs_real_inner_le_norm (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t)
        (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t)
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ -
        ‖expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖)]
    have h3 : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
        ⟪β ^ (-(t + 1 : ℤ)) • expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t,
          u p.1 p.2⟫_ℝ) (μS.prod μZFin) := by
      simp_rw [real_inner_smul_left]
      refine ((((integrable_const (D ^ 2)).add hg_sq).div_const 2).const_mul
          (β ^ (-(t + 1 : ℤ)))).mono'
        ((measurable_inner_pair (hj t).2.2 hu_meas).const_mul _).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zpow_nonneg hβ0.le _)]
      refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hβ0.le _)
      have hcs := abs_real_inner_le_norm
        (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t) (u p.1 p.2)
      have hu_n := hu p
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (D - ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖),
        norm_nonneg (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t),
        norm_nonneg (u p.1 p.2)]
    have h4 : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
        (μSeq t / 2) * ‖u p.1 p.2‖ ^ 2) (μS.prod μZFin) := by
      refine (integrable_const ((μSeq t / 2) * D ^ 2)).mono'
        (measurable_const.mul (hu_meas.norm.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      have hμ2 : 0 ≤ μSeq t / 2 := div_nonneg (hμSeq_nn t) zero_le_two
      rw [Real.norm_of_nonneg (mul_nonneg hμ2 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [norm_nonneg (u p.1 p.2), hD]) (hu p)) hμ2
    exact ((h1.add (ha_sq.const_mul _)).sub (h3.add h4)).congr
      (Eventually.of_forall fun p ↦ by dsimp only [Pi.add_apply, Pi.sub_apply])
  have hpw : ∀ p : (Fin N → ℝ) × (Fin N → Z),
      ocoRegret (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
        (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) m (u p.1 p.2) ≤
      (2 / η + μ / 2) * D ^ 2 * β ^ (-(m + 1 : ℤ)) +
        (η / 2) * ∑ t ∈ Finset.range m,
          β ^ (-(t + 1 : ℤ)) * ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2 := by
    intro p
    let Δ : ℕ → E := expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)
    let gTilde : ℕ → E := fun t ↦
      β ^ (-(t + 1 : ℤ)) • expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t
    have hΔ0 : Δ 0 = 0 := by
      dsimp only [Δ]; rw [expO2NCAction_ogdExplicitOCOStep_eq, ogdExplicitActionSeq_zero]
    have hΔ_step : ∀ t : ℕ,
        Δ (t + 1) = ogdExplicitUpdate (ηSeq t) (ηSeq (t + 1)) (μSeq (t + 1)) (Δ t) (gTilde t) :=
      fun t ↦ by
        dsimp only [Δ, gTilde]
        rw [expO2NCAction_ogdExplicitOCOStep_eq, expO2NCAction_ogdExplicitOCOStep_eq,
          ogdExplicitActionSeq_succ]
    have hreg := ogdExplicit_regret_le hηSeq_pos hηSeq_anti hμSeq_nn hΔ0 hΔ_step m (u p.1 p.2)
    have hreg_eq : ocoRegret
        (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
        (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) m (u p.1 p.2) =
        ∑ t ∈ Finset.range m, (⟪gTilde t, Δ t - u p.1 p.2⟫_ℝ +
          (μSeq t / 2) * ‖Δ t‖ ^ 2 - (μSeq t / 2) * ‖u p.1 p.2‖ ^ 2) := by
      rw [ocoRegret_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [expO2NCLoss_def, expO2NCLoss_def]; dsimp only [Δ, gTilde]; rw [inner_sub_right]; ring
    rw [hreg_eq]
    have hu_sq : ‖u p.1 p.2‖ ^ 2 ≤ D ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (u p.1 p.2), hD]) (hu p)
    have hcoeff1 : (2 / ηSeq m + μSeq m / 2) * ‖u p.1 p.2‖ ^ 2 ≤
        (2 / η + μ / 2) * D ^ 2 * β ^ (-(m + 1 : ℤ)) := by
      have heq_c : 2 / ηSeq m + μSeq m / 2 = (2 / η + μ / 2) * β ^ (-(m + 1 : ℤ)) := by
        dsimp only [ηSeq, μSeq]; rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast]
        field_simp [pow_ne_zero (m + 1) hβ0.ne', hη_pos.ne']
      have hc_nn : 0 ≤ (2 / η + μ / 2) * β ^ (-(m + 1 : ℤ)) :=
        mul_nonneg (add_nonneg (div_nonneg zero_le_two hη_pos.le)
          (div_nonneg hμ_nn zero_le_two)) (zpow_nonneg hβ0.le _)
      calc (2 / ηSeq m + μSeq m / 2) * ‖u p.1 p.2‖ ^ 2
          = ((2 / η + μ / 2) * β ^ (-(m + 1 : ℤ))) * ‖u p.1 p.2‖ ^ 2 := by rw [heq_c]
        _ ≤ ((2 / η + μ / 2) * β ^ (-(m + 1 : ℤ))) * D ^ 2 :=
            mul_le_mul_of_nonneg_left hu_sq hc_nn
        _ = (2 / η + μ / 2) * D ^ 2 * β ^ (-(m + 1 : ℤ)) := by ring
    have hcoeff2 : (1 / 2) * ∑ t ∈ Finset.range m, ηSeq t * ‖gTilde t‖ ^ 2 =
        (η / 2) * ∑ t ∈ Finset.range m,
          β ^ (-(t + 1 : ℤ)) * ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2 := by
      have hterm : ∀ t ∈ Finset.range m, ηSeq t * ‖gTilde t‖ ^ 2 = η * (β ^ (-(t + 1 : ℤ)) *
          ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2) := fun t _ ↦ by
        dsimp only [ηSeq, gTilde]; rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg hβ0.le _),
          zpow_neg, ← Nat.cast_add_one, zpow_natCast]
        field_simp [pow_ne_zero (t + 1) hβ0.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring
    linarith
  have hg_int : ∀ t ∈ Finset.range m, Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      β ^ (-(t + 1 : ℤ)) * ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2)
      (μS.prod μZFin) := fun t ht ↦
    ((sgdm_grad_sq_integrable hF hG horacle ocoStep x₀ hoco
      ((Finset.mem_range.mp ht).trans_le hmN)).1).const_mul _
  have hint_le : ∫ p, ocoRegret
      (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
      (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) m (u p.1 p.2) ∂(μS.prod μZFin) ≤
      (2 / η + μ / 2) * D ^ 2 * β ^ (-(m + 1 : ℤ)) +
        (η / 2) * (G ^ 2 + σ ^ 2) * ∑ t ∈ Finset.range m, β ^ (-(t + 1 : ℤ)) := by
    have hrhs_int : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
        (2 / η + μ / 2) * D ^ 2 * β ^ (-(m + 1 : ℤ)) + (η / 2) * ∑ t ∈ Finset.range m,
          β ^ (-(t + 1 : ℤ)) * ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2)
        (μS.prod μZFin) :=
      (integrable_const _).add ((integrable_finsetSum _ hg_int).const_mul _)
    have h1 := integral_mono hreg_int hrhs_int hpw
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ hg_int).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ hg_int] at h1
    have hsum_le : ∑ t ∈ Finset.range m, ∫ p, β ^ (-(t + 1 : ℤ)) *
          ‖expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2 ∂(μS.prod μZFin) ≤
        (∑ t ∈ Finset.range m, β ^ (-(t + 1 : ℤ))) * (G ^ 2 + σ ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (sgdm_grad_sq_integrable hF hG horacle ocoStep x₀ hoco
        ((Finset.mem_range.mp ht).trans_le hmN)).2 (zpow_nonneg hβ0.le _)
    nlinarith [hη_pos]
  have hmul_pow : β ^ (m + 1) * ∫ p, ocoRegret
      (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
      (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) m (u p.1 p.2) ∂(μS.prod μZFin) ≤
      (2 / η + μ / 2) * D ^ 2 + η * (G ^ 2 + σ ^ 2) / (2 * α) := by
    have hpow_pos : 0 < β ^ (m + 1) := pow_pos hβ0 _
    have h1 := mul_le_mul_of_nonneg_left hint_le hpow_pos.le
    have hc1 : β ^ (m + 1) * ((2 / η + μ / 2) * D ^ 2 * β ^ (-(m + 1 : ℤ))) =
        (2 / η + μ / 2) * D ^ 2 := by
      rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast]; field_simp [hpow_pos.ne']
    have hgeom : β ^ (m + 1) * ∑ t ∈ Finset.range m, β ^ (-(t + 1 : ℤ)) ≤ 1 / α := by
      rw [Finset.mul_sum]
      have hterm : ∀ t ∈ Finset.range m,
          β ^ (m + 1) * β ^ (-(t + 1 : ℤ)) = β ^ (m - t) := fun t ht ↦ by
        have htm : t < m := Finset.mem_range.mp ht
        rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast]
        calc β ^ (m + 1) * (β ^ (t + 1))⁻¹
            = (β ^ (m - t) * β ^ (t + 1)) * (β ^ (t + 1))⁻¹ := by
                rw [← pow_add, show (m - t) + (t + 1) = m + 1 by omega]
          _ = β ^ (m - t) := mul_inv_cancel_right₀ (pow_ne_zero _ hβ0.ne') _
      have hrev : ∑ t ∈ Finset.range m, β ^ (m - t) = ∑ k ∈ Finset.range m, β ^ (k + 1) := by
        rw [show ∑ t ∈ Finset.range m, β ^ (m - t) =
            ∑ t ∈ Finset.range m, β ^ ((m - 1 - t) + 1) from
          Finset.sum_congr rfl fun t ht ↦ by
            have := Finset.mem_range.mp ht; congr 1; omega]
        exact Finset.sum_range_reflect (fun k ↦ β ^ (k + 1)) m
      rw [Finset.sum_congr rfl hterm, hrev, le_div_iff₀ hα]
      have h2 : ∑ k ∈ Finset.range m, β ^ (k + 1) = β * ∑ k ∈ Finset.range m, β ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      have h1 : (∑ k ∈ Finset.range m, β ^ (k + 1)) * α = β * (1 - β ^ m) := by
        rw [h2]; have hg := geom_sum_mul β m; dsimp only [α]; nlinarith
      rw [h1]; nlinarith [mul_nonneg hβ0.le (pow_nonneg hβ0.le m)]
    have hc2 :
        β ^ (m + 1) * ((η / 2) * (G ^ 2 + σ ^ 2) * ∑ t ∈ Finset.range m, β ^ (-(t + 1 : ℤ))) ≤
          η * (G ^ 2 + σ ^ 2) / (2 * α) := by
      calc β ^ (m + 1) * ((η / 2) * (G ^ 2 + σ ^ 2) * ∑ t ∈ Finset.range m, β ^ (-(t + 1 : ℤ)))
          = ((η / 2) * (G ^ 2 + σ ^ 2)) *
              (β ^ (m + 1) * ∑ t ∈ Finset.range m, β ^ (-(t + 1 : ℤ))) := by ring
        _ ≤ ((η / 2) * (G ^ 2 + σ ^ 2)) * (1 / α) := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = η * (G ^ 2 + σ ^ 2) / (2 * α) := by field_simp [hα.ne']
    linarith
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hterm1 : (2 / η) * D ^ 2 = D * (G + σ) / Real.sqrt α := by
    dsimp only [η]; field_simp [hD.ne', hsqrt_pos.ne', hGσ.ne']
  have hterm2 : (μ / 2) * D ^ 2 = 12 * c * D ^ 3 / α ^ 2 := by dsimp only [μ]; ring
  have hterm3 : η * (G ^ 2 + σ ^ 2) / (2 * α) ≤ D * (G + σ) / Real.sqrt α := by
    have hsq_le : G ^ 2 + σ ^ 2 ≤ (G + σ) ^ 2 := by nlinarith
    have heq : η * (G ^ 2 + σ ^ 2) / (2 * α) =
        (D / Real.sqrt α) * ((G ^ 2 + σ ^ 2) / (G + σ)) := by
      dsimp only [η]
      conv_lhs => rhs; rhs; rw [← Real.mul_self_sqrt hα.le]
      field_simp [hsqrt_pos.ne', hGσ.ne']
    rw [heq]
    have hdiv_le : (G ^ 2 + σ ^ 2) / (G + σ) ≤ G + σ := (div_le_iff₀ hGσ).mpr (by nlinarith)
    calc (D / Real.sqrt α) * ((G ^ 2 + σ ^ 2) / (G + σ))
        ≤ (D / Real.sqrt α) * (G + σ) :=
          mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hD.le hsqrt_pos.le)
      _ = D * (G + σ) / Real.sqrt α := by ring
  have h2D : 2 * D * (G + σ) / Real.sqrt α =
      D * (G + σ) / Real.sqrt α + D * (G + σ) / Real.sqrt α := by ring
  rw [add_mul] at hmul_pow; linarith

private lemma three_le_N_of_rpow_le_half {N : ℕ} (hN : 1 ≤ N)
    (h : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2) : 3 ≤ N := by
  by_contra hlt
  have hcases : N = 1 ∨ N = 2 := by omega
  rcases hcases with rfl | rfl
  · norm_num at h
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
    have hpow := pow_le_pow_left₀ hpos.le h 3
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(2 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num)] at hpow
    have hexp : (-(2 : ℝ) / 3) * (3 : ℕ) = (-2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_two] at hpow
    norm_num at hpow

private lemma sgdm_rpow_bounds {FStar Gσ c : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hFStar : 0 < FStar) (hGσ : 0 < Gσ) (hc : 0 < c) :
    let A : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
    let B : ℝ := FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
      (Gσ ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))
    let α : ℝ := max A B
    let T₁ : ℝ := Gσ / (N : ℝ) ^ ((1 : ℝ) / 3)
    let T₂ : ℝ := FStar ^ ((2 : ℝ) / 7) * Gσ ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7) /
      (N : ℝ) ^ ((2 : ℝ) / 7)
    Gσ / (α * N) ≤ T₁ ∧
      c * FStar ^ 2 / (Gσ ^ 2 * α ^ 3 * (N : ℝ) ^ 2) ≤ T₂ ∧
      Gσ * Real.sqrt α ≤ T₁ + T₂ := by
  intro A B α T₁ T₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have h1 : Gσ / (α * N) ≤ T₁ := by
    have hAN : A * (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 3) := by
      calc A * (N : ℝ) = (N : ℝ) ^ (-(2 : ℝ) / 3) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (-(2 : ℝ) / 3 + 1) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ ((1 : ℝ) / 3) := by congr 1; norm_num
    calc Gσ / (α * N) ≤ Gσ / (A * N) :=
          div_le_div_of_nonneg_left hGσ.le (mul_pos hA_pos hN_pos)
            (mul_le_mul_of_nonneg_right (le_max_left A B) hN_pos.le)
      _ = T₁ := by rw [hAN]
  have h2 : c * FStar ^ 2 / (Gσ ^ 2 * α ^ 3 * (N : ℝ) ^ 2) ≤ T₂ := by
    have hB_pow : B ^ 3 = FStar ^ ((12 : ℝ) / 7) * c ^ ((6 : ℝ) / 7) /
        (Gσ ^ ((18 : ℝ) / 7) * (N : ℝ) ^ ((12 : ℝ) / 7)) := by
      dsimp only [B]
      rw [div_pow, mul_pow, mul_pow, ← Real.rpow_natCast (FStar ^ _), ← Real.rpow_mul hFStar.le,
        ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc.le, ← Real.rpow_natCast (Gσ ^ _),
        ← Real.rpow_mul hGσ.le, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
      norm_num
    have hB3 : Gσ ^ 2 * B ^ 3 * (N : ℝ) ^ 2 * T₂ = c * FStar ^ 2 := by
      dsimp only [T₂]; rw [hB_pow]
      have hG_ne : Gσ ^ ((18 : ℝ) / 7) ≠ 0 := (Real.rpow_pos_of_pos hGσ _).ne'
      have hN12_ne : (N : ℝ) ^ ((12 : ℝ) / 7) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      have hN2_ne : (N : ℝ) ^ ((2 : ℝ) / 7) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      field_simp [hG_ne, hN12_ne, hN2_ne]
      have hF_c : FStar ^ ((12 : ℝ) / 7) * FStar ^ ((2 : ℝ) / 7) = FStar ^ 2 := by
        rw [← Real.rpow_add hFStar, show (12 : ℝ) / 7 + 2 / 7 =
          (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hc_c : c ^ ((6 : ℝ) / 7) * c ^ ((1 : ℝ) / 7) = c := by
        rw [← Real.rpow_add hc, show (6 : ℝ) / 7 + 1 / 7 = 1 by norm_num, Real.rpow_one]
      have hG_c : Gσ ^ 2 * Gσ ^ ((4 : ℝ) / 7) = Gσ ^ ((18 : ℝ) / 7) := by
        rw [← Real.rpow_natCast Gσ 2, ← Real.rpow_add hGσ]; congr 1; norm_num
      have hN_c : (N : ℝ) ^ 2 = (N : ℝ) ^ ((12 : ℝ) / 7) * (N : ℝ) ^ ((2 : ℝ) / 7) := by
        rw [← Real.rpow_add hN_pos, show (12 : ℝ) / 7 + 2 / 7 =
          (2 : ℕ) by norm_num, Real.rpow_natCast]
      calc Gσ ^ 2 * FStar ^ ((12 : ℝ) / 7) * c ^ ((6 : ℝ) / 7) * (N : ℝ) ^ 2 *
              FStar ^ ((2 : ℝ) / 7) * Gσ ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7)
          = (Gσ ^ 2 * Gσ ^ ((4 : ℝ) / 7)) * (N : ℝ) ^ 2 * (c ^ ((6 : ℝ) / 7) * c ^ ((1 : ℝ) / 7)) *
              (FStar ^ ((12 : ℝ) / 7) * FStar ^ ((2 : ℝ) / 7)) := by ring
        _ = Gσ ^ ((18 : ℝ) / 7) * (N : ℝ) ^ ((12 : ℝ) / 7) * (N : ℝ) ^ ((2 : ℝ) / 7) *
              c * FStar ^ 2 := by rw [hG_c, hN_c, hc_c, hF_c]; ring
    have hBeq : c * FStar ^ 2 / (Gσ ^ 2 * B ^ 3 * (N : ℝ) ^ 2) = T₂ := by
      rw [← hB3]; have hden : Gσ ^ 2 * B ^ 3 * (N : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hden]
    have hα3 : B ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ hB_pos.le (le_max_right A B) 3
    calc c * FStar ^ 2 / (Gσ ^ 2 * α ^ 3 * (N : ℝ) ^ 2)
        ≤ c * FStar ^ 2 / (Gσ ^ 2 * B ^ 3 * (N : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα3 (sq_nonneg _)) (sq_nonneg _))
      _ = T₂ := hBeq
  have h3 : Gσ * Real.sqrt α ≤ T₁ + T₂ := by
    have hsqrtA : Gσ * Real.sqrt A = T₁ := by
      dsimp only [A, T₁]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le,
        show (-(2 : ℝ) / 3) * (1 / 2 : ℝ) = -((1 : ℝ) / 3) by norm_num,
        Real.rpow_neg hN_pos.le, ← div_eq_mul_inv]
    have hsqrtB : Gσ * Real.sqrt B = T₂ := by
      dsimp only [B, T₂]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hFStar.le, ← Real.rpow_mul hc.le, ← Real.rpow_mul hGσ.le,
        ← Real.rpow_mul hN_pos.le, show ((4 : ℝ) / 7) * (1 / 2 : ℝ) = 2 / 7 by norm_num,
        show ((2 : ℝ) / 7) * (1 / 2 : ℝ) = 1 / 7 by norm_num,
        show ((6 : ℝ) / 7) * (1 / 2 : ℝ) = 3 / 7 by norm_num]
      have hG3_ne : Gσ ^ ((3 : ℝ) / 7) ≠ 0 := (Real.rpow_pos_of_pos hGσ _).ne'
      have hN2_ne : (N : ℝ) ^ ((2 : ℝ) / 7) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      field_simp [hG3_ne, hN2_ne]; symm
      rw [← Real.rpow_add hGσ, show (3 : ℝ) / 7 + 4 / 7 = 1 by norm_num, Real.rpow_one]
    have hmax_le : Real.sqrt α ≤ Real.sqrt A + Real.sqrt B := by
      dsimp only [α]
      rcases le_total A B with hAB | hBA
      · rw [max_eq_right hAB]; linarith [Real.sqrt_nonneg A]
      · rw [max_eq_left hBA]; linarith [Real.sqrt_nonneg B]
    calc Gσ * Real.sqrt α ≤ Gσ * (Real.sqrt A + Real.sqrt B) :=
          mul_le_mul_of_nonneg_left hmax_le hGσ.le
      _ = T₁ + T₂ := by rw [mul_add, hsqrtA, hsqrtB]
  exact ⟨h1, h2, h3⟩

private lemma stationarityNorm_eq_zero_of_lipschitz_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : Differentiable ℝ F)
    (hG : IsLipschitzObjective 0 F) (x : E) :
    stationarityNorm F c x = 0 := by
  have h1 := stationarityNorm_nonneg F hc x
  have h2 := (stationarityNorm_le_norm_gradient F hc x).trans (hG.norm_gradient_le hF x)
  linarith

private lemma stationarityNorm_eq_zero_of_subopt_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} {x₀ : E} {c : ℝ} (hc : 0 ≤ c)
    (hbdd : HasBoundedSuboptimality F x₀ 0) :
    stationarityNorm F c x₀ = 0 := by
  rw [hasBoundedSuboptimality_def] at hbdd
  have hmin_on : IsMinOn F Set.univ x₀ := fun x _ ↦ sub_nonpos.mp (hbdd x)
  have hmin : IsLocalMin F x₀ := hmin_on.isLocalMin Filter.univ_mem
  have hg0 : gradient F x₀ = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
  have h1 := stationarityNorm_nonneg F hc x₀
  have h2 := stationarityNorm_le_norm_gradient F hc x₀
  rw [hg0, norm_zero] at h2; linarith

private lemma expO2NCAvg_ogdExplicit_eta_zero
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (μSeq : ℕ → ℝ) (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) (n : ℕ) :
    expO2NCAvg (ogdExplicitOCOStep β (fun _ ↦ 0) μSeq) gradEst x₀ β s z n = x₀ := by
  have hact0 : ∀ (gTilde : ℕ → E) (t : ℕ), ogdExplicitActionSeq (fun _ ↦ 0) μSeq gTilde t = 0 := by
    intro gTilde t
    induction t with
    | zero => exact ogdExplicitActionSeq_zero _ _ _
    | succ t ih => simp [ogdExplicitActionSeq_succ, ih, ogdExplicitUpdate_def]
  have hoco0 : ∀ (t : ℕ) (hist : Fin t → E),
      ogdExplicitOCOStep β (fun _ ↦ 0) μSeq t hist = 0 := fun t hist ↦ by
    rw [ogdExplicitOCOStep_def]
    exact hact0 _ t
  have hiter : ∀ t : ℕ,
      expO2NCIterate (ogdExplicitOCOStep β (fun _ ↦ 0) μSeq) gradEst x₀ s z t = x₀ := by
    intro t
    induction t with
    | zero => exact expO2NCIterate_zero _ _ _ _ _
    | succ t ih =>
        rw [expO2NCIterate_succ, expO2NCAction_def, hoco0, smul_zero, add_zero, ih]
  rw [expO2NCAvg_def]
  simp_rw [hiter, ← Finset.sum_smul, sum_expO2NCWeight hβ0 hβ1 n, one_smul]

/-- **Theorem 4.2 (`\label{thm:sgdm}`, `sgdm.tex:48-58`, `appendix/sgdm_proof.tex:118-160`):**
Under `Assumption \ref{as:optimization}` (`hF`, `hG`, `hbdd`, `horacle`) with `c > 0` and `N ≥ 1`
large enough that `α ≤ 1 / 2`, Exponentiated O2NC instantiated with the explicit unconstrained OGD
update (`ogdExplicitOCOStep`) achieves:
`𝔼[‖∇F(x̄)‖_c] ≤ 41 * ((G + σ) / N^(1/3) + (FStar^(2/7) * (G + σ)^(4/7) * c^(1/7)) / N^(2/7))`. -/
theorem sgdm_stationarityNorm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {G σ FStar c : ℝ} {F : E → ℝ}
    (gradEst : E → Z → E) (x₀ : E) (μZ : Measure Z)
    {N : ℕ} (hN : 1 ≤ N) (hc : 0 < c)
    (hF : Differentiable ℝ F)
    (hG : IsLipschitzObjective G F)
    (hbdd : HasBoundedSuboptimality F x₀ FStar)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (hα_le :
      max ((N : ℝ) ^ (-(2 : ℝ) / 3))
        (FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
          ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))) ≤ 1 / 2) :
    let α : ℝ := max ((N : ℝ) ^ (-(2 : ℝ) / 3))
      (FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
        ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7)))
    let β : ℝ := 1 - α
    let η : ℝ := 2 * FStar / ((G + σ) ^ 2 * N)
    let μ : ℝ := 24 * FStar * c / ((G + σ) * α ^ ((5 : ℝ) / 2) * N)
    let ηSeq : ℕ → ℝ := fun t ↦ β ^ (t + 1) * η
    let μSeq : ℕ → ℝ := fun t ↦ β ^ (-(t + 1 : ℤ)) * μ
    let ocoStep := ogdExplicitOCOStep β ηSeq μSeq
    let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
    let μZFin : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ μZ
    let μAll : Measure ((Fin N → ℝ) × (Fin N → Z) × Fin N) :=
      μS.prod (μZFin.prod (ProbabilityTheory.uniformFinMeasure N hN))
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    let zExt : (Fin N → Z) → ℕ → Z := fun z k ↦
      if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z
    ∫ ω, stationarityNorm F c
      (expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1) ∂μAll ≤
      41 * ((G + σ) / (N : ℝ) ^ ((1 : ℝ) / 3) +
        (FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7)) /
          (N : ℝ) ^ ((2 : ℝ) / 7)) := by
  intro α β η μ ηSeq μSeq ocoStep μS μZFin μAll sExt zExt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hN3 : 3 ≤ N := three_le_N_of_rpow_le_half hN ((le_max_left _ _).trans hα_le)
  have hN3_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hα_pos : 0 < α := lt_max_of_lt_left (by positivity)
  have hα_half : α ≤ 1 / 2 := hα_le
  have hβ0 : 0 < β := by dsimp only [β]; linarith [hα_half]
  have hβ1 : β < 1 := by dsimp only [β]; linarith [hα_pos]
  have hβ_half : 1 / 2 ≤ β := by dsimp only [β]; linarith [hα_half]
  have hG_nn : 0 ≤ G := hG.nonneg
  have hFStar_nn : 0 ≤ FStar := hbdd.nonneg
  have hor := horacle
  rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨hσ_nn, hμZ, hgrad_m, _, _, _, _⟩
  have hGσ_nn : 0 ≤ G + σ := add_nonneg hG_nn hσ_nn
  have hRHS_nn : 0 ≤ 41 * ((G + σ) / (N : ℝ) ^ ((1 : ℝ) / 3) +
      (FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7)) /
        (N : ℝ) ^ ((2 : ℝ) / 7)) := by positivity
  by_cases hGσ0 : G + σ = 0
  · have hG0 : G = 0 := by linarith
    have hint0 : (fun ω : (Fin N → ℝ) × (Fin N → Z) × Fin N ↦ stationarityNorm F c
        (expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1)) = fun _ ↦ 0 :=
      funext fun ω ↦ stationarityNorm_eq_zero_of_lipschitz_zero hc.le hF (hG0 ▸ hG) _
    rw [hint0, integral_zero]
    exact hRHS_nn
  have hGσ : 0 < G + σ := lt_of_le_of_ne hGσ_nn (Ne.symm hGσ0)
  by_cases hF0 : FStar = 0
  · have hη0 : η = 0 := by dsimp only [η]; simp [hF0]
    have hηSeq0 : ηSeq = fun _ ↦ 0 := funext fun t ↦ by dsimp only [ηSeq]; rw [hη0, mul_zero]
    have havg : ∀ ω : (Fin N → ℝ) × (Fin N → Z) × Fin N,
        expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1 = x₀ := fun ω ↦ by
      dsimp only [ocoStep]
      rw [hηSeq0]
      exact expO2NCAvg_ogdExplicit_eta_zero hβ0.le hβ1 μSeq gradEst x₀ _ _ _
    have hint0 : (fun ω : (Fin N → ℝ) × (Fin N → Z) × Fin N ↦ stationarityNorm F c
        (expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1)) = fun _ ↦ 0 :=
      funext fun ω ↦ by rw [havg ω, stationarityNorm_eq_zero_of_subopt_zero hc.le (hF0 ▸ hbdd)]
    rw [hint0, integral_zero]
    exact hRHS_nn
  have hFStar : 0 < FStar := lt_of_le_of_ne hFStar_nn (Ne.symm hF0)
  let D : ℝ := FStar / ((G + σ) * Real.sqrt α * N)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hη_eq : η = 2 * D * Real.sqrt α / (G + σ) := by
    dsimp only [η, D]; field_simp [hGσ.ne', hsqrt_pos.ne', hN_pos.ne']
  have hμ_eq : μ = 24 * c * D / α ^ 2 := by
    have hα52 : α ^ ((5 : ℝ) / 2) = α ^ 2 * Real.sqrt α := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast α 2, ← Real.rpow_add hα_pos]; congr 1; norm_num
    dsimp only [μ, D]; rw [hα52]
    field_simp [hGσ.ne', hα_pos.ne', hsqrt_pos.ne', hN_pos.ne']
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hμ_nn : 0 ≤ μ := by rw [hμ_eq]; positivity
  have hoco : ∀ t : ℕ, Measurable (ocoStep t) := measurable_ogdExplicitOCOStep β ηSeq μSeq
  have hint : ∀ t < N, Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2) t‖ ^ 2) (μS.prod μZFin) :=
    fun t htN ↦ sgdm_action_sq_integrable hβ0 hβ1 hη_pos hμ_nn hF hG horacle x₀ htN
  have hmain := expO2NC_stationarityNorm_le ocoStep gradEst x₀ μZ hN hβ0 hβ1 hD_pos hc.le
    hF hG hbdd horacle hoco hint
  have h1β : 1 - β = α := by dsimp only [β]; ring
  have hμSeq_eq : (fun t : ℕ ↦ (24 * c * D / α ^ 2) * β ^ (-(t + 1 : ℤ))) = μSeq := by
    ext t; dsimp only [μSeq]; rw [← hμ_eq]; ring
  dsimp only at hmain; rw [h1β, hμSeq_eq] at hmain
  let u : (Fin N → ℝ) → (Fin N → Z) → ℕ → E := fun s z n ↦ expO2NCComparator D β
    (fun t ↦ gradient F (expO2NCIterate ocoStep gradEst x₀ (sExt s) (zExt z) (t + 1))) n
  have hj := measurable_expO2NC_trajectory ocoStep gradEst x₀ hoco hgrad_m N
  have hu_meas : ∀ n : ℕ, Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦ u p.1 p.2 n) :=
    fun n ↦ by
      dsimp only [u]; simp_rw [expO2NCComparator_def]
      have hv : Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
          ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t •
            gradient F (expO2NCIterate ocoStep gradEst x₀ (sExt p.1) (zExt p.2) (t + 1))) :=
        Finset.measurable_sum _ fun t _ ↦
          ((gradient_measurable_of_differentiable hF).comp (hj (t + 1)).1).const_smul _
      exact (measurable_const.div hv.norm).smul hv
  let R : ℝ := 2 * D * (G + σ) / Real.sqrt α + 12 * c * D ^ 3 / α ^ 2
  have hreg_m : ∀ m ≤ N, ∀ n : ℕ, β ^ (m + 1) * ∫ p, ocoRegret
      (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
      (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) m (u p.1 p.2 n)
      ∂(μS.prod μZFin) ≤ R := fun m hmN n ↦ by
    have hraw := sgdm_expected_regret_le hβ0 hβ1 hD_pos hc.le hGσ hF hG horacle x₀ hmN
      (fun s z ↦ u s z n) (hu_meas n) (fun p ↦ norm_expO2NCComparator_le hD_pos.le β _ n)
    dsimp only at hraw
    rw [h1β, show (fun k : ℕ ↦ β ^ (k + 1) * (2 * D * Real.sqrt α / (G + σ))) = ηSeq from
        funext fun k ↦ by dsimp only [ηSeq]; rw [← hη_eq],
      show (fun k : ℕ ↦ β ^ (-(k + 1 : ℤ)) * (24 * c * D / α ^ 2)) = μSeq from
        funext fun k ↦ by dsimp only [μSeq]; rw [← hμ_eq]] at hraw
    exact hraw
  have hreg_N := hreg_m N (le_refl N) (N - 1)
  have hreg_n : ∀ n ∈ Finset.range N, β ^ (n + 1) * ∫ p, ocoRegret
      (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
      (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) (n + 1) (u p.1 p.2 n)
      ∂(μS.prod μZFin) ≤ 2 * R := fun n hn ↦ by
    have h1 := hreg_m (n + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hn)) n
    rw [show β ^ ((n + 1) + 1) = β * β ^ (n + 1) by ring, mul_assoc] at h1
    set I : ℝ := β ^ (n + 1) * ∫ p, ocoRegret
      (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
      (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2))
      (n + 1) (u p.1 p.2 n) ∂(μS.prod μZFin)
    have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
    by_cases hI : 0 ≤ I
    · linarith [mul_le_mul_of_nonneg_right hβ_half hI]
    · linarith
  have hreg_tot : (β ^ (N + 1) * ∫ p, ocoRegret
        (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
        (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) N (u p.1 p.2 (N - 1))
        ∂(μS.prod μZFin) +
      α * ∑ n ∈ Finset.range N, β ^ (n + 1) * ∫ p, ocoRegret
        (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
        (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) (n + 1) (u p.1 p.2 n)
        ∂(μS.prod μZFin)) / (D * N) ≤
      2 * (G + σ) / (N * Real.sqrt α) + 12 * c * D ^ 2 / (α ^ 2 * N) +
        4 * (G + σ) * Real.sqrt α + 24 * c * D ^ 2 / α := by
    have hsum_le : ∑ n ∈ Finset.range N, β ^ (n + 1) * ∫ p, ocoRegret
        (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
        (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) (n + 1) (u p.1 p.2 n)
        ∂(μS.prod μZFin) ≤ (N : ℝ) * (2 * R) :=
      (Finset.sum_le_sum hreg_n).trans_eq (by rw [Finset.sum_const, Finset.card_range,
        nsmul_eq_mul])
    have hnum_le : β ^ (N + 1) * ∫ p, ocoRegret
          (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
          (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) N (u p.1 p.2 (N - 1))
          ∂(μS.prod μZFin) +
        α * ∑ n ∈ Finset.range N, β ^ (n + 1) * ∫ p, ocoRegret
          (expO2NCLoss β μSeq (expO2NCGrad ocoStep gradEst x₀ (sExt p.1) (zExt p.2)))
          (expO2NCAction ocoStep gradEst x₀ (sExt p.1) (zExt p.2)) (n + 1) (u p.1 p.2 n)
          ∂(μS.prod μZFin) ≤ (1 + 2 * α * N) * R := by
      nlinarith [mul_le_mul_of_nonneg_left hsum_le hα_pos.le]
    have hdiv_le : ((1 + 2 * α * N) * R) / (D * N) =
        2 * (G + σ) / (N * Real.sqrt α) + 12 * c * D ^ 2 / (α ^ 2 * N) +
          4 * (G + σ) * Real.sqrt α + 24 * c * D ^ 2 / α := by
      dsimp only [R]; field_simp [hD_pos.ne', hN_pos.ne', hsqrt_pos.ne', hα_pos.ne']
      rw [Real.sq_sqrt hα_pos.le]; ring
    exact (div_le_div_of_nonneg_right hnum_le (mul_pos hD_pos hN_pos).le).trans_eq hdiv_le
  have hFDN : FStar / (D * N) = (G + σ) * Real.sqrt α := by
    dsimp only [D]; field_simp [hGσ.ne', hsqrt_pos.ne', hN_pos.ne']
  have hsqrt_ge_α : α ≤ Real.sqrt α := by
    have h1 : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
    have hle1 : Real.sqrt α ≤ 1 := by nlinarith [show α ≤ 1 by linarith [hα_half]]
    nlinarith
  have hterm_inv_sqrt : 2 * (G + σ) / (N * Real.sqrt α) ≤ 2 * ((G + σ) / (α * N)) := by
    rw [show 2 * (G + σ) / (N * Real.sqrt α) = 2 * ((G + σ) / (Real.sqrt α * N)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hGσ.le (mul_pos hα_pos hN_pos)
      (mul_le_mul_of_nonneg_right hsqrt_ge_α hN_pos.le)) zero_le_two
  have hterm_2Gσ : (2 * G + σ) / (α * N) ≤ 2 * ((G + σ) / (α * N)) := by
    rw [show 2 * ((G + σ) / (α * N)) = (2 * G + 2 * σ) / (α * N) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg hα_pos.le hN_pos.le)
  have hterm_σsqrt : σ * Real.sqrt α ≤ (G + σ) * Real.sqrt α :=
    mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
  have hterm_c1 : 12 * c * D ^ 2 / (α ^ 2 * N) ≤ 4 * (c * D ^ 2 / α ^ 2) := by
    rw [show 12 * c * D ^ 2 / (α ^ 2 * N) = (12 / N) * (c * D ^ 2 / α ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hN_pos).mpr (by linarith)) (by positivity)
  have hterm_c2 : 24 * c * D ^ 2 / α ≤ 12 * (c * D ^ 2 / α ^ 2) := by
    rw [show 24 * c * D ^ 2 / α = (24 * α) * (c * D ^ 2 / α ^ 2) by field_simp [hα_pos.ne']]
    exact mul_le_mul_of_nonneg_right (by linarith [hα_half]) (by positivity)
  have hcD2_eq : c * D ^ 2 / α ^ 2 = c * FStar ^ 2 / ((G + σ) ^ 2 * α ^ 3 * (N : ℝ) ^ 2) := by
    dsimp only [D]; field_simp [hGσ.ne', hsqrt_pos.ne', hN_pos.ne', hα_pos.ne']
    rw [Real.sq_sqrt hα_pos.le]
  have hrp := sgdm_rpow_bounds hN hFStar hGσ hc
  dsimp only at hrp
  have hcomb : ∫ ω, stationarityNorm F c
      (expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1) ∂μAll ≤
      4 * ((G + σ) / (α * N)) + 6 * ((G + σ) * Real.sqrt α) + 28 * (c * D ^ 2 / α ^ 2) := by
    dsimp only [μS, μZFin, μAll, sExt, zExt, u] at hreg_tot ⊢
    have hstep1 := hmain.trans (add_le_add le_rfl hreg_tot)
    rw [show 12 * c * D ^ 2 / α ^ 2 = 12 * (c * D ^ 2 / α ^ 2) by ring,
      show 4 * (G + σ) * Real.sqrt α = 4 * ((G + σ) * Real.sqrt α) by ring] at hstep1
    linarith [hstep1, hFDN, hterm_inv_sqrt, hterm_2Gσ, hterm_σsqrt, hterm_c1, hterm_c2]
  rw [hcD2_eq] at hcomb
  exact hcomb.trans (by
    dsimp only [α]
    have hT₁_nn : 0 ≤ (G + σ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hT₂_nn : 0 ≤ FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7) /
        (N : ℝ) ^ ((2 : ℝ) / 7) := by positivity
    linarith [hrp.1, hrp.2.1, hrp.2.2, hT₁_nn, hT₂_nn])

private def finCyclicShift {N : ℕ} (hN : 1 ≤ N) : Fin N ≃ Fin N where
  toFun i := if i.1 = 0 then ⟨N - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  invFun j := if hj : j.1 + 1 < N then ⟨j.1 + 1, hj⟩ else ⟨0, by omega⟩
  left_inv i := by
    ext; by_cases h0 : i.1 = 0
    · have hlt : ¬(N - 1 + 1 < N) := by omega
      simp [h0, hlt]
    · have hlt : i.1 - 1 + 1 < N := by omega
      simp [h0, hlt]; omega
  right_inv j := by
    ext; by_cases hj : j.1 + 1 < N <;> simp [hj]; omega

private lemma sgdmRandomIterate_congr_lt
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β η μ : ℝ) (gradEst : E → Z → E) (x₀ : E)
    {s₁ s₂ : ℕ → ℝ} {z₁ z₂ : ℕ → Z} {t : ℕ}
    (hs : ∀ i < t, s₁ i = s₂ i) (hz : ∀ i < t, z₁ i = z₂ i) :
    sgdmRandomIterate β η μ gradEst x₀ s₁ z₁ t =
      sgdmRandomIterate β η μ gradEst x₀ s₂ z₂ t := by
  have htr : ∀ k ≤ t, sgdmRandomIterate β η μ gradEst x₀ s₁ z₁ k =
        sgdmRandomIterate β η μ gradEst x₀ s₂ z₂ k ∧
      sgdmRandomMom β η μ gradEst x₀ s₁ z₁ k =
        sgdmRandomMom β η μ gradEst x₀ s₂ z₂ k := fun k hk ↦ by
    induction k with
    | zero => simp only [sgdmRandomIterate_zero, sgdmRandomMom_zero, and_self]
    | succ k ih =>
        have hprev := ih (Nat.le_of_succ_le hk)
        have hmom : sgdmRandomMom β η μ gradEst x₀ s₁ z₁ (k + 1) =
            sgdmRandomMom β η μ gradEst x₀ s₂ z₂ (k + 1) := by
          rw [sgdmRandomMom_succ, sgdmRandomMom_succ, hprev.1, hprev.2, hz k hk]
        exact ⟨by rw [sgdmRandomIterate_succ, sgdmRandomIterate_succ, hprev.1, hmom, hs k hk],
          hmom⟩
  exact (htr t (le_refl t)).1

/-- **Theorem 4.2 for standalone SGDM (`\eqref{eq:sgdm-1}`, `sgdm.tex:48-58, 71-86`):**
Under `Assumption \ref{as:optimization}` (`hF`, `hG`, `hbdd`, `horacle`) with `c > 0` and `N ≥ 1`
large enough that `α ≤ 1 / 2`, the standalone SGDM recursion `sgdmRandomIterate` with exponential
random scaling achieves the same `O(41 * ...)` expected `(c, ·)`-stationarity bound. -/
theorem sgdmRandomTrace_stationarityNorm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {G σ FStar c : ℝ} {F : E → ℝ}
    (gradEst : E → Z → E) (x₀ : E) (μZ : Measure Z)
    {N : ℕ} (hN : 1 ≤ N) (hc : 0 < c)
    (hF : Differentiable ℝ F)
    (hG : IsLipschitzObjective G F)
    (hbdd : HasBoundedSuboptimality F x₀ FStar)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (hα_le :
      max ((N : ℝ) ^ (-(2 : ℝ) / 3))
        (FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
          ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))) ≤ 1 / 2) :
    let α := max ((N : ℝ) ^ (-(2 : ℝ) / 3))
      (FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
        ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7)))
    let β := 1 - α
    let η := 2 * FStar / ((G + σ) ^ 2 * N)
    let μ := 24 * FStar * c / ((G + σ) * α ^ ((5 : ℝ) / 2) * N)
    let μAll : Measure ((Fin N → ℝ) × (Fin N → Z) × Fin N) :=
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
        ((Measure.pi fun _ : Fin N ↦ μZ).prod (ProbabilityTheory.uniformFinMeasure N hN))
    ∫ ω, stationarityNorm F c
      (∑ t ∈ Finset.range (ω.2.2.1 + 1),
        expO2NCWeight β ω.2.2.1 t •
          sgdmRandomIterate β η μ gradEst x₀
            (fun k ↦ if hk : k < N then ω.1 ⟨k, hk⟩ else 0)
            (fun k ↦ if hk : k < N then ω.2.1 ⟨k, hk⟩ else Classical.arbitrary Z) t) ∂μAll ≤
      41 * ((G + σ) / (N : ℝ) ^ ((1 : ℝ) / 3) +
        (FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7)) /
          (N : ℝ) ^ ((2 : ℝ) / 7)) := by
  intro α β η μ μAll
  let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
  let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
  let zExt : (Fin N → Z) → ℕ → Z := fun z k ↦
    if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z
  have hα_pos : 0 < α := lt_max_of_lt_left (by positivity)
  have hα_half : α ≤ 1 / 2 := hα_le
  have hβ0 : 0 < β := by dsimp only [β]; linarith [hα_half]
  have hβ1 : β < 1 := by dsimp only [β]; linarith [hα_pos]
  have hG_nn : 0 ≤ G := hG.nonneg
  have hFStar_nn : 0 ≤ FStar := hbdd.nonneg
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨hσ_nn, hμZ, _, _, _, _, _⟩
  have hGσ_nn : 0 ≤ G + σ := add_nonneg hG_nn hσ_nn
  have hRHS_nn : 0 ≤ 41 * ((G + σ) / (N : ℝ) ^ ((1 : ℝ) / 3) +
      (FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7)) /
        (N : ℝ) ^ ((2 : ℝ) / 7)) := by positivity
  by_cases hGσ0 : G + σ = 0
  · have hG0 : G = 0 := by linarith
    have hint0 : (fun ω : (Fin N → ℝ) × (Fin N → Z) × Fin N ↦ stationarityNorm F c
        (∑ t ∈ Finset.range (ω.2.2.1 + 1), expO2NCWeight β ω.2.2.1 t •
          sgdmRandomIterate β η μ gradEst x₀ (sExt ω.1) (zExt ω.2.1) t)) = fun _ ↦ 0 :=
      funext fun ω ↦ stationarityNorm_eq_zero_of_lipschitz_zero hc.le hF (hG0 ▸ hG) _
    rw [hint0, integral_zero]; exact hRHS_nn
  have hGσ : 0 < G + σ := lt_of_le_of_ne hGσ_nn (Ne.symm hGσ0)
  by_cases hF0 : FStar = 0
  · have hη0 : η = 0 := by dsimp only [η]; simp [hF0]
    have hiter0 : ∀ (s : ℕ → ℝ) (z : ℕ → Z) (t : ℕ),
        sgdmRandomIterate β 0 μ gradEst x₀ s z t = x₀ := fun s z t ↦ by
      induction t with
      | zero => simp [sgdmRandomIterate_zero]
      | succ t ih => simp [sgdmRandomIterate_succ, ih]
    have hsum0 : ∀ ω : (Fin N → ℝ) × (Fin N → Z) × Fin N,
        (∑ t ∈ Finset.range (ω.2.2.1 + 1), expO2NCWeight β ω.2.2.1 t •
          sgdmRandomIterate β η μ gradEst x₀ (sExt ω.1) (zExt ω.2.1) t) = x₀ := fun ω ↦ by
      simp_rw [hη0, hiter0, ← Finset.sum_smul, sum_expO2NCWeight hβ0.le hβ1 ω.2.2.1, one_smul]
    have hint0 : (fun ω : (Fin N → ℝ) × (Fin N → Z) × Fin N ↦ stationarityNorm F c
        (∑ t ∈ Finset.range (ω.2.2.1 + 1), expO2NCWeight β ω.2.2.1 t •
          sgdmRandomIterate β η μ gradEst x₀ (sExt ω.1) (zExt ω.2.1) t)) = fun _ ↦ 0 :=
      funext fun ω ↦ by rw [hsum0 ω, stationarityNorm_eq_zero_of_subopt_zero hc.le (hF0 ▸ hbdd)]
    rw [hint0, integral_zero]; exact hRHS_nn
  have hFStar : 0 < FStar := lt_of_le_of_ne hFStar_nn (Ne.symm hF0)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hμ_nn : 0 ≤ μ := by dsimp only [μ]; positivity
  let rot : Fin N ≃ Fin N := finCyclicShift hN
  let eS : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) rot
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) := fun _ ↦ inferInstance
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have heS : MeasurePreserving eS μS μS :=
    measurePreserving_piCongrLeft (fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1) rot
  let eAll : ((Fin N → ℝ) × (Fin N → Z) × Fin N) ≃ᵐ ((Fin N → ℝ) × (Fin N → Z) × Fin N) :=
    eS.prodCongr (MeasurableEquiv.refl _)
  have heAll : MeasurePreserving eAll μAll μAll := heS.prod (MeasurePreserving.id _)
  have hs_shift : ∀ (s : Fin N → ℝ) {i : ℕ}, i + 1 < N → sExt (eS s) i = sExt s (i + 1) :=
    fun s i hiN ↦ by
      have hi : i < N := by omega
      have hrot : rot ⟨i + 1, hiN⟩ = ⟨i, hi⟩ := by simp [rot, finCyclicShift]
      dsimp only [sExt, eS]; simp only [hi, hiN, ↓reduceDIte]
      rw [← hrot, MeasurableEquiv.piCongrLeft_apply_apply]
  let ocoStep :=
    ogdExplicitOCOStep (E := E) β (fun t ↦ β ^ (t + 1) * η) (fun t ↦ β ^ (-(t + 1 : ℤ)) * μ)
  have hint_eq :
      ∫ ω, stationarityNorm F c (∑ t ∈ Finset.range (ω.2.2.1 + 1), expO2NCWeight β ω.2.2.1 t •
        sgdmRandomIterate β η μ gradEst x₀ (sExt ω.1) (zExt ω.2.1) t) ∂μAll =
      ∫ ω, stationarityNorm F c
        (expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1) ∂μAll := by
    rw [← heAll.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [show (eAll ω).1 = eS ω.1 from rfl, show (eAll ω).2.1 = ω.2.1 from rfl,
      show (eAll ω).2.2 = ω.2.2 from rfl]; congr 1; rw [expO2NCAvg_def]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htN : t < N := by have := Finset.mem_range.mp ht; have := ω.2.2.isLt; omega
    have hcongr : sgdmRandomIterate β η μ gradEst x₀ (sExt (eS ω.1)) (zExt ω.2.1) t =
        sgdmRandomIterate β η μ gradEst x₀ (fun k ↦ sExt ω.1 (k + 1)) (zExt ω.2.1) t :=
      sgdmRandomIterate_congr_lt β η μ gradEst x₀
        (fun i hi ↦ hs_shift ω.1 (by omega)) (fun _ _ ↦ rfl)
    rw [hcongr, ← (sgdmRandomTrace_eq_expO2NCIterate hβ0 hβ1 hη_pos hμ_nn gradEst x₀
      (sExt ω.1) (zExt ω.2.1)).1 t]
  rw [hint_eq]
  have hle := sgdm_stationarityNorm_le gradEst x₀ μZ hN hc hF hG hbdd horacle hα_le
  dsimp only at hle ⊢; exact hle

/-- **Iteration complexity of SGDM (`sgdm.tex:60`):**
For any target accuracy `ε > 0`, when `N` satisfies `82 ^ 3 * (G + σ) ^ 3 / ε ^ 3 ≤ N` and
`82 ^ (7/2) * FStar * (G + σ) ^ 2 * c ^ (1/2) / ε ^ (7/2) ≤ N` (with `α ≤ 1 / 2`), SGDM finds a
point with `𝔼[‖∇F(x̄)‖_c] ≤ ε`. -/
theorem sgdm_iteration_complexity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {G σ FStar c ε : ℝ} {F : E → ℝ}
    (gradEst : E → Z → E) (x₀ : E) (μZ : Measure Z)
    {N : ℕ} (hN : 1 ≤ N) (hc : 0 < c) (hε : 0 < ε)
    (hF : Differentiable ℝ F)
    (hG : IsLipschitzObjective G F)
    (hbdd : HasBoundedSuboptimality F x₀ FStar)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (hN_term1 : (82 : ℝ) ^ 3 * (G + σ) ^ 3 / ε ^ 3 ≤ (N : ℝ))
    (hN_term2 : (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * c ^ ((1 : ℝ) / 2) /
      ε ^ ((7 : ℝ) / 2) ≤ (N : ℝ))
    (hα_le :
      max ((N : ℝ) ^ (-(2 : ℝ) / 3))
        (FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
          ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))) ≤ 1 / 2) :
    let α : ℝ := max ((N : ℝ) ^ (-(2 : ℝ) / 3))
      (FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
        ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7)))
    let β : ℝ := 1 - α
    let η : ℝ := 2 * FStar / ((G + σ) ^ 2 * N)
    let μ : ℝ := 24 * FStar * c / ((G + σ) * α ^ ((5 : ℝ) / 2) * N)
    let ocoStep := ogdExplicitOCOStep β (fun t ↦ β ^ (t + 1) * η) (fun t ↦ β ^ (-(t + 1 : ℤ)) * μ)
    let μAll : Measure ((Fin N → ℝ) × (Fin N → Z) × Fin N) :=
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
        ((Measure.pi fun _ : Fin N ↦ μZ).prod (ProbabilityTheory.uniformFinMeasure N hN))
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    let zExt : (Fin N → Z) → ℕ → Z := fun z k ↦
      if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z
    ∫ ω, stationarityNorm F c
      (expO2NCAvg ocoStep gradEst x₀ β (sExt ω.1) (zExt ω.2.1) ω.2.2.1) ∂μAll ≤ ε := by
  intro α β η μ ocoStep μAll sExt zExt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hFStar_nn : 0 ≤ FStar := hbdd.nonneg
  have hσ_nn : 0 ≤ σ := by
    have hor := horacle; rw [hasStochasticGradOracle_def] at hor; exact hor.1
  have hGσ_nn : 0 ≤ G + σ := add_nonneg hG.nonneg hσ_nn
  have hmain := sgdm_stationarityNorm_le gradEst x₀ μZ hN hc hF hG hbdd horacle hα_le
  dsimp only at hmain
  dsimp only [α, β, η, μ, ocoStep, μAll, sExt, zExt]
  have ht1 : 41 * ((G + σ) / (N : ℝ) ^ ((1 : ℝ) / 3)) ≤ ε / 2 := by
    have hpow : ((82 : ℝ) * (G + σ) / ε) ^ 3 ≤ (N : ℝ) := by
      calc ((82 : ℝ) * (G + σ) / ε) ^ 3 = (82 : ℝ) ^ 3 * (G + σ) ^ 3 / ε ^ 3 := by ring
        _ ≤ (N : ℝ) := hN_term1
    have hrp := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast ((82 : ℝ) * (G + σ) / ε) 3, ← Real.rpow_mul (by positivity),
      show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one, div_le_iff₀ hε] at hrp
    have hdiv : 82 * (G + σ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ ε :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mpr (by linarith)
    linarith [show 82 * ((G + σ) / (N : ℝ) ^ ((1 : ℝ) / 3)) =
      82 * (G + σ) / (N : ℝ) ^ ((1 : ℝ) / 3) by ring]
  have ht2 : 41 * (FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7) /
      (N : ℝ) ^ ((2 : ℝ) / 7)) ≤ ε / 2 := by
    let M : ℝ := 82 * (FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7)) / ε
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hpow : M ^ ((7 : ℝ) / 2) ≤ (N : ℝ) := by
      dsimp only [M]
      rw [Real.div_rpow (by positivity) hε.le, Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hFStar_nn, ← Real.rpow_mul hGσ_nn, ← Real.rpow_mul hc.le,
        show ((2 : ℝ) / 7) * ((7 : ℝ) / 2) = 1 by norm_num,
        show ((4 : ℝ) / 7) * ((7 : ℝ) / 2) = (2 : ℕ) by norm_num,
        show ((1 : ℝ) / 7) * ((7 : ℝ) / 2) = (1 : ℝ) / 2 by norm_num,
        Real.rpow_one, Real.rpow_natCast]
      linarith [hN_term2, show (82 : ℝ) ^ ((7 : ℝ) / 2) * (FStar * (G + σ) ^ 2 *
        c ^ ((1 : ℝ) / 2)) / ε ^ ((7 : ℝ) / 2) = (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar *
          (G + σ) ^ 2 * c ^ ((1 : ℝ) / 2) / ε ^ ((7 : ℝ) / 2) by ring]
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hM_nn _) hpow (show (0 : ℝ) ≤ 2 / 7 by norm_num)
    rw [← Real.rpow_mul hM_nn, show ((7 : ℝ) / 2) * ((2 : ℝ) / 7) = 1 by norm_num,
      Real.rpow_one] at hrp
    dsimp only [M] at hrp; rw [div_le_iff₀ hε] at hrp
    have hdiv : 82 * (FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7)) /
        (N : ℝ) ^ ((2 : ℝ) / 7) ≤ ε :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mpr (by linarith)
    linarith [show 82 * (FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) * c ^ ((1 : ℝ) / 7) /
        (N : ℝ) ^ ((2 : ℝ) / 7)) = 82 * (FStar ^ ((2 : ℝ) / 7) * (G + σ) ^ ((4 : ℝ) / 7) *
          c ^ ((1 : ℝ) / 7)) / (N : ℝ) ^ ((2 : ℝ) / 7) by ring]
  linarith [hmain, ht1, ht2]

private def sgdmAllMeasure {Z : Type*} [MeasurableSpace Z] (μZ : Measure Z)
    {N : ℕ} (hN : 1 ≤ N) : Measure ((Fin N → ℝ) × (Fin N → Z) × Fin N) :=
  (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
    ((Measure.pi fun _ : Fin N ↦ μZ).prod (ProbabilityTheory.uniformFinMeasure N hN))

private def sgdmPadSeq {α : Type*} (a₀ : α) {N : ℕ} (v : Fin N → α) (k : ℕ) : α :=
  if hk : k < N then v ⟨k, hk⟩ else a₀

private lemma sgdm_gradient_norm_le_of_stationarity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {G σ c ε β a b : ℝ} {F : E → ℝ} (ocoStep : ∀ t : ℕ, (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (μZ : Measure Z) {N : ℕ} (hN : 1 ≤ N)
    (hc : 0 < c) (ha : 0 ≤ a) (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ) (hoco : ∀ t : ℕ, Measurable (ocoStep t))
    (hpw : ∀ x : E, ‖gradient F x‖ ≤ a * stationarityNorm F c x + b)
    (hstat : ∫ ω, stationarityNorm F c (expO2NCAvg ocoStep gradEst x₀ β
        (sgdmPadSeq 0 ω.1) (sgdmPadSeq (Classical.arbitrary Z) ω.2.1) ω.2.2.1)
        ∂(sgdmAllMeasure μZ hN) ≤ ε) :
    ∫ ω, ‖gradient F (expO2NCAvg ocoStep gradEst x₀ β
        (sgdmPadSeq 0 ω.1) (sgdmPadSeq (Classical.arbitrary Z) ω.2.1) ω.2.2.1)‖
      ∂(sgdmAllMeasure μZ hN) ≤ a * ε + b := by
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨_, hμZ, hgrad_m, _, _, _, _⟩
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) := fun _ ↦ inferInstance
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have : IsProbabilityMeasure (sgdmAllMeasure μZ hN) := by
    dsimp only [sgdmAllMeasure]; infer_instance
  have hj := measurable_expO2NC_trajectory ocoStep gradEst x₀ hoco hgrad_m N
  have hmeas_xBar : Measurable (fun ω : (Fin N → ℝ) × (Fin N → Z) × Fin N ↦
      expO2NCAvg ocoStep gradEst x₀ β
        (sgdmPadSeq 0 ω.1) (sgdmPadSeq (Classical.arbitrary Z) ω.2.1) ω.2.2.1) := by
    have hfin : Measurable (fun p : ((Fin N → ℝ) × (Fin N → Z)) × Fin N ↦
        expO2NCAvg ocoStep gradEst x₀ β
          (sgdmPadSeq 0 p.1.1) (sgdmPadSeq (Classical.arbitrary Z) p.1.2) p.2.1) := by
      refine measurable_from_prod_countable_left fun _ : Fin N ↦ ?_
      simp_rw [expO2NCAvg_def]
      exact Finset.measurable_sum _ fun t _ ↦ (hj (t + 1)).1.const_smul _
    exact hfin.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hint_grad : Integrable (fun ω : (Fin N → ℝ) × (Fin N → Z) × Fin N ↦
      ‖gradient F (expO2NCAvg ocoStep gradEst x₀ β
        (sgdmPadSeq 0 ω.1) (sgdmPadSeq (Classical.arbitrary Z) ω.2.1) ω.2.2.1)‖)
      (sgdmAllMeasure μZ hN) :=
    (integrable_const G).mono'
      ((gradient_measurable_of_differentiable hF).comp hmeas_xBar).norm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hG.norm_gradient_le hF _)
  have hint_s0 : Integrable (fun ω : (Fin N → ℝ) × (Fin N → Z) × Fin N ↦
      stationarityNorm F c (expO2NCAvg ocoStep gradEst x₀ β
        (sgdmPadSeq 0 ω.1) (sgdmPadSeq (Classical.arbitrary Z) ω.2.1) ω.2.2.1))
      (sgdmAllMeasure μZ hN) :=
    (integrable_const G).mono'
      ((measurable_stationarityNorm hF hG hc.le).comp hmeas_xBar).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (stationarityNorm_nonneg F hc.le _)]
        exact (stationarityNorm_le_norm_gradient F hc.le _).trans (hG.norm_gradient_le hF _))
  calc ∫ ω, ‖gradient F (expO2NCAvg ocoStep gradEst x₀ β
          (sgdmPadSeq 0 ω.1) (sgdmPadSeq (Classical.arbitrary Z) ω.2.1) ω.2.2.1)‖
        ∂(sgdmAllMeasure μZ hN)
      ≤ ∫ ω, (a * stationarityNorm F c (expO2NCAvg ocoStep gradEst x₀ β
            (sgdmPadSeq 0 ω.1) (sgdmPadSeq (Classical.arbitrary Z) ω.2.1) ω.2.2.1) + b)
          ∂(sgdmAllMeasure μZ hN) :=
          integral_mono hint_grad ((hint_s0.const_mul a).add (integrable_const b)) fun ω ↦ hpw _
    _ = a * (∫ ω, stationarityNorm F c (expO2NCAvg ocoStep gradEst x₀ β
            (sgdmPadSeq 0 ω.1) (sgdmPadSeq (Classical.arbitrary Z) ω.2.1) ω.2.2.1)
          ∂(sgdmAllMeasure μZ hN)) + b := by
          rw [integral_add (hint_s0.const_mul a) (integrable_const b),
            integral_const_mul a _, integral_const, probReal_univ, one_smul]
    _ ≤ a * ε + b := add_le_add (mul_le_mul_of_nonneg_left hstat ha) le_rfl

/-- **Smooth gradient norm convergence (`sgdm.tex:64, 89`):**
When `F` is `H`-smooth (`TauCeti.HasLipschitzGrad H F (gradient F)`, `0 < H`) and `c = H ^ 2 / ε`,
combining `sgdm_iteration_complexity` with
`norm_gradient_le_stationarityNorm_add_quarter_of_hasLipschitzGrad` yields `𝔼[‖∇F(x̄)‖] ≤ 2 * ε`
within `O(FStar * H * (G + σ)^2 * ε⁻⁴ + (G + σ)^3 * ε⁻³)` iterations. -/
theorem sgdm_smooth_gradient_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {G σ FStar H ε : ℝ} {F : E → ℝ} (gradEst : E → Z → E) (x₀ : E) (μZ : Measure Z)
    {N : ℕ} (hN : 1 ≤ N) (hH_pos : 0 < H) (hε : 0 < ε) (hF : Differentiable ℝ F)
    (hG : IsLipschitzObjective G F) (hH : TauCeti.HasLipschitzGrad H F (gradient F))
    (hbdd : HasBoundedSuboptimality F x₀ FStar) (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (hN_term1 : (82 : ℝ) ^ 3 * (G + σ) ^ 3 / ε ^ 3 ≤ (N : ℝ))
    (hN_term2 : (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * H / ε ^ 4 ≤ (N : ℝ))
    (hα_le : max ((N : ℝ) ^ (-(2 : ℝ) / 3))
      (FStar ^ ((4 : ℝ) / 7) * (H ^ 2 / ε) ^ ((2 : ℝ) / 7) /
        ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))) ≤ 1 / 2) :
    let α : ℝ := max ((N : ℝ) ^ (-(2 : ℝ) / 3))
      (FStar ^ ((4 : ℝ) / 7) * (H ^ 2 / ε) ^ ((2 : ℝ) / 7) /
        ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7)))
    let β : ℝ := 1 - α
    let η : ℝ := 2 * FStar / ((G + σ) ^ 2 * N)
    let μ : ℝ := 24 * FStar * (H ^ 2 / ε) / ((G + σ) * α ^ ((5 : ℝ) / 2) * N)
    let ocoStep := ogdExplicitOCOStep β (fun t ↦ β ^ (t + 1) * η) (fun t ↦ β ^ (-(t + 1 : ℤ)) * μ)
    let μAll : Measure ((Fin N → ℝ) × (Fin N → Z) × Fin N) :=
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
        ((Measure.pi fun _ : Fin N ↦ μZ).prod (ProbabilityTheory.uniformFinMeasure N hN))
    ∫ ω, ‖gradient F (expO2NCAvg ocoStep gradEst x₀ β
        (fun k ↦ if hk : k < N then ω.1 ⟨k, hk⟩ else 0)
        (fun k ↦ if hk : k < N then ω.2.1 ⟨k, hk⟩ else Classical.arbitrary Z) ω.2.2.1)‖
      ∂μAll ≤ 2 * ε := by
  intro α β η μ ocoStep μAll
  have hc : 0 < H ^ 2 / ε := by positivity
  have hc_half : (H ^ 2 / ε) ^ ((1 : ℝ) / 2) = H / Real.sqrt ε := by
    rw [Real.div_rpow (sq_nonneg H) hε.le, ← Real.rpow_natCast H 2, ← Real.rpow_mul hH_pos.le,
      show (2 : ℕ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hN_term2' : (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * (H ^ 2 / ε) ^ ((1 : ℝ) / 2) /
      ε ^ ((7 : ℝ) / 2) ≤ (N : ℝ) := by
    rw [hc_half]
    have hε72 : ε ^ ((7 : ℝ) / 2) * Real.sqrt ε = ε ^ 4 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε,
        show (7 : ℝ) / 2 + 1 / 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have heq : (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * (H / Real.sqrt ε) /
        ε ^ ((7 : ℝ) / 2) = (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * H / ε ^ 4 := by
      rw [← hε72]; field_simp [(Real.sqrt_pos.mpr hε).ne']
    exact heq ▸ hN_term2
  have hstat := sgdm_iteration_complexity gradEst x₀ μZ hN hc hε
    hF hG hbdd horacle hN_term1 hN_term2' hα_le
  have hle := sgdm_gradient_norm_le_of_stationarity (β := β) ocoStep gradEst x₀ μZ hN hc zero_le_one
    hF hG horacle (measurable_ogdExplicitOCOStep (E := E) β _ _) (a := 1) (b := ε / 4)
    (fun x ↦ by simpa only [one_mul] using
      norm_gradient_le_stationarityNorm_add_quarter_of_hasLipschitzGrad (x := x) hH hε) hstat
  change ∫ ω, ‖gradient F (expO2NCAvg ocoStep gradEst x₀ β
      (fun k ↦ if hk : k < N then ω.1 ⟨k, hk⟩ else 0)
      (fun k ↦ if hk : k < N then ω.2.1 ⟨k, hk⟩ else Classical.arbitrary Z) ω.2.2.1)‖
    ∂μAll ≤ _ at hle
  linarith

/-- **Second-order-smooth gradient norm convergence (`sgdm.tex:64, 94`):**
When `F` is `ρ`-second-order-smooth (`TauCeti.HasLipschitzHessian ρ F`, `0 < ρ`) and `c = ρ / 2`,
combining `sgdm_iteration_complexity` with
`norm_gradient_le_of_isCStationary_of_hasLipschitzHessian` yields `𝔼[‖∇F(x̄)‖] ≤ 2 * ε` within
`O(FStar * √ρ * (G + σ)^2 * ε⁻(7/2) + (G + σ)^3 * ε⁻³)` iterations. -/
theorem sgdm_secondOrderSmooth_gradient_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    {G σ FStar ρ ε : ℝ} {F : E → ℝ} (gradEst : E → Z → E) (x₀ : E) (μZ : Measure Z)
    {N : ℕ} (hN : 1 ≤ N) (hρ_pos : 0 < ρ) (hε : 0 < ε) (hF : Differentiable ℝ F)
    (hG : IsLipschitzObjective G F) (hρ : TauCeti.HasLipschitzHessian ρ F)
    (hbdd : HasBoundedSuboptimality F x₀ FStar) (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (hN_term1 : (82 : ℝ) ^ 3 * (G + σ) ^ 3 / ε ^ 3 ≤ (N : ℝ))
    (hN_term2 : (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * (ρ / 2) ^ ((1 : ℝ) / 2) /
      ε ^ ((7 : ℝ) / 2) ≤ (N : ℝ))
    (hα_le : max ((N : ℝ) ^ (-(2 : ℝ) / 3))
      (FStar ^ ((4 : ℝ) / 7) * (ρ / 2) ^ ((2 : ℝ) / 7) /
        ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))) ≤ 1 / 2) :
    let α : ℝ := max ((N : ℝ) ^ (-(2 : ℝ) / 3))
      (FStar ^ ((4 : ℝ) / 7) * (ρ / 2) ^ ((2 : ℝ) / 7) /
        ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7)))
    let β : ℝ := 1 - α
    let η : ℝ := 2 * FStar / ((G + σ) ^ 2 * N)
    let μ : ℝ := 24 * FStar * (ρ / 2) / ((G + σ) * α ^ ((5 : ℝ) / 2) * N)
    let ocoStep := ogdExplicitOCOStep β (fun t ↦ β ^ (t + 1) * η) (fun t ↦ β ^ (-(t + 1 : ℤ)) * μ)
    let μAll : Measure ((Fin N → ℝ) × (Fin N → Z) × Fin N) :=
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).prod
        ((Measure.pi fun _ : Fin N ↦ μZ).prod (ProbabilityTheory.uniformFinMeasure N hN))
    ∫ ω, ‖gradient F (expO2NCAvg ocoStep gradEst x₀ β
        (fun k ↦ if hk : k < N then ω.1 ⟨k, hk⟩ else 0)
        (fun k ↦ if hk : k < N then ω.2.1 ⟨k, hk⟩ else Classical.arbitrary Z) ω.2.2.1)‖
      ∂μAll ≤ 2 * ε := by
  intro α β η μ ocoStep μAll
  have hc : 0 < ρ / 2 := by positivity
  have hstat := sgdm_iteration_complexity gradEst x₀ μZ hN hc hε
    hF hG hbdd horacle hN_term1 hN_term2 hα_le
  have hle := sgdm_gradient_norm_le_of_stationarity (β := β) ocoStep gradEst x₀ μZ hN hc zero_le_two
    hF hG horacle (measurable_ogdExplicitOCOStep (E := E) β _ _) (a := 2) (b := 0)
    (fun x ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
      have hcs : IsCStationary F (ρ / 2) (stationarityNorm F (ρ / 2) x + δ / 2) x := by
        rw [isCStationary_def]; exact ⟨hc.le, by linarith⟩
      linarith [norm_gradient_le_of_isCStationary_of_hasLipschitzHessian hρ hcs]) hstat
  change ∫ ω, ‖gradient F (expO2NCAvg ocoStep gradEst x₀ β
      (fun k ↦ if hk : k < N then ω.1 ⟨k, hk⟩ else 0)
      (fun k ↦ if hk : k < N then ω.2.1 ⟨k, hk⟩ else Classical.arbitrary Z) ω.2.2.1)‖
    ∂μAll ≤ _ at hle
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness inhabiting all hypotheses of
`sgdm_stationarityNorm_le`, `sgdmRandomTrace_stationarityNorm_le`, `sgdm_iteration_complexity`,
`sgdm_smooth_gradient_norm_le`, and `sgdm_secondOrderSmooth_gradient_norm_le` simultaneously. -/
theorem sgdm_convergence_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - Real.cos (x 0)
    let gradEst : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun x b ↦ gradient F x + (if b then (1 : ℝ) else -1) • e₀
    let μZ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let N : ℕ := 82 ^ 4
    let G : ℝ := 1; let σ : ℝ := 1; let FStar : ℝ := 2; let H : ℝ := 1; let ρ : ℝ := 1
    let ε : ℝ := 1
    1 ≤ N ∧ (0 : ℝ) < H ∧ (0 : ℝ) < ρ ∧ (0 : ℝ) < ε ∧
      Differentiable ℝ F ∧ IsLipschitzObjective G F ∧
      TauCeti.HasLipschitzGrad H F (gradient F) ∧ TauCeti.HasLipschitzHessian ρ F ∧
      HasBoundedSuboptimality F x₀ FStar ∧ HasStochasticGradOracle F gradEst μZ σ ∧
      (82 : ℝ) ^ 3 * (G + σ) ^ 3 / ε ^ 3 ≤ (N : ℝ) ∧
      (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * H / ε ^ 4 ≤ (N : ℝ) ∧
      (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * (ρ / 2) ^ ((1 : ℝ) / 2) /
        ε ^ ((7 : ℝ) / 2) ≤ (N : ℝ) ∧
      max ((N : ℝ) ^ (-(2 : ℝ) / 3))
        (FStar ^ ((4 : ℝ) / 7) * (H ^ 2 / ε) ^ ((2 : ℝ) / 7) /
          ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))) ≤ 1 / 2 ∧
      max ((N : ℝ) ^ (-(2 : ℝ) / 3))
        (FStar ^ ((4 : ℝ) / 7) * (ρ / 2) ^ ((2 : ℝ) / 7) /
          ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))) ≤ 1 / 2 ∧
      F (EuclideanSpace.single 0 Real.pi) ≠ F 0 ∧
      (∀ x, gradEst x true ≠ gradEst x false) := by
  intro e₀ F gradEst μZ x₀ N G σ FStar H ρ ε
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hF : Differentiable ℝ F :=
    (differentiable_const 1).sub (Real.differentiable_cos.comp p.differentiable)
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt F (Real.sin (x 0) • p) x := fun x ↦ by
    have hc : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (x 0)) (x 0) := by
      convert (hasDerivAt_const (x 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (x 0)) using 1; simp
    simpa [F, p, Function.comp_def] using hc.comp_hasFDerivAt x p.hasFDerivAt
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient F x = Real.sin (x 0) • e₀ := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (by
      convert hfd x using 1; ext v; simp [e₀, p, EuclideanSpace.inner_single_left])).gradient
  have hcoord : ∀ x y : EuclideanSpace ℝ (Fin 1), |x 0 - y 0| ≤ ‖x - y‖ := fun x y ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 1)
  have hG : IsLipschitzObjective G F := by
    rw [isLipschitzObjective_iff_norm_gradient_le hF]
    exact ⟨zero_le_one, fun x ↦ by
      rw [hgrad x, norm_smul, Real.norm_eq_abs, he₀, mul_one]; exact Real.abs_sin_le_one (x 0)⟩
  have hH : TauCeti.HasLipschitzGrad H F (gradient F) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hdual : innerSL ℝ (gradient F x) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (gradient F x) := by ext v; rfl
      rw [hdual]; exact (hF x).hasGradientAt.hasFDerivAt
    · rw [hgrad x, hgrad y, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one, one_mul]
      exact (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans (hcoord x y)
  have hhess_fd : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (gradient F) ((Real.cos (x 0) • p).smulRight e₀) x := fun x ↦ by
    rw [show gradient F = fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (z 0) • e₀ from funext hgrad]
    exact ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x p.hasFDerivAt).smul_const e₀
  have hρ : TauCeti.HasLipschitzHessian ρ F := by
    rw [TauCeti.hasLipschitzHessian_iff_fderiv]
    refine ⟨zero_le_one, hF, fun x ↦ (hhess_fd x).differentiableAt, fun x y ↦ ?_⟩
    rw [(hhess_fd x).fderiv, (hhess_fd y).fderiv, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, p]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one, ← sub_mul, abs_mul]
    have h2 : |(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) v| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 1)
    exact mul_le_mul ((Real.abs_cos_sub_cos_le (x 0) (y 0)).trans (hcoord x y))
      h2 (abs_nonneg _) (norm_nonneg _)
  have hbdd : HasBoundedSuboptimality F x₀ FStar := by
    rw [hasBoundedSuboptimality_def]; intro x
    dsimp only [F, x₀, FStar]; simp only [PiLp.zero_apply, Real.cos_zero]
    linarith [Real.cos_le_one (x 0)]
  have hprob : IsProbabilityMeasure μZ := ⟨by
    dsimp only [μZ]; rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, smul_eq_mul, one_div, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hmeas : Measurable (Function.uncurry gradEst) := by
    have hc_g : Continuous (gradient F) := by
      rw [show gradient F = fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0) • e₀ from
        funext hgrad]
      exact (Real.continuous_sin.comp p.continuous).smul continuous_const
    exact ((hc_g.comp continuous_fst).add
      (((continuous_of_discreteTopology (f := fun b : Bool ↦ if b = true then (1 : ℝ) else -1)).comp
        continuous_snd).smul continuous_const)).measurable
  have hμ_sing : ∀ b : Bool, μZ.real {b} = 1 / 2 := fun b ↦ by simp [Measure.real, μZ]
  have horacle : HasStochasticGradOracle F gradEst μZ σ := by
    rw [hasStochasticGradOracle_def]
    refine ⟨zero_le_one, hprob, hmeas, fun _ ↦ Integrable.of_finite, fun x ↦ ?_,
      fun _ ↦ Integrable.of_finite, fun x ↦ ?_⟩
    · rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hμ_sing true, hμ_sing false]
      dsimp only [gradEst]; simp only [↓reduceIte, Bool.false_eq_true]; module
    · rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hμ_sing true, hμ_sing false]
      have hv : ∀ b : Bool, ‖gradient F x - gradEst x b‖ ^ 2 = 1 := fun b ↦ by
        dsimp only [gradEst]; rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          he₀, mul_one]; cases b <;> norm_num
      rw [hv true, hv false]; dsimp only [σ]; norm_num
  have hN_t2H : (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * H / ε ^ 4 ≤ (N : ℝ) := by
    dsimp only [FStar, G, σ, H, ε, N]
    have h8 : (8 : ℝ) ≤ (82 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hmul : (82 : ℝ) ^ ((7 : ℝ) / 2) * (82 : ℝ) ^ ((1 : ℝ) / 2) = ((82 ^ 4 : ℕ) : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    rw [show (82 : ℝ) ^ ((7 : ℝ) / 2) * 2 * (1 + 1) ^ 2 * 1 / 1 ^ 4 =
      (82 : ℝ) ^ ((7 : ℝ) / 2) * 8 by ring]
    exact (mul_le_mul_of_nonneg_left h8 (by positivity)).trans_eq hmul
  have hN_t2ρ : (82 : ℝ) ^ ((7 : ℝ) / 2) * FStar * (G + σ) ^ 2 * (ρ / 2) ^ ((1 : ℝ) / 2) /
      ε ^ ((7 : ℝ) / 2) ≤ (N : ℝ) := by
    have hle := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (x := (1 : ℝ) / 2) (z := 1 / 2) (by norm_num) (by norm_num) (by norm_num))
      (by positivity : (0 : ℝ) ≤ (82 : ℝ) ^ ((7 : ℝ) / 2) * 2 * (1 + 1) ^ 2)
    dsimp only [FStar, G, σ, ρ, ε, H] at hle hN_t2H ⊢
    rw [Real.one_rpow, div_one]; norm_num at hN_t2H ⊢; linarith
  have hN23 : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2 := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 8)
      (by dsimp only [N]; norm_num : (8 : ℝ) ≤ (N : ℝ)) (by norm_num : (-(2 : ℝ) / 3) ≤ 0)
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
      ← Real.rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (-(2 : ℝ) / 3) = (-2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_two] at h1; linarith
  have hN47 : (2 : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 7) := by
    have h24 : ((2 : ℝ) ^ (7 : ℕ)) ^ ((4 : ℝ) / 7) = 16 := by
      rw [← Real.rpow_natCast (2 : ℝ) 7, ← Real.rpow_mul (by norm_num)]; norm_num
    have hle := Real.rpow_le_rpow (by positivity)
      (by dsimp only [N]; norm_num : ((2 : ℝ) ^ (7 : ℕ)) ≤ (N : ℝ)) (by norm_num : (0 : ℝ) ≤ 4 / 7)
    linarith [h24 ▸ hle]
  have hα_bound : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      FStar ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
        ((G + σ) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7)) ≤ 1 / 2 := fun c hc0 hc1 ↦ by
    dsimp only [FStar, G, σ]
    have hnum : (2 : ℝ) ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) ≤ (2 : ℝ) ^ ((6 : ℝ) / 7) :=
      (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hc0 hc1 (by norm_num))).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    have hden := mul_le_mul_of_nonneg_left hN47 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((6 : ℝ) / 7))
    have h26_pos : (0 : ℝ) < (2 : ℝ) ^ ((6 : ℝ) / 7) := by positivity
    calc (2 : ℝ) ^ ((4 : ℝ) / 7) * c ^ ((2 : ℝ) / 7) /
          ((1 + 1) ^ ((6 : ℝ) / 7) * (N : ℝ) ^ ((4 : ℝ) / 7))
        ≤ (2 : ℝ) ^ ((6 : ℝ) / 7) / ((2 : ℝ) ^ ((6 : ℝ) / 7) * 2) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (by simpa [one_add_one_eq_two] using hden)
      _ = 1 / 2 := by field_simp [h26_pos.ne']
  have hF_ne : F (EuclideanSpace.single 0 Real.pi) ≠ F 0 := by
    dsimp only [F]; simp [Real.cos_pi, Real.cos_zero]
  have hnoise_ne : ∀ x : EuclideanSpace ℝ (Fin 1), gradEst x true ≠ gradEst x false := fun x h ↦ by
    have h1 : (2 : ℝ) • e₀ = 0 := by
      have hsub' := congrArg (fun v ↦ v - gradient F x) h
      dsimp only [gradEst] at hsub'; simp only [↓reduceIte, Bool.false_eq_true,
        add_sub_cancel_left] at hsub'
      rw [← sub_eq_zero, ← sub_smul] at hsub'; convert hsub' using 2; norm_num
    have h2 := congrArg norm h1; simp [norm_smul, he₀] at h2
  exact ⟨by dsimp only [N]; norm_num, by norm_num, by norm_num, by norm_num, hF, hG, hH, hρ,
    hbdd, horacle, by dsimp only [G, σ, ε, N]; norm_num, hN_t2H, hN_t2ρ,
    max_le hN23 (hα_bound _ (by dsimp only [H, ε]; norm_num) (by dsimp only [H, ε]; norm_num)),
    max_le hN23 (hα_bound _ (by dsimp only [ρ]; norm_num) (by dsimp only [ρ]; norm_num)),
    hF_ne, hnoise_ne⟩

end SGDMConvergenceProofs

end Papers.arxiv_2405_09742

end

end
