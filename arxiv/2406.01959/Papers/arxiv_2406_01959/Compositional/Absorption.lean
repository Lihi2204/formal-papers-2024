module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2406_01959.Compositional.Descent

import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
import PaperLib.Probability.StochasticApproximation.Storm

/-!
# Compositional Ada-STORM: Explicit Constants and Two-Stage Adaptive Absorption

Explicit absorption and rate constants and two-stage adaptive clipped step-size absorption bounds
(`compositionalStorm_absorption`, `compositionalStorm_avg_v_norm_le`,
`compositionalStorm_error_sum_bound`) for Compositional STORM (`arXiv:2406.01959v1`, Appendix C,
`eq. 923-941`).

## Main declarations

* `Papers.arxiv_2406_01959.compositionalAbsorbC0`,
  `Papers.arxiv_2406_01959.compositionalErrCoeff1`,
  `Papers.arxiv_2406_01959.compositionalErrCoeff2`,
  `Papers.arxiv_2406_01959.compositionalErrConst`,
  `Papers.arxiv_2406_01959.compositionalExplicitConst`,
  `Papers.arxiv_2406_01959.compositionalAsympConst`: explicit absorption and rate constants.
* `Papers.arxiv_2406_01959.compositionalStorm_absorption`,
  `Papers.arxiv_2406_01959.compositionalStorm_avg_v_norm_le`,
  `Papers.arxiv_2406_01959.compositionalStorm_error_sum_bound`: two-stage absorption, average
  estimator norm `O(T^{-1/3})` bound, and average gradient-error `O(T^{-1/3})` bound.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_01959

section Constants

/-- Stage-1/Stage-2 absorption constant `C₀` from the Young-decoupled compositional descent
inequality (`eq. 923-925`). -/
def compositionalAbsorbC0 (α ΔF C L σ : ℝ) : ℝ :=
  Optimization.adaptiveClippedAbsorbConst α
    (2 * ΔF + (12 * C ^ 2 + 102 * C ^ 2 * L ^ 2) * σ ^ 2)
    (8 * C ^ 2 * L ^ 2 + 76 * C ^ 4 * L ^ 2)
    (L * C ^ 2 + C * L)

/-- Definitional unfolding of `compositionalAbsorbC0`. -/
theorem compositionalAbsorbC0_def (α ΔF C L σ : ℝ) :
    compositionalAbsorbC0 α ΔF C L σ =
      Optimization.adaptiveClippedAbsorbConst α
        (2 * ΔF + (12 * C ^ 2 + 102 * C ^ 2 * L ^ 2) * σ ^ 2)
        (8 * C ^ 2 * L ^ 2 + 76 * C ^ 4 * L ^ 2)
        (L * C ^ 2 + C * L) := rfl

/-- Nonnegativity of `compositionalAbsorbC0` for `0 < α < 1 / 3` and `ΔF, C, L ≥ 0`. -/
theorem compositionalAbsorbC0_nonneg {α ΔF C L σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hΔF : 0 ≤ ΔF) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    0 ≤ compositionalAbsorbC0 α ΔF C L σ := by
  rw [compositionalAbsorbC0_def]
  exact Optimization.adaptiveClippedAbsorbConst_nonneg hα0 hα1 (by positivity) (by positivity)
    (by positivity)

/-- First Young-decoupling coefficient in the unweighted compositional error bound. -/
def compositionalErrCoeff1 (α : ℝ) : ℝ :=
  2 * α * (1 - 2 * α) ^ ((1 - 2 * α) / (2 * α))

/-- Second Young-decoupling coefficient in the unweighted compositional error bound. -/
def compositionalErrCoeff2 (α : ℝ) : ℝ :=
  (α / (1 - α)) * ((1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α)

/-- Explicit squared-error constant multiplying `T ^ (1 / 3)` in the unweighted compositional
error bound (`eq. 935`). -/
def compositionalErrConst (α ΔF C L σ : ℝ) : ℝ :=
  let KA := 8 * C ^ 2 * L ^ 2 + 76 * C ^ 4 * L ^ 2
  (12 * C ^ 2 + 102 * C ^ 2 * L ^ 2) * σ ^ 2 + KA +
    4 * compositionalAbsorbC0 α ΔF C L σ +
    compositionalErrCoeff1 α * (KA / (1 - 2 * α)) ^ (1 / (2 * α)) +
    compositionalErrCoeff2 α * (KA / (1 - 2 * α)) ^ ((1 - α) / α)

/-- Definitional unfolding of `compositionalErrConst`. -/
theorem compositionalErrConst_def (α ΔF C L σ : ℝ) :
    compositionalErrConst α ΔF C L σ =
      let KA := 8 * C ^ 2 * L ^ 2 + 76 * C ^ 4 * L ^ 2
      (12 * C ^ 2 + 102 * C ^ 2 * L ^ 2) * σ ^ 2 + KA +
        4 * compositionalAbsorbC0 α ΔF C L σ +
        compositionalErrCoeff1 α * (KA / (1 - 2 * α)) ^ (1 / (2 * α)) +
        compositionalErrCoeff2 α * (KA / (1 - 2 * α)) ^ ((1 - α) / α) := rfl

/-- Nonnegativity of `compositionalErrConst` for `0 < α < 1 / 3` and `ΔF, C, L ≥ 0`. -/
theorem compositionalErrConst_nonneg {α ΔF C L σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hΔF : 0 ≤ ΔF) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    0 ≤ compositionalErrConst α ΔF C L σ := by
  have h12 : 0 < 1 - 2 * α := by linarith
  have h1 : 0 < 1 - α := by linarith
  have hC0 := compositionalAbsorbC0_nonneg hα0 hα1 hΔF hC hL (σ := σ)
  rw [compositionalErrConst_def, compositionalErrCoeff1, compositionalErrCoeff2]
  dsimp only; positivity

/-- Explicit problem-dependent constant multiplying `T ^ (-1 / 3)` in Theorem 3 (`thm:main_0+`). -/
def compositionalExplicitConst (α ΔF C L σ : ℝ) : ℝ :=
  3 * (compositionalAbsorbC0 α ΔF C L σ) ^ (1 / 2 : ℝ) +
    (4 * compositionalAbsorbC0 α ΔF C L σ) ^ (1 / (2 * (1 - α))) +
    Real.sqrt (compositionalErrConst α ΔF C L σ)

/-- Definitional unfolding of `compositionalExplicitConst`. -/
theorem compositionalExplicitConst_def (α ΔF C L σ : ℝ) :
    compositionalExplicitConst α ΔF C L σ =
      3 * (compositionalAbsorbC0 α ΔF C L σ) ^ (1 / 2 : ℝ) +
        (4 * compositionalAbsorbC0 α ΔF C L σ) ^ (1 / (2 * (1 - α))) +
        Real.sqrt (compositionalErrConst α ΔF C L σ) := rfl

/-- Nonnegativity of `compositionalExplicitConst` for `0 < α < 1 / 3` and `ΔF, C, L ≥ 0`. -/
theorem compositionalExplicitConst_nonneg {α ΔF C L σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hΔF : 0 ≤ ΔF) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    0 ≤ compositionalExplicitConst α ΔF C L σ := by
  have hC0 := compositionalAbsorbC0_nonneg hα0 hα1 hΔF hC hL (σ := σ)
  rw [compositionalExplicitConst_def]; positivity

/-- Asymptotic `α`-dependent constant `K(α)` in `compositionalStorm_rate`. -/
def compositionalAsympConst (α : ℝ) : ℝ := compositionalExplicitConst α 1 1 1 1

/-- Definitional unfolding of `compositionalAsympConst`. -/
theorem compositionalAsympConst_def (α : ℝ) :
    compositionalAsympConst α = compositionalExplicitConst α 1 1 1 1 := rfl

/-- Nonnegativity of `compositionalAsympConst` for `0 < α < 1 / 3`. -/
theorem compositionalAsympConst_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3) :
    0 ≤ compositionalAsympConst α :=
  compositionalExplicitConst_nonneg hα0 hα1 zero_le_one zero_le_one zero_le_one

end Constants

section AbsorptionProofs

private lemma measurable_compositionalCutoff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (M : ℝ) (T : ℕ) {a : ℕ → Ω → ℝ} (ha : ∀ i, Measurable (a i)) :
    Measurable (fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ a i ω) T) := by
  let s : Ω → ℕ := fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ a i ω) T
  let P_lt : ℕ → Ω → Prop := fun k ω ↦ k < T ∧ M < ∑ i ∈ Finset.range (k + 1), a i ω
  have hP : ∀ k, MeasurableSet {ω | P_lt k ω} := fun k ↦ by
    by_cases hk : k < T
    · simp only [P_lt, hk, true_and]
      exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ ha i)
    · simp [P_lt, hk]
  have hs_eq : ∀ n : ℕ, MeasurableSet (s ⁻¹' {n}) := fun n ↦ by
    by_cases hlt : n < T
    · have heq : s ⁻¹' {n} = {ω | P_lt n ω} ∩ ⋂ j ∈ Finset.range n, {ω | P_lt j ω}ᶜ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range]
        dsimp only [s]; rw [Optimization.adaptiveClippedCutoff_def]; split_ifs with h
        · rw [Nat.find_eq_iff h]
        · exact ⟨fun hTn ↦ absurd hTn.symm hlt.ne, fun ⟨hn, _⟩ ↦ absurd ⟨n, hn⟩ h⟩
      rw [heq]
      exact (hP n).inter (MeasurableSet.biInter (Finset.range n).countable_toSet fun j _ ↦
        (hP j).compl)
    · by_cases heqT : n = T
      · have heq : s ⁻¹' {n} = ⋂ j ∈ Finset.range T, {ω | P_lt j ω}ᶜ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
            Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_range, heqT]
          dsimp only [s]; rw [Optimization.adaptiveClippedCutoff_def]; split_ifs with h
          · exact ⟨fun hsT ↦ absurd hsT (Nat.find_spec h).1.ne,
              fun hn ↦ absurd (Nat.find_spec h) (hn (Nat.find h) (Nat.find_spec h).1)⟩
          · exact ⟨fun _ j hj hPj ↦ h ⟨j, hPj⟩, fun _ ↦ rfl⟩
        rw [heq]
        exact MeasurableSet.biInter (Finset.range T).countable_toSet fun j _ ↦ (hP j).compl
      · have hgt : T < n := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heqT)
        have heq : s ⁻¹' {n} = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          exact fun hsn ↦ (Optimization.adaptiveClippedCutoff_le M _ T).not_gt (hsn ▸ hgt)
        rw [heq]; exact MeasurableSet.empty
  intro u _; rw [show u = ⋃ n ∈ u, ({n} : Set ℕ) from by ext; simp, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion u.to_countable fun n _ ↦ hs_eq n

variable {H₁ H₂ Ξ Ζ Ω : Type*} [mΞ : MeasurableSpace Ξ] [mΖ : MeasurableSpace Ζ]
  {μ : Measure Ξ} {ν : Measure Ζ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [MeasurableSpace H₁] [BorelSpace H₁] [SecondCountableTopology H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂] [SecondCountableTopology H₂]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (prob : CompositionalStormMomentProblem H₁ H₂ Ξ Ζ μ ν) {T : ℕ} (hT : 1 ≤ T)
  {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
  {ζ_u0 ζ_v0 : Fin (adaStormB₀ T) → Ω → Ζ} {ξ₀ : Fin (adaStormB₀ T) → Ω → Ξ}
  {ζ_u ζ_v : ℕ → Ω → Ζ} {ξ : ℕ → Ω → Ξ}
  (hζu0_meas : ∀ i, Measurable (ζ_u0 i)) (hζv0_meas : ∀ i, Measurable (ζ_v0 i))
  (hξ0_meas : ∀ i, Measurable (ξ₀ i)) (hζu_meas : ∀ t, Measurable (ζ_u t))
  (hζv_meas : ∀ t, Measurable (ζ_v t)) (hξ_meas : ∀ t, Measurable (ξ t))
  (hζu0_map : ∀ i, P.map (ζ_u0 i) = ν) (hζv0_map : ∀ i, P.map (ζ_v0 i) = ν)
  (hξ0_map : ∀ i, P.map (ξ₀ i) = μ) (hζu_map : ∀ t, P.map (ζ_u t) = ν)
  (hζv_map : ∀ t, P.map (ζ_v t) = ν) (hξ_map : ∀ t, P.map (ξ t) = μ)
  (hIndep : iIndepFun (compositionalOracleStream ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ) P)

include hT hα0 hα1 hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Two-stage adaptive clipped step-size absorption for Compositional STORM. -/
theorem compositionalStorm_absorption :
    let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
      T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
    let M := adaStormM T
    let s : Ω → ℕ := fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ ‖v i ω‖ ^ 2) T
    let S₁ : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (s ω), ‖v i ω‖ ^ 2
    let A : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ i ∈ Finset.Ico (s ω) T, ‖v i ω‖ ^ 2
    let Γ : Ω → ℝ := fun ω ↦ min (A ω) ((A ω) ^ (1 - α))
    Integrable (fun ω ↦ M⁻¹ * S₁ ω) P ∧ Integrable Γ P ∧
      (∀ ω, 0 ≤ M⁻¹ * S₁ ω) ∧ (∀ ω, 0 ≤ Γ ω) ∧
      ∫ ω, M⁻¹ * S₁ ω ∂P ≤ compositionalAbsorbC0 α prob.ΔF prob.C prob.L prob.σ ∧
      ∫ ω, Γ ω ∂P ≤ 4 * compositionalAbsorbC0 α prob.ΔF prob.C prob.L prob.σ := by
  intro v M s S₁ A Γ
  let ℱ := compositionalFiltration ζ_u0 ζ_v0 ξ₀ ζ_u ζ_v ξ
    hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  let Cbase := 2 * prob.ΔF + (12 * prob.C ^ 2 + 102 * prob.C ^ 2 * prob.L ^ 2) * prob.σ ^ 2
  let KA := 8 * prob.C ^ 2 * prob.L ^ 2 + 76 * prob.C ^ 4 * prob.L ^ 2
  let KB := prob.L * prob.C ^ 2 + prob.C * prob.L
  let C₀ := compositionalAbsorbC0 α prob.ΔF prob.C prob.L prob.σ
  have hml := compositionalStorm_measurable_L2 prob hT hα0.le hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hv_meas : ∀ i, Measurable (fun ω ↦ ‖v i ω‖ ^ 2) := fun i ↦
    ((hml i i le_rfl).1.mono (ℱ.le i) le_rfl).norm.pow_const 2
  have hs_meas : Measurable s := measurable_compositionalCutoff M T hv_meas
  have hS₁_meas : Measurable S₁ := by
    rw [show S₁ = fun ω ↦ ∑ i ∈ Finset.range T, if i < s ω then ‖v i ω‖ ^ 2 else 0 from
      funext fun ω ↦ by
        dsimp only [S₁]; rw [← Finset.sum_filter]; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ ⟨lt_of_lt_of_le h (Optimization.adaptiveClippedCutoff_le M _ T), h⟩,
          fun h ↦ h.2⟩]
    exact Finset.measurable_sum _ fun i _ ↦
      Measurable.ite (measurableSet_lt measurable_const hs_meas) (hv_meas i) measurable_const
  have hA_meas : Measurable A := by
    refine measurable_const.mul ?_
    rw [show (fun ω ↦ ∑ i ∈ Finset.Ico (s ω) T, ‖v i ω‖ ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.range T, if s ω ≤ i then ‖v i ω‖ ^ 2 else 0 from
      funext fun ω ↦ by rw [← Finset.sum_filter]; congr 1; ext i; simp; tauto]
    exact Finset.measurable_sum _ fun i _ ↦
      Measurable.ite (measurableSet_le hs_meas measurable_const) (hv_meas i) measurable_const
  have hΓ_meas : Measurable Γ := hA_meas.min (hA_meas.pow_const (1 - α))
  have hV_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range T, ‖v i ω‖ ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦
      (hml i i le_rfl).2.2.2.2.2.2.1.integrable_norm_pow (by norm_num)
  have hM_pos : 0 < M := adaStormM_pos hT
  have hM1 : 1 ≤ M := one_le_adaStormM hT
  have hS₁_nn : ∀ ω, 0 ≤ M⁻¹ * S₁ ω := fun ω ↦
    mul_nonneg (inv_nonneg.2 hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA_nn : ∀ ω, 0 ≤ A ω := fun ω ↦
    mul_nonneg (inv_nonneg.2 hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hΓ_nn : ∀ ω, 0 ≤ Γ ω := fun ω ↦ le_min (hA_nn ω) (Real.rpow_nonneg (hA_nn ω) _)
  have hS₁_int : Integrable (fun ω ↦ M⁻¹ * S₁ ω) P :=
    (hV_int.const_mul M⁻¹).mono' (measurable_const.mul hS₁_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hS₁_nn ω)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Optimization.adaptiveClippedCutoff_le M _ T))
          (fun _ _ _ ↦ sq_nonneg _)) (inv_nonneg.2 hM_pos.le))
  have hΓ_int : Integrable Γ P :=
    (hV_int.const_mul M⁻¹).mono' hΓ_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hΓ_nn ω)]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun _ _ _ ↦ sq_nonneg _)
        (inv_nonneg.2 hM_pos.le)))
  have h13α : 0 < 1 - 3 * α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hKA_nn : 0 ≤ KA := by dsimp only [KA]; positivity
  have hKB_nn : 0 ≤ KB := by dsimp only [KB]; positivity [prob.hL_nonneg, prob.hC_nonneg]
  have hlow : ∀ ω, M⁻¹ * S₁ ω + (1 / 2 : ℝ) * Γ ω ≤ ∑ t ∈ Finset.range T, η t ω * ‖v t ω‖ ^ 2 :=
    fun ω ↦ Optimization.sum_range_adaptiveClippedStep_mul_ge hM_pos hα0 (by linarith)
      (fun _ ↦ sq_nonneg _) T
  have hupp : ∀ ω, Cbase + (KA / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 +
      KB * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ≤ C₀ + (1 / 4 : ℝ) * Γ ω := fun ω ↦ by
    have hk3 := Optimization.sum_range_adaptiveClippedStep_pow_mul_le (k := 3)
      (a := fun i ↦ ‖v i ω‖ ^ 2) (by omega) hM_pos hα0 (by norm_num; linarith)
      (fun _ ↦ sq_nonneg _) T
    have hk2 := Optimization.sum_range_adaptiveClippedStep_pow_mul_le (k := 2)
      (a := fun i ↦ ‖v i ω‖ ^ 2) (by omega) hM_pos hα0 (by norm_num; linarith)
      (fun _ ↦ sq_nonneg _) T
    push_cast at hk3 hk2
    have hk3_sc : (KA / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 3 * ‖v t ω‖ ^ 2 ≤
        KA + (KA / (1 - 3 * α)) * (A ω) ^ (1 - 3 * α) := by
      rw [div_eq_mul_inv, adaStormBeta_inv_eq_M_sq hT]
      have hm := mul_le_mul_of_nonneg_left hk3 (mul_nonneg hKA_nn (sq_nonneg M))
      have hcan : KA * M ^ 2 * M ^ (1 - (3 : ℝ)) = KA := by
        rw [mul_assoc, ← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; push_cast
        rw [show (2 : ℝ) + (1 - 3) = 0 by norm_num, Real.rpow_zero, mul_one]
      refine hm.trans_eq ?_; rw [show (KA * M ^ 2) * (M ^ (1 - (3 : ℝ)) *
          (1 + 1 / (1 - 3 * α) * A ω ^ (1 - 3 * α))) =
        (KA * M ^ 2 * M ^ (1 - (3 : ℝ))) * (1 + 1 / (1 - 3 * α) * A ω ^ (1 - 3 * α))
        by ring, hcan]; ring
    have hk2_sc : KB * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ≤
        KB + (KB / (1 - 2 * α)) * (A ω) ^ (1 - 2 * α) := by
      have hM_le : M ^ (1 - (2 : ℝ)) ≤ 1 := by
        rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
        exact inv_le_one_of_one_le₀ hM1
      have h_rhs_nn : 0 ≤ 1 + 1 / (1 - 2 * α) * A ω ^ (1 - 2 * α) :=
        add_nonneg zero_le_one
          (mul_nonneg (div_nonneg zero_le_one h12α.le) (Real.rpow_nonneg (hA_nn ω) _))
      exact (mul_le_mul_of_nonneg_left hk2 hKB_nn).trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hM_le h_rhs_nn).trans_eq (one_mul _))
        hKB_nn) |>.trans_eq (by ring)
    have hy3 := Optimization.mul_rpow_le_const_add_min hα0 h13α (by linarith : 1 - 3 * α < 1 - α)
      (by norm_num : (0 : ℝ) < 1 / 8) (div_nonneg hKA_nn h13α.le) (hA_nn ω)
    have hy2 := Optimization.mul_rpow_le_const_add_min hα0 h12α (by linarith : 1 - 2 * α < 1 - α)
      (by norm_num : (0 : ℝ) < 1 / 8) (div_nonneg hKB_nn h12α.le) (hA_nn ω)
    rw [show 1 - (1 - 3 * α) = 3 * α by ring, show 1 - α - (1 - 3 * α) = 2 * α by ring,
      show (1 - 3 * α) / (1 / 8 : ℝ) = 8 * (1 - 3 * α) by ring,
      show (1 - 3 * α) / ((1 - α) * (1 / 8 : ℝ)) = 8 * (1 - 3 * α) / (1 - α) by
        field_simp [h1α.ne']] at hy3
    rw [show 1 - (1 - 2 * α) = 2 * α by ring, show 1 - α - (1 - 2 * α) = α by ring,
      show (1 - 2 * α) / (1 / 8 : ℝ) = 8 * (1 - 2 * α) by ring,
      show (1 - 2 * α) / ((1 - α) * (1 / 8 : ℝ)) = 8 * (1 - 2 * α) / (1 - α) by
        field_simp [h1α.ne']] at hy2
    dsimp only [C₀]; rw [compositionalAbsorbC0_def, Optimization.adaptiveClippedAbsorbConst_def]
    dsimp only [Cbase, KA, KB] at hk3_sc hk2_sc hy3 hy2 ⊢
    linarith
  have hηv_int : ∀ t, Integrable (fun ω ↦ η t ω * ‖v t ω‖ ^ 2) P := fun t ↦ by
    simpa only [pow_one] using compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα0.le
      hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map
      hζv_map hξ_map hIndep t 1 (hml t t le_rfl).2.2.2.2.2.2.1
  have hη2v_int : ∀ t, Integrable (fun ω ↦ (η t ω) ^ 2 * ‖v t ω‖ ^ 2) P := fun t ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα0.le hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t 2
      (hml t t le_rfl).2.2.2.2.2.2.1
  have hη3v_int : ∀ t, Integrable (fun ω ↦ (η t ω) ^ 3 * ‖v t ω‖ ^ 2) P := fun t ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα0.le hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep t 3
      (hml t t le_rfl).2.2.2.2.2.2.1
  have hint_low := integral_mono (hS₁_int.add (hΓ_int.const_mul _))
    (integrable_finsetSum _ fun t _ ↦ hηv_int t) hlow
  have hadd_low := integral_add hS₁_int (hΓ_int.const_mul (1 / 2 : ℝ))
  dsimp only [Pi.add_apply] at hadd_low hint_low
  rw [hadd_low, integral_const_mul (1 / 2 : ℝ) Γ,
    integral_finsetSum _ fun t _ ↦ hηv_int t] at hint_low
  have hdesc := compositionalStorm_descent_combined_le prob hT hα0.le hζu0_meas hζv0_meas
    hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have h_r1 := (integrable_const Cbase).add
    ((integrable_finsetSum (Finset.range T) fun t _ ↦ hη3v_int t).const_mul (KA / β))
  have h_r2 := (integrable_finsetSum (Finset.range T) fun t _ ↦ hη2v_int t).const_mul KB
  have hint_upp := integral_mono (h_r1.add h_r2)
    ((integrable_const C₀).add (hΓ_int.const_mul (1 / 4 : ℝ))) hupp
  have hadd_u1 := integral_add h_r1 h_r2
  have hadd_u2 := integral_add (integrable_const Cbase)
    ((integrable_finsetSum (Finset.range T) fun t _ ↦ hη3v_int t).const_mul (KA / β))
  have hadd_u3 := integral_add (integrable_const C₀) (hΓ_int.const_mul (1 / 4 : ℝ))
  dsimp only [Pi.add_apply] at hadd_u1 hadd_u2 hadd_u3 hint_upp
  rw [hadd_u1, hadd_u2, hadd_u3,
    integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul,
    integral_const_mul (KA / β), integral_const_mul KB, integral_const_mul (1 / 4 : ℝ) Γ,
    integral_finsetSum _ fun t _ ↦ hη3v_int t,
    integral_finsetSum _ fun t _ ↦ hη2v_int t] at hint_upp
  have hS₁_nn_int : 0 ≤ ∫ ω, M⁻¹ * S₁ ω ∂P := integral_nonneg hS₁_nn
  have hΓ_nn_int : 0 ≤ ∫ ω, Γ ω ∂P := integral_nonneg hΓ_nn
  dsimp only [Cbase, KA, KB, η, v, β] at hint_upp hint_low hdesc
  simp only [div_eq_mul_inv] at hint_upp hint_low hdesc
  exact ⟨hS₁_int, hΓ_int, hS₁_nn, hΓ_nn, by linarith, by linarith⟩

include hT hα0 hα1 hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Average estimator norm bound `(T : ℝ)⁻¹ * ∑ 𝔼[‖v_t‖] ≤ O(T^{-1/3})` (`eq. 929`). -/
theorem compositionalStorm_avg_v_norm_le :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
        T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω‖ ∂P ≤
      (3 * (compositionalAbsorbC0 α prob.ΔF prob.C prob.L prob.σ) ^ (1 / 2 : ℝ) +
        (4 * compositionalAbsorbC0 α prob.ΔF prob.C prob.L prob.σ) ^ (1 / (2 * (1 - α)))) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let M := adaStormM T
  let s : Ω → ℕ := fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ ‖v i ω‖ ^ 2) T
  let S₁ : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (s ω), ‖v i ω‖ ^ 2
  let A : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ i ∈ Finset.Ico (s ω) T, ‖v i ω‖ ^ 2
  let Γ : Ω → ℝ := fun ω ↦ min (A ω) ((A ω) ^ (1 - α))
  obtain ⟨hS₁_int, hΓ_int, hS₁_nn, hΓ_nn, hS₁_bd, hΓ_bd⟩ :=
    compositionalStorm_absorption prob hT hα0 hα1 hζu0_meas hζv0_meas hξ0_meas hζu_meas
      hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hml := compositionalStorm_measurable_L2 prob hT hα0.le hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hv_int : ∀ t, Integrable (fun ω ↦ ‖v t ω‖) P := fun t ↦
    (hml t t le_rfl).2.2.2.2.2.2.1.norm.integrable one_le_two
  have hj1 := ProbabilityTheory.integral_rpow_le_rpow_integral (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (Eventually.of_forall hS₁_nn) hS₁_int
  have hj2 := ProbabilityTheory.integral_rpow_le_rpow_integral (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (Eventually.of_forall hΓ_nn) hΓ_int
  have hp_pos : (0 : ℝ) < 1 / (2 * (1 - α)) := by positivity [show 0 < 1 - α by linarith]
  have hp_le : 1 / (2 * (1 - α)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hj3 := ProbabilityTheory.integral_rpow_le_rpow_integral hp_pos hp_le
    (Eventually.of_forall hΓ_nn) hΓ_int
  have hC₀_nn := compositionalAbsorbC0_nonneg hα0 hα1 prob.ΔF_nonneg prob.hC_nonneg prob.hL_nonneg
    (σ := prob.σ)
  have hpath : ∀ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖v t ω‖ ≤
      ((M⁻¹ * S₁ ω) ^ (1 / 2 : ℝ) + Γ ω ^ (1 / 2 : ℝ) + Γ ω ^ (1 / (2 * (1 - α)))) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := fun ω ↦ by
    have havg := Optimization.adaptiveClippedStep_avg_sqrt_le hT (adaStormM_def T) hα0.le
      (by linarith) (fun _ ↦ sq_nonneg _) (le_refl (M⁻¹ * S₁ ω))
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow] at havg; exact havg
  have hj12 := hj1.1.add hj2.1
  have hj123 := hj12.add hj3.1
  have hrhs_int := hj123.mul_const ((T : ℝ) ^ (-1 / 3 : ℝ))
  have hint :=
    integral_mono ((integrable_finsetSum _ fun t _ ↦ hv_int t).const_mul _) hrhs_int hpath
  have ha1 := integral_add hj12 hj3.1
  have ha2 := integral_add hj1.1 hj2.1
  dsimp only [Pi.add_apply] at ha1 ha2
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hv_int t, integral_mul_const] at hint
  dsimp only [Pi.add_apply] at hint
  rw [ha1, ha2] at hint
  have h1_bd := hj1.2.trans (Real.rpow_le_rpow (integral_nonneg hS₁_nn) hS₁_bd (by norm_num))
  have h2_bd : ∫ ω, Γ ω ^ (1 / 2 : ℝ) ∂P ≤
      2 * (compositionalAbsorbC0 α prob.ΔF prob.C prob.L prob.σ) ^ (1 / 2 : ℝ) := by
    have h4 : (4 * compositionalAbsorbC0 α prob.ΔF prob.C prob.L prob.σ) ^ (1 / 2 : ℝ) =
        2 * (compositionalAbsorbC0 α prob.ΔF prob.C prob.L prob.σ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hC₀_nn, show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact hj2.2.trans ((Real.rpow_le_rpow (integral_nonneg hΓ_nn) hΓ_bd (by norm_num)).trans_eq h4)
  have h3_bd := hj3.2.trans (Real.rpow_le_rpow (integral_nonneg hΓ_nn) hΓ_bd hp_pos.le)
  exact hint.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg T) _))

include hT hα0 hα1 hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas hξ_meas
  hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep in
/-- Average gradient-estimator error bound `(T : ℝ)⁻¹ * ∑ 𝔼[‖v_t - ∇F(x_t)‖] ≤ O(T^{-1/3})`. -/
theorem compositionalStorm_error_sum_bound :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
          T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω -
        compositionalGrad prob.dg prob.gradf prob.g
          (compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
            T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v t ω)‖ ∂P ≤
      Real.sqrt (compositionalErrConst α prob.ΔF prob.C prob.L prob.σ) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
  let v := compositionalStormV prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let x := compositionalStormX prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let η := compositionalStormEta prob.x₀ prob.gEst prob.dgEst prob.gradfEst
    T α ζ_u0 ζ_u ξ₀ ζ_v0 ξ ζ_v
  let β := adaStormBeta T
  let M := adaStormM T
  let KA := 8 * prob.C ^ 2 * prob.L ^ 2 + 76 * prob.C ^ 4 * prob.L ^ 2
  let e : ℕ → Ω → H₁ := fun k ω ↦
    v k ω - compositionalGrad prob.dg prob.gradf prob.g (x k ω)
  let s : Ω → ℕ := fun ω ↦ Optimization.adaptiveClippedCutoff M (fun i ↦ ‖v i ω‖ ^ 2) T
  let A : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ i ∈ Finset.Ico (s ω) T, ‖v i ω‖ ^ 2
  let Γ : Ω → ℝ := fun ω ↦ min (A ω) ((A ω) ^ (1 - α))
  obtain ⟨_, hΓ_int, _, hΓ_nn, _, hΓ_bd⟩ :=
    compositionalStorm_absorption prob hT hα0 hα1 hζu0_meas hζv0_meas hξ0_meas hζu_meas
      hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hml := compositionalStorm_measurable_L2 prob hT hα0.le hζu0_meas hζv0_meas hξ0_meas
    hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have he_L2 : ∀ k, MemLp (e k) 2 P := fun k ↦
    (compositionalStorm_errors_L2 prob hT hα0.le hζu0_meas hζv0_meas hξ0_meas hζu_meas hζv_meas
      hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k).2.2
  have hη2v_int : ∀ k, Integrable (fun ω ↦ (η k ω) ^ 2 * ‖v k ω‖ ^ 2) P := fun k ↦
    compositionalStorm_eta_pow_mul_norm_sq_integrable prob hT hα0.le hζu0_meas hζv0_meas hξ0_meas
      hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep k 2
      (hml k k le_rfl).2.2.2.2.2.2.1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hM_pos : 0 < M := adaStormM_pos hT
  have h12α : 0 < 1 - 2 * α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hKA_nn : 0 ≤ KA := by dsimp only [KA]; positivity
  let C_K := KA + compositionalErrCoeff1 α * (KA / (1 - 2 * α)) ^ (1 / (2 * α)) +
    compositionalErrCoeff2 α * (KA / (1 - 2 * α)) ^ ((1 - α) / α)
  have hpath : ∀ ω, (KA / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ≤
      (C_K + Γ ω) * (T : ℝ) ^ (1 / 3 : ℝ) := fun ω ↦ by
    have hk2 := Optimization.sum_range_adaptiveClippedStep_pow_mul_le (k := 2)
      (a := fun i ↦ ‖v i ω‖ ^ 2) (by omega) hM_pos hα0 (by norm_num; linarith)
      (fun _ ↦ sq_nonneg _) T
    push_cast at hk2
    have hM_can : KA * M ^ 2 * M ^ (1 - (2 : ℝ)) = KA * (T : ℝ) ^ (1 / 3 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; push_cast
      rw [show (2 : ℝ) + (1 - 2) = 1 by norm_num, Real.rpow_one]
      dsimp only [M]; rw [adaStormM_def]
    have hA_nn : 0 ≤ A ω :=
      mul_nonneg (inv_nonneg.2 hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hstep1 : (KA / β) * ∑ t ∈ Finset.range T, (η t ω) ^ 2 * ‖v t ω‖ ^ 2 ≤
        (KA + (KA / (1 - 2 * α)) * (A ω) ^ (1 - 2 * α)) * (T : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_eq_mul_inv, adaStormBeta_inv_eq_M_sq hT]
      have hm := mul_le_mul_of_nonneg_left hk2 (mul_nonneg hKA_nn (sq_nonneg M))
      refine hm.trans_eq ?_; rw [show (KA * M ^ 2) * (M ^ (1 - (2 : ℝ)) *
          (1 + 1 / (1 - 2 * α) * A ω ^ (1 - 2 * α))) =
        (KA * M ^ 2 * M ^ (1 - (2 : ℝ))) * (1 + 1 / (1 - 2 * α) * A ω ^ (1 - 2 * α))
        by ring, hM_can]; ring
    have hy := Optimization.mul_rpow_le_const_add_min hα0 h12α
      (by linarith : 1 - 2 * α < 1 - α) zero_lt_one (div_nonneg hKA_nn h12α.le) hA_nn
    rw [show 1 - (1 - 2 * α) = 2 * α by ring, div_one,
      show 1 - α - (1 - 2 * α) = α by ring, mul_one, one_mul] at hy
    have hy' : (KA / (1 - 2 * α)) * (A ω) ^ (1 - 2 * α) ≤
        compositionalErrCoeff1 α * (KA / (1 - 2 * α)) ^ (1 / (2 * α)) +
          compositionalErrCoeff2 α * (KA / (1 - 2 * α)) ^ ((1 - α) / α) + Γ ω := by
      rw [compositionalErrCoeff1, compositionalErrCoeff2]; exact hy
    exact hstep1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_K]; linarith)
      (Real.rpow_nonneg hT_pos.le _))
  have hrhs_int : Integrable (fun ω ↦ (C_K + Γ ω) * (T : ℝ) ^ (1 / 3 : ℝ)) P :=
    ((integrable_const C_K).add hΓ_int).mul_const _
  have hint_path := integral_mono ((integrable_finsetSum _ fun t _ ↦ hη2v_int t).const_mul (KA / β))
    hrhs_int hpath
  rw [integral_const_mul (KA / β), integral_finsetSum _ fun t _ ↦ hη2v_int t,
    integral_mul_const, integral_add (integrable_const C_K) hΓ_int,
    integral_const, probReal_univ, one_smul] at hint_path
  have hunw := compositionalStorm_unweighted_grad_err_sum_le prob hT hα0.le hζu0_meas hζv0_meas
    hξ0_meas hζu_meas hζv_meas hξ_meas hζu0_map hζv0_map hξ0_map hζu_map hζv_map hξ_map hIndep
  have hE_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂P ≤
      compositionalErrConst α prob.ΔF prob.C prob.L prob.σ * (T : ℝ) ^ (1 / 3 : ℝ) := by
    have he_eq : ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ^ 2 ∂P =
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖compositionalGrad prob.dg prob.gradf prob.g (x t ω) - v t ω‖ ^ 2 ∂P :=
      Finset.sum_congr rfl fun t _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [e]; rw [norm_sub_rev])
    have hr := mul_le_mul_of_nonneg_right
      (by linarith : C_K + ∫ ω, Γ ω ∂P ≤ C_K + 4 * compositionalAbsorbC0 α prob.ΔF prob.C prob.L
        prob.σ) (Real.rpow_nonneg hT_pos.le (1 / 3 : ℝ))
    rw [he_eq, compositionalErrConst_def]
    dsimp only [C_K, KA, x, v, η, β] at hint_path hunw hr ⊢
    linarith
  have hjensen : ∀ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖e t ω‖ ^ 2 ∂P) :=
    fun t _ ↦ by simpa only [Real.sqrt_sq (norm_nonneg _)] using
      (ProbabilityTheory.integrable_and_integral_sqrt_le_sqrt_integral
        (Eventually.of_forall fun ω ↦ sq_nonneg ‖e t ω‖)
        ((he_L2 t).integrable_norm_pow (by norm_num))).2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ))
    (fun t ↦ Real.sqrt (∫ ω, ‖e t ω‖ ^ 2 ∂P))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)] at hcs
  have hsum_le : ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ∂P ≤
      Real.sqrt ((T : ℝ) * (compositionalErrConst α prob.ΔF prob.C prob.L prob.σ *
        (T : ℝ) ^ (1 / 3 : ℝ))) :=
    (Finset.sum_le_sum hjensen).trans ((Real.le_sqrt_of_sq_le hcs).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE_sum hT_pos.le)))
  have hT_pow : (T : ℝ)⁻¹ * Real.sqrt ((T : ℝ) *
      (compositionalErrConst α prob.ΔF prob.C prob.L prob.σ * (T : ℝ) ^ (1 / 3 : ℝ))) =
      Real.sqrt (compositionalErrConst α prob.ΔF prob.C prob.L prob.σ) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
    rw [show (T : ℝ) * (compositionalErrConst α prob.ΔF prob.C prob.L prob.σ *
        (T : ℝ) ^ (1 / 3 : ℝ)) =
        compositionalErrConst α prob.ΔF prob.C prob.L prob.σ *
          ((T : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ)) by ring,
      Real.sqrt_mul (compositionalErrConst_nonneg hα0 hα1 prob.ΔF_nonneg prob.hC_nonneg
        prob.hL_nonneg)]
    simp_rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rhs; arg 1; lhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos, ← Real.rpow_mul hT_pos.le,
      show ((1 : ℝ) + 1 / 3) * (1 / 2) = 2 / 3 by norm_num, mul_left_comm,
      ← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hT_pos]
    congr 2; norm_num
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hT_pos.le)).trans_eq hT_pow

end AbsorptionProofs

end Papers.arxiv_2406_01959

end
