module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaSaTrajectory

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Main Non-Convex Convergence Theorem and Bernoulli Instantiation for `FSPDA-SA`

This module formalizes the randomized-stopping non-convex stationarity and consensus convergence
theorem for `FSPDA-SA` (`arXiv:2410.18774`) on `EuclideanSpace ℝ (Fin n × Fin d)` under standard
Lean axioms, and provides a complete end-to-end instantiation on the heterogeneous $n$-agent
Bernoulli complete-graph problem.

## Main declarations

- **Main non-convex convergence theorem**:
  `fspdaSa_main_convergence`.
- **Concrete end-to-end Bernoulli complete-graph instantiation**:
  `fspdaSa_complete_bernoulli_convergence`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`):
- Section 3 (`\label{thm:main}`, lines 523–583):
  `fspdaSa_main_convergence`, `fspdaSa_complete_bernoulli_convergence`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Uniform Stopping Expectation Helpers -/

private theorem measurePreserving_integral_comp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hmp : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have hae : AEStronglyMeasurable g (μ.map f) := by
    rw [hmp.map_eq]; exact hg.aestronglyMeasurable
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hae]

private theorem integral_prod_uniformOn_univ_fin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (T : ℕ) {h : Ω → Fin T → ℝ}
    (hh : ∀ t : Fin T, Integrable (fun ω ↦ h ω t) μ) :
    ∫ p : Ω × Fin T, h p.1 p.2
      ∂(μ.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) =
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ ω, h ω t ∂μ := by
  let μ_u := ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))
  let ind : Fin T → Fin T → ℝ := fun t s ↦ if s = t then 1 else 0
  have hsum_eq : (fun p : Ω × Fin T ↦ h p.1 p.2) =
      fun p ↦ ∑ t : Fin T, h p.1 t * ind t p.2 := by
    ext ⟨ω, s⟩; symm
    rw [Finset.sum_eq_single s]
    · simp [ind]
    · intro t _ hts; simp [ind, Ne.symm hts]
    · intro hs; exact False.elim (hs (Finset.mem_univ s))
  have hterm_int : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      Integrable (fun p : Ω × Fin T ↦ h p.1 t * ind t p.2) (μ.prod μ_u) :=
    fun t _ ↦ (hh t).mul_prod Integrable.of_finite
  rw [hsum_eq, integral_finsetSum Finset.univ hterm_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_prod_mul (fun ω ↦ h ω t) (ind t), integral_uniformOn_univ_fin T (ind t),
    smul_eq_mul, Finset.sum_eq_single t (fun s _ hst ↦ by simp [ind, hst])
      (fun ht ↦ False.elim (ht (Finset.mem_univ t)))]
  simp only [ind, ↓reduceIte, mul_one]; ring

/-! ### 2. Main Non-Convex Convergence Theorem -/

/-- Main non-convex stationarity and consensus convergence theorem for `FSPDA-SA` under uniform
random stopping ${\mathsf{T}} \sim \mathrm{Unif}(\mathrm{Fin}\ T)$ (`0 < T`). -/
theorem fspdaSa_main_convergence {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A) (hn : 0 < n)
    {a δ_1 α β η γ : ℝ} (ha : 0 < a)
    (hvalid : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    {T : ℕ} (hT : 0 < T) :
    let R := expectedMask P_a mask
    let b := a * η / β
    let d_coef := δ_1 * η * a
    let c := ((η * β + γ) * d_coef - 2 * η * γ * a) / (2 * β * b)
    let F_0 := fspdaSaPointPotential a b c d_coef α η f gradf A R x₀ lam₀
    let C_σ := fspdaSaNoiseConst n L ρ_min a b c d_coef α η
    let μ_traj := Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)
    let μ_stop := ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))
    let x_stop (p : (Fin T → (∀ i, Ξ_i i) × Ξ_a) × Fin T) :=
      (fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T p.1 p.2.castSucc).1
    ∫ p, ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2 ∂(μ_traj.prod μ_stop) ≤
        (F_0 - f_star) / (α * (T : ℝ) / 8) + 8 * α * C_σ * (avgVar σ / (n : ℝ)) ∧
      ∫ p, (∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2)
          ∂(μ_traj.prod μ_stop) ≤
        (F_0 - f_star) / (a * γ * ρ_min * (T : ℝ) / 8) +
          8 * α ^ 2 * C_σ * avgVar σ / (a * γ * ρ_min * (n : ℝ)) := by
  intro R b d_coef c F_0 C_σ μ_traj μ_stop x_stop
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hρ_pos : 0 < ρ_min := hspec.1
  have hvalid_cp := hvalid
  rcases hvalid_cp with ⟨hα0, _, _, hγ0, _⟩
  let μ_step := (Measure.pi P_i).prod P_a
  let K := consensusMat n d
  let F_pot (p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d)) :=
    fspdaSaPointPotential a b c d_coef α η f gradf A R p.1 p.2
  let N := C_σ * α ^ 2 * avgVar σ / (n : ℝ)
  let E_F (k : ℕ) : ℝ := ∫ ω : Fin k → (∀ i, Ξ_i i) × Ξ_a,
    F_pot (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ k ω)
    ∂(Measure.pi (fun _ : Fin k ↦ μ_step))
  let E_grad (k : ℕ) : ℝ := ∫ ω : Fin k → (∀ i, Ξ_i i) × Ξ_a,
    ‖globalGrad gradf (netAvg (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ k ω).1)‖ ^ 2
    ∂(Measure.pi (fun _ : Fin k ↦ μ_step))
  let E_cons (k : ℕ) : ℝ := ∫ ω : Fin k → (∀ i, Ξ_i i) × Ξ_a,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
      (fspdaSaTermState α β η γ stocGrad A mask x₀ lam₀ k ω).1
    ∂(Measure.pi (fun _ : Fin k ↦ μ_step))
  have htel : ∀ M : ℕ,
      (α / 8) * (∑ k ∈ Finset.range M, E_grad k) +
        (a * γ * ρ_min / 8) * (∑ k ∈ Finset.range M, E_cons k) ≤
      (E_F 0 - E_F M) + (M : ℝ) * N := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      have hstep := (fspdaSaTermState_potential_integrable_and_step P_i P_a hsmooth hspec hvar
        hvarA hn ha hvalid x₀ lam₀ M).2.2.2.2.1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih, hstep,
        show (α / 8) * (∑ k ∈ Finset.range M, E_grad k + E_grad M) =
          (α / 8) * (∑ k ∈ Finset.range M, E_grad k) + (α / 8) * E_grad M by ring,
        show (a * γ * ρ_min / 8) * (∑ k ∈ Finset.range M, E_cons k + E_cons M) =
          (a * γ * ρ_min / 8) * (∑ k ∈ Finset.range M, E_cons k) +
            (a * γ * ρ_min / 8) * E_cons M by ring,
        show ((M : ℝ) + 1) * N = (M : ℝ) * N + N by ring]
  have hEF0 : E_F 0 = F_0 := by
    dsimp only [E_F, F_pot, F_0]
    simp only [fspdaSaTermState_zero]
    rw [integral_const, probReal_univ, one_smul]
  have hEFT_lb : f_star ≤ E_F T := by
    have hF_T := (fspdaSaTermState_potential_integrable_and_step P_i P_a hsmooth hspec hvar
      hvarA hn ha hvalid x₀ lam₀ T).2.1
    calc f_star = ∫ _, f_star ∂μ_traj := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ E_F T := integral_mono (integrable_const f_star) hF_T fun ω ↦
          (fspdaSa_potential_step P_i P_a hsmooth hspec hvar hvarA hn ha hvalid _ _).1.2
  have htel_T := htel T
  rw [hEF0] at htel_T
  have hgrad_nn : 0 ≤ ∑ k ∈ Finset.range T, E_grad k :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hcons_nn : 0 ≤ ∑ k ∈ Finset.range T, E_cons k :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦
      matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _
  have hproj_grad : ∀ t : Fin T,
      Integrable (fun ω : Fin T → (∀ i, Ξ_i i) × Ξ_a ↦
        ‖globalGrad gradf
          (netAvg (fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω t.castSucc).1)‖ ^ 2)
        μ_traj ∧
      (∫ ω : Fin T → (∀ i, Ξ_i i) × Ξ_a,
        ‖globalGrad gradf
          (netAvg (fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω t.castSucc).1)‖ ^ 2
        ∂μ_traj) = E_grad t.val := fun t ↦ by
    simp_rw [fspdaSaFinTraj_def]
    let emb : Fin t.val ↪ Fin T := ⟨Fin.castLE t.isLt.le, Fin.castLE_injective t.isLt.le⟩
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin T ↦ μ_step) emb
    have hg_t := (fspdaSaTermState_potential_integrable_and_step P_i P_a hsmooth hspec hvar
      hvarA hn ha hvalid x₀ lam₀ t.val).2.2.1
    exact ⟨hmp.integrable_comp_of_integrable hg_t, measurePreserving_integral_comp hmp hg_t⟩
  have hproj_cons : ∀ t : Fin T,
      Integrable (fun ω : Fin T → (∀ i, Ξ_i i) × Ξ_a ↦
        ∑ i : Fin n,
          ‖agentBlock (fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω t.castSucc).1 i -
            netAvg (fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω t.castSucc).1‖ ^ 2)
        μ_traj ∧
      (∫ ω : Fin T → (∀ i, Ξ_i i) × Ξ_a,
        (∑ i : Fin n,
          ‖agentBlock (fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω t.castSucc).1 i -
            netAvg (fspdaSaFinTraj α β η γ stocGrad A mask x₀ lam₀ T ω t.castSucc).1‖ ^ 2)
        ∂μ_traj) = E_cons t.val := fun t ↦ by
    simp_rw [← weightedNormSq_consensusMat_eq_sum hn, fspdaSaFinTraj_def]
    let emb : Fin t.val ↪ Fin T := ⟨Fin.castLE t.isLt.le, Fin.castLE_injective t.isLt.le⟩
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin T ↦ μ_step) emb
    have hc_t := (fspdaSaTermState_potential_integrable_and_step P_i P_a hsmooth hspec hvar
      hvarA hn ha hvalid x₀ lam₀ t.val).2.2.2.1
    exact ⟨hmp.integrable_comp_of_integrable hc_t, measurePreserving_integral_comp hmp hc_t⟩
  refine ⟨?_, ?_⟩
  · rw [integral_prod_uniformOn_univ_fin μ_traj T (fun t ↦ (hproj_grad t).1),
      Finset.sum_congr rfl (fun t _ ↦ (hproj_grad t).2), Fin.sum_univ_eq_sum_range E_grad T]
    have hsum_ub : (α / 8) * (∑ k ∈ Finset.range T, E_grad k) ≤ (F_0 - f_star) + (T : ℝ) * N := by
      have hc0 : 0 ≤ (a * γ * ρ_min / 8) * (∑ k ∈ Finset.range T, E_cons k) :=
        mul_nonneg (by positivity) hcons_nn
      linarith only [htel_T, hEFT_lb, hc0]
    have hdiv := mul_le_mul_of_nonneg_left hsum_ub (by positivity : 0 ≤ 8 / (α * (T : ℝ)))
    exact (by field_simp [hα0.ne', hT_pos.ne'] :
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, E_grad k =
        (8 / (α * (T : ℝ))) * ((α / 8) * ∑ k ∈ Finset.range T, E_grad k)).trans_le
      (hdiv.trans_eq (by dsimp only [N]; field_simp [hα0.ne', hT_pos.ne', hn_pos.ne']))
  · rw [integral_prod_uniformOn_univ_fin μ_traj T (fun t ↦ (hproj_cons t).1),
      Finset.sum_congr rfl (fun t _ ↦ (hproj_cons t).2), Fin.sum_univ_eq_sum_range E_cons T]
    have hsum_ub : (a * γ * ρ_min / 8) * (∑ k ∈ Finset.range T, E_cons k) ≤
        (F_0 - f_star) + (T : ℝ) * N := by
      have hg0 : 0 ≤ (α / 8) * (∑ k ∈ Finset.range T, E_grad k) :=
        mul_nonneg (by positivity) hgrad_nn
      linarith only [htel_T, hEFT_lb, hg0]
    have hdiv := mul_le_mul_of_nonneg_left hsum_ub
      (by positivity : 0 ≤ 8 / (a * γ * ρ_min * (T : ℝ)))
    exact (by field_simp [ha.ne', hγ0.ne', hρ_pos.ne', hT_pos.ne'] :
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, E_cons k =
        (8 / (a * γ * ρ_min * (T : ℝ))) *
          ((a * γ * ρ_min / 8) * ∑ k ∈ Finset.range T, E_cons k)).trans_le
      (hdiv.trans_eq
        (by dsimp only [N]; field_simp [ha.ne', hγ0.ne', hρ_pos.ne', hT_pos.ne', hn_pos.ne']))

/-! ### 3. Intended-Domain Bernoulli Complete-Graph Instantiation -/

/-- End-to-end instantiation of `fspdaSa_main_convergence` and `fspdaSa_pl_iterated_convergence`
on the non-degenerate heterogeneous $n$-agent ($2 \le n$, $0 < d$) Bernoulli complete-graph
problem with strictly positive gradient and topology variances
(`exists_joint_assumptions_top_bernoulli`). -/
theorem fspdaSa_complete_bernoulli_convergence {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    ∃ (D : Digraph (Fin n)) (_ : DecidableRel D.Adj)
      (P_i : Fin n → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (P_i i))
      (P_a : Measure Bool) (_ : IsProbabilityMeasure P_a)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (stocGrad : Fin n → EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
      (σ : Fin n → ℝ) (μ f_star σ_A γ η α_max : ℝ),
      D.IsOrientationOf (⊤ : SimpleGraph (Fin n)) ∧
      (∃ z₀ : EuclideanSpace ℝ (Fin d), f ⟨0, by omega⟩ z₀ ≠ f ⟨1, by omega⟩ z₀) ∧
      (∀ i, 0 < σ i) ∧ 0 < σ_A ∧ 0 < γ ∧ 0 < η ∧ 0 < α_max ∧
      ∀ (α : ℝ), 0 < α → α ≤ α_max →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n × Fin d))
          (lam₀ : EuclideanSpace ℝ ((Fin n × Fin n) × Fin d)) (T : ℕ), 0 < T →
          let A := graphIncidence D d
          let R := expectedMask P_a uniformBoolMask
          let b := 1 * η / 1
          let d_coef := 8 * η * 1
          let c := ((η * 1 + γ) * d_coef - 2 * η * γ * 1) / (2 * 1 * b)
          let F_0 := fspdaSaPointPotential 1 b c d_coef α η f gradf A R x₀ lam₀
          let C_σ := fspdaSaNoiseConst n 1 ((n : ℝ) / 2) 1 b c d_coef α η
          let δ := fspdaSaPlRate μ ((n : ℝ) / 2) 8 α 1 η γ
          let μ_traj := Measure.pi (fun _ : Fin T ↦ (Measure.pi P_i).prod P_a)
          let μ_stop := ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))
          let x_stop (p : (Fin T → (Fin n → Bool) × Bool) × Fin T) :=
            (fspdaSaFinTraj α 1 η γ stocGrad A uniformBoolMask x₀ lam₀ T p.1 p.2.castSucc).1
          let s_T (ω : Fin T → (Fin n → Bool) × Bool) :=
            fspdaSaFinTraj α 1 η γ stocGrad A uniformBoolMask x₀ lam₀ T ω (Fin.last T)
          (0 < δ ∧ δ < 1) ∧
            ∫ p, ‖globalGrad gradf (netAvg (x_stop p))‖ ^ 2 ∂(μ_traj.prod μ_stop) ≤
              (F_0 - f_star) / (α * (T : ℝ) / 8) + 8 * α * C_σ * (avgVar σ / (n : ℝ)) ∧
            ∫ p, (∑ i : Fin n, ‖agentBlock (x_stop p) i - netAvg (x_stop p)‖ ^ 2)
                ∂(μ_traj.prod μ_stop) ≤
              (F_0 - f_star) / (1 * γ * ((n : ℝ) / 2) * (T : ℝ) / 8) +
                8 * α ^ 2 * C_σ * avgVar σ / (1 * γ * ((n : ℝ) / 2) * (n : ℝ)) ∧
            ∫ ω, (fspdaSaPointPotential 1 b c d_coef α η f gradf A R (s_T ω).1 (s_T ω).2 - f_star)
                ∂μ_traj ≤
              (1 - δ) ^ T * (F_0 - f_star) + (C_σ * α ^ 2 * avgVar σ / (n : ℝ)) / δ := by
  obtain ⟨D, instD, P_i, instPi, P_a, instPa, f, gradf, stocGrad, σ, μ, f_star, σ_A,
    hD, hhet, hσ_pos, hσA_pos, hsmooth, hspec, hvar, hvarA, hpl, _⟩ :=
    exists_joint_assumptions_top_bernoulli hn hd
  have hn0 : 0 < n := by omega
  let γ := fspdaSaGammaMax ((n : ℝ) / 2) ((n : ℝ) / 2) σ_A
  let η := fspdaSaEtaMax ((n : ℝ) / 2) ((n : ℝ) / 2) (n : ℝ) 8 γ
  let α_max := fspdaSaAlphaMax n 1 ((n : ℝ) / 2) 1 8 η γ
  obtain ⟨hγ, hη, hα_max, hvalid_fn⟩ := exists_isFspdaSaValidStepSizes (n := n) (L := 1)
    (ρ_min := (n : ℝ) / 2) (ρ_max := (n : ℝ) / 2) (bar_ρ_max := (n : ℝ)) (σ_A := σ_A)
    (a := 1) (δ_1 := 8) hn0 zero_lt_one hspec.1 hspec.rho_max_pos hspec.bar_rho_max_pos
    hvarA.2.1 zero_lt_one le_rfl
  refine ⟨D, instD, P_i, instPi, P_a, instPa, f, gradf, stocGrad, σ, μ, f_star, σ_A,
    γ, η, α_max, hD, hhet, hσ_pos, hσA_pos, hγ, hη, hα_max, ?_⟩
  intro α hα0 hα_le x₀ lam₀ T hT
  have hvalid := hvalid_fn α hα0 hα_le
  obtain ⟨hmain_g, hmain_c⟩ := fspdaSa_main_convergence P_i P_a hsmooth hspec hvar hvarA
    hn0 zero_lt_one hvalid x₀ lam₀ hT
  obtain ⟨hδ, hpl_T⟩ := fspdaSa_pl_iterated_convergence P_i P_a hsmooth hspec hvar hvarA hpl
    hn0 zero_lt_one hvalid x₀ lam₀ T
  exact ⟨hδ, hmain_g, hmain_c, hpl_T⟩

end Papers.arxiv_2410_18774

end
