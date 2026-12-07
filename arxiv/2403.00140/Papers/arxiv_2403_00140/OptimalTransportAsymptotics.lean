module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_00140.OptimalTransportScoreCLT

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Asymptotic Normality of the Optimal-Transport Estimator

This module establishes uniform Hessian convergence (`uniform_opNorm_otHessianMatrix_sub_lt`,
`tendsto_prob_euclidHessianMatrix_otEmpiricalLoss_uniform`) and root-`n` multivariate Gaussian
asymptotic normality of the optimal-transport minimum-distance estimator in Polina Arsenteva,
Mohamed Amine Benadjaoud, and Hervé
Cardot, *"Bootstrap inference for linear regression between variables that are never jointly
observed: application in in vivo experiments"*, `arXiv:2403.00140v4`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2403_00140.uniform_opNorm_otHessianMatrix_sub_lt`,
  `Papers.arxiv_2403_00140.tendsto_prob_euclidHessianMatrix_otEmpiricalLoss_uniform`,
  `Papers.arxiv_2403_00140.prop_ot_asympt_norm`.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `\label{prop:ot_asympt_norm}` (`Vivo_LR_11-24.tex:272-282, 660-762`): `prop_ot_asympt_norm`,
  `uniform_opNorm_otHessianMatrix_sub_lt`,
  `tendsto_prob_euclidHessianMatrix_otEmpiricalLoss_uniform`.

## Formalization Notes

- See `Papers/arxiv_2403_00140/OptimalTransportScoreCLT.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section UniformHessianAndAsymptoticNormality

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    simpa only [zero_add] using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Uniform continuity bound for the optimal-transport Hessian matrix `otHessianMatrix` over
`Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)` as `(μX, σY, ΓX)` varies near `(μX₀, σY₀, ΓX₀)`
with `(ΓX₀ k).PosSemidef`. -/
theorem uniform_opNorm_otHessianMatrix_sub_lt {d K : ℕ} (π : Fin K → ℝ)
    (μX₀ : Fin K → EuclideanSpace ℝ (Fin d)) (σY₀ : Fin K → ℝ)
    (ΓX₀ : Fin K → Matrix (Fin d) (Fin d) ℝ) (hΓ₀ : ∀ k, (ΓX₀ k).PosSemidef)
    (β₀ : EuclideanSpace ℝ (Fin (d + 1))) {σ₀Sq : ℝ} (hσ₀ : 0 < σ₀Sq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {μX : Fin K → EuclideanSpace ℝ (Fin d)} {σY : Fin K → ℝ}
      {ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ},
      (∀ k, ‖μX k - μX₀ k‖ < δ) →
      (∀ k, |σY k - σY₀ k| < δ) →
      (∀ k r c, |ΓX k r c - ΓX₀ k r c| < δ) →
      ∀ θ ∈ Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2),
        (∀ k, 0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) ∧
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            (otHessianMatrix π μX σY ΓX θ - otHessianMatrix π μX₀ σY₀ ΓX₀ θ)‖ < ε := by
  let N_nhd : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
    Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)
  let M := (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) × (Fin K → Fin d → Fin d → ℝ)
  let ΓX₀' : Fin K → Fin d → Fin d → ℝ := fun k r c ↦ ΓX₀ k r c
  let m₀ : M := (μX₀, σY₀, ΓX₀')
  let R : ℝ := ‖joinParam β₀ σ₀Sq‖ + σ₀Sq / 2
  have hR_bound {θ : EuclideanSpace ℝ (Fin (d + 2))} (hθ : θ ∈ N_nhd) :
      ‖slopeVec (paramBeta θ)‖ ≤ R := by
    have hθ_norm : ‖θ‖ ≤ R := by
      have hdist : ‖θ - joinParam β₀ σ₀Sq‖ ≤ σ₀Sq / 2 := by simpa [N_nhd, dist_eq_norm] using hθ
      calc
        ‖θ‖ = ‖(θ - joinParam β₀ σ₀Sq) + joinParam β₀ σ₀Sq‖ := by rw [sub_add_cancel]
        _ ≤ ‖θ - joinParam β₀ σ₀Sq‖ + ‖joinParam β₀ σ₀Sq‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    have hsl : ‖slopeVec (paramBeta θ)‖ ≤ ‖θ‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have hsub : ∑ j : Fin d, ‖slopeVec (paramBeta θ) j‖ ^ 2 ≤
          ∑ i : Fin (d + 2), ‖θ i‖ ^ 2 := by
        have hmap : ∀ j : Fin d, ‖slopeVec (paramBeta θ) j‖ ^ 2 = ‖θ j.succ.castSucc‖ ^ 2 := by
          intro j; simp [slopeVec_apply, paramBeta_apply]
        simp_rw [hmap]
        calc
          ∑ j : Fin d, ‖θ j.succ.castSucc‖ ^ 2
              = ∑ j ∈ Finset.univ.image (fun j : Fin d ↦ j.succ.castSucc), ‖θ j‖ ^ 2 := by
                rw [Finset.sum_image]
                intro a _ b _ hab
                exact Fin.succ_injective _ (Fin.castSucc_injective _ hab)
          _ ≤ ∑ i : Fin (d + 2), ‖θ i‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      exact hsub
    exact hsl.trans hθ_norm
  let δ₀ : ℝ := (σ₀Sq / 4) / ((d : ℝ) ^ 2 * R ^ 2 + 1)
  have hδ₀_pos : 0 < δ₀ := div_pos (by positivity) (by positivity)
  have hrad_pos : ∀ p ∈ (Metric.closedBall m₀ δ₀ ×ˢ N_nhd),
      ∀ k : Fin K,
        0 < quadFormSymm (Matrix.of (p.1.2.2 k)) (slopeVec (paramBeta p.2)) + paramSigmaSq p.2 := by
    rintro ⟨⟨μX, σY, ΓX⟩, θ⟩ ⟨hm, hθ⟩ k
    have hq₀ : σ₀Sq / 2 ≤
        quadFormSymm (ΓX₀ k) (slopeVec (paramBeta θ)) + paramSigmaSq θ := by
      have h1 := quadFormSymm_nonneg_of_posSemidef_matrix (hΓ₀ k) (slopeVec (paramBeta θ))
      have h2 := (paramSigmaSq_ge_of_mem_closedBall β₀ hσ₀ hθ).2
      linarith
    have hΓ_le : ∀ r c : Fin d, |ΓX k r c - ΓX₀ k r c| ≤ δ₀ := by
      intro r c
      have hm_dist : dist (μX, σY, ΓX) m₀ ≤ δ₀ := hm
      have hΓ_dist : dist ΓX ΓX₀' ≤ δ₀ := (max_le_iff.mp (max_le_iff.mp hm_dist).2).2
      have hΓk_dist : dist (ΓX k) (ΓX₀' k) ≤ δ₀ := (dist_pi_le_iff hδ₀_pos.le).mp hΓ_dist k
      have hΓr_dist : dist (ΓX k r) (ΓX₀' k r) ≤ δ₀ := (dist_pi_le_iff hδ₀_pos.le).mp hΓk_dist r
      exact Real.dist_eq _ _ ▸ (dist_pi_le_iff hδ₀_pos.le).mp hΓr_dist c
    have hdiff_le : |quadFormSymm (Matrix.of (ΓX k)) (slopeVec (paramBeta θ)) -
        quadFormSymm (ΓX₀ k) (slopeVec (paramBeta θ))| ≤ σ₀Sq / 4 := by
      have hsub_eq : quadFormSymm (Matrix.of (ΓX k)) (slopeVec (paramBeta θ)) -
          quadFormSymm (ΓX₀ k) (slopeVec (paramBeta θ)) =
          ∑ r : Fin d, ∑ c : Fin d,
            slopeVec (paramBeta θ) r * (ΓX k r c - ΓX₀ k r c) * slopeVec (paramBeta θ) c := by
        simp only [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hsub_eq]
      calc
        |∑ r : Fin d, ∑ c : Fin d,
            slopeVec (paramBeta θ) r * (ΓX k r c - ΓX₀ k r c) * slopeVec (paramBeta θ) c|
            ≤ ∑ r : Fin d, ∑ c : Fin d,
              |slopeVec (paramBeta θ) r * (ΓX k r c - ΓX₀ k r c) * slopeVec (paramBeta θ) c| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _r : Fin d, ∑ _c : Fin d, R ^ 2 * δ₀ := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
          have hr_le : |slopeVec (paramBeta θ) r| ≤ R :=
            (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ r).trans (hR_bound hθ))
          have hc_le : |slopeVec (paramBeta θ) c| ≤ R :=
            (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ c).trans (hR_bound hθ))
          rw [abs_mul, abs_mul]
          calc
            |slopeVec (paramBeta θ) r| * |ΓX k r c - ΓX₀ k r c| * |slopeVec (paramBeta θ) c|
                ≤ R * δ₀ * R :=
              mul_le_mul (mul_le_mul hr_le (hΓ_le r c) (abs_nonneg _)
                ((abs_nonneg _).trans hr_le)) hc_le (abs_nonneg _)
                (mul_nonneg ((abs_nonneg _).trans hr_le) hδ₀_pos.le)
            _ = R ^ 2 * δ₀ := by ring
        _ = ((d : ℝ) ^ 2 * R ^ 2) * δ₀ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        _ ≤ σ₀Sq / 4 := by
          dsimp [δ₀]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [div_nonneg hσ₀.le (by positivity : (0 : ℝ) ≤ 4)]
    linarith [(abs_le.mp hdiff_le).1]
  let Φ : M × EuclideanSpace ℝ (Fin (d + 2)) →
      (EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2))) :=
    fun p ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
      (otHessianMatrix π p.1.1 p.1.2.1 (fun k ↦ Matrix.of (p.1.2.2 k)) p.2)
  have hΦ_cont : ContinuousOn Φ (Metric.closedBall m₀ δ₀ ×ˢ N_nhd) := by
    have hΓ_cont : Continuous fun p : M × EuclideanSpace ℝ (Fin (d + 2)) ↦
        fun k : Fin K ↦ Matrix.of (p.1.2.2 k) :=
      continuous_pi fun k ↦ continuous_matrix fun r c ↦
        (continuous_apply c).comp ((continuous_apply r).comp
          ((continuous_apply k).comp continuous_fst.snd.snd))
    have hcont : ContinuousOn (fun p : M × EuclideanSpace ℝ (Fin (d + 2)) ↦
        otHessianMatrix π p.1.1 p.1.2.1 (fun k ↦ Matrix.of (p.1.2.2 k)) p.2)
        (Metric.closedBall m₀ δ₀ ×ˢ N_nhd) :=
      (continuousOn_otHessianMatrix π).comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
          (hΓ_cont.prodMk continuous_snd))).continuousOn
        fun p hp ↦ hrad_pos p hp
    exact Matrix.continuous_toEuclideanCLM.comp_continuousOn hcont
  have hK_compact : IsCompact (Metric.closedBall m₀ δ₀ ×ˢ N_nhd) :=
    (isCompact_closedBall m₀ δ₀).prod (isCompact_closedBall _ _)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK_compact.uniformContinuousOn_of_continuous hΦ_cont) ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, ?_⟩
  intro μX σY ΓX hμX hσY hΓX θ hθ
  let ΓX' : Fin K → Fin d → Fin d → ℝ := fun k r c ↦ ΓX k r c
  have hm_dist : dist ((μX, σY, ΓX') : M) m₀ < min δ₀ δ₁ := by
    have hδ_pos := lt_min hδ₀_pos hδ₁_pos
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_pi_lt_iff hδ_pos).mpr fun k ↦ by simpa [dist_eq_norm] using hμX k,
      (dist_pi_lt_iff hδ_pos).mpr fun k ↦ by simpa [Real.dist_eq] using hσY k,
      (dist_pi_lt_iff hδ_pos).mpr fun k ↦ (dist_pi_lt_iff hδ_pos).mpr fun r ↦
        (dist_pi_lt_iff hδ_pos).mpr fun c ↦ by simpa [Real.dist_eq] using hΓX k r c⟩
  have hm_mem : (μX, σY, ΓX') ∈ Metric.closedBall m₀ δ₀ :=
    (hm_dist.trans_le (min_le_left _ _)).le
  have hm₀_mem : m₀ ∈ Metric.closedBall m₀ δ₀ := Metric.mem_closedBall_self hδ₀_pos.le
  refine ⟨hrad_pos ((μX, σY, ΓX'), θ) ⟨hm_mem, hθ⟩, ?_⟩
  have hp_dist : dist (((μX, σY, ΓX') : M), θ) (m₀, θ) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hm_dist.trans_le (min_le_right _ _)
  have hnorm := hδ₁ ((μX, σY, ΓX'), θ) ⟨hm_mem, hθ⟩ (m₀, θ) ⟨hm₀_mem, hθ⟩ hp_dist
  dsimp only [Φ] at hnorm
  rw [dist_eq_norm, ← map_sub] at hnorm
  have hΓ_eq : (fun k ↦ Matrix.of (ΓX' k)) = ΓX := funext fun _ ↦ rfl
  have hΓ₀_eq : (fun k ↦ Matrix.of (m₀.2.2 k)) = ΓX₀ := funext fun _ ↦ rfl
  rwa [hΓ_eq, hΓ₀_eq] at hnorm

/-- Uniform convergence in probability of the empirical optimal-transport Hessian to the
population Hessian matrix on `Metric.closedBall (joinParam β (Var[ε; P])) (Var[ε; P] / 2)`. -/
theorem tendsto_prob_euclidHessianMatrix_otEmpiricalLoss_uniform
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (hVar : 0 < Var[ε; P])
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (π : Fin K → ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun m ↦ Ps.real
      {ω | ∃ θ ∈ Metric.closedBall (joinParam β (Var[ε; P])) (Var[ε; P] / 2),
        ε₀ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (euclidHessianMatrix
            (otEmpiricalLoss π (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω)) θ -
            otHessianMatrix π (condMeanX P X G) (condStdY P Y G) (condCovX P X G) θ)‖})
      atTop (𝓝 0) := by
  have hX2_int : Integrable X P := hX.integrable one_le_two
  obtain ⟨δ, hδ_pos, hδ⟩ := uniform_opNorm_otHessianMatrix_sub_lt π (condMeanX P X G)
    (condStdY P Y G) (condCovX P X G) (posSemidef_condCovX_of_memLp h hX) β hVar hε₀
  let E_X (m : ℕ) : Set Ωs :=
    {ω | ∃ k : Fin K, δ ≤ ‖sampleGroupMeanX (prefixX Xs (nx m) ω) k - condMeanX P X G k‖}
  let E_Y (m : ℕ) : Set Ωs :=
    {ω | ∃ k : Fin K, δ ≤ |sampleGroupStdY (prefixY Ys (ny m) ω) k - condStdY P Y G k|}
  let E_G (m : ℕ) : Set Ωs :=
    {ω | ∃ k : Fin K, ∃ r c : Fin d,
      δ ≤ |sampleGroupCovX (prefixX Xs (nx m) ω) k r c - condCovX P X G k r c|}
  have hEX : Tendsto (fun m ↦ Ps.real (E_X m)) atTop (𝓝 0) := by
    have htm := tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_sampleGroupMeanX h hX2_int hsamp hmin) δ hδ_pos
    have hsub : ∀ m, E_X m ⊆ {ω | δ ≤ dist (sampleGroupMeanX (prefixX Xs (nx m) ω))
        (condMeanX P X G)} := by
      rintro m ω ⟨k, hk⟩
      rw [← dist_eq_norm] at hk
      exact hk.trans (dist_le_pi_dist (sampleGroupMeanX (prefixX Xs (nx m) ω)) (condMeanX P X G) k)
    have hreal : Tendsto (fun m ↦ Ps.real {ω | δ ≤ dist (sampleGroupMeanX (prefixX Xs (nx m) ω))
        (condMeanX P X G)}) atTop (𝓝 0) := by
      simpa only [Measure.real, ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htm
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono (hsub m)) hreal
  have hEY : Tendsto (fun m ↦ Ps.real (E_Y m)) atTop (𝓝 0) := by
    have htm := tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_sampleGroupStdY h hX hsamp hmin) δ hδ_pos
    have hsub : ∀ m, E_Y m ⊆ {ω | δ ≤ dist (sampleGroupStdY (prefixY Ys (ny m) ω))
        (condStdY P Y G)} := by
      rintro m ω ⟨k, hk⟩
      exact hk.trans (Real.dist_eq _ _ ▸
        dist_le_pi_dist (sampleGroupStdY (prefixY Ys (ny m) ω)) (condStdY P Y G) k)
    have hreal : Tendsto (fun m ↦ Ps.real {ω | δ ≤ dist (sampleGroupStdY (prefixY Ys (ny m) ω))
        (condStdY P Y G)}) atTop (𝓝 0) := by
      simpa only [Measure.real, ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htm
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono (hsub m)) hreal
  have hEG_krc (k : Fin K) (r c : Fin d) :
      Tendsto (fun m ↦ Ps.real {ω | δ ≤
          |sampleGroupCovX (prefixX Xs (nx m) ω) k r c - condCovX P X G k r c|})
        atTop (𝓝 0) := by
    have htm := tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_sampleGroupCovX h hX hsamp hmin k r c) δ hδ_pos
    simpa only [Measure.real, ENNReal.toReal_zero, Real.dist_eq, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htm
  have hEG : Tendsto (fun m ↦ Ps.real (E_G m)) atTop (𝓝 0) := by
    have hsum_zero : Tendsto (fun m ↦ ∑ k : Fin K, ∑ r : Fin d, ∑ c : Fin d, Ps.real {ω | δ ≤
        |sampleGroupCovX (prefixX Xs (nx m) ω) k r c - condCovX P X G k r c|}) atTop (𝓝 0) :=
      tendsto_sum_zero Finset.univ fun k _ ↦
        tendsto_sum_zero Finset.univ fun r _ ↦
          tendsto_sum_zero Finset.univ fun c _ ↦ hEG_krc k r c
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum_zero
    have hunion : E_G m ⊆ ⋃ k : Fin K, ⋃ r : Fin d, ⋃ c : Fin d,
        {ω | δ ≤ |sampleGroupCovX (prefixX Xs (nx m) ω) k r c - condCovX P X G k r c|} := by
      rintro ω ⟨k, r, c, hge⟩
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨c, hge⟩⟩⟩
    exact (measureReal_mono hunion).trans <|
      (measureReal_iUnion_fintype_le _).trans <| Finset.sum_le_sum fun k _ ↦
        (measureReal_iUnion_fintype_le _).trans <| Finset.sum_le_sum fun r _ ↦
          measureReal_iUnion_fintype_le _
  have hsum : Tendsto (fun m ↦ Ps.real (E_X m) + Ps.real (E_Y m) + Ps.real (E_G m))
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hEX.add hEY).add hEG
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum
  have hsub : {ω | ∃ θ ∈ Metric.closedBall (joinParam β (Var[ε; P])) (Var[ε; P] / 2),
      ε₀ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix
            (otEmpiricalLoss π (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω)) θ -
          otHessianMatrix π (condMeanX P X G) (condStdY P Y G) (condCovX P X G) θ)‖} ⊆
      E_X m ∪ E_Y m ∪ E_G m := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, E_X, E_Y, E_G, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    obtain ⟨θ, hθ, hge⟩ := hω
    have hlt := (hδ hnot.1.1 hnot.1.2 hnot.2 θ hθ).2
    rw [euclidHessianMatrix_otEmpiricalLoss_eq π (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω)
      β hVar hθ] at hge
    exact not_le_of_gt hlt hge
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))

/-- **Asymptotic normality of the optimal-transport estimator**:
under the grouped linear regression model with fourth-moment integrability of `X` and `Y`
(equivalently `X` and `ε`), full column rank $\mathbf{H}_1$, positive weights $\pi_k > 0$,
compact feasible set $\Theta \subseteq \{\boldsymbol{\theta} \mid \sigma^2 \ge 0\}$ containing
$\boldsymbol{\theta}_0 = (\boldsymbol{\beta}, \sigma_\epsilon^2)$ in its interior, and balanced
two-cohort sampling, any sequence of `otEmpiricalLoss` minimizers over $\Theta$ satisfies
$\sqrt{n + 1}(\widehat{\boldsymbol{\theta}}_W - \boldsymbol{\theta}_0) \rightsquigarrow
\mathcal{N}(0, \boldsymbol{\Gamma}_W)$. -/
theorem prop_ot_asympt_norm
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    (hθ_meas : ∀ n, AEMeasurable (θHat n) Ps)
    (hmin_est : ∀ᶠ n in atTop, ∀ ω,
      IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    {W : Ω' → EuclideanSpace ℝ (Fin (d + 2))}
    (hW : HasLaw W (multivariateGaussian 0 (otAsympCov P X Y G π β ε)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) • (θHat n ω - joinParam β (Var[ε; P])))
      atTop W (fun _ ↦ Ps) P' := by
  have : NeZero K := ⟨fun hK ↦ by
    subst hK
    exact zero_ne_one (by
      rw [← measure_univ (μ := P), Set.univ_eq_empty_iff.mpr ⟨fun ω ↦ Fin.elim0 (G ω)⟩,
        measure_empty])⟩
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hVar : 0 < Var[ε; P] := var_eps_pos_of_mem_interior P ε β hΘ_sub hΘ_int
  let θ₀ : EuclideanSpace ℝ (Fin (d + 2)) := joinParam β (Var[ε; P])
  let N_nhd : Set (EuclideanSpace ℝ (Fin (d + 2))) := Metric.closedBall θ₀ (Var[ε; P] / 4)
  have hN_nhd : N_nhd ∈ 𝓝 θ₀ := Metric.closedBall_mem_nhds θ₀ (by positivity)
  have hN_sub : N_nhd ⊆ Metric.closedBall θ₀ (Var[ε; P] / 2) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hmin : Tendsto (fun m ↦ minSampleSize (fun _ : Fin K ↦ m + 1) (fun _ : Fin K ↦ m + 1))
      atTop atTop := by
    rw [show (fun m ↦ minSampleSize (fun _ : Fin K ↦ m + 1) (fun _ : Fin K ↦ m + 1)) =
        fun m ↦ m + 1 from funext fun m ↦ by rw [minSampleSize_def, Finset.inf'_const, min_self]]
    exact tendsto_add_atTop_nat 1
  have hcons : ∀ δ > 0, Tendsto (fun n ↦ Ps.real {ω | δ ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ lem_ot_consist h hX2 hRank hπ hΘ_compact (interior_subset hΘ_int) hΘ_sub hsamp
      hmin hmin_est hδ
  let Q (n : ℕ) (ω : Ωs) :=
    otEmpiricalLoss π (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)
  let S_sc := otScoreCov P X Y G π β ε
  have hS_sc : S_sc.PosSemidef := posSemidef_otScoreCov h hX4 hY4 π
  have hscore1 := tendstoInDistribution_otScore_emp h hX4 hY4 hVar π hsamp
    (HasLaw.id (μ := multivariateGaussian 0 S_sc))
  let a (n : ℕ) : ℝ := √((n : ℝ) / ((n : ℝ) + 1))
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
          fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1) := by
        ext n
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]
        ring
      rw [h1]
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Real.sqrt_one] using hdiv.sqrt
  have ha_dist : ∀ δ > 0, Tendsto (fun n : ℕ ↦ Ps.real {ω | δ ≤ dist (a n) 1}) atTop (𝓝 0) := by
    intro δ hδ
    have hev : ∀ᶠ n : ℕ in atTop, dist (a n) 1 < δ := ha_lim.eventually (Metric.ball_mem_nhds 1 hδ)
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    dsimp only
    rw [show {ω : Ωs | δ ≤ dist (a n) 1} = ∅ from Set.eq_empty_of_forall_notMem
      fun _ hge ↦ not_le_of_gt hn hge, measureReal_empty]
  have hscore_n : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀)
      atTop id (fun _ ↦ Ps) (multivariateGaussian 0 S_sc) := by
    have hprod := hscore1.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (g := fun p : EuclideanSpace ℝ (Fin (d + 2)) × ℝ ↦ p.2 • p.1)
      (continuous_snd.smul continuous_fst) (fun _ ↦ aemeasurable_const) ha_dist
    have heq : (fun (n : ℕ) (ω : Ωs) ↦ a n • (√((n : ℝ) + 1) •
        gradient (otEmpiricalLoss π (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω)) (joinParam β (Var[ε; P])))) =
        fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀ := by
      ext n ω i
      dsimp only [Q]
      rw [smul_smul, ← Real.sqrt_mul (by positivity),
        div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
    simpa only [one_smul, heq] using hprod
  let H_lim : EuclideanSpace ℝ (Fin (d + 2)) → Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
    otHessianMatrix π (condMeanX P X G) (condStdY P Y G) (condCovX P X G)
  have hH_cont : ContinuousAt H_lim θ₀ := by
    have hmem : (condMeanX P X G, condStdY P Y G, condCovX P X G, θ₀) ∈
        {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
            (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) |
          ∀ k : Fin K, 0 < quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) +
            paramSigmaSq p.2.2.2} :=
      quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β hVar
        (posSemidef_condCovX_of_memLp h hX2) (Metric.mem_closedBall_self (half_pos hVar).le)
    have hopen : IsOpen {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
        (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) |
        ∀ k : Fin K, 0 < quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) +
          paramSigmaSq p.2.2.2} := by
      rw [show {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
            (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) |
            ∀ k : Fin K, 0 < quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) +
              paramSigmaSq p.2.2.2} =
          ⋂ k : Fin K, (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
            (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) ↦
            quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) + paramSigmaSq p.2.2.2) ⁻¹'
            Set.Ioi 0 by ext p; simp]
      refine isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage ?_
      have hcov : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
          (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) :=
        (Matrix.continuous_toEuclideanCLM.comp
          ((continuous_apply k).comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).clm_apply
          (continuous_slopeVec_paramBeta.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      have hq : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
          (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) ↦
          quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) := by
        simp_rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
        exact (continuous_slopeVec_paramBeta.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).inner hcov
      exact hq.add (continuous_paramSigmaSq.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hg : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦
        (condMeanX P X G, condStdY P Y G, condCovX P X G, θ)) θ₀ :=
      continuousAt_const.prodMk (continuousAt_const.prodMk
        (continuousAt_const.prodMk continuousAt_id))
    exact ((continuousOn_otHessianMatrix π).continuousAt (hopen.mem_nhds hmem)).comp_of_eq hg rfl
  have hH_eq : H_lim θ₀ =
      euclidHessianMatrix (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
        (condCovX P X G)) θ₀ := by
    refine (euclidHessianMatrix_otLoss_eq π _ _ _ _
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (posSemidef_condCovX_of_memLp h hX2 k).isHermitian)
      (quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β hVar
        (posSemidef_condCovX_of_memLp h hX2)
        (Metric.mem_closedBall_self (half_pos hVar).le))).symm
  have hH_unit : IsUnit (H_lim θ₀).det := by
    rw [hH_eq]
    exact isUnit_det_otPopHessian h hX2 hRank hπ hVar
  have hC2 : ∀ᶠ n in atTop, ∀ ω, ContDiffOn ℝ 2 (Q n ω) (interior N_nhd) := by
    refine Eventually.of_forall fun n ω ↦ ?_
    exact (contDiffOn_otEmpiricalLoss_ball π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) β hVar).mono
      (interior_subset.trans (Metric.closedBall_subset_ball (by linarith)))
  have hH_unif : ∀ ε₀ : ℝ, 0 < ε₀ → Tendsto (fun n ↦ Ps.real
      {ω | ∃ θ ∈ N_nhd, ε₀ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖}) atTop (𝓝 0) := by
    intro ε₀ hε₀
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
      (tendsto_prob_euclidHessianMatrix_otEmpiricalLoss_uniform h hX2 hVar hsamp hmin π hε₀)
    dsimp only [Q, H_lim]
    rintro ω ⟨θ, hθ, hge⟩
    exact ⟨θ, hN_sub hθ, hge⟩
  have hW_eq : (H_lim θ₀)⁻¹ * S_sc * (H_lim θ₀)⁻¹ = otAsympCov P X Y G π β ε := by
    rw [hH_eq, ← otAsympCov_def]
  have hnm := the_newey_macfadden_3_isMinOn_opNorm hΘ_int hN_nhd hθ_meas hcons
    (hmin_est.mono fun _ hn ω θ hθ ↦ (isOtEstimator_iff.mp (hn ω)).2 θ hθ)
    hC2 hscore_n hS_sc (HasLaw.id (μ := multivariateGaussian 0 S_sc))
    hH_cont hH_unit hH_unif (hW_eq ▸ hW)
  let b (n : ℕ) : ℝ := √(((n : ℝ) + 1) / (n : ℝ))
  have hb_lim : Tendsto b atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = (1 : ℝ) + 1 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hpos]
      refine Tendsto.congr' (EventuallyEq.symm h1) ?_
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    simpa only [Real.sqrt_one] using hdiv.sqrt
  have hb_dist : ∀ δ > 0, Tendsto (fun n : ℕ ↦ Ps.real {ω | δ ≤ dist (b n) 1}) atTop (𝓝 0) := by
    intro δ hδ
    have hev : ∀ᶠ n : ℕ in atTop, dist (b n) 1 < δ := hb_lim.eventually (Metric.ball_mem_nhds 1 hδ)
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    dsimp only
    rw [show {ω : Ωs | δ ≤ dist (b n) 1} = ∅ from Set.eq_empty_of_forall_notMem
      fun _ hge ↦ not_le_of_gt hn hge, measureReal_empty]
  have hfinal := hnm.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : EuclideanSpace ℝ (Fin (d + 2)) × ℝ ↦ p.2 • p.1)
    (continuous_snd.smul continuous_fst) (fun _ ↦ aemeasurable_const) hb_dist
  simp only [one_smul] at hfinal
  refine ⟨fun n ↦ (measurable_const_smul (√((n : ℝ) + 1))).comp_aemeasurable
    ((hθ_meas n).sub_const θ₀), hW.aemeasurable, ?_⟩
  refine hfinal.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq : (fun ω ↦ b n • (√(n : ℝ) • (θHat n ω - θ₀))) =
      fun ω ↦ √((n : ℝ) + 1) • (θHat n ω - θ₀) := by
    ext ω i
    rw [smul_smul, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn_pos.ne']
  rw [heq]

end UniformHessianAndAsymptoticNormality

end Papers.arxiv_2403_00140
