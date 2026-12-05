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

public import Papers.arxiv_2410_18774.FspdaSaConsensusDrift

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Dual Gradient-Tracking Drift Bound for `FSPDA-SA`

This module establishes quadratic Bochner integrability of weighted bilinear/quadratic forms,
derives the exact one-step decomposition of `dualTrackVec`, and proves the
$(\mathbf{Q} + c\mathbf{K})$-weighted dual gradient-tracking error recursion for `FSPDA-SA`
(`arXiv:2410.18774`) on `EuclideanSpace ℝ (Fin n × Fin d)` under standard Lean axioms.

## Main declarations

- **Weighted form integrability and dual tracking step decomposition**:
  `integrable_weightedInner_of_norm_sq`, `integrable_weightedNormSq_of_norm_sq`,
  `dualTrackVec_step_sub`, `integrable_fspdaSa_deltaGrad_and_sq`.
- **Weighted dual gradient-tracking integrability and recursion**:
  `integrable_fspdaSa_dual_next`, `fspdaSa_dual_err`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`), Appendix C:
- Dual Error Lemma (`\label{lemma:dual_err}`, lines 1325–1331 and 1530–1572):
  `integrable_fspdaSa_dual_next`, `fspdaSa_dual_err`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators

namespace Papers.arxiv_2410_18774

/-! ### 1. Weighted Bilinear Form Integrability and Dual Tracking Step Decomposition -/

private theorem norm_add_three_sq_le {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b c : H) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * inner ℝ a b + 2 * inner ℝ a c + 2 * inner ℝ b c := by
    rw [norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left]; ring
  linarith [h1, norm_sub_sq_real a b, norm_sub_sq_real a c, norm_sub_sq_real b c,
    sq_nonneg ‖a - b‖, sq_nonneg ‖a - c‖, sq_nonneg ‖b - c‖]

private theorem integrable_inner_of_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {u v : Ω → EuclideanSpace ℝ ι}
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ inner ℝ (u ω) (v ω)) μ := by
  refine (hu2.add hv2).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  have hcs := abs_real_inner_le_norm (u ω) (v ω)
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖), abs_nonneg (inner ℝ (u ω) (v ω))]

/-- Bochner integrability of `ω ↦ W.weightedInner (u ω) (v ω)` from integrability and
square-integrability of `u` and `v`. -/
theorem integrable_weightedInner_of_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} (W : Matrix ι ι ℝ) {u v : Ω → EuclideanSpace ℝ ι}
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ W.weightedInner (u ω) (v ω)) μ := by
  have hWv : Integrable (fun ω ↦ W.toEuclideanLin (v ω)) μ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).integrable_comp hv
  have hWv2 : Integrable (fun ω ↦ ‖W.toEuclideanLin (v ω)‖ ^ 2) μ := by
    refine (hv2.const_mul (‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖ ^ 2)).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hWv.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) W]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) W).le_opNorm _) 2).trans_eq (mul_pow _ _ 2)
  simpa only [Matrix.weightedInner_def] using integrable_inner_of_norm_sq hu hWv hu2 hWv2

/-- Bochner integrability of `ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (u ω)` from
integrability and square-integrability of `u`. -/
theorem integrable_weightedNormSq_of_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} (W : Matrix ι ι ℝ) {u : Ω → EuclideanSpace ℝ ι}
    (hu : Integrable u μ) (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (u ω)) μ := by
  simpa only [matWeightedNormSq_eq_weightedInner] using
    integrable_weightedInner_of_norm_sq W hu hu hu2 hu2

/-- Exact one-step update formula for `dualTrackVec` under `FSPDA-SA`. -/
theorem dualTrackVec_step_sub {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (α β η γ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (g : EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : E × Fin d → ℝ) :
    dualTrackVec α η gradf A (fspdaSaPrimalStep α η γ A x lam g ξ_a)
      (fspdaSaDualStep β A x lam ξ_a) =
    dualTrackVec α η gradf A x lam +
      (β • (Aᵀ * randIncidence A ξ_a).toEuclideanLin x +
        (α / η) • (stackedGrad gradf
          (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam g ξ_a))) -
          stackedGrad gradf (oneTensor n (netAvg x)))) := by
  rw [dualTrackVec_def, dualTrackVec_def, toEuclideanLin_transpose_fspdaSaDualStep,
    fspdaSaHatDualStep_def, smul_sub]
  abel

/-- Bochner integrability and square-integrability of the consensus-gradient increment
`stackedGrad gradf (oneTensor n (netAvg x_next)) - stackedGrad gradf (oneTensor n (netAvg x))`
under `Measure.pi P_i`. -/
theorem integrable_fspdaSa_deltaGrad_and_sq {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hn : 0 < n)
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (α η γ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let Δg : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) := fun ζ ↦
      stackedGrad gradf (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
        (stackedStocGrad stocGrad x ζ) 0))) -
        stackedGrad gradf (oneTensor n (netAvg x))
    Integrable Δg (Measure.pi P_i) ∧
      Integrable (fun ζ ↦ ‖Δg ζ‖ ^ 2) (Measure.pi P_i) := by
  intro Δg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have havg_int : Integrable (fun ζ ↦ netAvg (fspdaSaPrimalStep α η γ A x lam
      (stackedStocGrad stocGrad x ζ) 0)) (Measure.pi P_i) := by
    have heq : (fun ζ ↦ netAvg (fspdaSaPrimalStep α η γ A x lam
        (stackedStocGrad stocGrad x ζ) 0)) =
        fun ζ ↦ netAvg x - α • netAvg (stackedStocGrad stocGrad x ζ) := by
      ext ζ; rw [netAvg_fspdaSaPrimalStep α η γ hA0, netAvg_stackedStocGrad, smul_smul,
        div_eq_mul_inv]
      simp only [agentBlock_stackedStocGrad]
    rw [heq]
    exact (integrable_const _).sub ((integrable_netAvg_stackedStocGrad P_i hvar x).smul α)
  have hΔg_aesm : AEStronglyMeasurable Δg (Measure.pi P_i) :=
    ((continuous_stackedGrad_oneTensor (n := n) hsmooth).sub
      continuous_const).comp_aestronglyMeasurable havg_int.aestronglyMeasurable
  have hpw_sq : ∀ ζ, ‖Δg ζ‖ ^ 2 ≤
      (α ^ 2 * L ^ 2 / (n : ℝ)) * ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 :=
    fun ζ ↦ by
      have havg_diff : netAvg (fspdaSaPrimalStep α η γ A x lam
            (stackedStocGrad stocGrad x ζ) 0) - netAvg x =
          -((α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)) := by
        rw [netAvg_fspdaSaPrimalStep α η γ hA0]
        simp only [agentBlock_stackedStocGrad, sub_sub_cancel_left]
      have hlip : ‖Δg ζ‖ ^ 2 ≤
          (n : ℝ) * L ^ 2 * ‖netAvg (fspdaSaPrimalStep α η γ A x lam
            (stackedStocGrad stocGrad x ζ) 0) - netAvg x‖ ^ 2 := by
        dsimp only [Δg]; rw [norm_sq_eq_sum_agentBlock]
        calc ∑ i : Fin n,
              ‖agentBlock (stackedGrad gradf (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
                (stackedStocGrad stocGrad x ζ) 0))) -
                stackedGrad gradf (oneTensor n (netAvg x))) i‖ ^ 2
            ≤ ∑ _i : Fin n, L ^ 2 * ‖netAvg (fspdaSaPrimalStep α η γ A x lam
                (stackedStocGrad stocGrad x ζ) 0) - netAvg x‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [agentBlock_sub, agentBlock_stackedGrad, agentBlock_stackedGrad,
                agentBlock_oneTensor, agentBlock_oneTensor]
              exact (pow_le_pow_left₀ (norm_nonneg _) ((hsmooth.1 i).lipschitz _ _) 2).trans_eq
                (mul_pow L _ 2)
          _ = _ := by simp [mul_assoc]
      rw [havg_diff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hlip
      exact hlip.trans_eq (by field_simp [hn_pos.ne'])
  have hΔg_sq_int : Integrable (fun ζ ↦ ‖Δg ζ‖ ^ 2) (Measure.pi P_i) :=
    ((integrable_norm_sum_stocGrad_sq P_i hvar x).const_mul _).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable hΔg_aesm)
      (Filter.Eventually.of_forall fun ζ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw_sq ζ)
  have hΔg_int : Integrable Δg (Measure.pi P_i) := by
    refine (hΔg_sq_int.add (integrable_const 1)).mono' hΔg_aesm
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖Δg ζ‖ - 1)]
  exact ⟨hΔg_int, hΔg_sq_int⟩

/-! ### 2. $(\mathbf{Q} + c\mathbf{K})$-Weighted Dual Gradient-Tracking Error Recursion -/

private theorem lapPinv_add_smul_consensusMat_le {E : Type*} [Fintype E] {n d : ℕ}
    {ρ_min ρ_max bar_ρ_min bar_ρ_max c : ℝ}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    lapPinv A R + c • consensusMat n d ≤ (ρ_min⁻¹ + c) • consensusMat n d := by
  simpa only [add_smul] using add_le_add hspec.lapPinv_le_inv_rho_min le_rfl

/-- Bochner integrability of the post-step $(\mathbf{Q} + c\mathbf{K})$-weighted dual tracking
norm `(Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • K)).weightedNormSq v_next` over
`(Measure.pi P_i).prod P_a`. -/
theorem integrable_fspdaSa_dual_next {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hmask : IsRandomMask mask) (hn : 0 < n)
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (α β η γ c : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let R := expectedMask P_a mask
    let W := lapPinv A R + c • consensusMat n d
    Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (dualTrackVec α η gradf A
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
        (fspdaSaDualStep β A x lam (mask ω.2)))) ((Measure.pi P_i).prod P_a) := by
  intro R W
  obtain ⟨hΔg_int, hΔg_sq_int⟩ :=
    integrable_fspdaSa_deltaGrad_and_sq P_i hsmooth hvar hn hA0 α η γ x lam
  let v₀ := dualTrackVec α η gradf A x lam
  let d_a : Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω_a ↦ β • (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x
  let d_g : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ζ ↦ (α / η) • (stackedGrad gradf (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
      (stackedStocGrad stocGrad x ζ) 0))) - stackedGrad gradf (oneTensor n (netAvg x)))
  let v_step : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ dualTrackVec α η gradf A
      (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
      (fspdaSaDualStep β A x lam (mask ω.2))
  have hv_eq : ∀ ω : (∀ i, Ξ_i i) × Ξ_a, v_step ω = v₀ + d_a ω.2 + d_g ω.1 := fun ω ↦ by
    dsimp only [v_step, v₀, d_a, d_g]
    rw [dualTrackVec_step_sub, netAvg_fspdaSaPrimalStep α η γ hA0,
      netAvg_fspdaSaPrimalStep α η γ hA0]
    abel
  have hda_int : Integrable d_a P_a :=
    (hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x).smul β
  have hdg_int : Integrable d_g (Measure.pi P_i) := hΔg_int.smul (α / η)
  have hv_int : Integrable v_step ((Measure.pi P_i).prod P_a) := by
    have hv_fun : v_step = fun ω ↦ v₀ + d_a ω.2 + d_g ω.1 := funext hv_eq
    rw [hv_fun]
    exact ((integrable_const v₀).add (hda_int.comp_snd (Measure.pi P_i))).add
      (hdg_int.comp_fst P_a)
  have hdg_sq_int : Integrable (fun ζ ↦ ‖d_g ζ‖ ^ 2) (Measure.pi P_i) := by
    have heq : (fun ζ ↦ ‖d_g ζ‖ ^ 2) = fun ζ ↦ (α / η) ^ 2 *
        ‖stackedGrad gradf (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
          (stackedStocGrad stocGrad x ζ) 0))) -
          stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 := by
      ext ζ; dsimp only [d_g]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]; exact hΔg_sq_int.const_mul _
  have hv_sq_int : Integrable (fun ω ↦ ‖v_step ω‖ ^ 2) ((Measure.pi P_i).prod P_a) := by
    refine (((integrable_const (3 * ‖v₀‖ ^ 2 +
        3 * β ^ 2 * ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          ‖A.toEuclideanLin x‖ ^ 2)).add
      ((hdg_sq_int.const_mul 3).comp_fst P_a))).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hv_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hv_eq ω]
    have h3 := norm_add_three_sq_le v₀ (d_a ω.2) (d_g ω.1)
    have hda_le : ‖d_a ω.2‖ ^ 2 ≤
        β ^ 2 * ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖A.toEuclideanLin x‖ ^ 2 := by
      dsimp only [d_a]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_nonneg β,
        norm_toEuclideanLin_transpose_randIncidence_le A (hmask.2 ω.2) x]
    dsimp only [Pi.add_apply]; linarith
  exact integrable_weightedNormSq_of_norm_sq W hv_int hv_sq_int

/-- One-step conditional expectation recursion for the $(\mathbf{Q} + c\mathbf{K})$-weighted dual
gradient-tracking error $\|\mathbf{v}\|_{\mathbf{Q} + c\mathbf{K}}^2$ under `FSPDA-SA` over
`(Measure.pi P_i).prod P_a`. -/
theorem fspdaSa_dual_err {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hmask : IsRandomMask mask) (hn : 0 < n)
    {α β η γ c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hη : η ≠ 0) (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let R := expectedMask P_a mask
    let K := consensusMat n d
    let Q := lapPinv A R
    let v := dualTrackVec α η gradf A x lam
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + c • K)).weightedNormSq
        (dualTrackVec α η gradf A
          (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
          (fspdaSaDualStep β A x lam (mask ω.2))) ∂((Measure.pi P_i).prod P_a) ≤
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + c • K)).weightedNormSq v +
      2 * α * (ρ_min⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
      2 * β * (K + c • (Aᵀ * R * A)).weightedInner v x +
      (2 * β ^ 2 * bar_ρ_max ^ 2 + 10 * α ^ 3 * L ^ 4 / η ^ 2) * (ρ_min⁻¹ + c) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
      (5 * α ^ 3 / η ^ 2) * L ^ 2 * (ρ_min⁻¹ + c) *
        (avgVar σ + 2 * (n : ℝ) * ‖globalGrad gradf (netAvg x)‖ ^ 2) := by
  intro R K Q v
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA0 := hspec.netAvg_toEuclideanLin_transpose
  let W := Q + c • K
  have hW_symm : W.IsSymm := hspec.isSymm_lapPinv.add ((isSymm_consensusMat n d).smul c)
  have hW_psd : W.PosSemidef :=
    hspec.posSemidef_lapPinv.add ((posSemidef_consensusMat n d).smul hc.le)
  have hW_le_K : ∀ u, (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq u ≤
      (ρ_min⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq u := fun u ↦ by
    simpa only [matWeightedNormSq_smul_mat] using
      matWeightedNormSq_le_of_le (lapPinv_add_smul_consensusMat_le (c := c) hspec) u
  have hrc_pos : 0 < ρ_min⁻¹ + c := add_pos (inv_pos.mpr hspec.1) hc
  have hW_le_norm : ∀ u, (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq u ≤
      (ρ_min⁻¹ + c) * ‖u‖ ^ 2 := fun u ↦
    (hW_le_K u).trans (mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d u)
      hrc_pos.le)
  obtain ⟨hΔg_int, hΔg_sq_int⟩ :=
    integrable_fspdaSa_deltaGrad_and_sq P_i hsmooth hvar hn hA0 α η γ x lam
  let Δg : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ζ ↦ stackedGrad gradf (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
      (stackedStocGrad stocGrad x ζ) 0))) - stackedGrad gradf (oneTensor n (netAvg x))
  let d_a : Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω_a ↦ β • (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x
  let v_step : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ dualTrackVec α η gradf A
      (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
      (fspdaSaDualStep β A x lam (mask ω.2))
  have hv_eq : ∀ ω : (∀ i, Ξ_i i) × Ξ_a,
      v_step ω = v + (d_a ω.2 + (α / η) • Δg ω.1) := fun ω ↦ by
    dsimp only [v_step, v, d_a, Δg]
    rw [dualTrackVec_step_sub, netAvg_fspdaSaPrimalStep α η γ hA0,
      netAvg_fspdaSaPrimalStep α η γ hA0]
  have hpw : ∀ ω : (∀ i, Ξ_i i) × Ξ_a,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (v_step ω) ≤
        (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq v + 2 * W.weightedInner v (d_a ω.2) +
          2 * α * (ρ_min⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
          2 * β ^ 2 * bar_ρ_max ^ 2 * (ρ_min⁻¹ + c) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
          ((2 * α ^ 2 + α / 2) / η ^ 2) * (ρ_min⁻¹ + c) * ‖Δg ω.1‖ ^ 2 := fun ω ↦ by
    rw [hv_eq ω, matWeightedNormSq_add hW_symm, Matrix.weightedInner_add_right]
    have hd_sq := matWeightedNormSq_add_le_of_posSemidef hW_psd zero_lt_one (d_a ω.2)
      ((α / η) • Δg ω.1)
    norm_num at hd_sq
    have hy := two_mul_weightedInner_le_of_posSemidef hW_psd (mul_pos two_pos hα0) v
      ((α / η) • Δg ω.1)
    have hda_W : (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (d_a ω.2) ≤
        β ^ 2 * bar_ρ_max ^ 2 * (ρ_min⁻¹ + c) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
      dsimp only [d_a]
      rw [ContinuousLinearMap.weightedNormSq_smul]
      calc β ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq
              ((Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x)
          ≤ β ^ 2 * ((ρ_min⁻¹ + c) *
              ‖(Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hW_le_norm _) (sq_nonneg β)
        _ ≤ β ^ 2 * ((ρ_min⁻¹ + c) * (bar_ρ_max ^ 2 *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hspec.norm_toEuclideanLin_transpose_randIncidence_sq_le (hmask.2 ω.2) x) hrc_pos.le)
              (sq_nonneg β)
        _ = β ^ 2 * bar_ρ_max ^ 2 * (ρ_min⁻¹ + c) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by ring
    have hdg_W : (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq ((α / η) • Δg ω.1) ≤
        (α ^ 2 / η ^ 2) * (ρ_min⁻¹ + c) * ‖Δg ω.1‖ ^ 2 := by
      rw [ContinuousLinearMap.weightedNormSq_smul, div_pow]
      exact (mul_le_mul_of_nonneg_left (hW_le_norm _) (by positivity)).trans_eq (by ring)
    have hinv : (2 * α)⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq ((α / η) • Δg ω.1) ≤
        (α / (2 * η ^ 2)) * (ρ_min⁻¹ + c) * ‖Δg ω.1‖ ^ 2 := by
      calc (2 * α)⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq ((α / η) • Δg ω.1)
          ≤ (2 * α)⁻¹ * ((α ^ 2 / η ^ 2) * (ρ_min⁻¹ + c) * ‖Δg ω.1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdg_W (by positivity)
        _ = (α / (2 * η ^ 2)) * (ρ_min⁻¹ + c) * ‖Δg ω.1‖ ^ 2 := by
            field_simp [hα0.ne', hη]
    have hv_W := mul_le_mul_of_nonneg_left (hW_le_K v) (mul_pos two_pos hα0).le
    have hcomb : 2 * ((α ^ 2 / η ^ 2) * (ρ_min⁻¹ + c) * ‖Δg ω.1‖ ^ 2) +
        (α / (2 * η ^ 2)) * (ρ_min⁻¹ + c) * ‖Δg ω.1‖ ^ 2 =
        ((2 * α ^ 2 + α / 2) / η ^ 2) * (ρ_min⁻¹ + c) * ‖Δg ω.1‖ ^ 2 := by ring
    linarith
  have hint_lhs : Integrable (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (v_step ω))
      ((Measure.pi P_i).prod P_a) :=
    integrable_fspdaSa_dual_next P_i P_a hsmooth hvar hmask hn hA0 α β η γ c x lam
  have hda_int : Integrable d_a P_a :=
    (hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x).smul β
  have hin_da_int : Integrable (fun ω_a ↦ 2 * W.weightedInner v (d_a ω_a)) P_a := by
    have heq : (fun ω_a ↦ 2 * W.weightedInner v (d_a ω_a)) =
        fun ω_a ↦ 2 * inner ℝ (W.toEuclideanLin v) (d_a ω_a) := by
      ext ω_a; rw [Matrix.weightedInner_def, inner_toEuclideanLin_right, hW_symm.eq]
    rw [heq]
    exact ((innerSL ℝ (W.toEuclideanLin v)).integrable_comp hda_int).const_mul 2
  have hin_da_exp : ∫ ω : (∀ i, Ξ_i i) × Ξ_a, 2 * W.weightedInner v (d_a ω.2)
      ∂((Measure.pi P_i).prod P_a) =
      2 * β * (K + c • (Aᵀ * R * A)).weightedInner v x := by
    rw [integral_prod_symm _ (hin_da_int.comp_snd (Measure.pi P_i))]
    simp only [integral_const, probReal_univ, one_smul]
    have heq : (fun ω_a ↦ 2 * W.weightedInner v (d_a ω_a)) =
        fun ω_a ↦ 2 * inner ℝ (W.toEuclideanLin v) (d_a ω_a) := by
      ext ω_a; rw [Matrix.weightedInner_def, inner_toEuclideanLin_right, hW_symm.eq]
    have hda_exp : ∫ ω_a, d_a ω_a ∂P_a = β • (Aᵀ * R * A).toEuclideanLin x := by
      dsimp only [d_a]
      rw [integral_smul, hmask.integral_toEuclideanLin_transpose_randIncidence P_a A x]
    rw [heq, integral_const_mul]
    have hc_in := (innerSL ℝ (W.toEuclideanLin v)).integral_comp_comm hda_int
    simp only [innerSL_apply_apply, hda_exp] at hc_in
    rw [hc_in, inner_smul_right, inner_toEuclideanLin_left, hW_symm.eq, ← toEuclideanLin_mul]
    have hW_lap : W * (Aᵀ * R * A) = K + c • (Aᵀ * R * A) := by
      dsimp only [W, Q]
      rw [Matrix.add_mul, Matrix.smul_mul, hspec.lapPinv_mul_lap, hspec.consensusMat_mul_lap]
    rw [hW_lap, ← Matrix.weightedInner_def]; ring
  let c₀ := (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq v +
    2 * α * (ρ_min⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
    2 * β ^ 2 * bar_ρ_max ^ 2 * (ρ_min⁻¹ + c) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x
  let c_g := ((2 * α ^ 2 + α / 2) / η ^ 2) * (ρ_min⁻¹ + c)
  have hΔg_sq_int' : Integrable (fun ζ ↦ ‖Δg ζ‖ ^ 2) (Measure.pi P_i) := hΔg_sq_int
  have hpart_da : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      c₀ + 2 * W.weightedInner v (d_a ω.2)) ((Measure.pi P_i).prod P_a) :=
    (integrable_const c₀).add (hin_da_int.comp_snd (Measure.pi P_i))
  have hpart_dg : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ c_g * ‖Δg ω.1‖ ^ 2)
      ((Measure.pi P_i).prod P_a) := (hΔg_sq_int'.const_mul c_g).comp_fst P_a
  have hstep1 : ∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (v_step ω)
      ∂((Measure.pi P_i).prod P_a) ≤
      c₀ + 2 * β * (K + c • (Aᵀ * R * A)).weightedInner v x +
        c_g * ∫ ζ, ‖Δg ζ‖ ^ 2 ∂(Measure.pi P_i) := by
    calc ∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) W).weightedNormSq (v_step ω)
          ∂((Measure.pi P_i).prod P_a)
        ≤ ∫ ω, ((c₀ + 2 * W.weightedInner v (d_a ω.2)) + c_g * ‖Δg ω.1‖ ^ 2)
            ∂((Measure.pi P_i).prod P_a) :=
          integral_mono hint_lhs (hpart_da.add hpart_dg) fun ω ↦ by
            dsimp only [c₀, c_g]; linarith [hpw ω]
      _ = c₀ + 2 * β * (K + c • (Aᵀ * R * A)).weightedInner v x +
            c_g * ∫ ζ, ‖Δg ζ‖ ^ 2 ∂(Measure.pi P_i) := by
          rw [integral_add hpart_da hpart_dg,
            integral_add (integrable_const c₀) (hin_da_int.comp_snd (Measure.pi P_i)),
            integral_const, probReal_univ, one_smul, hin_da_exp,
            integral_prod _ hpart_dg]
          simp [integral_const_mul]
  have hcg_le : c_g ≤ (5 * α / (2 * η ^ 2)) * (ρ_min⁻¹ + c) := by
    dsimp only [c_g]
    refine mul_le_mul_of_nonneg_right ?_ hrc_pos.le
    have hα_sq : 2 * α ^ 2 + α / 2 ≤ 5 * α / 2 := by nlinarith
    exact (div_le_div_of_nonneg_right hα_sq (sq_nonneg η)).trans_eq (by ring)
  have hupd := fspdaSa_update_err P_i hsmooth hvar hn hA0 α η γ x lam 0
  have hΔg_bound : c_g * ∫ ζ, ‖Δg ζ‖ ^ 2 ∂(Measure.pi P_i) ≤
      (10 * α ^ 3 * L ^ 4 / η ^ 2) * (ρ_min⁻¹ + c) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        (5 * α ^ 3 / η ^ 2) * L ^ 2 * (ρ_min⁻¹ + c) *
          (avgVar σ + 2 * (n : ℝ) * ‖globalGrad gradf (netAvg x)‖ ^ 2) := by
    have hnn_int : 0 ≤ ∫ ζ, ‖Δg ζ‖ ^ 2 ∂(Measure.pi P_i) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc c_g * ∫ ζ, ‖Δg ζ‖ ^ 2 ∂(Measure.pi P_i)
        ≤ ((5 * α / (2 * η ^ 2)) * (ρ_min⁻¹ + c)) * ∫ ζ, ‖Δg ζ‖ ^ 2 ∂(Measure.pi P_i) :=
          mul_le_mul_of_nonneg_right hcg_le hnn_int
      _ ≤ ((5 * α / (2 * η ^ 2)) * (ρ_min⁻¹ + c)) *
            (4 * α ^ 2 * (n : ℝ) * L ^ 2 *
              (avgVar σ / (2 * (n : ℝ)) + ‖globalGrad gradf (netAvg x)‖ ^ 2 +
                (L ^ 2 / (n : ℝ)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x)) :=
          mul_le_mul_of_nonneg_left hupd (by positivity)
      _ = (10 * α ^ 3 * L ^ 4 / η ^ 2) * (ρ_min⁻¹ + c) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
            (5 * α ^ 3 / η ^ 2) * L ^ 2 * (ρ_min⁻¹ + c) *
              (avgVar σ + 2 * (n : ℝ) * ‖globalGrad gradf (netAvg x)‖ ^ 2) := by
          field_simp [hn_pos.ne', hη]; ring
  dsimp only [c₀] at hstep1
  linarith

end Papers.arxiv_2410_18774

end
