module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Martin Jaggi, "A New
   First-Order Meta-Learning Algorithm with Convergence Guarantees", arXiv:2409.03682 (v2),
   https://arxiv.org/abs/2409.03682. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BiasedSGD
public import Papers.arxiv_2409_03682.OuterEstimators

/-!
# Convergence of Algorithm 1 (FO-B-MAML) with SGD under Classical Smoothness (Theorem 2)

This module proves Theorem 2 (`Th2`) of `arXiv:2409.03682v2` under standard Lean axioms, combining
biased SGD convergence under canonical `TauCeti.HasLipschitzGrad` smoothness with the classical
smoothness bridges and bias-variance decompositions in `Papers.arxiv_2409_03682.OuterEstimators`:

1. **Deterministic-inner mini-batch SGD**: `O(L_cl * Δ / ε² + L_cl * Δ * σ̃² / ε⁴)` outer
   iterations under `classicalSmoothConst L₀ L₁ LHat₂ lam μ` for both the forward
   (`O(|lam| * √δ)`) and symmetric (`O(|lam| * δ ^ (2 / 3))`) estimators.
2. **Stochastic-inner-solver SGD**: randomized inner-solver extensions over arbitrary probability
   spaces `(Ω_alg, μ_alg)` under `sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ` for all
   `lam > LHat₁`.

## Main declarations

* `Papers.arxiv_2409_03682.foBmaml_sgd_forward_convergence`,
  `Papers.arxiv_2409_03682.foBmaml_sgd_symmetric_convergence`,
  `Papers.arxiv_2409_03682.foBmaml_sgd_stochInner_forward_convergence`,
  `Papers.arxiv_2409_03682.foBmaml_sgd_stochInner_symmetric_convergence`.

## Source correspondence

* `arXiv:2409.03682v2`, Section 5.3 (`Th2`, `main.tex:437-439`): `foBmaml_sgd_*`.

## Formalization Notes

* Under `2 * LHat₁ ≤ lam`, `classicalSmoothConst` incorporates the repaired Proposition 3 factor
  `4` from `Smoothness.lean`; `foBmaml_sgd_stochInner_*` additionally provide the sharp
  `(lam / μ) ^ 2` classical smoothness constant for all `0 < μ`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_03682

open MeasureTheory Optimization PaperLib.Optimization ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

section Masters
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma batch_bmaml_sgd_master {T B M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam μ ζ FStar ε b : ℝ}
    {f fHat : Fin M → H → ℝ} (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL_cl : 0 < classicalSmoothConst L₀ L₁ LHat₂ lam μ) (hε : 0 < ε) (hb : 0 ≤ b) (θ₀ : H)
    (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) (gTask : ℕ → H → Fin M → H)
    (hbias : ∀ t z i, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) z - gTask t z i‖ ≤ b)
    (hT_bound : let L_cl := classicalSmoothConst L₀ L₁ LHat₂ lam μ
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      64 * (L_cl * Δ / ε ^ 2 + L_cl * Δ * σTilde ^ 2 / ε ^ 4) ≤ (T : ℝ)) :
    let L_cl := classicalSmoothConst L₀ L₁ LHat₂ lam μ
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let traj := stochasticTraj θ₀ fun k θ s ↦ sgdStep (sgdStepsize L_cl ε σTilde) θ
      (miniBatchGradEst fun b' ↦ gTask k θ (s b'))
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤
      ε + 2 * b := by
  have hM : 0 < M := lt_of_lt_of_le hB hBM
  have hF := hasLipschitzGrad_bmamlObj hM htrain htest hinner hlam_pos hlam
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  have hdec : ∀ t θ, _ := fun t θ ↦
    bmaml_batch_grad_decomp hB hBM htrain htest hinner hsim (gTask t θ) θ (hbias t θ)
  have hconv := exists_step_stochastic_sgd_convergence (ρ := withoutReplacementBatchLaw B M)
    hF hT hL_cl hε (Real.sqrt_nonneg _) hb θ₀ hlow (fun t θ k ↦ (hdec t θ).2.1 k)
    (fun t θ ↦
      (memLp_two_iff_integrable_sq_norm
        (f := fun k ↦ (miniBatchGradEst fun b' ↦
          gradient (bmamlTaskObj (f (k b')) (fHat (k b')) lam) θ) -
          gradient (bmamlObj f fHat lam) θ)
        (μ := withoutReplacementBatchLaw B M) AEStronglyMeasurable.of_discrete).mpr
      Integrable.of_finite)
    (fun t θ ↦ (hdec t θ).2.2.1) (fun t θ ↦ (hdec t θ).2.2.2)
    (fun _ _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) hT_bound
  have htraj : (fun (k : ℕ) (θ : H) (s : Fin B → Fin M) ↦ sgdStep
      (sgdStepsize (classicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ))) θ
      (gradient (bmamlObj f fHat lam) θ +
        (miniBatchGradEst fun b' ↦
          gTask k θ (s b') - gradient (bmamlTaskObj (f (s b')) (fHat (s b')) lam) θ) +
        (miniBatchGradEst (fun b' ↦
          gradient (bmamlTaskObj (f (s b')) (fHat (s b')) lam) θ) -
          gradient (bmamlObj f fHat lam) θ))) =
      fun k θ s ↦ sgdStep (sgdStepsize (classicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ))) θ
        (miniBatchGradEst fun b' ↦ gTask k θ (s b')) := by
    funext k θ s; rw [(hdec k θ).1 s]
  simpa only [htraj] using hconv

private lemma stochInner_bmaml_sgd_master {T B M : ℕ} {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] {μ_alg : Measure Ω_alg} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ LHat₁ LHat₂ lam μ ζ σ_in FStar ε b : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam_pos : 0 < lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL_cl : 0 < sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ) (hε : 0 < ε) (hb : 0 ≤ b) (θ₀ : H)
    (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) (gEst : ℕ → H → Fin M → Ω_alg → H)
    (hgEst_mem : ∀ t z i, MemLp (gEst t z i) 2 μ_alg)
    (hbias : ∀ t z i,
      (∫ s, ‖gEst t z i s - gradient (bmamlTaskObj (f i) (fHat i) lam) z‖ ∂μ_alg) ≤ b)
    (hvar_in : ∀ t z i, (∫ s, ‖gEst t z i s - ∫ u, gEst t z i u ∂μ_alg‖ ^ 2 ∂μ_alg) ≤ σ_in ^ 2)
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ bmamlObj f fHat lam (stochasticTraj θ₀
      (fun k θ p ↦ sgdStep (sgdStepsize (sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ)))) θ
        (miniBatchGradEst fun b' ↦ gEst k θ (p.1 b') (p.2 b'))) t ω))
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient (bmamlObj f fHat lam) (stochasticTraj θ₀
      (fun k θ p ↦ sgdStep (sgdStepsize (sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ)))) θ
        (miniBatchGradEst fun b' ↦ gEst k θ (p.1 b') (p.2 b'))) t.1 ω)‖)
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hT_bound : let L_cl := sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ
      let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      64 * (L_cl * Δ / ε ^ 2 + L_cl * Δ * σTot ^ 2 / ε ^ 4) ≤ (T : ℝ)) :
    let L_cl := sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ
    let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
    let ρ := (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)
    let traj := stochasticTraj θ₀ fun k θ p ↦ sgdStep (sgdStepsize L_cl ε σTot) θ
      (miniBatchGradEst fun b' ↦ gEst k θ (p.1 b') (p.2 b'))
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 2 * b := by
  have hM : 0 < M := lt_of_lt_of_le hB hBM
  have hF := hasLipschitzGrad_bmamlObj_sharp hM htrain htest hinner hlam_pos
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  set ρ := (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)
  have hdec : ∀ t θ, _ := fun t θ ↦ bmaml_stochInner_grad_decomp hB hBM htrain htest hinner hsim
    (gEst t θ) θ (hgEst_mem t θ) (hbias t θ) (hvar_in t θ)
  have htraj : (fun (k : ℕ) (θ : H) (p : (Fin B → Fin M) × (Fin B → Ω_alg)) ↦ sgdStep
      (sgdStepsize (sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ)))) θ
      (gradient (bmamlObj f fHat lam) θ +
        (miniBatchGradEst fun b' ↦ (∫ u, gEst k θ (p.1 b') u ∂μ_alg) -
          gradient (bmamlTaskObj (f (p.1 b')) (fHat (p.1 b')) lam) θ) +
        ((miniBatchGradEst fun b' ↦
            gradient (bmamlTaskObj (f (p.1 b')) (fHat (p.1 b')) lam) θ) -
            gradient (bmamlObj f fHat lam) θ +
          miniBatchGradEst fun b' ↦
            gEst k θ (p.1 b') (p.2 b') - ∫ u, gEst k θ (p.1 b') u ∂μ_alg))) =
      fun k θ p ↦ sgdStep (sgdStepsize (sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ)))) θ
        (miniBatchGradEst fun b' ↦ gEst k θ (p.1 b') (p.2 b')) := by
    funext k θ p; exact congrArg (sgdStep _ θ) ((hdec k θ).1 p).symm
  have hconv := exists_step_stochastic_sgd_convergence (ρ := ρ) hF hT hL_cl hε
    (Real.sqrt_nonneg _) hb θ₀ hlow (fun t θ p ↦ (hdec t θ).2.1 p)
    (fun t θ ↦ (hdec t θ).2.2.1) (fun t θ ↦ (hdec t θ).2.2.2.1) (fun t θ ↦ (hdec t θ).2.2.2.2)
    (fun t ht ↦ by simpa only [htraj] using hF_int t ht)
    (fun t ↦ by simpa only [htraj] using hg_int t) hT_bound
  simpa only [htraj] using hconv

end Masters

/-! ### Theorem 2: FO-B-MAML Using SGD under Classical Smoothness (`Th2`) -/

section Theorem2SGD
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 2 (`Th2`, Forward SGD):** under `TrainRegularity`, `TestRegularity`,
`IsInnerStronglyConvex`, `2 * LHat₁ ≤ lam`, `HasTaskSimilarity`, and positive classical smoothness
constant `L_cl = classicalSmoothConst L₀ L₁ LHat₂ lam μ`, Algorithm 1 with unclipped `sgdStep`
reaches `𝔼‖∇ F(θ_t)‖ ≤ ε + 2 * b` in `64 * (L_cl * Δ / ε² + L_cl * Δ * σ̃² / ε⁴)` outer steps. -/
theorem foBmaml_sgd_forward_convergence {T B M : ℕ}
    {L₀ L₁ LHat₁ LHat₂ lam μ ζ FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL_cl : 0 < classicalSmoothConst L₀ L₁ LHat₂ lam μ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * Real.sqrt δ) (hν : |ν| * L₁ < μ)
    (hε : 0 < ε) (θ₀ : H) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ)
    {φNu φZero : ℕ → H → Fin M → H}
    (hNu : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam ν δ z (φNu t z i))
    (hZero : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam 0 δ z (φZero t z i))
    (hT_bound : let L_cl := classicalSmoothConst L₀ L₁ LHat₂ lam μ
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      64 * (L_cl * Δ / ε ^ 2 + L_cl * Δ * σTilde ^ 2 / ε ^ 4) ≤ (T : ℝ)) :
    let L_cl := classicalSmoothConst L₀ L₁ LHat₂ lam μ
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let traj := stochasticTraj θ₀ fun k θ s ↦ sgdStep (sgdStepsize L_cl ε σTilde) θ
      (foBmamlBatchForwardEst lam ν (φNu k θ) (φZero k θ) s)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤
      ε + 2 * (|lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * c_ν + 2 / c_ν) * Real.sqrt δ) := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ (fHat i₀)).mp (hinner i₀)).1
  have hb := forwardBias_nonneg δ (lam := lam) (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
    (htrain i₀).nonneg_LHat₂ hμ hc_ν
  simp only [foBmamlBatchForwardEst_apply]
  exact batch_bmaml_sgd_master hT hB hBM htrain htest hinner hlam_pos hlam hsim hL_cl hε hb θ₀
    hlow (fun t z i ↦ inexactForwardEst lam ν (φNu t z i) (φZero t z i))
    (fun t z i ↦ inexactForwardEst_total_bias_sqrt_delta (htrain i) (htest i) (hinner i) hδ hc_ν
      hν_eq hν (hNu t z i) (hZero t z i)) hT_bound

/-- **Theorem 2 (`Th2`, Symmetric SGD):** unclipped SGD convergence of Algorithm 1 using the
symmetric estimator (`b = O(|lam| * δ ^ (2 / 3))`) under classical smoothness
`L_cl = classicalSmoothConst L₀ L₁ LHat₂ lam μ`. -/
theorem foBmaml_sgd_symmetric_convergence {T B M : ℕ}
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ζ FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainHigherRegularity LHat₁ LHat₂ LHat₃ (fHat i))
    (htest : ∀ i : Fin M, TestHigherRegularity L₀ L₁ L₂ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam_pos : 0 < lam) (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL_cl : 0 < classicalSmoothConst L₀ L₁ LHat₂ lam μ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ)) (hν : |ν| * L₁ < μ)
    (hε : 0 < ε) (θ₀ : H) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ)
    {φPos φNeg : ℕ → H → Fin M → H}
    (hPos : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam ν δ z (φPos t z i))
    (hNeg : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam (-ν) δ z (φNeg t z i))
    (hT_bound : let L_cl := classicalSmoothConst L₀ L₁ LHat₂ lam μ
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      64 * (L_cl * Δ / ε ^ 2 + L_cl * Δ * σTilde ^ 2 / ε ^ 4) ≤ (T : ℝ)) :
    let L_cl := classicalSmoothConst L₀ L₁ LHat₂ lam μ
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let traj := stochasticTraj θ₀ fun k θ s ↦ sgdStep (sgdStepsize L_cl ε σTilde) θ
      (foBmamlBatchSymmetricEst lam ν (φPos k θ) (φNeg k θ) s)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤
      ε + 2 * (|lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * c_ν ^ 2 + 1 / c_ν) *
        δ ^ (2 / 3 : ℝ)) := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ (fHat i₀)).mp (hinner i₀)).1
  have hb := symmetricBias_nonneg (lam := lam) (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
    (htest i₀).nonneg_L₂ (htrain i₀).nonneg_LHat₂ (htrain i₀).nonneg_LHat₃ hμ hδ.le hc_ν
  simp only [foBmamlBatchSymmetricEst_apply]
  exact batch_bmaml_sgd_master hT hB hBM (fun i ↦ (htrain i).toTrainRegularity)
    (fun i ↦ (htest i).toTestRegularity) hinner hlam_pos hlam hsim hL_cl hε hb θ₀ hlow
    (fun t z i ↦ inexactSymmetricEst lam ν (φPos t z i) (φNeg t z i))
    (fun t z i ↦ inexactSymmetricEst_total_bias_rpow_two_thirds (htrain i) (htest i) (hinner i) hδ
      hc_ν hν_eq hν (hPos t z i) (hNeg t z i)) hT_bound

/-- **Theorem 2 (`Th2`, Stochastic-Inner-Solver Forward SGD):** randomized-inner-solver version
over an arbitrary probability space `(Ω_alg, μ_alg)` for unclipped SGD under
`sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ`. -/
theorem foBmaml_sgd_stochInner_forward_convergence {T B M : ℕ} {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] {μ_alg : Measure Ω_alg} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ LHat₁ LHat₂ lam μ ζ σ_in FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam_pos : 0 < lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL_cl : 0 < sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * Real.sqrt δ) (hν : |ν| * L₁ < μ)
    (hε : 0 < ε) (θ₀ : H) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ)
    {φNu φZero : ℕ → H → Fin M → Ω_alg → H}
    (hNu_mem : ∀ t z i, MemLp (φNu t z i) 2 μ_alg)
    (hZero_mem : ∀ t z i, MemLp (φZero t z i) 2 μ_alg)
    (hNu : ∀ t z i, IsStochasticApproxPerturbedSol μ_alg (f i) (fHat i) lam ν δ z (φNu t z i))
    (hZero : ∀ t z i,
      IsStochasticApproxPerturbedSol μ_alg (f i) (fHat i) lam 0 δ z (φZero t z i))
    (hvar_in : ∀ t z i,
      (∫ s, ‖inexactForwardEst lam ν (φNu t z i s) (φZero t z i s) -
        ∫ u, inexactForwardEst lam ν (φNu t z i u) (φZero t z i u) ∂μ_alg‖ ^ 2 ∂μ_alg) ≤
      σ_in ^ 2)
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ bmamlObj f fHat lam (stochasticTraj θ₀
      (fun k θ p ↦ sgdStep (sgdStepsize (sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ)))) θ
        (foBmamlStochForwardEst lam ν (φNu k θ) (φZero k θ) p)) t ω))
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient (bmamlObj f fHat lam) (stochasticTraj θ₀
      (fun k θ p ↦ sgdStep (sgdStepsize (sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ)))) θ
        (foBmamlStochForwardEst lam ν (φNu k θ) (φZero k θ) p)) t.1 ω)‖)
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hT_bound : let L_cl := sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ
      let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      64 * (L_cl * Δ / ε ^ 2 + L_cl * Δ * σTot ^ 2 / ε ^ 4) ≤ (T : ℝ)) :
    let L_cl := sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ
    let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
    let ρ := (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)
    let traj := stochasticTraj θ₀ fun k θ p ↦ sgdStep (sgdStepsize L_cl ε σTot) θ
      (foBmamlStochForwardEst lam ν (φNu k θ) (φZero k θ) p)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 2 * (|lam| * (forwardBiasConst L₀ L₁ LHat₂ μ * c_ν + 2 / c_ν) * Real.sqrt δ) := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ (fHat i₀)).mp (hinner i₀)).1
  have hb := forwardBias_nonneg δ (lam := lam) (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
    (htrain i₀).nonneg_LHat₂ hμ hc_ν
  have hgEst_mem : ∀ t z i,
      MemLp (fun s ↦ inexactForwardEst lam ν (φNu t z i s) (φZero t z i s)) 2 μ_alg :=
    fun t z i ↦ by
    have hfun : (fun s ↦ inexactForwardEst lam ν (φNu t z i s) (φZero t z i s)) =
        (-lam) • (ν⁻¹ • (φNu t z i - φZero t z i)) := funext fun s ↦ by
      simp [inexactForwardEst_apply]
    rw [hfun]
    exact (((hNu_mem t z i).sub (hZero_mem t z i)).const_smul ν⁻¹).const_smul (-lam)
  simp only [foBmamlStochForwardEst_apply]
  exact stochInner_bmaml_sgd_master hT hB hBM htrain htest hinner hlam_pos hsim hL_cl hε hb θ₀
    hlow (fun t z i s ↦ inexactForwardEst lam ν (φNu t z i s) (φZero t z i s)) hgEst_mem
    (fun t z i ↦ by
      simp_rw [norm_sub_rev (inexactForwardEst lam ν _ _)]
      exact integral_inexactForwardEst_total_bias_sqrt_delta (htrain i) (htest i) (hinner i) hδ
        hc_ν hν_eq hν (hNu_mem t z i).aestronglyMeasurable (hZero_mem t z i).aestronglyMeasurable
        (hNu t z i) (hZero t z i))
    hvar_in (by simpa only [foBmamlStochForwardEst_apply] using hF_int)
    (by simpa only [foBmamlStochForwardEst_apply] using hg_int) hT_bound

/-- **Theorem 2 (`Th2`, Stochastic-Inner-Solver Symmetric SGD):** randomized-inner-solver version
over an arbitrary probability space `(Ω_alg, μ_alg)` for unclipped SGD under
`sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ` (covering arbitrary `lam > LHat₁` without requiring
`2 * LHat₁ ≤ lam`). -/
theorem foBmaml_sgd_stochInner_symmetric_convergence {T B M : ℕ} {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] {μ_alg : Measure Ω_alg} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam μ ζ σ_in FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainHigherRegularity LHat₁ LHat₂ LHat₃ (fHat i))
    (htest : ∀ i : Fin M, TestHigherRegularity L₀ L₁ L₂ (f i))
    (hinner : ∀ i : Fin M, IsInnerStronglyConvex lam μ (fHat i))
    (hlam_pos : 0 < lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL_cl : 0 < sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ)) (hν : |ν| * L₁ < μ)
    (hε : 0 < ε) (θ₀ : H) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ)
    {φPos φNeg : ℕ → H → Fin M → Ω_alg → H}
    (hPos_mem : ∀ t z i, MemLp (φPos t z i) 2 μ_alg)
    (hNeg_mem : ∀ t z i, MemLp (φNeg t z i) 2 μ_alg)
    (hPos : ∀ t z i, IsStochasticApproxPerturbedSol μ_alg (f i) (fHat i) lam ν δ z (φPos t z i))
    (hNeg : ∀ t z i,
      IsStochasticApproxPerturbedSol μ_alg (f i) (fHat i) lam (-ν) δ z (φNeg t z i))
    (hvar_in : ∀ t z i,
      (∫ s, ‖inexactSymmetricEst lam ν (φPos t z i s) (φNeg t z i s) -
        ∫ u, inexactSymmetricEst lam ν (φPos t z i u) (φNeg t z i u) ∂μ_alg‖ ^ 2 ∂μ_alg) ≤
      σ_in ^ 2)
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ bmamlObj f fHat lam (stochasticTraj θ₀
      (fun k θ p ↦ sgdStep (sgdStepsize (sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ)))) θ
        (foBmamlStochSymmetricEst lam ν (φPos k θ) (φNeg k θ) p)) t ω))
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient (bmamlObj f fHat lam) (stochasticTraj θ₀
      (fun k θ p ↦ sgdStep (sgdStepsize (sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ)))) θ
        (foBmamlStochSymmetricEst lam ν (φPos k θ) (φNeg k θ) p)) t.1 ω)‖)
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hT_bound : let L_cl := sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ
      let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      64 * (L_cl * Δ / ε ^ 2 + L_cl * Δ * σTot ^ 2 / ε ^ 4) ≤ (T : ℝ)) :
    let L_cl := sharpClassicalSmoothConst L₀ L₁ LHat₂ lam μ
    let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
    let ρ := (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)
    let traj := stochasticTraj θ₀ fun k θ p ↦ sgdStep (sgdStepsize L_cl ε σTot) θ
      (foBmamlStochSymmetricEst lam ν (φPos k θ) (φNeg k θ) p)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 2 * (|lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ μ * c_ν ^ 2 + 1 / c_ν) *
        δ ^ (2 / 3 : ℝ)) := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hμ : 0 < μ := ((isInnerStronglyConvex_iff lam μ (fHat i₀)).mp (hinner i₀)).1
  have hb := symmetricBias_nonneg (lam := lam) (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
    (htest i₀).nonneg_L₂ (htrain i₀).nonneg_LHat₂ (htrain i₀).nonneg_LHat₃ hμ hδ.le hc_ν
  have hgEst_mem : ∀ t z i,
      MemLp (fun s ↦ inexactSymmetricEst lam ν (φPos t z i s) (φNeg t z i s)) 2 μ_alg :=
    fun t z i ↦ by
    have hfun : (fun s ↦ inexactSymmetricEst lam ν (φPos t z i s) (φNeg t z i s)) =
        (-lam) • ((2 * ν)⁻¹ • (φPos t z i - φNeg t z i)) := funext fun s ↦ by
      simp [inexactSymmetricEst_apply]
    rw [hfun]
    exact (((hPos_mem t z i).sub (hNeg_mem t z i)).const_smul (2 * ν)⁻¹).const_smul (-lam)
  simp only [foBmamlStochSymmetricEst_apply]
  exact stochInner_bmaml_sgd_master hT hB hBM (fun i ↦ (htrain i).toTrainRegularity)
    (fun i ↦ (htest i).toTestRegularity) hinner hlam_pos hsim hL_cl hε hb θ₀ hlow
    (fun t z i s ↦ inexactSymmetricEst lam ν (φPos t z i s) (φNeg t z i s)) hgEst_mem
    (fun t z i ↦ by
      simp_rw [norm_sub_rev (inexactSymmetricEst lam ν _ _)]
      exact integral_inexactSymmetricEst_total_bias_rpow_two_thirds (htrain i) (htest i)
        (hinner i) hδ hc_ν hν_eq hν (hPos_mem t z i).aestronglyMeasurable
        (hNeg_mem t z i).aestronglyMeasurable (hPos t z i) (hNeg t z i))
    hvar_in (by simpa only [foBmamlStochSymmetricEst_apply] using hF_int)
    (by simpa only [foBmamlStochSymmetricEst_apply] using hg_int) hT_bound

end Theorem2SGD

end Papers.arxiv_2409_03682
