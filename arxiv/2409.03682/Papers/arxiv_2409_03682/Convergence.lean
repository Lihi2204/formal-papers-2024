module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Martin Jaggi, "A New
   First-Order Meta-Learning Algorithm with Convergence Guarantees", arXiv:2409.03682 (v1),
   https://arxiv.org/abs/2409.03682. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ClippedGradientDescent
public import Papers.arxiv_2409_03682.OuterEstimators

/-!
# Convergence of Algorithm 1 (FO-B-MAML) with ClippedGD (Theorem 1)

This module proves Theorem 1 (`Th1`) of `arXiv:2409.03682v1` under standard Lean axioms,
combining `Optimization.IsMinL0L1Smooth` ClippedGD convergence results with the generalized
smoothness bridge and bias-variance decompositions in `Papers.arxiv_2409_03682.OuterEstimators`:

1. **Deterministic ClippedGD (`B = M`)**: reaching `‖∇ F(θ_t)‖ ≤ ε + 32 * b` within `K` outer
   steps for both forward (`O(|lam| * √δ)`) and symmetric (`O(|lam| * δ ^ (2 / 3))`) estimators.
2. **Stochastic mini-batch ClippedGD (`1 ≤ B ≤ M`)**: reaching `𝔼‖∇ F(θ_t)‖ ≤ ε + 96 * b`
   over `withoutReplacementBatchLaw B M`, retaining the additive deterministic complexity term as
   well as specializing to `O(Δ σ̃² max(L₀ / ε⁴, L₁⁴ / L₀³))` in the non-vanishing-noise regime.
3. **Stochastic inner-solver ClippedGD**: extending both forward and symmetric Theorem 1 guarantees
   to randomized inner solvers satisfying `IsStochasticApproxPerturbedSol`.

## Main declarations

* `Papers.arxiv_2409_03682.foBmaml_clippedGD_det_forward_convergence`,
  `Papers.arxiv_2409_03682.foBmaml_clippedGD_det_symmetric_convergence`,
  `Papers.arxiv_2409_03682.foBmaml_clippedGD_stochastic_forward_convergence`,
  `Papers.arxiv_2409_03682.foBmaml_clippedGD_stochastic_symmetric_convergence`,
  `Papers.arxiv_2409_03682.foBmaml_clippedGD_stochastic_forward_nonvanishing_noise`,
  `Papers.arxiv_2409_03682.foBmaml_clippedGD_stochastic_symmetric_nonvanishing_noise`,
  `Papers.arxiv_2409_03682.foBmaml_clippedGD_stochInner_forward_convergence`,
  `Papers.arxiv_2409_03682.foBmaml_clippedGD_stochInner_symmetric_convergence`.

## Source correspondence

* `arXiv:2409.03682v1`, Section 5.3 (`Th1`, `main.tex:428-435`) and Appendix C.5–C.6
  (`main.tex:843-905`): `foBmaml_clippedGD_*`.

## Formalization Notes

* In `arXiv:2409.03682v1`, Proposition 3 (`main.tex:420`) uses factor `1 / 4` instead of `4`, and
  multi-task averaging under `HasTaskSimilarity` shifts `L₀` by `smoothConstL1 * ζ`.
* In the stochastic branch of Theorem 1 (`main.tex:432`), the literal statement omits the
  additive deterministic term `L₀ Δ / ε² + L₁² Δ / L₀`; `foBmaml_clippedGD_stochastic_*` retain
  the full additive term while `*_nonvanishing_noise` recover the pure `O(Δ σ̃² max(...))` rate
  when `min ε (L₀_sm / L₁_sm) ≤ σ̃`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_03682

open MeasureTheory Optimization PaperLib.Optimization ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

section Masters
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma det_bmaml_clippedGD_master {M K : ℕ} {L₀ L₁ LHat₁ LHat₂ lam ζ FStar ε b : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (hε : 0 < ε) (hb : 0 ≤ b)
    (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) (gTask : ℕ → H → Fin M → H) {θ : ℕ → H}
    (hbias : ∀ t i, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) (θ t) - gTask t (θ t) i‖ ≤ b)
    (hx : ∀ t, θ (t + 1) = adaptiveClippedGDStep
      (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε 0 (θ t)
      (miniBatchGradEst (gTask t (θ t))))
    (hK : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      128 * (L₀_sm * (bmamlObj f fHat lam (θ 0) - FStar) / ε ^ 2 +
        L₁_sm ^ 2 * (bmamlObj f fHat lam (θ 0) - FStar) / L₀_sm) < (K : ℝ)) :
    ∃ t < K, ‖gradient (bmamlObj f fHat lam) (θ t)‖ ≤ ε + 32 * b := by
  have i₀ : Fin M := ⟨0, hM⟩
  have hlt : LHat₁ < lam := by linarith [(htrain i₀).nonneg_LHat₁]
  have hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (lam - LHat₁) (fHat i) := fun i ↦
    (htrain i).isInnerStronglyConvex_of_lt hlt
  obtain ⟨hF, _⟩ := bmaml_minL0L1_setup hM htrain htest hlam_pos hlam hsim hL₀_sm
  refine hF.exists_grad_le_of_adaptiveClippedGDStep_det hL₀_sm hε hb hx (fun t ↦ ?_) hlow hK
  rw [gradient_bmamlObj hinner htrain (fun i ↦ (htest i).differentiable) (θ t)]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [miniBatchGradEst_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
  calc (M : ℝ)⁻¹ * ‖∑ i : Fin M, (gTask t (θ t) i -
          gradient (bmamlTaskObj (f i) (fHat i) lam) (θ t))‖
      ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖gTask t (θ t) i -
          gradient (bmamlTaskObj (f i) (fHat i) lam) (θ t)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_pos.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _i : Fin M, b := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
        rw [norm_sub_rev]; exact hbias t i) (inv_nonneg.mpr hM_pos.le)
    _ = b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hM_pos.ne']

private lemma batch_bmaml_clippedGD_master {T B M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam ζ FStar ε b : ℝ}
    {f fHat : Fin M → H → ℝ} (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (hε : 0 < ε) (hb : 0 ≤ b)
    (θ₀ : H) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) (gTask : ℕ → H → Fin M → H)
    (hbias : ∀ t z i, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) z - gTask t z i‖ ≤ b)
    (hT_bound : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      131072 * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
        Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) ≤ (T : ℝ)) :
    let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
    let L₁_sm := smoothConstL1 LHat₂ lam
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let traj := stochasticTraj θ₀ fun k θ s ↦ adaptiveClippedGDStep L₀_sm L₁_sm ε σTilde θ
      (miniBatchGradEst fun b' ↦ gTask k θ (s b'))
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤
      ε + 96 * b := by
  have hM : 0 < M := lt_of_lt_of_le hB hBM
  have i₀ : Fin M := ⟨0, hM⟩
  have hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (lam - LHat₁) (fHat i) := fun i ↦
    (htrain i).isInnerStronglyConvex_of_lt (by linarith [(htrain i₀).nonneg_LHat₁])
  obtain ⟨hF, _⟩ := bmaml_minL0L1_setup hM htrain htest hlam_pos hlam hsim hL₀_sm
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  have hdec : ∀ t θ, _ := fun t θ ↦
    bmaml_batch_grad_decomp hB hBM htrain htest hinner hsim (gTask t θ) θ (hbias t θ)
  have hconv := hF.exists_step_stochastic_adaptiveClippedGD_convergence
    (ρ := withoutReplacementBatchLaw B M) hT hL₀_sm hε (Real.sqrt_nonneg _) hb θ₀ hlow
    (fun t θ k ↦ (hdec t θ).2.1 k)
    (fun t θ ↦
      (memLp_two_iff_integrable_sq_norm
        (f := fun k ↦ (miniBatchGradEst fun b' ↦
          gradient (bmamlTaskObj (f (k b')) (fHat (k b')) lam) θ) -
          gradient (bmamlObj f fHat lam) θ)
        (μ := withoutReplacementBatchLaw B M) AEStronglyMeasurable.of_discrete).mpr
      Integrable.of_finite)
    (fun t θ ↦ (hdec t θ).2.2.1) (fun t θ ↦ (hdec t θ).2.2.2)
    Integrable.of_finite (fun _ _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) hT_bound
  have htraj : (fun (k : ℕ) (θ : H) (s : Fin B → Fin M) ↦ adaptiveClippedGDStep
      (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
      (Real.sqrt (2 * outerTaskVariance M B ζ)) θ
      (gradient (bmamlObj f fHat lam) θ +
        (miniBatchGradEst fun b' ↦
          gTask k θ (s b') - gradient (bmamlTaskObj (f (s b')) (fHat (s b')) lam) θ) +
        (miniBatchGradEst (fun b' ↦
          gradient (bmamlTaskObj (f (s b')) (fHat (s b')) lam) θ) -
          gradient (bmamlObj f fHat lam) θ))) =
      fun k θ s ↦ adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ)) θ
        (miniBatchGradEst fun b' ↦ gTask k θ (s b')) := by
    funext k θ s; rw [(hdec k θ).1 s]
  simpa only [htraj] using hconv

private lemma stochInner_bmaml_clippedGD_master {T B M : ℕ} {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] {μ_alg : Measure Ω_alg} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ LHat₁ LHat₂ lam ζ σ_in FStar ε b : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (hε : 0 < ε) (hb : 0 ≤ b)
    (θ₀ : H) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) (gEst : ℕ → H → Fin M → Ω_alg → H)
    (hgEst_mem : ∀ t z i, MemLp (gEst t z i) 2 μ_alg)
    (hbias : ∀ t z i,
      (∫ s, ‖gEst t z i s - gradient (bmamlTaskObj (f i) (fHat i) lam) z‖ ∂μ_alg) ≤ b)
    (hvar_in : ∀ t z i, (∫ s, ‖gEst t z i s - ∫ u, gEst t z i u ∂μ_alg‖ ^ 2 ∂μ_alg) ≤ σ_in ^ 2)
    (hF_step0 : Integrable (fun p : (Fin B → Fin M) × (Fin B → Ω_alg) ↦
      bmamlObj f fHat lam (adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ₀
        (miniBatchGradEst fun b' ↦ gEst 0 θ₀ (p.1 b') (p.2 b'))))
      ((withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ bmamlObj f fHat lam (stochasticTraj θ₀
      (fun k θ p ↦ adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ
        (miniBatchGradEst fun b' ↦ gEst k θ (p.1 b') (p.2 b'))) t ω))
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient (bmamlObj f fHat lam) (stochasticTraj θ₀
      (fun k θ p ↦ adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ
        (miniBatchGradEst fun b' ↦ gEst k θ (p.1 b') (p.2 b'))) t.1 ω)‖)
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hT_bound : 131072 * ((smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) *
        (bmamlObj f fHat lam θ₀ - FStar) / ε ^ 2 + (smoothConstL1 LHat₂ lam) ^ 2 *
        (bmamlObj f fHat lam θ₀ - FStar) / (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) +
        (bmamlObj f fHat lam θ₀ - FStar) *
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) ^ 2 *
        max ((smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) / ε ^ 4)
          ((smoothConstL1 LHat₂ lam) ^ 4 /
            (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) ^ 3)) ≤ (T : ℝ)) :
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam)
        (stochasticTraj θ₀ (fun k θ p ↦ adaptiveClippedGDStep
          (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
          (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ
          (miniBatchGradEst fun b' ↦ gEst k θ (p.1 b') (p.2 b'))) t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦
          (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)) ≤
      ε + 96 * b := by
  have hM : 0 < M := lt_of_lt_of_le hB hBM
  have i₀ : Fin M := ⟨0, hM⟩
  have hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (lam - LHat₁) (fHat i) := fun i ↦
    (htrain i).isInnerStronglyConvex_of_lt (by linarith [(htrain i₀).nonneg_LHat₁])
  obtain ⟨hF, _⟩ := bmaml_minL0L1_setup hM htrain htest hlam_pos hlam hsim hL₀_sm
  have : IsProbabilityMeasure (withoutReplacementBatchLaw B M) :=
    isProbabilityMeasure_withoutReplacementBatchLaw hBM
  set ρ := (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)
  have hdec : ∀ t θ, _ := fun t θ ↦ bmaml_stochInner_grad_decomp hB hBM htrain htest hinner hsim
    (gEst t θ) θ (hgEst_mem t θ) (hbias t θ) (hvar_in t θ)
  have htraj : (fun (k : ℕ) (θ : H) (p : (Fin B → Fin M) × (Fin B → Ω_alg)) ↦
      adaptiveClippedGDStep (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
      (smoothConstL1 LHat₂ lam) ε
      (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ
      (gradient (bmamlObj f fHat lam) θ +
        (miniBatchGradEst fun b' ↦ (∫ u, gEst k θ (p.1 b') u ∂μ_alg) -
          gradient (bmamlTaskObj (f (p.1 b')) (fHat (p.1 b')) lam) θ) +
        ((miniBatchGradEst fun b' ↦
            gradient (bmamlTaskObj (f (p.1 b')) (fHat (p.1 b')) lam) θ) -
            gradient (bmamlObj f fHat lam) θ +
          miniBatchGradEst fun b' ↦
            gEst k θ (p.1 b') (p.2 b') - ∫ u, gEst k θ (p.1 b') u ∂μ_alg))) =
      fun k θ p ↦ adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ
        (miniBatchGradEst fun b' ↦ gEst k θ (p.1 b') (p.2 b')) := by
    funext k θ p; exact congrArg (adaptiveClippedGDStep _ _ _ _ θ) ((hdec k θ).1 p).symm
  have hconv := hF.exists_step_stochastic_adaptiveClippedGD_convergence
    (ρ := ρ) hT hL₀_sm hε (Real.sqrt_nonneg _) hb θ₀ hlow
    (fun t θ p ↦ (hdec t θ).2.1 p) (fun t θ ↦ (hdec t θ).2.2.1)
    (fun t θ ↦ (hdec t θ).2.2.2.1) (fun t θ ↦ (hdec t θ).2.2.2.2)
    (by
      have h0 : (fun p : (Fin B → Fin M) × (Fin B → Ω_alg) ↦ bmamlObj f fHat lam
          (adaptiveClippedGDStep (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
            (smoothConstL1 LHat₂ lam) ε
            (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ₀
            (gradient (bmamlObj f fHat lam) θ₀ +
              (miniBatchGradEst fun b' ↦ (∫ u, gEst 0 θ₀ (p.1 b') u ∂μ_alg) -
                gradient (bmamlTaskObj (f (p.1 b')) (fHat (p.1 b')) lam) θ₀) +
              ((miniBatchGradEst fun b' ↦
                  gradient (bmamlTaskObj (f (p.1 b')) (fHat (p.1 b')) lam) θ₀) -
                  gradient (bmamlObj f fHat lam) θ₀ +
                miniBatchGradEst fun b' ↦
                  gEst 0 θ₀ (p.1 b') (p.2 b') - ∫ u, gEst 0 θ₀ (p.1 b') u ∂μ_alg)))) =
          fun p ↦ bmamlObj f fHat lam (adaptiveClippedGDStep
            (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
            (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ₀
            (miniBatchGradEst fun b' ↦ gEst 0 θ₀ (p.1 b') (p.2 b'))) := by
        funext p
        exact congrArg (bmamlObj f fHat lam) (congrFun (congrFun (congrFun htraj 0) θ₀) p)
      exact h0 ▸ hF_step0)
    (fun t ht ↦ by simpa only [htraj] using hF_int t ht)
    (fun t ↦ by simpa only [htraj] using hg_int t)
    hT_bound
  simpa only [htraj] using hconv

private lemma forward_bias_of_two_mul {M : ℕ} {L₀ L₁ LHat₁ LHat₂ lam ν δ c_ν : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * Real.sqrt δ)
    (hν : |ν| * L₁ < lam - LHat₁) :
    0 ≤ |lam| * (forwardBiasConst L₀ L₁ LHat₂ (lam - LHat₁) * c_ν + 2 / c_ν) * Real.sqrt δ ∧
      ∀ (i : Fin M) (z φNu φZero : H),
        IsApproxPerturbedSol (f i) (fHat i) lam ν δ z φNu →
        IsApproxPerturbedSol (f i) (fHat i) lam 0 δ z φZero →
        ‖gradient (bmamlTaskObj (f i) (fHat i) lam) z - inexactForwardEst lam ν φNu φZero‖ ≤
          |lam| * (forwardBiasConst L₀ L₁ LHat₂ (lam - LHat₁) * c_ν + 2 / c_ν) *
            Real.sqrt δ := by
  have i₀ : Fin M := ⟨0, hM⟩
  have hlt : LHat₁ < lam := by linarith [(htrain i₀).nonneg_LHat₁]
  have hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (lam - LHat₁) (fHat i) := fun i ↦
    (htrain i).isInnerStronglyConvex_of_lt hlt
  refine ⟨forwardBias_nonneg δ (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
      (htrain i₀).nonneg_LHat₂ (sub_pos.mpr hlt) hc_ν,
    fun i z φNu φZero hNu hZero ↦ inexactForwardEst_total_bias_sqrt_delta (htrain i) (htest i)
      (hinner i) hδ hc_ν hν_eq hν hNu hZero⟩

private lemma symmetric_bias_of_two_mul {M : ℕ} {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam ν δ c_ν : ℝ}
    {f fHat : Fin M → H → ℝ} (hM : 0 < M)
    (htrain : ∀ i : Fin M, TrainHigherRegularity LHat₁ LHat₂ LHat₃ (fHat i))
    (htest : ∀ i : Fin M, TestHigherRegularity L₀ L₁ L₂ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ))
    (hν : |ν| * L₁ < lam - LHat₁) :
    0 ≤ |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ (lam - LHat₁) * c_ν ^ 2 + 1 / c_ν) *
        δ ^ (2 / 3 : ℝ) ∧
      ∀ (i : Fin M) (z φPos φNeg : H),
        IsApproxPerturbedSol (f i) (fHat i) lam ν δ z φPos →
        IsApproxPerturbedSol (f i) (fHat i) lam (-ν) δ z φNeg →
        ‖gradient (bmamlTaskObj (f i) (fHat i) lam) z - inexactSymmetricEst lam ν φPos φNeg‖ ≤
          |lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ (lam - LHat₁) * c_ν ^ 2 + 1 / c_ν) *
            δ ^ (2 / 3 : ℝ) := by
  have i₀ : Fin M := ⟨0, hM⟩
  have hlt : LHat₁ < lam := by linarith [(htrain i₀).nonneg_LHat₁]
  have hinner : ∀ i : Fin M, IsInnerStronglyConvex lam (lam - LHat₁) (fHat i) := fun i ↦
    (htrain i).toTrainRegularity.isInnerStronglyConvex_of_lt hlt
  refine ⟨symmetricBias_nonneg (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁ (htest i₀).nonneg_L₂
      (htrain i₀).nonneg_LHat₂ (htrain i₀).nonneg_LHat₃ (sub_pos.mpr hlt) hδ.le hc_ν,
    fun i z φPos φNeg hPos hNeg ↦ inexactSymmetricEst_total_bias_rpow_two_thirds (htrain i)
      (htest i) (hinner i) hδ hc_ν hν_eq hν hPos hNeg⟩

end Masters

/-! ### Theorem 1: FO-B-MAML Using ClippedGD (`Th1`) -/

section Theorem1ClippedGD
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 1 (`Th1`, Deterministic Forward ClippedGD):** under `TrainRegularity`,
`TestRegularity`, `2 * LHat₁ ≤ lam`, `HasTaskSimilarity`, positive outer smoothness constant
`smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ`, and deterministic inner precision `δ` with
`ν = c_ν * √δ`, Algorithm 1 with `B = M` and `adaptiveClippedGDStep` reaches
`‖∇ F(θ_t)‖ ≤ ε + 32 * b` within `K` outer steps, where `b = O(|lam| * √δ)`. -/
theorem foBmaml_clippedGD_det_forward_convergence {M K : ℕ}
    {L₀ L₁ LHat₁ LHat₂ lam ζ FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hM : 0 < M) (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * Real.sqrt δ)
    (hν : |ν| * L₁ < lam - LHat₁) (hε : 0 < ε) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ)
    {φNu φZero : ℕ → H → Fin M → H} {θ : ℕ → H}
    (hNu : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam ν δ z (φNu t z i))
    (hZero : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam 0 δ z (φZero t z i))
    (hx : ∀ t, θ (t + 1) = adaptiveClippedGDStep
      (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε 0 (θ t)
      (miniBatchGradEst fun i : Fin M ↦ inexactForwardEst lam ν (φNu t (θ t) i) (φZero t (θ t) i)))
    (hK : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      128 * (L₀_sm * (bmamlObj f fHat lam (θ 0) - FStar) / ε ^ 2 +
        L₁_sm ^ 2 * (bmamlObj f fHat lam (θ 0) - FStar) / L₀_sm) < (K : ℝ)) :
    ∃ t < K, ‖gradient (bmamlObj f fHat lam) (θ t)‖ ≤
      ε + 32 * (|lam| * (forwardBiasConst L₀ L₁ LHat₂ (lam - LHat₁) * c_ν + 2 / c_ν) *
        Real.sqrt δ) := by
  obtain ⟨hb, hbias⟩ := forward_bias_of_two_mul hM htrain htest hlam_pos hlam hδ hc_ν hν_eq hν
  exact det_bmaml_clippedGD_master hM htrain htest hlam_pos hlam hsim hL₀_sm hε hb hlow
    (fun t z i ↦ inexactForwardEst lam ν (φNu t z i) (φZero t z i))
    (fun t i ↦ hbias i (θ t) _ _ (hNu t (θ t) i) (hZero t (θ t) i)) hx hK

/-- **Theorem 1 (`Th1`, Deterministic Symmetric ClippedGD):** under `TrainHigherRegularity`,
`TestHigherRegularity`, `2 * LHat₁ ≤ lam`, `HasTaskSimilarity`, positive outer smoothness
constant `smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ`, and deterministic inner precision
`δ` with `ν = c_ν * δ ^ (1 / 3)`, Algorithm 1 with `B = M` and `adaptiveClippedGDStep` reaches
`‖∇ F(θ_t)‖ ≤ ε + 32 * b` within `K` outer steps, where `b = O(|lam| * δ ^ (2 / 3))`. -/
theorem foBmaml_clippedGD_det_symmetric_convergence {M K : ℕ}
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam ζ FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hM : 0 < M) (htrain : ∀ i : Fin M, TrainHigherRegularity LHat₁ LHat₂ LHat₃ (fHat i))
    (htest : ∀ i : Fin M, TestHigherRegularity L₀ L₁ L₂ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ))
    (hν : |ν| * L₁ < lam - LHat₁) (hε : 0 < ε) (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ)
    {φPos φNeg : ℕ → H → Fin M → H} {θ : ℕ → H}
    (hPos : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam ν δ z (φPos t z i))
    (hNeg : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam (-ν) δ z (φNeg t z i))
    (hx : ∀ t, θ (t + 1) = adaptiveClippedGDStep
      (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε 0 (θ t)
      (miniBatchGradEst fun i : Fin M ↦
        inexactSymmetricEst lam ν (φPos t (θ t) i) (φNeg t (θ t) i)))
    (hK : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      128 * (L₀_sm * (bmamlObj f fHat lam (θ 0) - FStar) / ε ^ 2 +
        L₁_sm ^ 2 * (bmamlObj f fHat lam (θ 0) - FStar) / L₀_sm) < (K : ℝ)) :
    ∃ t < K, ‖gradient (bmamlObj f fHat lam) (θ t)‖ ≤
      ε + 32 * (|lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ (lam - LHat₁) * c_ν ^ 2 +
        1 / c_ν) * δ ^ (2 / 3 : ℝ)) := by
  obtain ⟨hb, hbias⟩ := symmetric_bias_of_two_mul hM htrain htest hlam_pos hlam hδ hc_ν hν_eq hν
  exact det_bmaml_clippedGD_master hM (fun i ↦ (htrain i).toTrainRegularity)
    (fun i ↦ (htest i).toTestRegularity) hlam_pos hlam hsim hL₀_sm hε hb hlow
    (fun t z i ↦ inexactSymmetricEst lam ν (φPos t z i) (φNeg t z i))
    (fun t i ↦ hbias i (θ t) _ _ (hPos t (θ t) i) (hNeg t (θ t) i)) hx hK

/-- **Theorem 1 (`Th1`, Stochastic Forward ClippedGD):** with without-replacement mini-batch
sampling `withoutReplacementBatchLaw B M` (`0 < B ≤ M`) and outer noise level
`σ̃ = Real.sqrt (2 * outerTaskVariance M B ζ)`, Algorithm 1 with `adaptiveClippedGDStep` finds an
iterate `t : Fin T` with `𝔼‖∇ F(θ_t)‖ ≤ ε + 96 * b`, where `b = O(|lam| * √δ)`. -/
theorem foBmaml_clippedGD_stochastic_forward_convergence {T B M : ℕ}
    {L₀ L₁ LHat₁ LHat₂ lam ζ FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * Real.sqrt δ)
    (hν : |ν| * L₁ < lam - LHat₁) (hε : 0 < ε) (θ₀ : H)
    (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) {φNu φZero : ℕ → H → Fin M → H}
    (hNu : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam ν δ z (φNu t z i))
    (hZero : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam 0 δ z (φZero t z i))
    (hT_bound : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      131072 * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
        Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) ≤ (T : ℝ)) :
    let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
    let L₁_sm := smoothConstL1 LHat₂ lam
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let traj := stochasticTraj θ₀ fun k θ s ↦ adaptiveClippedGDStep L₀_sm L₁_sm ε σTilde θ
      (foBmamlBatchForwardEst lam ν (φNu k θ) (φZero k θ) s)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤
      ε + 96 * (|lam| * (forwardBiasConst L₀ L₁ LHat₂ (lam - LHat₁) * c_ν + 2 / c_ν) *
        Real.sqrt δ) := by
  obtain ⟨hb, hbias⟩ :=
    forward_bias_of_two_mul (lt_of_lt_of_le hB hBM) htrain htest hlam_pos hlam hδ hc_ν hν_eq hν
  simp only [foBmamlBatchForwardEst_apply]
  exact batch_bmaml_clippedGD_master hT hB hBM htrain htest hlam_pos hlam hsim hL₀_sm hε hb θ₀ hlow
    (fun t z i ↦ inexactForwardEst lam ν (φNu t z i) (φZero t z i))
    (fun t z i ↦ hbias i z _ _ (hNu t z i) (hZero t z i)) hT_bound

/-- **Theorem 1 (`Th1`, Stochastic Symmetric ClippedGD):** with without-replacement mini-batch
sampling `withoutReplacementBatchLaw B M` (`0 < B ≤ M`) and outer noise level
`σ̃ = Real.sqrt (2 * outerTaskVariance M B ζ)`, Algorithm 1 with `adaptiveClippedGDStep` finds an
iterate `t : Fin T` with `𝔼‖∇ F(θ_t)‖ ≤ ε + 96 * b`, where `b = O(|lam| * δ ^ (2 / 3))`. -/
theorem foBmaml_clippedGD_stochastic_symmetric_convergence {T B M : ℕ}
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam ζ FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainHigherRegularity LHat₁ LHat₂ LHat₃ (fHat i))
    (htest : ∀ i : Fin M, TestHigherRegularity L₀ L₁ L₂ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ))
    (hν : |ν| * L₁ < lam - LHat₁) (hε : 0 < ε) (θ₀ : H)
    (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) {φPos φNeg : ℕ → H → Fin M → H}
    (hPos : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam ν δ z (φPos t z i))
    (hNeg : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam (-ν) δ z (φNeg t z i))
    (hT_bound : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      131072 * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
        Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) ≤ (T : ℝ)) :
    let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
    let L₁_sm := smoothConstL1 LHat₂ lam
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let traj := stochasticTraj θ₀ fun k θ s ↦ adaptiveClippedGDStep L₀_sm L₁_sm ε σTilde θ
      (foBmamlBatchSymmetricEst lam ν (φPos k θ) (φNeg k θ) s)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤
      ε + 96 * (|lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ (lam - LHat₁) * c_ν ^ 2 +
        1 / c_ν) * δ ^ (2 / 3 : ℝ)) := by
  obtain ⟨hb, hbias⟩ :=
    symmetric_bias_of_two_mul (lt_of_lt_of_le hB hBM) htrain htest hlam_pos hlam hδ hc_ν hν_eq hν
  simp only [foBmamlBatchSymmetricEst_apply]
  exact batch_bmaml_clippedGD_master hT hB hBM (fun i ↦ (htrain i).toTrainRegularity)
    (fun i ↦ (htest i).toTestRegularity) hlam_pos hlam hsim hL₀_sm hε hb θ₀ hlow
    (fun t z i ↦ inexactSymmetricEst lam ν (φPos t z i) (φNeg t z i))
    (fun t z i ↦ hbias i z _ _ (hPos t z i) (hNeg t z i)) hT_bound

/-- **Non-vanishing-noise specialization of Theorem 1 (`Th1`, Forward):** when `σ̃` dominates
`min ε (L₀_sm / L₁_sm)` (or `ε ≤ σ̃` when `L₁_sm = 0`), the pure `O(Δ σ̃² max(L₀ / ε⁴, L₁⁴ / L₀³))`
iteration bound suffices. -/
theorem foBmaml_clippedGD_stochastic_forward_nonvanishing_noise {T B M : ℕ}
    {L₀ L₁ LHat₁ LHat₂ lam ζ FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * Real.sqrt δ)
    (hν : |ν| * L₁ < lam - LHat₁) (hε : 0 < ε) (θ₀ : H)
    (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) {φNu φZero : ℕ → H → Fin M → H}
    (hNu : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam ν δ z (φNu t z i))
    (hZero : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam 0 δ z (φZero t z i))
    (hnoise : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      L₁_sm = 0 ∧ ε ≤ σTilde ∨ ∃ (_ : 0 < L₁_sm), min ε (L₀_sm / L₁_sm) ≤ σTilde)
    (hT_bound : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      393216 * (Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) ≤ (T : ℝ)) :
    let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
    let L₁_sm := smoothConstL1 LHat₂ lam
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let traj := stochasticTraj θ₀ fun k θ s ↦ adaptiveClippedGDStep L₀_sm L₁_sm ε σTilde θ
      (foBmamlBatchForwardEst lam ν (φNu k θ) (φZero k θ) s)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤
      ε + 96 * (|lam| * (forwardBiasConst L₀ L₁ LHat₂ (lam - LHat₁) * c_ν + 2 / c_ν) *
        Real.sqrt δ) := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hdom := det_le_stoch_of_nonvanishing_noise hL₀_sm
    (smoothConstL1_nonneg (htrain i₀).nonneg_LHat₂ hlam_pos.le) hε
    (sub_nonneg.mpr (hlow θ₀)) hnoise
  exact foBmaml_clippedGD_stochastic_forward_convergence hT hB hBM htrain htest hlam_pos hlam
    hsim hL₀_sm hδ hc_ν hν_eq hν hε θ₀ hlow hNu hZero (by linarith)

/-- **Non-vanishing-noise specialization of Theorem 1 (`Th1`, Symmetric).** -/
theorem foBmaml_clippedGD_stochastic_symmetric_nonvanishing_noise {T B M : ℕ}
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam ζ FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainHigherRegularity LHat₁ LHat₂ LHat₃ (fHat i))
    (htest : ∀ i : Fin M, TestHigherRegularity L₀ L₁ L₂ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ))
    (hν : |ν| * L₁ < lam - LHat₁) (hε : 0 < ε) (θ₀ : H)
    (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) {φPos φNeg : ℕ → H → Fin M → H}
    (hPos : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam ν δ z (φPos t z i))
    (hNeg : ∀ t z i, IsApproxPerturbedSol (f i) (fHat i) lam (-ν) δ z (φNeg t z i))
    (hnoise : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      L₁_sm = 0 ∧ ε ≤ σTilde ∨ ∃ (_ : 0 < L₁_sm), min ε (L₀_sm / L₁_sm) ≤ σTilde)
    (hT_bound : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      393216 * (Δ * σTilde ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) ≤ (T : ℝ)) :
    let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
    let L₁_sm := smoothConstL1 LHat₂ lam
    let σTilde := Real.sqrt (2 * outerTaskVariance M B ζ)
    let traj := stochasticTraj θ₀ fun k θ s ↦ adaptiveClippedGDStep L₀_sm L₁_sm ε σTilde θ
      (foBmamlBatchSymmetricEst lam ν (φPos k θ) (φNeg k θ) s)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ withoutReplacementBatchLaw B M) ≤
      ε + 96 * (|lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ (lam - LHat₁) * c_ν ^ 2 +
        1 / c_ν) * δ ^ (2 / 3 : ℝ)) := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hdom := det_le_stoch_of_nonvanishing_noise hL₀_sm
    (smoothConstL1_nonneg (htrain i₀).nonneg_LHat₂ hlam_pos.le) hε
    (sub_nonneg.mpr (hlow θ₀)) hnoise
  exact foBmaml_clippedGD_stochastic_symmetric_convergence hT hB hBM htrain htest hlam_pos
    hlam hsim hL₀_sm hδ hc_ν hν_eq hν hε θ₀ hlow hPos hNeg (by linarith)

/-- **Theorem 1 (`Th1`, Stochastic-Inner-Solver Forward ClippedGD):** extending
`foBmaml_clippedGD_stochastic_forward_convergence` to randomized inner solvers over an arbitrary
probability space `(Ω_alg, μ_alg)` satisfying `IsStochasticApproxPerturbedSol`
(`𝔼‖φ̃ - φ★‖ ≤ δ`) and inner estimator variance `≤ σ_in²`. -/
theorem foBmaml_clippedGD_stochInner_forward_convergence {T B M : ℕ} {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] {μ_alg : Measure Ω_alg} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ LHat₁ LHat₂ lam ζ σ_in FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainRegularity LHat₁ LHat₂ (fHat i))
    (htest : ∀ i : Fin M, TestRegularity L₀ L₁ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * Real.sqrt δ)
    (hν : |ν| * L₁ < lam - LHat₁) (hε : 0 < ε) (θ₀ : H)
    (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) {φNu φZero : ℕ → H → Fin M → Ω_alg → H}
    (hNu_mem : ∀ t z i, MemLp (φNu t z i) 2 μ_alg)
    (hZero_mem : ∀ t z i, MemLp (φZero t z i) 2 μ_alg)
    (hNu : ∀ t z i, IsStochasticApproxPerturbedSol μ_alg (f i) (fHat i) lam ν δ z (φNu t z i))
    (hZero : ∀ t z i,
      IsStochasticApproxPerturbedSol μ_alg (f i) (fHat i) lam 0 δ z (φZero t z i))
    (hvar_in : ∀ t z i,
      (∫ s, ‖inexactForwardEst lam ν (φNu t z i s) (φZero t z i s) -
        ∫ u, inexactForwardEst lam ν (φNu t z i u) (φZero t z i u) ∂μ_alg‖ ^ 2 ∂μ_alg) ≤
      σ_in ^ 2)
    (hF_step0 : Integrable (fun p : (Fin B → Fin M) × (Fin B → Ω_alg) ↦
      bmamlObj f fHat lam (adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ₀
        (foBmamlStochForwardEst lam ν (φNu 0 θ₀) (φZero 0 θ₀) p)))
      ((withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ bmamlObj f fHat lam (stochasticTraj θ₀
      (fun k θ p ↦ adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ
        (foBmamlStochForwardEst lam ν (φNu k θ) (φZero k θ) p)) t ω))
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient (bmamlObj f fHat lam) (stochasticTraj θ₀
      (fun k θ p ↦ adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ
        (foBmamlStochForwardEst lam ν (φNu k θ) (φZero k θ) p)) t.1 ω)‖)
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hT_bound : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      131072 * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
        Δ * σTot ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) ≤ (T : ℝ)) :
    let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
    let L₁_sm := smoothConstL1 LHat₂ lam
    let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
    let ρ := (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)
    let traj := stochasticTraj θ₀ fun k θ p ↦ adaptiveClippedGDStep L₀_sm L₁_sm ε σTot θ
      (foBmamlStochForwardEst lam ν (φNu k θ) (φZero k θ) p)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 96 * (|lam| * (forwardBiasConst L₀ L₁ LHat₂ (lam - LHat₁) * c_ν + 2 / c_ν) *
        Real.sqrt δ) := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hlt : LHat₁ < lam := by linarith [(htrain i₀).nonneg_LHat₁]
  have hb := forwardBias_nonneg δ (lam := lam) (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
    (htrain i₀).nonneg_LHat₂ (sub_pos.mpr hlt) hc_ν
  have hgEst_mem : ∀ t z i,
      MemLp (fun s ↦ inexactForwardEst lam ν (φNu t z i s) (φZero t z i s)) 2 μ_alg :=
    fun t z i ↦ by
    have hfun : (fun s ↦ inexactForwardEst lam ν (φNu t z i s) (φZero t z i s)) =
        (-lam) • (ν⁻¹ • (φNu t z i - φZero t z i)) := funext fun s ↦ by
      simp [inexactForwardEst_apply]
    rw [hfun]
    exact (((hNu_mem t z i).sub (hZero_mem t z i)).const_smul ν⁻¹).const_smul (-lam)
  simp only [foBmamlStochForwardEst_apply]
  exact stochInner_bmaml_clippedGD_master hT hB hBM htrain htest hlam_pos hlam hsim hL₀_sm hε hb
    θ₀ hlow (fun t z i s ↦ inexactForwardEst lam ν (φNu t z i s) (φZero t z i s)) hgEst_mem
    (fun t z i ↦ by
      simp_rw [norm_sub_rev (inexactForwardEst lam ν _ _)]
      exact integral_inexactForwardEst_total_bias_sqrt_delta (htrain i) (htest i)
        ((htrain i).isInnerStronglyConvex_of_lt hlt) hδ hc_ν hν_eq hν
        (hNu_mem t z i).aestronglyMeasurable (hZero_mem t z i).aestronglyMeasurable
        (hNu t z i) (hZero t z i))
    hvar_in (by simpa only [foBmamlStochForwardEst_apply] using hF_step0)
    (by simpa only [foBmamlStochForwardEst_apply] using hF_int)
    (by simpa only [foBmamlStochForwardEst_apply] using hg_int) hT_bound

/-- **Theorem 1 (`Th1`, Stochastic-Inner-Solver Symmetric ClippedGD):** randomized-inner-solver
version over an arbitrary probability space `(Ω_alg, μ_alg)` for the symmetric estimator
satisfying `IsStochasticApproxPerturbedSol` at `±ν`. -/
theorem foBmaml_clippedGD_stochInner_symmetric_convergence {T B M : ℕ} {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] {μ_alg : Measure Ω_alg} [IsProbabilityMeasure μ_alg]
    {L₀ L₁ L₂ LHat₁ LHat₂ LHat₃ lam ζ σ_in FStar ε ν δ c_ν : ℝ} {f fHat : Fin M → H → ℝ}
    (hT : 0 < T) (hB : 0 < B) (hBM : B ≤ M)
    (htrain : ∀ i : Fin M, TrainHigherRegularity LHat₁ LHat₂ LHat₃ (fHat i))
    (htest : ∀ i : Fin M, TestHigherRegularity L₀ L₁ L₂ (f i)) (hlam_pos : 0 < lam)
    (hlam : 2 * LHat₁ ≤ lam) (hsim : HasTaskSimilarity f fHat lam ζ)
    (hL₀_sm : 0 < smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ)
    (hδ : 0 < δ) (hc_ν : 0 < c_ν) (hν_eq : ν = c_ν * δ ^ (1 / 3 : ℝ))
    (hν : |ν| * L₁ < lam - LHat₁) (hε : 0 < ε) (θ₀ : H)
    (hlow : ∀ θ, FStar ≤ bmamlObj f fHat lam θ) {φPos φNeg : ℕ → H → Fin M → Ω_alg → H}
    (hPos_mem : ∀ t z i, MemLp (φPos t z i) 2 μ_alg)
    (hNeg_mem : ∀ t z i, MemLp (φNeg t z i) 2 μ_alg)
    (hPos : ∀ t z i, IsStochasticApproxPerturbedSol μ_alg (f i) (fHat i) lam ν δ z (φPos t z i))
    (hNeg : ∀ t z i,
      IsStochasticApproxPerturbedSol μ_alg (f i) (fHat i) lam (-ν) δ z (φNeg t z i))
    (hvar_in : ∀ t z i,
      (∫ s, ‖inexactSymmetricEst lam ν (φPos t z i s) (φNeg t z i s) -
        ∫ u, inexactSymmetricEst lam ν (φPos t z i u) (φNeg t z i u) ∂μ_alg‖ ^ 2 ∂μ_alg) ≤
      σ_in ^ 2)
    (hF_step0 : Integrable (fun p : (Fin B → Fin M) × (Fin B → Ω_alg) ↦
      bmamlObj f fHat lam (adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ₀
        (foBmamlStochSymmetricEst lam ν (φPos 0 θ₀) (φNeg 0 θ₀) p)))
      ((withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hF_int : ∀ t ≤ T, Integrable (fun ω ↦ bmamlObj f fHat lam (stochasticTraj θ₀
      (fun k θ p ↦ adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ
        (foBmamlStochSymmetricEst lam ν (φPos k θ) (φNeg k θ) p)) t ω))
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hg_int : ∀ t : Fin T, Integrable (fun ω ↦ ‖gradient (bmamlObj f fHat lam) (stochasticTraj θ₀
      (fun k θ p ↦ adaptiveClippedGDStep
        (smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ) (smoothConstL1 LHat₂ lam) ε
        (Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))) θ
        (foBmamlStochSymmetricEst lam ν (φPos k θ) (φNeg k θ) p)) t.1 ω)‖)
      (Measure.pi fun _ : Fin T ↦
        (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)))
    (hT_bound : let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
      let L₁_sm := smoothConstL1 LHat₂ lam
      let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
      let Δ := bmamlObj f fHat lam θ₀ - FStar
      131072 * (L₀_sm * Δ / ε ^ 2 + L₁_sm ^ 2 * Δ / L₀_sm +
        Δ * σTot ^ 2 * max (L₀_sm / ε ^ 4) (L₁_sm ^ 4 / L₀_sm ^ 3)) ≤ (T : ℝ)) :
    let L₀_sm := smoothConstL0 L₁ + smoothConstL1 LHat₂ lam * ζ
    let L₁_sm := smoothConstL1 LHat₂ lam
    let σTot := Real.sqrt (2 * outerTaskVariance M B ζ + σ_in ^ 2 / (B : ℝ))
    let ρ := (withoutReplacementBatchLaw B M).prod (Measure.pi fun _ : Fin B ↦ μ_alg)
    let traj := stochasticTraj θ₀ fun k θ p ↦ adaptiveClippedGDStep L₀_sm L₁_sm ε σTot θ
      (foBmamlStochSymmetricEst lam ν (φPos k θ) (φNeg k θ) p)
    ∃ t : Fin T, ∫ ω, ‖gradient (bmamlObj f fHat lam) (traj t.1 ω)‖
        ∂(Measure.pi fun _ : Fin T ↦ ρ) ≤
      ε + 96 * (|lam| * (symmetricBiasConst L₀ L₁ L₂ LHat₂ LHat₃ (lam - LHat₁) * c_ν ^ 2 +
        1 / c_ν) * δ ^ (2 / 3 : ℝ)) := by
  have i₀ : Fin M := ⟨0, lt_of_lt_of_le hB hBM⟩
  have hlt : LHat₁ < lam := by linarith [(htrain i₀).nonneg_LHat₁]
  have hb := symmetricBias_nonneg (lam := lam) (htest i₀).nonneg_L₀ (htest i₀).nonneg_L₁
    (htest i₀).nonneg_L₂ (htrain i₀).nonneg_LHat₂ (htrain i₀).nonneg_LHat₃
    (sub_pos.mpr hlt) hδ.le hc_ν
  have hgEst_mem : ∀ t z i,
      MemLp (fun s ↦ inexactSymmetricEst lam ν (φPos t z i s) (φNeg t z i s)) 2 μ_alg :=
    fun t z i ↦ by
    have hfun : (fun s ↦ inexactSymmetricEst lam ν (φPos t z i s) (φNeg t z i s)) =
        (-lam) • ((2 * ν)⁻¹ • (φPos t z i - φNeg t z i)) := funext fun s ↦ by
      simp [inexactSymmetricEst_apply]
    rw [hfun]
    exact (((hPos_mem t z i).sub (hNeg_mem t z i)).const_smul (2 * ν)⁻¹).const_smul (-lam)
  simp only [foBmamlStochSymmetricEst_apply]
  exact stochInner_bmaml_clippedGD_master hT hB hBM (fun i ↦ (htrain i).toTrainRegularity)
    (fun i ↦ (htest i).toTestRegularity) hlam_pos hlam hsim hL₀_sm hε hb θ₀ hlow
    (fun t z i s ↦ inexactSymmetricEst lam ν (φPos t z i s) (φNeg t z i s)) hgEst_mem
    (fun t z i ↦ by
      simp_rw [norm_sub_rev (inexactSymmetricEst lam ν _ _)]
      exact integral_inexactSymmetricEst_total_bias_rpow_two_thirds (htrain i) (htest i)
        ((htrain i).toTrainRegularity.isInnerStronglyConvex_of_lt hlt) hδ hc_ν hν_eq hν
        (hPos_mem t z i).aestronglyMeasurable (hNeg_mem t z i).aestronglyMeasurable
        (hPos t z i) (hNeg t z i))
    hvar_in (by simpa only [foBmamlStochSymmetricEst_apply] using hF_step0)
    (by simpa only [foBmamlStochSymmetricEst_apply] using hF_int)
    (by simpa only [foBmamlStochSymmetricEst_apply] using hg_int) hT_bound

end Theorem1ClippedGD

end Papers.arxiv_2409_03682
