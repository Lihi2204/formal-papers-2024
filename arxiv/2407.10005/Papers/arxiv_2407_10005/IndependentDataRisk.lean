module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.IndependentDataLaw
public import Papers.arxiv_2407_10005.GaussianMoments

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Population Risk for Independent Gaussian Linear Data

Derives the signal/noise decomposition `\eqref{loss expanded}` and the whitened exact trace
formula `\eqref{loss}` for `pgdRisk` under independent Gaussian linear data
`IsIndependentLinearData`.

## Main declarations

* `Papers.arxiv_2407_10005.pgdRisk_independent_expanded`:
  expansion `\eqref{loss expanded}` into signal, demonstration-noise, and query-noise terms.
* `Papers.arxiv_2407_10005.pgdRisk_independent_eq`:
  exact trace formula `\eqref{loss}` via covariance whitening.

## Source correspondence

* `sec/main.tex`: `\eqref{data ind}`, lines 8–12.
* `app/proof_iid.tex`: `\eqref{loss expanded}`, `\eqref{loss}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_10005

/-! ### Whitening and exact population risk expansion (`\eqref{loss expanded}`, `\eqref{loss}`) -/

section LossExpansion

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

private lemma continuous_euclid_ofLp {d : ℕ} :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp) :=
  PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ

private lemma measurePreserving_prodAssoc {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving MeasurableEquiv.prodAssoc ((μ.prod ν).prod τ) (μ.prod (ν.prod τ)) :=
  ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν :=
  (⟨hmp.measurable.aemeasurable, hmp.map_eq⟩ : HasLaw f ν μ).integral_comp hg

private def stdDataLaw (n d : ℕ) (σ : ℝ) :
    Measure ((Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ)) :=
  (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))))

private instance instIsProbabilityMeasure_stdDataLaw (n d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (stdDataLaw n d σ) := by
  unfold stdDataLaw
  have (_ : Fin (n + 1)) :
      IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  infer_instance

private def whitenMap {d : ℕ} (n : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) →
    (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) :=
  Prod.map (fun Xs i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) (Xs i))
    (Prod.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx))
      (Prod.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sβ)) id))

private lemma measurable_whitenMap (n : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (whitenMap n Sx Sβ) :=
  (measurable_pi_iff.mpr fun i ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx)).continuous.measurable.comp
      (measurable_pi_apply i)).prodMap
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx)).continuous.measurable.prodMap
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sβ)).continuous.measurable.prodMap measurable_id))

private lemma map_whitenMap_stdDataLaw (n : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    (stdDataLaw n d σ).map (whitenMap n Sx Sβ) = indepDataLaw n d Sx Sβ σ := by
  unfold stdDataLaw whitenMap
  rw [indepDataLaw_def]
  have h1 : (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun Xs i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) (Xs i)) =
      Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx := by
    rw [Measure.pi_map_pi fun _ ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx)).continuous.measurable.aemeasurable]
    simp_rw [← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
  have hx : (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx)) = multivariateGaussian 0 Sx :=
    (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt Sx).symm
  have hβ : (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sβ)) = multivariateGaussian 0 Sβ :=
    (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt Sβ).symm
  have (_ : Fin (n + 1)) :
      IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have hm_pi : Measurable (fun (Xs : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) (Xs i)) :=
    measurable_pi_iff.mpr fun i ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx)).continuous.measurable.comp
        (measurable_pi_apply i)
  have hmx : Measurable (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx)).continuous.measurable
  have hmβ : Measurable (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sβ)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sβ)).continuous.measurable
  calc (stdDataLaw n d σ).map (whitenMap n Sx Sβ)
      = ((Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).map
          (fun Xs i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) (Xs i))).prod
          (((stdGaussian (EuclideanSpace ℝ (Fin d))).map
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx))).prod
            (((stdGaussian (EuclideanSpace ℝ (Fin d))).map
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sβ))).prod
              ((Measure.pi fun _ : Fin (n + 1) ↦
                gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map id))) := by
        unfold stdDataLaw whitenMap
        rw [← Measure.map_prod_map _ _ hm_pi (hmx.prodMap (hmβ.prodMap measurable_id)),
          ← Measure.map_prod_map _ _ hmx (hmβ.prodMap measurable_id),
          ← Measure.map_prod_map _ _ hmβ measurable_id]
    _ = _ := by rw [h1, hx, hβ, Measure.map_id]

private lemma cfcSqrt_transpose (S : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma cfcSqrt_mul_cfcSqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * CFC.sqrt S = S :=
  CFC.sqrt_mul_sqrt_self S hS.nonneg

private lemma indepFun_xiQuery_of_isIndependentLinearData
    {P : Measure Ω} {Sx Sβ : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    IndepFun ξ_query (fun ω ↦ (X ω, x ω, ξ ω)) P := by
  have := h.isProbabilityMeasure
  let μX := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx
  let μx := multivariateGaussian 0 Sx
  let μβ := multivariateGaussian 0 Sβ
  let μ₀ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have : IsProbabilityMeasure μ₀ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have : ∀ _ : Fin (n + 1), IsProbabilityMeasure μ₀ := fun _ ↦ inferInstance
  have : ∀ _ : Fin n, IsProbabilityMeasure μ₀ := fun _ ↦ inferInstance
  let μξn := Measure.pi fun _ : Fin n ↦ μ₀
  let μξ := Measure.pi fun _ : Fin (n + 1) ↦ μ₀
  have h0 : HasLaw (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
      WithLp.toLp 2 (β ω), noiseCoord (ξ ω) (ξ_query ω)))
      (μX.prod (μx.prod (μβ.prod μξ))) P := by
    simpa only [indepDataLaw_def] using (isIndependentLinearData_def ..).mp h
  have h1 : HasLaw (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
      noiseCoord (ξ ω) (ξ_query ω))) (μX.prod (μx.prod μξ)) P :=
    ((MeasurePreserving.id μX).prod ((MeasurePreserving.id μx).prod
      (measurePreserving_snd (μ := μβ) (ν := μξ)))).fun_comp_hasLaw h0
  have hpi : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ)
      (Fin.last n)) μξ (μ₀.prod μξn) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀) (Fin.last n)
  have h2 : HasLaw (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
      (ξ_query ω, ξ ω))) (μX.prod (μx.prod (μ₀.prod μξn))) P := by
    have ht := ((MeasurePreserving.id μX).prod
      ((MeasurePreserving.id μx).prod hpi)).fun_comp_hasLaw h1
    refine ht.congr ?_
    filter_upwards with ω
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp [noiseCoord_last]
    · ext i; simp [noiseCoord_def]
  have h3 := ((MeasurePreserving.id μX).prod
    (measurePreserving_prodAssoc μx μ₀ μξn).symm).fun_comp_hasLaw h2
  have h4 := ((MeasurePreserving.id μX).prod
    ((Measure.measurePreserving_swap (μ := μx) (ν := μ₀)).prod
      (MeasurePreserving.id μξn))).fun_comp_hasLaw h3
  have h5 := ((MeasurePreserving.id μX).prod
    (measurePreserving_prodAssoc μ₀ μx μξn)).fun_comp_hasLaw h4
  have h6 := (measurePreserving_prodAssoc μX μ₀ (μx.prod μξn)).symm.fun_comp_hasLaw h5
  have h7 := ((Measure.measurePreserving_swap (μ := μX) (ν := μ₀)).prod
    (MeasurePreserving.id (μx.prod μξn))).fun_comp_hasLaw h6
  have h8 := (measurePreserving_prodAssoc μ₀ μX (μx.prod μξn)).fun_comp_hasLaw h7
  have hlaw : HasLaw (fun ω ↦ (ξ_query ω,
      ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω), ξ ω)))
      (μ₀.prod (μX.prod (μx.prod μξn))) P :=
    h8.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hlaw_rest : HasLaw (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)),
      WithLp.toLp 2 (x ω), ξ ω)) (μX.prod (μx.prod μξn)) P :=
    (measurePreserving_snd (μ := μ₀) (ν := μX.prod (μx.prod μξn))).fun_comp_hasLaw hlaw
  have hind_raw := (indepFun_iff_hasLaw_prodMk_prod h.hasLaw_ξ_query hlaw_rest).mpr hlaw
  let f : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × (Fin n → ℝ) →
      Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin n → ℝ) :=
    fun q ↦ (Matrix.of fun i k ↦ (q.1 i).ofLp k, q.2.1.ofLp, q.2.2)
  have hf : Measurable f :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
      (measurable_pi_apply k).comp (continuous_euclid_ofLp.measurable.comp
        ((measurable_pi_apply i).comp measurable_fst))).prodMk
      ((continuous_euclid_ofLp.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  exact hind_raw.comp measurable_id hf

/-- Expansion of `pgdRisk` into signal, demonstration-noise, and query-noise variance terms for
independent Gaussian linear data. -/
theorem pgdRisk_independent_expanded
    {P : Measure Ω} {Sx Sβ : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdRisk P X x β ξ ξ_query W =
      (∫ ω, (x ω ⬝ᵥ β ω - x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P) +
        (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P) + σ ^ 2 := by
  have := h.isProbabilityMeasure
  have h_data := hasZeroOddDataMoments_of_isIndependentLinearData h
  have h_noise := hasIndependentZeroOddNoise_of_isIndependentLinearData h
  have ht := integrable_pgdRisk_terms h_data.1 h_noise W
  let sig : Ω → ℝ := fun ω ↦ x ω ⬝ᵥ β ω - x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)
  let noi : Ω → ℝ := fun ω ↦ ξ_query ω - x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)
  have h1 : ∀ ω, (linearQueryLabel (x ω) (β ω) (ξ_query ω) -
      pgdPred W (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 =
      ((sig ω) ^ 2 + (noi ω) ^ 2) + 2 * (sig ω * noi ω) := fun ω ↦ by
    rw [linearQueryLabel_def, pgdPred_def, linearDemoLabels_def, Matrix.mulVec_add, dotProduct_add]
    simp only [Matrix.mulVec_mulVec, sig, noi]
    ring
  have hξq_sq : ∫ ω, (ξ_query ω) ^ 2 ∂P = σ ^ 2 := by
    change ∫ ω, ((fun u : ℝ ↦ u ^ 2) ∘ ξ_query) ω ∂P = σ ^ 2
    rw [h.hasLaw_ξ_query.integral_comp (f := fun u : ℝ ↦ u ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable]
    simpa [← pow_mul] using
      integral_pow_two_mul_gaussianReal_zero (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 1
  have hξq_mean : ∫ ω, ξ_query ω ∂P = 0 := by
    change ∫ ω, (id ∘ ξ_query) ω ∂P = 0
    rw [h.hasLaw_ξ_query.integral_comp (f := id) measurable_id.aestronglyMeasurable]
    simp
  have hcross_noi : ∫ ω, ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ∂P = 0 := by
    let f : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin n → ℝ) → ℝ :=
      fun q ↦ q.2.1 ⬝ᵥ (W * q.1ᵀ).mulVec q.2.2
    have hf : Measurable f := by
      simp only [f, dotProduct, Matrix.mulVec]
      refine Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).mul
          (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      have h_entry : Measurable (fun q : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin n → ℝ) ↦
          (W * q.1ᵀ) k i) := by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_const.mul ((measurable_pi_apply l).comp
            ((measurable_pi_apply i).comp measurable_fst))
      exact h_entry.mul ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have hind_term : IndepFun ξ_query (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) P :=
      (indepFun_xiQuery_of_isIndependentLinearData h).comp measurable_id hf
    have hint_t : Integrable (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) P := by
      have hm_rhs : AEStronglyMeasurable (fun ω ↦ x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) P :=
        (hf.comp_aemeasurable (h.aemeasurable_components.1.prodMk
          (h.aemeasurable_components.2.1.prodMk
            h.aemeasurable_components.2.2.2.1))).aestronglyMeasurable
      exact (memLp_two_iff_integrable_sq hm_rhs |>.mpr ht.2.2.2.2.2.2.1).integrable one_le_two
    have hint_ξq : Integrable ξ_query P :=
      (memLp_two_iff_integrable_sq h.hasLaw_ξ_query.aemeasurable.aestronglyMeasurable |>.mpr
        ht.2.2.2.2.2.2.2.1).integrable one_le_two
    rw [hind_term.integral_fun_mul_eq_mul_integral
        hint_ξq.aestronglyMeasurable hint_t.aestronglyMeasurable,
      hξq_mean, zero_mul]
  have hnoi_sq : ∫ ω, (noi ω) ^ 2 ∂P =
      (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P) + σ ^ 2 := by
    have hn : ∀ ω, (noi ω) ^ 2 = ((ξ_query ω) ^ 2 +
        (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) -
        2 * (ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) := fun ω ↦ by
      dsimp [noi]; ring
    simp_rw [hn]
    have hsum_int : Integrable (fun ω ↦ (ξ_query ω) ^ 2 +
        (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) P :=
      ht.2.2.2.2.2.2.2.1.add ht.2.2.2.2.2.2.1
    rw [integral_sub hsum_int ht.2.2.2.2.2.2.2.2.1,
      integral_add ht.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.1, hξq_sq,
      integral_const_mul, hcross_noi, mul_zero, sub_zero, add_comm]
  rw [pgdRisk_def]
  simp_rw [h1]
  have hsig_noi_int : Integrable (fun ω ↦ (sig ω) ^ 2 + (noi ω) ^ 2) P := ht.1.add ht.2.1
  rw [integral_add hsig_noi_int ht.2.2.1, integral_add ht.1 ht.2.1,
    integral_const_mul, ht.2.2.2.2.2.2.2.2.2, mul_zero, add_zero, hnoi_sq, add_assoc]

private lemma integrable_quad_vecMulVec_stdGaussian (v : Fin d → ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp ⬝ᵥ v) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp ⬝ᵥ v) ^ 2) =
      fun u ↦ u.ofLp ⬝ᵥ (Matrix.vecMulVec v v).mulVec u.ofLp := by
    ext u
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact integrable_quad_stdGaussian (Matrix.vecMulVec v v)

private lemma integral_quad_vecMulVec_stdGaussian (v : Fin d → ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d), (u.ofLp ⬝ᵥ v) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = v ⬝ᵥ v := by
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp ⬝ᵥ v) ^ 2) =
      fun u ↦ u.ofLp ⬝ᵥ (Matrix.vecMulVec v v).mulVec u.ofLp := by
    ext u
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_quad_stdGaussian]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec, dotProduct]

private lemma integral_gram_trace_stdGaussian (S : Matrix (Fin d) (Fin d) ℝ) :
    (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
      (S * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace
      ∂Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (n : ℝ) * S.trace := by
  let μX := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  have hint_ij (l : Fin n) (i j : Fin d) :
      Integrable (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦ X_bar l i * X_bar l j) μX :=
    (measurePreserving_eval (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      l).integrable_comp_of_integrable (g := fun u : EuclideanSpace ℝ (Fin d) ↦ u i * u j)
      (integrable_mul_stdGaussian i j)
  have hexp (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
      (S * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace =
        ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin n, S i j * (X_bar l j * X_bar l i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      sampleMatrix_apply, Finset.mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun l _ ↦ (hint_ij l j i).const_mul (S i j)]
  have hrow (i : Fin d) :
      (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
        ∑ j : Fin d, ∑ l : Fin n, S i j * (X_bar l j * X_bar l i) ∂μX) =
      (n : ℝ) * S i i := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
      (hint_ij l j i).const_mul (S i j)]
    have hcol (j : Fin d) :
        (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
          ∑ l : Fin n, S i j * (X_bar l j * X_bar l i) ∂μX) =
        (n : ℝ) * (S i j * (1 : Matrix (Fin d) (Fin d) ℝ) j i) := by
      rw [integral_finsetSum _ fun l _ ↦ (hint_ij l j i).const_mul (S i j)]
      have hl (l : Fin n) :
          (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d), S i j * (X_bar l j * X_bar l i) ∂μX) =
            S i j * (1 : Matrix (Fin d) (Fin d) ℝ) j i := by
        rw [integral_const_mul]
        have heval : (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
            X_bar l j * X_bar l i ∂μX) =
            ∫ u : EuclideanSpace ℝ (Fin d), u j * u i
              ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
          integral_comp_mp (measurePreserving_eval
            (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) l)
            (integrable_mul_stdGaussian j i).aestronglyMeasurable
        rw [heval, integral_mul_stdGaussian]
      simp_rw [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hcol, Matrix.one_apply]
    simp [mul_comm]
  simp_rw [hrow, ← Finset.mul_sum]
  rfl

private lemma integral_signal_sq_stdDataLaw {Sx Sβ : Matrix (Fin d) (Fin d) ℝ}
    (_hSx : Sx.PosSemidef) (hSβ : Sβ.PosSemidef) (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    (∫ q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ),
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) q.2.1).ofLp ⬝ᵥ
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sβ) q.2.2.1).ofLp) -
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) q.2.1).ofLp ⬝ᵥ
          (W * (Matrix.of fun (i : Fin n) (k : Fin d) ↦
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) (q.1 i)).ofLp k)ᵀ *
            Matrix.of fun (i : Fin n) (k : Fin d) ↦
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) (q.1 i)).ofLp k).mulVec
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sβ) q.2.2.1).ofLp)) ^ 2
      ∂stdDataLaw n d σ) =
      (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace -
        2 * (n : ℝ) * (CFC.sqrt Sx * Sβ * CFC.sqrt Sx *
          (CFC.sqrt Sx * W * CFC.sqrt Sx)).trace +
        (n : ℝ) * (n + 1 : ℝ) * (CFC.sqrt Sx * Sβ * CFC.sqrt Sx *
          ((CFC.sqrt Sx * W * CFC.sqrt Sx)ᵀ * (CFC.sqrt Sx * W * CFC.sqrt Sx))).trace +
        (n : ℝ) * (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace *
          ((CFC.sqrt Sx * W * CFC.sqrt Sx) * (CFC.sqrt Sx * W * CFC.sqrt Sx)ᵀ).trace := by
  let Rx := CFC.sqrt Sx
  let Rβ := CFC.sqrt Sβ
  let S := Rx * Sβ * Rx
  let W_bar := Rx * W * Rx
  let μX := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let μx := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μβ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μ₀ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have : IsProbabilityMeasure μ₀ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have : ∀ _ : Fin (n + 1), IsProbabilityMeasure μ₀ := fun _ ↦ inferInstance
  let μξ := Measure.pi fun _ : Fin (n + 1) ↦ μ₀
  have : IsProbabilityMeasure μξ := inferInstance
  have : IsProbabilityMeasure μx := inferInstance
  have : IsProbabilityMeasure μβ := inferInstance
  have hRxT : Rxᵀ = Rx := cfcSqrt_transpose Sx
  have hRβT : Rβᵀ = Rβ := cfcSqrt_transpose Sβ
  have hRβ2 : Rβ * Rβ = Sβ := cfcSqrt_mul_cfcSqrt hSβ
  have hS_symm : S.IsSymm := by
    rw [Matrix.IsSymm]
    dsimp only [S]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hRxT, hSβ.isHermitian.isSymm.eq,
      Matrix.mul_assoc]
  have hX_mat (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
      (Matrix.of fun (i : Fin n) (k : Fin d) ↦
          (Matrix.toEuclideanCLM (𝕜 := ℝ) Rx (X_bar i)).ofLp k) =
        sampleMatrix X_bar * Rx := by
    ext i k
    simp only [Matrix.of_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, sampleMatrix_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hk : Rx k l = Rx l k := congrFun (congrFun hRxT l) k
    rw [hk, mul_comm]
  have hpt (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) (x_bar β_bar : EuclideanSpace ℝ (Fin d)) :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) Rx x_bar).ofLp ⬝ᵥ
          (Matrix.toEuclideanCLM (𝕜 := ℝ) Rβ β_bar).ofLp -
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Rx x_bar).ofLp ⬝ᵥ
          (W * (Matrix.of fun (i : Fin n) (k : Fin d) ↦
              (Matrix.toEuclideanCLM (𝕜 := ℝ) Rx (X_bar i)).ofLp k)ᵀ *
            Matrix.of fun (i : Fin n) (k : Fin d) ↦
              (Matrix.toEuclideanCLM (𝕜 := ℝ) Rx (X_bar i)).ofLp k).mulVec
            (Matrix.toEuclideanCLM (𝕜 := ℝ) Rβ β_bar).ofLp) ^ 2 =
      (x_bar.ofLp ⬝ᵥ ((1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) *
        (Rx * Rβ)).mulVec β_bar.ofLp) ^ 2 := by
    rw [hX_mat X_bar]
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    have hx_dot : ∀ v : Fin d → ℝ, (Rx.mulVec x_bar.ofLp) ⬝ᵥ v = x_bar.ofLp ⬝ᵥ Rx.mulVec v :=
      fun v ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRxT]
    have hL : x_bar.ofLp ⬝ᵥ Rx.mulVec (Rβ.mulVec β_bar.ofLp) =
        x_bar.ofLp ⬝ᵥ (Rx * Rβ).mulVec β_bar.ofLp := by rw [Matrix.mulVec_mulVec]
    have hR : x_bar.ofLp ⬝ᵥ Rx.mulVec ((W * (sampleMatrix X_bar * Rx)ᵀ *
          (sampleMatrix X_bar * Rx)).mulVec (Rβ.mulVec β_bar.ofLp)) =
        x_bar.ofLp ⬝ᵥ (W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar) *
          (Rx * Rβ)).mulVec β_bar.ofLp := by
      simp only [Matrix.mulVec_mulVec, Matrix.transpose_mul, hRxT, W_bar, Matrix.mul_assoc]
    rw [hx_dot, hx_dot, hL, hR, ← dotProduct_sub, ← Matrix.sub_mulVec]
    simp only [Matrix.sub_mul, Matrix.one_mul]
  let f : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (q.2.1.ofLp ⬝ᵥ ((1 - W_bar * ((sampleMatrix q.1)ᵀ * sampleMatrix q.1)) *
      (Rx * Rβ)).mulVec q.2.2.ofLp) ^ 2
  have hf_meas : Measurable f := by
    have h_entry (a b : Fin d) : Measurable (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (((1 : Matrix (Fin d) (Fin d) ℝ) -
          W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * (Rx * Rβ)) a b) := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
        sampleMatrix_apply]
      refine Finset.measurable_sum Finset.univ fun c _ ↦
        (measurable_const.sub (Finset.measurable_sum Finset.univ fun e _ ↦
          measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
            ((EuclideanSpace.proj e).continuous.measurable.comp (measurable_pi_apply l)).mul
              ((EuclideanSpace.proj c).continuous.measurable.comp (measurable_pi_apply l))))).mul
          measurable_const
    refine (Finset.measurable_sum Finset.univ fun a _ ↦
      ((EuclideanSpace.proj a).continuous.measurable.comp (measurable_fst.comp measurable_snd)).mul
        (Finset.measurable_sum Finset.univ fun b _ ↦ (h_entry a b).comp measurable_fst |>.mul
          ((EuclideanSpace.proj b).continuous.measurable.comp
            (measurable_snd.comp measurable_snd)))).pow_const 2
  have hf_nonneg : ∀ q, 0 ≤ f q := fun _ ↦ sq_nonneg _
  have hinner_x (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) (β_bar : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun x_bar : EuclideanSpace ℝ (Fin d) ↦ f (X_bar, x_bar, β_bar)) μx ∧
      (∫ x_bar : EuclideanSpace ℝ (Fin d), f (X_bar, x_bar, β_bar) ∂μx) =
        β_bar.ofLp ⬝ᵥ (((1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * (Rx * Rβ))ᵀ *
          ((1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * (Rx * Rβ))).mulVec
            β_bar.ofLp := by
    let A := (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * (Rx * Rβ)
    refine ⟨integrable_quad_vecMulVec_stdGaussian (A.mulVec β_bar.ofLp), ?_⟩
    rw [integral_quad_vecMulVec_stdGaussian (A.mulVec β_bar.ofLp),
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hinner_β (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f (X_bar, q.1, q.2)) (μx.prod μβ) ∧
      (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        f (X_bar, q.1, q.2) ∂(μx.prod μβ)) =
      ((1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * S *
        (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar))ᵀ).trace := by
    let A := (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * (Rx * Rβ)
    have hint_β : Integrable (fun β_bar : EuclideanSpace ℝ (Fin d) ↦
        ∫ x_bar, f (X_bar, x_bar, β_bar) ∂μx) μβ := by
      simp_rw [(hinner_x X_bar _).2]
      exact integrable_quad_stdGaussian (Aᵀ * A)
    have hint_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f (X_bar, q.2, q.1)) (μβ.prod μx) :=
      (integrable_prod_iff (hf_meas.comp (measurable_const.prodMk
        (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable).mpr
        ⟨Filter.Eventually.of_forall fun β_bar ↦ (hinner_x X_bar β_bar).1, by
          simpa [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)] using hint_β⟩
    have hint_swap : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f (X_bar, q.1, q.2)) (μx.prod μβ) := by
      simpa [Function.comp_def] using hint_prod.swap
    refine ⟨hint_swap, ?_⟩
    rw [integral_prod_symm (fun q ↦ f (X_bar, q.1, q.2)) hint_swap]
    simp_rw [(hinner_x X_bar _).2]
    rw [integral_quad_stdGaussian (Aᵀ * A), Matrix.trace_mul_comm Aᵀ A]
    have hmid : (Rx * Rβ) * (Rβ * Rx) = Rx * Sβ * Rx := by
      rw [Matrix.mul_assoc Rx, ← Matrix.mul_assoc Rβ, hRβ2, Matrix.mul_assoc]
    have hAA : A * Aᵀ = (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * S *
        (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar))ᵀ := by
      dsimp only [A, S]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hRxT, hRβT]
      calc (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * (Rx * Rβ) *
            (Rβ * Rx * (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar))ᵀ)
          = (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * ((Rx * Rβ) * (Rβ * Rx)) *
              (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar))ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hmid]
    rw [hAA]
  have htrace_exp (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
      ((1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * S *
        (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar))ᵀ).trace =
      S.trace - 2 * (S * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace +
        (W_barᵀ * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar * S *
          (sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace := by
    let G := (sampleMatrix X_bar)ᵀ * sampleMatrix X_bar
    have hGT : Gᵀ = G := by simp [G, Matrix.transpose_mul]
    have hT : (1 - W_bar * G)ᵀ = 1 - G * W_barᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hGT]
    have hprod : (1 - W_bar * G) * S * (1 - G * W_barᵀ) =
        S - W_bar * G * S - S * G * W_barᵀ + W_bar * G * S * G * W_barᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have htr1 : (W_bar * G * S).trace = (S * W_bar * G).trace := by
      rw [Matrix.trace_mul_comm (W_bar * G) S, ← Matrix.mul_assoc]
    have htr2 : (S * G * W_barᵀ).trace = (S * W_bar * G).trace := by
      calc (S * G * W_barᵀ).trace
          = ((S * G * W_barᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (W_bar * (G * S)).trace := by
            rw [Matrix.transpose_mul (S * G) W_barᵀ, Matrix.transpose_transpose,
              Matrix.transpose_mul S G, hGT, hS_symm.eq]
        _ = (G * S * W_bar).trace := Matrix.trace_mul_comm W_bar (G * S)
        _ = (G * (S * W_bar)).trace := by rw [Matrix.mul_assoc]
        _ = (S * W_bar * G).trace := Matrix.trace_mul_comm G (S * W_bar)
    have htr3 : (W_bar * G * S * G * W_barᵀ).trace =
        (W_barᵀ * W_bar * (G * S * G)).trace := by
      rw [Matrix.trace_mul_comm (W_bar * G * S * G) W_barᵀ]
      simp only [Matrix.mul_assoc]
    rw [hT, hprod, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr1, htr2, htr3]
    simp only [G, Matrix.mul_assoc]
    ring
  have hint_X_trace : Integrable (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) * S *
        (1 - W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar))ᵀ).trace) μX := by
    simp_rw [htrace_exp]
    have h1 : Integrable (fun _ : Fin n → EuclideanSpace ℝ (Fin d) ↦ S.trace) μX :=
      integrable_const _
    have h2 : Integrable (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
        2 * (S * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace) μX := by
      have hexp (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
          (S * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace =
            ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin n, (S * W_bar) i j * (X_bar l j * X_bar l i) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          sampleMatrix_apply, Finset.mul_sum]
      simp_rw [hexp]
      refine (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun l _ ↦
          ((measurePreserving_eval (fun _ : Fin n ↦ μx) l).integrable_comp_of_integrable
            (g := fun u : EuclideanSpace ℝ (Fin d) ↦ u j * u i)
            (integrable_mul_stdGaussian j i)).const_mul _).const_mul 2
    have h3 : Integrable (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (W_barᵀ * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar * S *
          (sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace) μX := by
      have hexp (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
          (W_barᵀ * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar * S *
            (sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace =
            ∑ i : Fin d, ∑ j : Fin d, (W_barᵀ * W_bar) i j *
              ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar * S *
                (sampleMatrix X_bar)ᵀ * sampleMatrix X_bar) j i := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      simp_rw [hexp]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_gram_mul_cov_mul_gram_apply S j i).const_mul _
    exact (h1.sub h2).add h3
  have hint_full : Integrable f (μX.prod (μx.prod μβ)) := by
    refine (integrable_prod_iff hf_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun X_bar ↦ (hinner_β X_bar).1, ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _), (hinner_β _).2] using hint_X_trace
  have houter : (∫ q, f q ∂(μX.prod (μx.prod μβ))) =
      S.trace - 2 * (n : ℝ) * (S * W_bar).trace +
        (n : ℝ) * (n + 1 : ℝ) * (S * (W_barᵀ * W_bar)).trace +
        (n : ℝ) * S.trace * (W_bar * W_barᵀ).trace := by
    rw [integral_prod _ hint_full]
    simp_rw [(hinner_β _).2, htrace_exp]
    have h1 : Integrable (fun _ : Fin n → EuclideanSpace ℝ (Fin d) ↦ S.trace) μX :=
      integrable_const _
    have h2 : Integrable (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
        2 * (S * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace) μX := by
      have hexp (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
          (S * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace =
            ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin n, (S * W_bar) i j * (X_bar l j * X_bar l i) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          sampleMatrix_apply, Finset.mul_sum]
      simp_rw [hexp]
      refine (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun l _ ↦
          ((measurePreserving_eval (fun _ : Fin n ↦ μx) l).integrable_comp_of_integrable
            (g := fun u : EuclideanSpace ℝ (Fin d) ↦ u j * u i)
            (integrable_mul_stdGaussian j i)).const_mul _).const_mul 2
    have h3 : Integrable (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (W_barᵀ * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar * S *
          (sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace) μX := by
      have hexp (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
          (W_barᵀ * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar * S *
            (sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace =
            ∑ i : Fin d, ∑ j : Fin d, (W_barᵀ * W_bar) i j *
              ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar * S *
                (sampleMatrix X_bar)ᵀ * sampleMatrix X_bar) j i := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      simp_rw [hexp]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_gram_mul_cov_mul_gram_apply S j i).const_mul _
    rw [integral_add
        (f := fun X_bar ↦ S.trace -
          2 * (S * W_bar * ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)).trace) (h1.sub h2) h3,
      integral_sub (f := fun _ ↦ S.trace) h1 h2, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_gram_trace_stdGaussian (S * W_bar),
      integral_trace_mul_gram_mul_cov_mul_gram hS_symm W_bar]
    ring
  have hdrop :
      (∫ q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ), f (q.1, q.2.1, q.2.2.1)
        ∂stdDataLaw n d σ) = ∫ q, f q ∂(μX.prod (μx.prod μβ)) := by
    have hmp := (MeasurePreserving.id μX).prod ((MeasurePreserving.id μx).prod
      (measurePreserving_fst (μ := μβ) (ν := μξ)))
    rw [← show stdDataLaw n d σ = μX.prod (μx.prod (μβ.prod μξ)) from rfl] at hmp
    exact integral_comp_mp hmp hf_meas.aestronglyMeasurable
  calc (∫ q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ), _ ∂stdDataLaw n d σ)
      = ∫ q, f (q.1, q.2.1, q.2.2.1) ∂stdDataLaw n d σ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ hpt q.1 q.2.1 q.2.2.1)
    _ = _ := hdrop.trans houter

private lemma integral_noise_sq_stdDataLaw {Sx : Matrix (Fin d) (Fin d) ℝ}
    (_hSx : Sx.PosSemidef) (W : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    (∫ q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ),
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) q.2.1).ofLp ⬝ᵥ
        (W * (Matrix.of fun (i : Fin n) (k : Fin d) ↦
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sx) (q.1 i)).ofLp k)ᵀ).mulVec
          (fun i : Fin n ↦ q.2.2.2 i.castSucc)) ^ 2
      ∂stdDataLaw n d σ) =
      (n : ℝ) * σ ^ 2 * ((CFC.sqrt Sx * W * CFC.sqrt Sx) *
        (CFC.sqrt Sx * W * CFC.sqrt Sx)ᵀ).trace := by
  let Rx := CFC.sqrt Sx
  let W_bar := Rx * W * Rx
  let μX := Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let μx := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μβ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μ₀ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have : IsProbabilityMeasure μ₀ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have : ∀ _ : Fin (n + 1), IsProbabilityMeasure μ₀ := fun _ ↦ inferInstance
  let μξ := Measure.pi fun _ : Fin (n + 1) ↦ μ₀
  have : IsProbabilityMeasure μξ := inferInstance
  have : IsProbabilityMeasure μx := inferInstance
  have : IsProbabilityMeasure μβ := inferInstance
  have hRxT : Rxᵀ = Rx := cfcSqrt_transpose Sx
  have hX_mat (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
      (Matrix.of fun (i : Fin n) (k : Fin d) ↦
          (Matrix.toEuclideanCLM (𝕜 := ℝ) Rx (X_bar i)).ofLp k) =
        sampleMatrix X_bar * Rx := by
    ext i k
    simp only [Matrix.of_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, sampleMatrix_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hk : Rx k l = Rx l k := congrFun (congrFun hRxT l) k
    rw [hk, mul_comm]
  have hpt (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) (x_bar : EuclideanSpace ℝ (Fin d))
      (η : Fin (n + 1) → ℝ) :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) Rx x_bar).ofLp ⬝ᵥ
        (W * (Matrix.of fun (i : Fin n) (k : Fin d) ↦
          (Matrix.toEuclideanCLM (𝕜 := ℝ) Rx (X_bar i)).ofLp k)ᵀ).mulVec
          (fun i : Fin n ↦ η i.castSucc)) ^ 2 =
      (x_bar.ofLp ⬝ᵥ (W_bar * (sampleMatrix X_bar)ᵀ).mulVec
        (fun i : Fin n ↦ η i.castSucc)) ^ 2 := by
    rw [hX_mat X_bar]
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    have hx_dot : ∀ v : Fin d → ℝ, (Rx.mulVec x_bar.ofLp) ⬝ᵥ v = x_bar.ofLp ⬝ᵥ Rx.mulVec v :=
      fun v ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRxT]
    have hR : x_bar.ofLp ⬝ᵥ Rx.mulVec ((W * (sampleMatrix X_bar * Rx)ᵀ).mulVec
        (fun i : Fin n ↦ η i.castSucc)) =
        x_bar.ofLp ⬝ᵥ (W_bar * (sampleMatrix X_bar)ᵀ).mulVec (fun i : Fin n ↦ η i.castSucc) := by
      simp only [Matrix.mulVec_mulVec, Matrix.transpose_mul, hRxT, W_bar, Matrix.mul_assoc]
    rw [hx_dot, hR]
  let g : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      (Fin (n + 1) → ℝ) → ℝ := fun q ↦
    (q.2.1.ofLp ⬝ᵥ (W_bar * (sampleMatrix q.1)ᵀ).mulVec (fun i : Fin n ↦ q.2.2 i.castSucc)) ^ 2
  have hg_nn : ∀ X_bar x_bar η, 0 ≤ g (X_bar, x_bar, η) := fun _ _ _ ↦ sq_nonneg _
  have hg_meas : Measurable g := by
    have heq : g = fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        (Fin (n + 1) → ℝ) ↦
        (∑ a : Fin d, q.2.1.ofLp a * ∑ l : Fin n,
          (∑ b : Fin d, W_bar a b * (q.1 l).ofLp b) * q.2.2 l.castSucc) ^ 2 := rfl
    rw [heq]
    refine (Finset.measurable_sum Finset.univ fun a _ ↦ ?_).pow_const 2
    refine ((EuclideanSpace.proj a).continuous.measurable.comp
      (measurable_fst.comp measurable_snd)).mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
    exact (Finset.measurable_sum Finset.univ fun b _ ↦ measurable_const.mul
      ((EuclideanSpace.proj b).continuous.measurable.comp
        ((measurable_pi_apply l).comp measurable_fst))).mul
      ((measurable_pi_apply l.castSucc).comp (measurable_snd.comp measurable_snd))
  have hdrop :
      (∫ q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ), g (q.1, q.2.1, q.2.2.2)
        ∂stdDataLaw n d σ) = ∫ q, g q ∂(μX.prod (μx.prod μξ)) := by
    have hmp := (MeasurePreserving.id μX).prod ((MeasurePreserving.id μx).prod
      (measurePreserving_snd (μ := μβ) (ν := μξ)))
    rw [← show stdDataLaw n d σ = μX.prod (μx.prod (μβ.prod μξ)) from rfl] at hmp
    exact integral_comp_mp hmp hg_meas.aestronglyMeasurable
  have hinner_x (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) (η : Fin (n + 1) → ℝ) :
      Integrable (fun x_bar : EuclideanSpace ℝ (Fin d) ↦ g (X_bar, x_bar, η)) μx ∧
      (∫ x_bar : EuclideanSpace ℝ (Fin d), g (X_bar, x_bar, η) ∂μx) =
        ∑ l₁ : Fin n, ∑ l₂ : Fin n, (η l₁.castSucc * η l₂.castSucc) *
          ((X_bar l₁).ofLp ⬝ᵥ (W_barᵀ * W_bar).mulVec (X_bar l₂).ofLp) := by
    let u := (W_bar * (sampleMatrix X_bar)ᵀ).mulVec (fun i : Fin n ↦ η i.castSucc)
    refine ⟨integrable_quad_vecMulVec_stdGaussian u, ?_⟩
    rw [integral_quad_vecMulVec_stdGaussian u]
    have hu_eq : u = ∑ l : Fin n, η l.castSucc • W_bar.mulVec (X_bar l).ofLp := by
      ext a
      simp only [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        sampleMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hw (a b : Fin d → ℝ) :
        W_bar.mulVec a ⬝ᵥ W_bar.mulVec b = a ⬝ᵥ (W_barᵀ * W_bar).mulVec b := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
    rw [hu_eq, sum_dotProduct]
    simp_rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hw]
    ring
  have hint_η (l₁ l₂ : Fin n) :
      Integrable (fun η : Fin (n + 1) → ℝ ↦ η l₁.castSucc * η l₂.castSucc) μξ ∧
      (∫ η : Fin (n + 1) → ℝ, η l₁.castSucc * η l₂.castSucc ∂μξ) =
        if l₁ = l₂ then σ ^ 2 else 0 := by
    by_cases h12 : l₁ = l₂
    · subst h12
      have hm := measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ₀) l₁.castSucc
      have hi1 : Integrable (fun u : ℝ ↦ u ^ 2) μ₀ := (memLp_id_gaussianReal 2).integrable_sq
      refine ⟨?_, ?_⟩
      · have heq : (fun η : Fin (n + 1) → ℝ ↦ η l₁.castSucc * η l₁.castSucc) =
            (fun u : ℝ ↦ u ^ 2) ∘ Function.eval l₁.castSucc := funext fun η ↦ (sq _).symm
        rw [heq]
        exact hm.integrable_comp_of_integrable hi1
      · simp_rw [← sq]
        rw [integral_comp_mp hm hi1.aestronglyMeasurable]
        simp only [ite_true]
        simpa [μ₀, ← pow_mul] using
          integral_pow_two_mul_gaussianReal_zero (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 1
    · have hc : l₁.castSucc ≠ l₂.castSucc := fun hc ↦ h12 (Fin.castSucc_injective _ hc)
      let f_η : Fin (n + 1) → ℝ → ℝ := fun r u ↦
        if r = l₁.castSucc then u else if r = l₂.castSucc then u else 1
      have hf_prod (η : Fin (n + 1) → ℝ) :
          (∏ r : Fin (n + 1), f_η r (η r)) = η l₁.castSucc * η l₂.castSucc := by
        have hsp (r : Fin (n + 1)) : f_η r (η r) =
            (if r = l₁.castSucc then η l₁.castSucc else 1) *
              (if r = l₂.castSucc then η l₂.castSucc else 1) := by
          dsimp [f_η]
          by_cases h1 : r = l₁.castSucc
          · subst h1; simp [hc]
          · by_cases h2 : r = l₂.castSucc
            · subst h2; simp [h1]
            · simp [h1, h2]
        simp_rw [hsp, Finset.prod_mul_distrib]
        simp
      have hi_id : Integrable (id : ℝ → ℝ) μ₀ := (memLp_id_gaussianReal 1).integrable le_rfl
      have hi_f (r : Fin (n + 1)) : Integrable (f_η r) μ₀ := by
        dsimp [f_η]
        split_ifs
        · exact hi_id
        · exact hi_id
        · exact integrable_const 1
      simp_rw [← hf_prod]
      refine ⟨Integrable.fintype_prod hi_f, ?_⟩
      rw [integral_fintype_prod_eq_prod]
      simp only [h12, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ l₁.castSucc) ?_
      simp [f_η, μ₀, integral_id_gaussianReal]
  have hinner_xξ (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦
        g (X_bar, q.1, q.2)) (μx.prod μξ) ∧
      (∫ q : EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ),
        g (X_bar, q.1, q.2) ∂(μx.prod μξ)) =
        σ ^ 2 * ∑ l : Fin n, (X_bar l).ofLp ⬝ᵥ (W_barᵀ * W_bar).mulVec (X_bar l).ofLp := by
    have hint_ξ : Integrable (fun η : Fin (n + 1) → ℝ ↦
        ∫ x_bar, g (X_bar, x_bar, η) ∂μx) μξ := by
      simp_rw [(hinner_x X_bar _).2]
      exact integrable_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦
        (hint_η l₁ l₂).1.mul_const _
    have hint_prod : Integrable (fun q : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        g (X_bar, q.2, q.1)) (μξ.prod μx) :=
      (integrable_prod_iff (hg_meas.comp (measurable_const.prodMk
        (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable).mpr
        ⟨Filter.Eventually.of_forall fun η ↦ (hinner_x X_bar η).1, by
          simpa [Real.norm_eq_abs, abs_of_nonneg (hg_nn _ _ _)] using hint_ξ⟩
    have hint_swap : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦
        g (X_bar, q.1, q.2)) (μx.prod μξ) := by
      simpa [Function.comp_def] using hint_prod.swap
    refine ⟨hint_swap, ?_⟩
    rw [integral_prod_symm (fun q ↦ g (X_bar, q.1, q.2)) hint_swap]
    simp_rw [(hinner_x X_bar _).2]
    rw [integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦
      (hint_η l₁ l₂).1.mul_const _]
    have hsum : ∑ l₁ : Fin n, ∫ η : Fin (n + 1) → ℝ,
        ∑ l₂ : Fin n, (η l₁.castSucc * η l₂.castSucc) *
          ((X_bar l₁).ofLp ⬝ᵥ (W_barᵀ * W_bar).mulVec (X_bar l₂).ofLp) ∂μξ =
        ∑ l : Fin n, σ ^ 2 * ((X_bar l).ofLp ⬝ᵥ (W_barᵀ * W_bar).mulVec (X_bar l).ofLp) := by
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [integral_finsetSum _ fun l₂ _ ↦ (hint_η l₁ l₂).1.mul_const _]
      simp_rw [integral_mul_const, (hint_η l₁ _).2]
      rw [Finset.sum_eq_single l₁ (fun l₂ _ hne ↦ by simp [hne.symm])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp
    rw [hsum, Finset.mul_sum]
  have hint_X_l (l : Fin n) :
      Integrable (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (X_bar l).ofLp ⬝ᵥ (W_barᵀ * W_bar).mulVec (X_bar l).ofLp) μX := by
    simpa [Function.comp_def] using
      (measurePreserving_eval (fun _ : Fin n ↦ μx) l).integrable_comp_of_integrable
        (integrable_quad_stdGaussian (W_barᵀ * W_bar))
  have hint_X : Integrable (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
      σ ^ 2 * ∑ l : Fin n, (X_bar l).ofLp ⬝ᵥ (W_barᵀ * W_bar).mulVec (X_bar l).ofLp) μX :=
    (integrable_finsetSum _ fun l _ ↦ hint_X_l l).const_mul _
  have hint_full : Integrable g (μX.prod (μx.prod μξ)) :=
    (integrable_prod_iff hg_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun X_bar ↦ (hinner_xξ X_bar).1, by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hg_nn _ _ _), (hinner_xξ _).2] using hint_X⟩
  have houter : (∫ q, g q ∂(μX.prod (μx.prod μξ))) = (n : ℝ) * σ ^ 2 * (W_bar * W_barᵀ).trace := by
    rw [integral_prod _ hint_full]
    simp_rw [(hinner_xξ _).2]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hint_X_l l]
    have hl (l : Fin n) : (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
        (X_bar l).ofLp ⬝ᵥ (W_barᵀ * W_bar).mulVec (X_bar l).ofLp ∂μX) = (W_bar * W_barᵀ).trace := by
      rw [integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ μx) l)
          (integrable_quad_stdGaussian (W_barᵀ * W_bar)).aestronglyMeasurable,
        integral_quad_stdGaussian, Matrix.trace_mul_comm]
    simp_rw [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc (∫ q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ), _ ∂stdDataLaw n d σ)
      = ∫ q, g (q.1, q.2.1, q.2.2.2) ∂stdDataLaw n d σ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ hpt q.1 q.2.1 q.2.2.2)
    _ = _ := hdrop.trans houter

/-- Exact population risk formula for independent Gaussian linear data:
with $\Sigma = \Sigma_x^{1/2} \Sigma_\beta \Sigma_x^{1/2}$, $M = \mathrm{tr}(\Sigma) + \sigma^2$,
and $\overline{W} = \Sigma_x^{1/2} W \Sigma_x^{1/2}$,
$$\mathcal{L}_{\mathrm{gd}}(W) = M - 2n\,\mathrm{tr}(\Sigma \overline{W})
+ n(n+1)\,\mathrm{tr}(\Sigma \overline{W}^\top \overline{W})
+ n M\,\mathrm{tr}(\overline{W}\overline{W}^\top).$$ -/
theorem pgdRisk_independent_eq
    {P : Measure Ω} {Sx Sβ : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hSx : Sx.PosSemidef) (hSβ : Sβ.PosSemidef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let M := S.trace + σ ^ 2
    let W_bar := CFC.sqrt Sx * W * CFC.sqrt Sx
    pgdRisk P X x β ξ ξ_query W =
      M - 2 * (n : ℝ) * (S * W_bar).trace +
        (n : ℝ) * (n + 1 : ℝ) * (S * (W_barᵀ * W_bar)).trace +
        (n : ℝ) * M * (W_bar * W_barᵀ).trace := by
  dsimp only
  let Φ : Ω → (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) :=
    fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
      WithLp.toLp 2 (β ω), noiseCoord (ξ ω) (ξ_query ω))
  have hΦ := (isIndependentLinearData_def ..).mp h
  let f_sig : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) → ℝ := fun q ↦
    (q.2.1.ofLp ⬝ᵥ q.2.2.1.ofLp -
      q.2.1.ofLp ⬝ᵥ (W * (Matrix.of fun i k ↦ (q.1 i).ofLp k)ᵀ *
        Matrix.of fun i k ↦ (q.1 i).ofLp k).mulVec q.2.2.1.ofLp) ^ 2
  let f_noi : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) → ℝ := fun q ↦
    (q.2.1.ofLp ⬝ᵥ (W * (Matrix.of fun i k ↦ (q.1 i).ofLp k)ᵀ).mulVec
      (fun i ↦ q.2.2.2 i.castSucc)) ^ 2
  have hf_sig_meas : Measurable f_sig := by
    have hmX : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦
        Matrix.of fun i k ↦ (q.1 i).ofLp k) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
        (measurable_pi_apply k).comp
          (continuous_euclid_ofLp.measurable.comp ((measurable_pi_apply i).comp measurable_fst))
    have hmx : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦ q.2.1.ofLp) :=
      continuous_euclid_ofLp.measurable.comp (measurable_fst.comp measurable_snd)
    have hmβ : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦ q.2.2.1.ofLp) :=
      continuous_euclid_ofLp.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    refine ((Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp hmx).mul ((measurable_pi_apply k).comp hmβ)).sub
      (Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pi_apply k).comp hmx).mul
        (Finset.measurable_sum Finset.univ fun m _ ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
          (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
            ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hmX))).mul
            ((measurable_pi_apply m).comp ((measurable_pi_apply i).comp hmX))).mul
          ((measurable_pi_apply m).comp hmβ)))).pow_const 2
  have hf_noi_meas : Measurable f_noi := by
    have hmX : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦
        Matrix.of fun i k ↦ (q.1 i).ofLp k) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
        (measurable_pi_apply k).comp
          (continuous_euclid_ofLp.measurable.comp ((measurable_pi_apply i).comp measurable_fst))
    have hmx : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦ q.2.1.ofLp) :=
      continuous_euclid_ofLp.measurable.comp (measurable_fst.comp measurable_snd)
    have hmξ : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦
        fun i : Fin n ↦ q.2.2.2 i.castSucc) :=
      measurable_pi_iff.mpr fun i : Fin n ↦ (measurable_pi_apply i.castSucc).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
    refine (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp hmx).mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
          ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hmX))).mul
          ((measurable_pi_apply i).comp hmξ))).pow_const 2
  have hsig_eq :
      (∫ ω, (x ω ⬝ᵥ β ω - x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P) =
        ∫ q, f_sig (whitenMap n Sx Sβ q) ∂stdDataLaw n d σ := by
    have heq : (fun ω ↦ (x ω ⬝ᵥ β ω - x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2) =
        f_sig ∘ Φ := by
      ext ω; rfl
    rw [heq, hΦ.integral_comp hf_sig_meas.aestronglyMeasurable, ← map_whitenMap_stdDataLaw,
      integral_map (measurable_whitenMap n Sx Sβ).aemeasurable
        hf_sig_meas.aestronglyMeasurable]
  have hnoi_eq :
      (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P) =
        ∫ q, f_noi (whitenMap n Sx Sβ q) ∂stdDataLaw n d σ := by
    have heq : (fun ω ↦ (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) = f_noi ∘ Φ := by
      ext ω
      simp only [Function.comp_apply, f_noi, Φ, noiseCoord_castSucc]
      rfl
    rw [heq, hΦ.integral_comp hf_noi_meas.aestronglyMeasurable, ← map_whitenMap_stdDataLaw,
      integral_map (measurable_whitenMap n Sx Sβ).aemeasurable
        hf_noi_meas.aestronglyMeasurable]
  rw [pgdRisk_independent_expanded h W, hsig_eq, hnoi_eq]
  dsimp only [f_sig, f_noi, whitenMap, Prod.map, id]
  rw [integral_signal_sq_stdDataLaw hSx hSβ W σ, integral_noise_sq_stdDataLaw hSx W σ]
  ring

end LossExpansion

end Papers.arxiv_2407_10005
