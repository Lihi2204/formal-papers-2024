module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.ExponentialRatioAndSymmetry
public import Papers.arxiv_2402_05708.MatchedPairsConsistency

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Exponential Matched Pairs: Consistency, Orthogonality, and Non-Symmetric Rates

This module formalizes matched-pairs consistency, local `m`-orthogonality `ψ^* ⊥_m Λ`, failure of
global `m`-orthogonality, and the Remark 2.1 non-symmetric exponential rates `(γ θ, γ)` comparison
from §1.1 and §2.1 of Heather Battey and Nancy Reid's paper *"On the role of parametrization in
models with a misspecified nuisance component"* (`arXiv:2402.05708`), under standard Lean axioms.

## Main declarations

- `exExpMP_propConsistencyPairs`, `expectedScorePsi_expGammaFitted_eq_zero`,
  `isLocalMOrthogonalPsi_expGammaFitted`, `expectedScorePsi_expGammaFitted_eq_zero_iff`,
  `expGammaFitted_scoreLimit_consistent`, `isMOrthogonalAt_expGammaFitted_iff`,
  `not_isGlobalMOrthogonal_expGammaFitted`, `not_concaveOn_expGammaFittedLogLik_pointwise`,
  `not_strictConcaveOn_expGammaFittedLogLik_pointwise`, `not_strictConcaveOn_expGammaFittedLogLik`:
  matched-pairs consistency, unconditional score characterization without concavity assumptions,
  failure of global `m`-orthogonality away from `ψStar`, and non-concavity of `expGammaFittedLogLik`
  both pointwise and in expectation.
- `expNonsymFittedDensity`, `expNonsymLogLik2`, `expNonsymUnitMeanLogLik`,
  `expNonsymFittedDensity_eq_sym`, `expNonsymLogLik2_scoreLimit_consistent`, `unifPosRate23`,
  `expectedScorePsi_expNonsymUnitMean_pos`, `expNonsymUnitMean_scoreLimit_inconsistent`:
  reparametrization consistency for free two-parameter gamma mixing versus inconsistency under
  unit-mean `Gamma(κ, κ)` mixing when the random-effects distribution is misspecified.

## Source correspondence

- `main.tex:183-185`, `822`: `isLocalMOrthogonalPsi_expGammaFitted`,
  `isMOrthogonalAt_expGammaFitted_iff`, `not_isGlobalMOrthogonal_expGammaFitted`.
- `main.tex:450-456` (`\label{exExpMP}`, Remark 2.1): `exExpMP_propConsistencyPairs`,
  `expectedScorePsi_expGammaFitted_eq_zero_iff`, `expGammaFitted_scoreLimit_consistent`,
  `not_concaveOn_expGammaFittedLogLik_pointwise`, `not_strictConcaveOn_expGammaFittedLogLik`,
  `expNonsymFittedDensity_eq_sym`, `expNonsymLogLik2_scoreLimit_consistent`,
  `expectedScorePsi_expNonsymUnitMean_pos`, `expNonsymUnitMean_scoreLimit_inconsistent`.

## Source notes

1. In `main.tex:184` (Remark 1.3), parameter `m`-orthogonality in the fitted gamma-mixture model is
   described as global in `(ψ, λ)`, whereas the proof in `main.tex:822` establishes local
   `m`-orthogonality at `ψ^*` globally across `λ ∈ Λ`. We prove both `ψ^* ⊥_m Λ` and
   `¬ IsMOrthogonalAt` whenever `ψ > 0` and `ψ ≠ ψ^*` (including under a correctly specified gamma
   mixing law); see `not_isGlobalMOrthogonal_expGammaFitted`.
2. In `main.tex:450-452`, consistency of `ψ_hat` in the gamma-mixture model
   `eqFitted` is deduced by invoking Proposition 2.1 (`propConsistencyPairs`), whose hypothesis
   assumes strict concavity of the log-likelihood. However, `expGammaFittedLogLik` is neither
   pointwise concave nor strictly concave in expectation for any true random-effects measure
   (`not_concaveOn_expGammaFittedLogLik_pointwise`, `not_strictConcaveOn_expGammaFittedLogLik`).
   Consistency (`exExpMP_propConsistencyPairs`) holds unconditionally without concavity because the
   expected `ψ`-score vanishes if and only if `ψ = ψ^*`.
3. In `main.tex:454-456` (Remark 2.1), non-symmetric rates `(γ_i θ, γ_i)` are contrasted with the
   symmetric model of `main.tex:148`. When both gamma parameters `(κ, ρ) ∈ (0, ∞)²` vary freely,
   `(ψ, ρ') = (√θ, ρ / √θ)` reparametrizes the family and every score limit still satisfies
   `θ₀ = θ^*` (`expNonsymLogLik2_scoreLimit_consistent`), whereas under the constrained unit-mean
   `Gamma(κ, κ)` random-effects specification (`ρ = κ`), misspecification makes the score biased at
   `θ^*` for all `κ > 0` (`expNonsymUnitMean_scoreLimit_inconsistent`).
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

public section

/-! ### Matched-pairs consistency and `m`-orthogonality (`main.tex:183-185`, `450-452`, `822`) -/

section MatchedPairsConsistencyAndOrthogonality

private lemma exponentialPDFReal_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  change gammaPDFReal 1 r x = r * Real.exp (-(r * x))
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx]; simp [Real.Gamma_one]

private lemma exponentialPDFReal_of_neg {r x : ℝ} (hx : x < 0) : exponentialPDFReal r x = 0 :=
  ite_eq_right_iff.mpr fun h0 ↦ (not_le.mpr hx h0).elim

private lemma exponentialPDFReal_eq_ite (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  by_cases hx : 0 ≤ x
  · rw [exponentialPDFReal_of_nonneg hx, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
  · rw [exponentialPDFReal_of_neg (not_le.mp hx), ite_eq_right_iff.mpr fun h ↦ (hx h).elim]

private lemma measurable_exponentialPDFReal_uncurry :
    Measurable (fun q : ℝ × ℝ ↦ exponentialPDFReal q.1 q.2) := by
  rw [show (fun q : ℝ × ℝ ↦ exponentialPDFReal q.1 q.2) = fun q ↦
      if 0 ≤ q.2 then q.1 * Real.exp (-(q.1 * q.2)) else 0 from
    funext fun q ↦ exponentialPDFReal_eq_ite q.1 q.2]
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
    (measurable_fst.mul (Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg))
    measurable_const

private lemma exponentialPDFReal_le_inv {r x : ℝ} (hx : 0 < x) : exponentialPDFReal r x ≤ x⁻¹ := by
  rw [exponentialPDFReal_of_nonneg hx.le, ← one_div, le_div_iff₀ hx]
  calc r * Real.exp (-(r * x)) * x = (r * x) * Real.exp (-(r * x)) := by ring
    _ ≤ Real.exp (r * x) * Real.exp (-(r * x)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (r * x)]) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma expMeasure_one_prod_map_div {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) :
    ((expMeasure 1).prod (expMeasure 1)).map (fun u : ℝ × ℝ ↦ (u.1 / r₁, u.2 / r₀)) =
      (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (exponentialPDFReal r₁ p.1 * exponentialPDFReal r₀ p.2)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hp : ∀ r, exponentialPDF r = fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := fun r ↦ by
    ext x; rw [exponentialPDF_eq, exponentialPDFReal_eq_ite]
  rw [show (fun u : ℝ × ℝ ↦ (u.1 / r₁, u.2 / r₀)) = Prod.map (r₁⁻¹ * ·) (r₀⁻¹ * ·) by
      ext u <;> simp [div_eq_inv_mul],
    ← Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _),
    TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hr₁),
    TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hr₀),
    one_div, inv_inv, one_div, inv_inv, TauCeti.Probability.expMeasure_eq_withDensity r₁,
    TauCeti.Probability.expMeasure_eq_withDensity r₀, hp r₁, hp r₀,
    prod_withDensity (measurable_exponentialPDFReal r₁).ennreal_ofReal
      (measurable_exponentialPDFReal r₀).ennreal_ofReal]
  exact withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; rw [← ENNReal.ofReal_mul (exponentialPDFReal_nonneg hr₁ p.1)])

private lemma withDensity_integral_expProd_eq_map {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {r₁ r₀ : α → ℝ}
    (hr₁_m : Measurable r₁) (hr₀_m : Measurable r₀) (hr₁ : ∀ ω, 0 < r₁ ω) (hr₀ : ∀ ω, 0 < r₀ ω) :
    (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (∫ ω, exponentialPDFReal (r₁ ω) p.1 * exponentialPDFReal (r₀ ω) p.2 ∂ν)) =
      (ν.prod ((expMeasure 1).prod (expMeasure 1))).map
        (fun q : α × (ℝ × ℝ) ↦ (q.2.1 / r₁ q.1, q.2.2 / r₀ q.1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Φ : α × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.2.1 / r₁ q.1, q.2.2 / r₀ q.1)
  have hΦ : Measurable Φ := (measurable_snd.fst.div (hr₁_m.comp measurable_fst)).prodMk
    (measurable_snd.snd.div (hr₀_m.comp measurable_fst))
  have hF : Measurable (fun q : α × (ℝ × ℝ) ↦
      ENNReal.ofReal (exponentialPDFReal (r₁ q.1) q.2.1 * exponentialPDFReal (r₀ q.1) q.2.2)) :=
    ((measurable_exponentialPDFReal_uncurry.comp ((hr₁_m.comp measurable_fst).prodMk
      measurable_snd.fst)).mul (measurable_exponentialPDFReal_uncurry.comp
        ((hr₀_m.comp measurable_fst).prodMk measurable_snd.snd))).ennreal_ofReal
  have hae_v : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hae_ne0 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 :=
    ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hae_v).and
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hae_v)
  rw [withDensity_congr_ae (by
    filter_upwards [hae_ne0] with p ⟨hp₁, hp₂⟩; by_cases hpos : 0 < p.1 ∧ 0 < p.2
    · refine ofReal_integral_eq_lintegral_ofReal ((integrable_const (p.1⁻¹ * p.2⁻¹)).mono'
          ((measurable_exponentialPDFReal_uncurry.comp (hr₁_m.prodMk measurable_const)).mul
            (measurable_exponentialPDFReal_uncurry.comp
              (hr₀_m.prodMk measurable_const))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (exponentialPDFReal_nonneg (hr₁ ω) p.1)
              (exponentialPDFReal_nonneg (hr₀ ω) p.2))]
            exact mul_le_mul (exponentialPDFReal_le_inv hpos.1) (exponentialPDFReal_le_inv hpos.2)
              (exponentialPDFReal_nonneg (hr₀ ω) p.2) (inv_nonneg.mpr hpos.1.le)))
        (Filter.Eventually.of_forall fun ω ↦ mul_nonneg
          (exponentialPDFReal_nonneg (hr₁ ω) p.1) (exponentialPDFReal_nonneg (hr₀ ω) p.2))
    · simp [fun ω ↦ show exponentialPDFReal (r₁ ω) p.1 * exponentialPDFReal (r₀ ω) p.2 = 0 by
        rcases lt_or_gt_of_ne hp₁ with h1 | h1; · rw [exponentialPDFReal_of_neg h1, zero_mul]
        · rcases lt_or_gt_of_ne hp₂ with h2 | h2
          · rw [exponentialPDFReal_of_neg h2, mul_zero]
          · exact (hpos ⟨h1, h2⟩).elim])]
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hΦ hs, Measure.prod_apply (hs.preimage hΦ)]
  have hslice : ∀ ω : α, ((expMeasure 1).prod (expMeasure 1)) (Prod.mk ω ⁻¹' (Φ ⁻¹' s)) =
      ∫⁻ p in s, ENNReal.ofReal (exponentialPDFReal (r₁ ω) p.1 *
        exponentialPDFReal (r₀ ω) p.2) ∂(volume.prod volume) := fun ω ↦ by
    let T : ℝ × ℝ → ℝ × ℝ := fun u ↦ (u.1 / r₁ ω, u.2 / r₀ ω)
    change ((expMeasure 1).prod (expMeasure 1)) (T ⁻¹' s) = _
    rw [← Measure.map_apply ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _)) hs,
      expMeasure_one_prod_map_div (hr₁ ω) (hr₀ ω), withDensity_apply _ hs]
  simp_rw [hslice]; exact (lintegral_lintegral_swap hF.aemeasurable).symm

private noncomputable def expPairMeas (ν_true : Measure PosRate) (ψStar : ℝ) : Measure (ℝ × ℝ) :=
  marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
    (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar

private noncomputable def symPairProd (ν_true : Measure PosRate) : Measure (PosRate × (ℝ × ℝ)) :=
  ν_true.prod ((expMeasure 1).prod (expMeasure 1))

private noncomputable def symPairPhi (ψStar : ℝ) (q : PosRate × (ℝ × ℝ)) : ℝ × ℝ :=
  (q.2.1 / (ψStar * q.1.1), q.2.2 / (q.1.1 / ψStar))

private lemma measurable_symPairPhi (ψStar : ℝ) : Measurable (symPairPhi ψStar) :=
  (measurable_snd.fst.div
    (measurable_const.mul (measurable_subtype_coe.comp measurable_fst))).prodMk
    (measurable_snd.snd.div ((measurable_subtype_coe.comp measurable_fst).div_const _))

private def swapPosRateEquiv : (PosRate × (ℝ × ℝ)) ≃ᵐ (PosRate × (ℝ × ℝ)) :=
  (MeasurableEquiv.refl PosRate).prodCongr MeasurableEquiv.prodComm

private lemma measurePreserving_swapPosRateEquiv (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] :
    MeasurePreserving swapPosRateEquiv (symPairProd ν_true) (symPairProd ν_true) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (MeasurePreserving.id ν_true).prod
    (Measure.measurePreserving_swap (μ := expMeasure 1) (ν := expMeasure 1))

private lemma symPairProd_symmetrize (ν_true : Measure PosRate) [IsProbabilityMeasure ν_true]
    {K : PosRate × (ℝ × ℝ) → ℝ} (hK_int : Integrable K (symPairProd ν_true)) :
    2 * ∫ q, K q ∂(symPairProd ν_true) =
      ∫ q, (K q + K (swapPosRateEquiv q)) ∂(symPairProd ν_true) := by
  have hmp := measurePreserving_swapPosRateEquiv ν_true
  have hswap_int : Integrable (fun q ↦ K (swapPosRateEquiv q)) (symPairProd ν_true) :=
    (hmp.integrable_comp_emb swapPosRateEquiv.measurableEmbedding).mpr hK_int
  have heq : ∫ q, K (swapPosRateEquiv q) ∂(symPairProd ν_true) =
      ∫ q, K q ∂(symPairProd ν_true) := hmp.integral_comp' K
  rw [integral_add hK_int hswap_int, heq]; ring

private lemma marginalPairMeasure_expPosPDF_eq_map (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψStar : ℝ} (hψStar : 0 < ψStar) :
    expPairMeas ν_true ψStar = (symPairProd ν_true).map (symPairPhi ψStar) := by
  rw [show expPairMeas ν_true ψStar = (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (∫ γ : PosRate,
        exponentialPDFReal (ψStar * γ.1) p.1 * exponentialPDFReal (γ.1 / ψStar) p.2 ∂ν_true)) by
    rw [expPairMeas, marginalPairMeasure_def]; congr 1; ext p; congr 1; rw [marginalPairDensity_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
    dsimp only; rw [expPosPDF_def, expPosPDF_def, gExpRate_smul_posRate_coe hψStar,
      gExpRate_inv_smul_posRate_coe hψStar]]
  exact withDensity_integral_expProd_eq_map ν_true (measurable_const.mul measurable_subtype_coe)
    (measurable_subtype_coe.div_const _) (fun γ ↦ mul_pos hψStar γ.2) (fun γ ↦ div_pos γ.2 hψStar)

private lemma isProbabilityMeasure_symPairProd (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] : IsProbabilityMeasure (symPairProd ν_true) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  dsimp [symPairProd]; infer_instance

private lemma isProbabilityMeasure_marginalPairMeasure_expPosPDF (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψStar : ℝ} (hψStar : 0 < ψStar) :
    IsProbabilityMeasure (expPairMeas ν_true ψStar) := by
  have : IsProbabilityMeasure (symPairProd ν_true) := isProbabilityMeasure_symPairProd ν_true
  rw [marginalPairMeasure_expPosPDF_eq_map ν_true hψStar]
  exact ⟨by rw [Measure.map_apply (measurable_symPairPhi ψStar) MeasurableSet.univ]; simp⟩

private lemma ae_pos_expProd {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    ∀ᵐ q : α × (ℝ × ℝ) ∂(ν.prod ((expMeasure 1).prod (expMeasure 1))), 0 < q.2.1 ∧ 0 < q.2.2 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := (expMeasure 1).prod (expMeasure 1))).ae
    (((Measure.quasiMeasurePreserving_fst (μ := expMeasure 1) (ν := expMeasure 1)).ae
      (TauCeti.Probability.ae_pos_expMeasure 1)).and
      ((Measure.quasiMeasurePreserving_snd (μ := expMeasure 1) (ν := expMeasure 1)).ae
      (TauCeti.Probability.ae_pos_expMeasure 1)))

/-- Almost every observation pair `(y₁, y₀)` under the exponential matched-pairs mixture
measure has strictly positive coordinates `0 < y₁ ∧ 0 < y₀`. -/
theorem ae_pos_marginalPairMeasure_expPosPDF (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψStar : ℝ} (hψStar : 0 < ψStar) :
    ∀ᵐ y : ℝ × ℝ ∂(marginalPairMeasure ν_true (fun ψ γ y' ↦ expPosPDF (gExpRate ψ • γ) y')
      (fun ψ γ y' ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y') ψStar), 0 < y.1 ∧ 0 < y.2 := by
  change ∀ᵐ y : ℝ × ℝ ∂(expPairMeas ν_true ψStar), 0 < y.1 ∧ 0 < y.2
  have hs_meas : MeasurableSet {y : ℝ × ℝ | 0 < y.1 ∧ 0 < y.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  rw [marginalPairMeasure_expPosPDF_eq_map ν_true hψStar]
  rw [ae_map_iff (measurable_symPairPhi ψStar).aemeasurable hs_meas]
  filter_upwards [ae_pos_expProd ν_true] with q ⟨hu₁, hu₀⟩
  exact ⟨div_pos hu₁ (mul_pos hψStar q.1.2), div_pos hu₀ (div_pos q.1.2 hψStar)⟩

private noncomputable def expGammaRatio (ψ ρ : ℝ) (y : ℝ × ℝ) : ℝ :=
  (y.1 - y.2 / ψ ^ 2) / (y.1 * ψ + y.2 / ψ + ρ)

private lemma abs_expGammaRatio_le {ψ ρ : ℝ} {y : ℝ × ℝ}
    (hψ : 0 < ψ) (hρ : 0 < ρ) (hy₁ : 0 ≤ y.1) (hy₀ : 0 ≤ y.2) :
    |expGammaRatio ψ ρ y| ≤ 1 / ψ := by
  have hs : 0 < y.1 * ψ + y.2 / ψ + ρ := by positivity
  rw [show expGammaRatio ψ ρ y = (y.1 * ψ - y.2 / ψ) / (ψ * (y.1 * ψ + y.2 / ψ + ρ)) by
    dsimp [expGammaRatio]; field_simp [hψ.ne'], abs_div, abs_of_pos (mul_pos hψ hs),
    div_le_div_iff₀ (mul_pos hψ hs) hψ]
  have habs : |y.1 * ψ - y.2 / ψ| ≤ y.1 * ψ + y.2 / ψ + ρ := by
    rw [abs_le]; constructor <;> linarith [mul_nonneg hy₁ hψ.le, div_nonneg hy₀ hψ.le]
  nlinarith

private lemma fderiv_expGammaFittedLogLik_psi {ψ : ℝ} {lam : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ × ℝ} (hψ : 0 < ψ) (hρ : 0 < lam 1) (hy₁ : 0 ≤ y.1) (hy₀ : 0 ≤ y.2) :
    fderiv ℝ (fun ψ' ↦ expGammaFittedLogLik ψ' lam y) ψ =
      (-(lam 0 + 2) * expGammaRatio ψ (lam 1) y) • (1 : ℝ →L[ℝ] ℝ) := by
  have hs : y.1 * ψ + y.2 / ψ + lam 1 ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun ψ' : ℝ ↦ y.2 / ψ') (-y.2 / ψ ^ 2) ψ := by
    convert (hasDerivAt_inv hψ.ne').const_mul y.2 using 1; · ext ψ'; exact div_eq_mul_inv y.2 ψ'
    · ring
  have hbot : HasDerivAt (fun ψ' : ℝ ↦ y.1 * ψ' + y.2 / ψ' + lam 1) (y.1 - y.2 / ψ ^ 2) ψ := by
    convert (((hasDerivAt_id ψ).const_mul y.1).add hdiv).add_const (lam 1) using 1
    · ext ψ'; simp
    · ring
  let c := Real.log (Real.Gamma (lam 0 + 2)) - Real.log (Real.Gamma (lam 0)) +
    lam 0 * Real.log (lam 1)
  have hfull : HasDerivAt (fun ψ' ↦ expGammaFittedLogLik ψ' lam y)
      (-(lam 0 + 2) * expGammaRatio ψ (lam 1) y) ψ := by
    convert (hasDerivAt_const ψ c).sub ((hbot.log hs).const_mul (lam 0 + 2)) using 1
    · ext ψ'; simp [expGammaFittedLogLik_apply, c]
    · simp [expGammaRatio]; ring
  rw [hfull.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext fun v ↦ by
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]

private lemma expectedScorePsi_expGammaFitted_eq (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψ ψStar : ℝ} (hψ : 0 < ψ) (hψStar : 0 < ψStar)
    {lam : EuclideanSpace ℝ (Fin 2)} (hρ : 0 < lam 1) :
    expectedScorePsi (expPairMeas ν_true ψStar) expGammaFittedLogLik ψ lam =
      (-(lam 0 + 2) * ∫ y, expGammaRatio ψ (lam 1) y ∂(expPairMeas ν_true ψStar)) •
        (1 : ℝ →L[ℝ] ℝ) := by
  rw [expectedScorePsi_def, integral_congr_ae (by
    filter_upwards [ae_pos_marginalPairMeasure_expPosPDF ν_true hψStar] with y ⟨hy₁, hy₀⟩
    exact fderiv_expGammaFittedLogLik_psi hψ hρ hy₁.le hy₀.le),
    integral_smul_const, integral_const_mul]

private lemma expGammaRatio_integral_eq_zero_iff (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψ ψStar ρ : ℝ}
    (hψ : 0 < ψ) (hψStar : 0 < ψStar) (hρ : 0 < ρ) :
    ∫ y, expGammaRatio ψ ρ y ∂(expPairMeas ν_true ψStar) = 0 ↔ ψ = ψStar := by
  have : IsProbabilityMeasure (symPairProd ν_true) := isProbabilityMeasure_symPairProd ν_true
  have hrat_m : Measurable (expGammaRatio ψ ρ) := (measurable_fst.sub
    (measurable_snd.div_const _)).div (((measurable_fst.mul_const ψ).add
      (measurable_snd.div_const ψ)).add_const ρ)
  rw [marginalPairMeasure_expPosPDF_eq_map ν_true hψStar,
    integral_map (measurable_symPairPhi ψStar).aemeasurable hrat_m.aestronglyMeasurable]
  let r := ψ / ψStar; have hr : 0 < r := div_pos hψ hψStar
  let K : PosRate × (ℝ × ℝ) → ℝ := fun q ↦ if 0 < q.2.1 ∧ 0 < q.2.2 then
    (1 / ψ) * ((r ^ 2 * q.2.1 - q.2.2) / (r ^ 2 * q.2.1 + q.2.2 + r * q.1.1 * ρ)) else 0
  have hK_m : Measurable K := Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_const measurable_snd.snd))
    (measurable_const.mul (((measurable_snd.fst.const_mul _).sub measurable_snd.snd).div
      (((measurable_snd.fst.const_mul _).add measurable_snd.snd).add
        (((measurable_subtype_coe.comp measurable_fst).const_mul r).mul_const ρ)))) measurable_const
  have hK_int : Integrable K (symPairProd ν_true) := by
    refine (integrable_const (1 / ψ)).mono' hK_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [K]; split_ifs with hq
    · rcases hq with ⟨_, _⟩; have := q.1.2
      have hden : 0 < r ^ 2 * q.2.1 + q.2.2 + r * q.1.1 * ρ := by positivity
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hψ), abs_div, abs_of_pos hden]
      exact mul_le_of_le_one_right (one_div_nonneg.mpr hψ.le) ((div_le_one hden).mpr (abs_le.mpr
        ⟨by linarith [show 0 < r ^ 2 * q.2.1 by positivity, show 0 < r * q.1.1 * ρ by positivity],
         by linarith [show 0 < r ^ 2 * q.2.1 by positivity, show 0 < r * q.1.1 * ρ by positivity]⟩))
    · rw [abs_zero]; exact one_div_nonneg.mpr hψ.le
  let W : PosRate × (ℝ × ℝ) → ℝ := fun q ↦ if 0 < q.2.1 ∧ 0 < q.2.2 then
    (2 * (r ^ 2 + 1) * q.2.1 * q.2.2 + r * q.1.1 * ρ * (q.2.1 + q.2.2)) /
      ((r ^ 2 * q.2.1 + q.2.2 + r * q.1.1 * ρ) * (r ^ 2 * q.2.2 + q.2.1 + r * q.1.1 * ρ)) else 0
  have hsum_eq : ∀ q, K q + K (swapPosRateEquiv q) = ((r ^ 2 - 1) / ψ) * W q := fun q ↦ by
    change K q + K (q.1, q.2.2, q.2.1) = ((r ^ 2 - 1) / ψ) * W q; dsimp [K, W]
    by_cases hq : 0 < q.2.1 ∧ 0 < q.2.2
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨hq.2, hq.1⟩).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hq).elim]; rcases hq with ⟨_, _⟩; have := q.1.2
      field_simp [hψ.ne', (by positivity : r ^ 2 * q.2.1 + q.2.2 + r * q.1.1 * ρ ≠ 0),
        (by positivity : r ^ 2 * q.2.2 + q.2.1 + r * q.1.1 * ρ ≠ 0)]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hq ⟨h.2, h.1⟩).elim,
        ite_eq_right_iff.mpr fun h ↦ (hq h).elim, add_zero, mul_zero]
  have htwo : 2 * ∫ q, K q ∂(symPairProd ν_true) =
      ((r ^ 2 - 1) / ψ) * ∫ q, W q ∂(symPairProd ν_true) := by
    rw [symPairProd_symmetrize ν_true hK_int, show (fun q ↦ K q + K (swapPosRateEquiv q)) =
      fun q ↦ ((r ^ 2 - 1) / ψ) * W q from funext hsum_eq, integral_const_mul]
  have hcongr_K : (fun q ↦ expGammaRatio ψ ρ (symPairPhi ψStar q)) =ᵐ[symPairProd ν_true] K := by
    filter_upwards [ae_pos_expProd ν_true] with q ⟨hu₁, hu₀⟩
    dsimp [symPairPhi, K, expGammaRatio, r]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hu₁, hu₀⟩).elim]
    have := q.1.2
    field_simp [q.1.2.ne', hψ.ne', hψStar.ne',
      (by positivity : q.2.1 / (ψStar * q.1.1) * ψ + q.2.2 / (q.1.1 / ψStar) / ψ + ρ ≠ 0),
      (by positivity : (ψ / ψStar) ^ 2 * q.2.1 + q.2.2 + ψ / ψStar * q.1.1 * ρ ≠ 0)]
  rw [integral_congr_ae hcongr_K]
  constructor
  · intro hI; by_contra hne
    have hr_ne : r ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hψStar.ne').mp h1)
    have hr2_ne : r ^ 2 - 1 ≠ 0 := fun h0 ↦ by
      rcases mul_eq_zero.mp (show (r - 1) * (r + 1) = 0 by linarith) with hm | hp
      exacts [hr_ne (sub_eq_zero.mp hm), by linarith]
    have hc_ne : (r ^ 2 - 1) / ψ ≠ 0 := div_ne_zero hr2_ne hψ.ne'
    have hW_int : Integrable W (symPairProd ν_true) := by
      rw [show W = fun q ↦ ((r ^ 2 - 1) / ψ)⁻¹ * (K q + K (swapPosRateEquiv q)) from
        funext fun q ↦ by rw [hsum_eq q, inv_mul_cancel_left₀ hc_ne]]
      exact (hK_int.add (((measurePreserving_swapPosRateEquiv ν_true).integrable_comp_emb
        swapPosRateEquiv.measurableEmbedding).mpr hK_int)).const_mul _
    have hsupp : Function.support W = Set.univ ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      ext q; simp only [Function.mem_support, W, mem_prod, mem_univ, true_and, mem_Ioi]
      split_ifs with hq
      · rcases hq with ⟨hu₁, hu₀⟩; have := q.1.2
        exact ⟨fun _ ↦ ⟨hu₁, hu₀⟩, fun _ ↦ (by positivity : 0 < (2 * (r ^ 2 + 1) * q.2.1 * q.2.2 +
          r * q.1.1 * ρ * (q.2.1 + q.2.2)) / ((r ^ 2 * q.2.1 + q.2.2 + r * q.1.1 * ρ) *
            (r ^ 2 * q.2.2 + q.2.1 + r * q.1.1 * ρ))).ne'⟩
      · exact ⟨fun h0 ↦ (h0 rfl).elim, fun h ↦ (hq h).elim⟩
    have hW_pos : 0 < ∫ q, W q ∂(symPairProd ν_true) :=
      (integral_pos_iff_support_of_nonneg (fun q ↦ by
        dsimp [W]; split_ifs with hq; · rcases hq with ⟨_, _⟩; have := q.1.2; positivity
        · exact le_rfl) hW_int).mpr <| by
        have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
        rw [hsupp]; dsimp [symPairProd]; rw [Measure.prod_prod, Measure.prod_prod, measure_univ,
          TauCeti.Probability.measure_Ioi_expMeasure one_pos]; simp
    rw [hI, mul_zero] at htwo; exact mul_ne_zero hc_ne hW_pos.ne' htwo.symm
  · intro heq; have hr1 : r = 1 := by dsimp [r]; rw [heq, div_self hψStar.ne']
    rw [hr1] at htwo; norm_num at htwo; exact htwo

/-- Unconditional vanishing characterization of `expectedScorePsi` for `expGammaFittedLogLik`
under any true random-effects probability measure `ν_true`: for `ψ > 0`, `ψStar > 0`, and
`(κ, ρ) ∈ (0, ∞)²`, the expected `ψ`-score vanishes if and only if `ψ = ψStar`. -/
theorem expectedScorePsi_expGammaFitted_eq_zero_iff (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψ ψStar : ℝ} (hψ : 0 < ψ) (hψStar : 0 < ψStar)
    {lam : EuclideanSpace ℝ (Fin 2)} (hκ : 0 < lam 0) (hρ : 0 < lam 1) :
    expectedScorePsi
      (marginalPairMeasure ν_true (fun ψ' γ y ↦ expPosPDF (gExpRate ψ' • γ) y)
        (fun ψ' γ y ↦ expPosPDF ((gExpRate ψ')⁻¹ • γ) y) ψStar)
      expGammaFittedLogLik ψ lam = 0 ↔ ψ = ψStar := by
  change expectedScorePsi (expPairMeas ν_true ψStar) expGammaFittedLogLik ψ lam = 0 ↔ ψ = ψStar
  rw [expectedScorePsi_expGammaFitted_eq ν_true hψ hψStar hρ, smul_eq_zero]
  have hone : (1 : ℝ →L[ℝ] ℝ) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (1 : ℝ)) h0; simp at hv
  refine ⟨fun h ↦ (expGammaRatio_integral_eq_zero_iff ν_true hψ hψStar hρ).mp
      ((mul_eq_zero.mp (h.resolve_right hone)).resolve_left (by linarith)),
    fun h ↦ Or.inl (mul_eq_zero_of_right _
      ((expGammaRatio_integral_eq_zero_iff ν_true hψ hψStar hρ).mpr h))⟩

/-- Unconditional unbiasedness of the `ψ`-score of `expGammaFittedLogLik` at `ψStar` across all
`(κ, ρ) ∈ (0, ∞)²` under arbitrary random-effects mixing `ν_true`. -/
theorem expectedScorePsi_expGammaFitted_eq_zero (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψStar : ℝ} (hψStar : 0 < ψStar)
    {lam : EuclideanSpace ℝ (Fin 2)} (hκ : 0 < lam 0) (hρ : 0 < lam 1) :
    expectedScorePsi
      (marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
        (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar)
      expGammaFittedLogLik ψStar lam = 0 :=
  (expectedScorePsi_expGammaFitted_eq_zero_iff ν_true hψStar hψStar hκ hρ).mpr rfl

/-- Unconditional consistency of every score limit `(ψ₀, lam₀)` of `expGammaFittedLogLik` on
`(0, ∞) × (0, ∞)²` under arbitrary true random-effects mixing `ν_true`, without concavity
assumptions. -/
theorem expGammaFitted_scoreLimit_consistent (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψ₀ ψStar : ℝ} {lam₀ : EuclideanSpace ℝ (Fin 2)}
    (hψStar : 0 < ψStar)
    (hlim : IsScoreLimit
      (marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
        (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar)
      expGammaFittedLogLik (Ioi 0)
      {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1} ψ₀ lam₀) :
    ψ₀ = ψStar := by
  rcases (isScoreLimit_iff _ _ _ _ _ _).mp hlim with ⟨hψ₀, ⟨hκ₀, hρ₀⟩, hscore, _⟩
  exact (expectedScorePsi_expGammaFitted_eq_zero_iff ν_true hψ₀ hψStar hκ₀ hρ₀).mp hscore

private lemma fderiv_lam_fderiv_psi_expGammaFitted {ψ : ℝ} {lam : EuclideanSpace ℝ (Fin 2)}
    {y : ℝ × ℝ} (hψ : 0 < ψ) (hρ : 0 < lam 1) (hy₁ : 0 ≤ y.1) (hy₀ : 0 ≤ y.2) :
    fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ expGammaFittedLogLik ψ' lam' y) ψ) lam =
      (-expGammaRatio ψ (lam 1) y) •
        (EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℝ →L[ℝ] ℝ) +
      ((lam 0 + 2) * expGammaRatio ψ (lam 1) y / (y.1 * ψ + y.2 / ψ + lam 1)) •
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (1 : ℝ →L[ℝ] ℝ) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let d := y.1 - y.2 / ψ ^ 2; let s := y.1 * ψ + y.2 / ψ + lam 1; have hs : s ≠ 0 := by positivity
  have hev : (fun lam' : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun ψ' ↦ expGammaFittedLogLik ψ' lam' y) ψ) =ᶠ[𝓝 lam]
      fun lam' ↦ ((-(p0 lam' + 2) * d) * (y.1 * ψ + y.2 / ψ + p1 lam')⁻¹) • (1 : ℝ →L[ℝ] ℝ) := by
    filter_upwards [(isOpen_Ioi.preimage p1.continuous).mem_nhds hρ] with lam' (hρ' : 0 < lam' 1)
    rw [fderiv_expGammaFittedLogLik_psi hψ hρ' hy₁ hy₀]
    dsimp [expGammaRatio, p0, p1, d, EuclideanSpace.proj]; rw [div_eq_mul_inv, mul_assoc]
  have hA : HasFDerivAt (fun lam' ↦ -(p0 lam' + 2) * d) ((-d) • p0) lam := by
    convert (((p0.hasFDerivAt.add_const (2 : ℝ)).neg).mul_const d) using 1; ext v; simp
  have hB : HasFDerivAt (fun lam' ↦ (y.1 * ψ + y.2 / ψ + p1 lam')⁻¹) (-(s ^ 2)⁻¹ • p1) lam :=
    (hasDerivAt_inv hs).comp_hasFDerivAt lam (p1.hasFDerivAt.const_add (y.1 * ψ + y.2 / ψ))
  have hAB : HasFDerivAt (fun lam' ↦ (-(p0 lam' + 2) * d) * (y.1 * ψ + y.2 / ψ + p1 lam')⁻¹)
      ((-(lam 0 + 2) * d) • (-(s ^ 2)⁻¹ • p1) +
        (y.1 * ψ + y.2 / ψ + lam 1)⁻¹ • ((-d) • p0)) lam := hA.mul hB
  have hfull : HasFDerivAt (fun lam' ↦ fderiv ℝ (fun ψ' ↦ expGammaFittedLogLik ψ' lam' y) ψ)
      (((-(lam 0 + 2) * d) • (-(s ^ 2)⁻¹ • p1) +
        (y.1 * ψ + y.2 / ψ + lam 1)⁻¹ • ((-d) • p0)).smulRight (1 : ℝ →L[ℝ] ℝ)) lam :=
    (hAB.smul_const (1 : ℝ →L[ℝ] ℝ)).congr_of_eventuallyEq hev
  rw [hfull.fderiv]
  apply ContinuousLinearMap.ext; intro w; apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, one_apply_eq_self,
    smul_eq_mul, p0, p1, expGammaRatio, d, s]
  change ((-(lam 0 + 2) * (y.1 - y.2 / ψ ^ 2)) * (-((y.1 * ψ + y.2 / ψ + lam 1) ^ 2)⁻¹ * w 1) +
      (y.1 * ψ + y.2 / ψ + lam 1)⁻¹ * (-(y.1 - y.2 / ψ ^ 2) * w 0)) * v =
    -((y.1 - y.2 / ψ ^ 2) / (y.1 * ψ + y.2 / ψ + lam 1)) * (w 0 * v) +
      (lam 0 + 2) * ((y.1 - y.2 / ψ ^ 2) / (y.1 * ψ + y.2 / ψ + lam 1)) /
        (y.1 * ψ + y.2 / ψ + lam 1) * (w 1 * v)
  field_simp [hs, (by positivity : y.1 * ψ ^ 2 + ψ * lam 1 + y.2 ≠ 0)]; ring

private lemma expectedCrossDeriv_expGammaFitted_eq (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψ ψStar : ℝ} (hψ : 0 < ψ) (hψStar : 0 < ψStar)
    {lam : EuclideanSpace ℝ (Fin 2)} (hρ : 0 < lam 1) :
    expectedCrossDeriv (expPairMeas ν_true ψStar) expGammaFittedLogLik ψ lam =
      (-∫ y, expGammaRatio ψ (lam 1) y ∂(expPairMeas ν_true ψStar)) •
        (EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℝ →L[ℝ] ℝ) +
      (∫ y, (lam 0 + 2) * expGammaRatio ψ (lam 1) y / (y.1 * ψ + y.2 / ψ + lam 1)
          ∂(expPairMeas ν_true ψStar)) •
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (1 : ℝ →L[ℝ] ℝ) := by
  have : IsProbabilityMeasure (expPairMeas ν_true ψStar) :=
    isProbabilityMeasure_marginalPairMeasure_expPosPDF ν_true hψStar
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℝ →L[ℝ] ℝ)
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (1 : ℝ →L[ℝ] ℝ)
  have hden_m : Measurable (fun y : ℝ × ℝ ↦ y.1 * ψ + y.2 / ψ + lam 1) :=
    ((measurable_fst.mul_const ψ).add (measurable_snd.div_const ψ)).add_const (lam 1)
  have hr_m : Measurable (expGammaRatio ψ (lam 1)) :=
    (measurable_fst.sub (measurable_snd.div_const _)).div hden_m
  have hr1_int : Integrable (fun y ↦ -expGammaRatio ψ (lam 1) y) (expPairMeas ν_true ψStar) := by
    refine (integrable_const (1 / ψ)).mono' hr_m.neg.aestronglyMeasurable ?_
    filter_upwards [ae_pos_marginalPairMeasure_expPosPDF ν_true hψStar] with y ⟨hy₁, hy₀⟩
    rw [Real.norm_eq_abs, abs_neg]; exact abs_expGammaRatio_le hψ hρ hy₁.le hy₀.le
  have hr2_int : Integrable (fun y ↦
      (lam 0 + 2) * expGammaRatio ψ (lam 1) y / (y.1 * ψ + y.2 / ψ + lam 1))
      (expPairMeas ν_true ψStar) := by
    refine (integrable_const (|lam 0 + 2| * (1 / ψ) / lam 1)).mono'
      ((hr_m.const_mul (lam 0 + 2)).div hden_m).aestronglyMeasurable ?_
    filter_upwards [ae_pos_marginalPairMeasure_expPosPDF ν_true hψStar] with y ⟨hy₁, hy₀⟩
    have hs_ge : lam 1 ≤ y.1 * ψ + y.2 / ψ + lam 1 := by
      linarith [show 0 ≤ y.1 * ψ + y.2 / ψ by positivity]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (lt_of_lt_of_le hρ hs_ge)]
    exact div_le_div₀ (mul_nonneg (abs_nonneg _) (one_div_nonneg.mpr hψ.le))
      (mul_le_mul_of_nonneg_left (abs_expGammaRatio_le hψ hρ hy₁.le hy₀.le) (abs_nonneg _))
      hρ hs_ge
  rw [expectedCrossDeriv_def, integral_congr_ae (by
      filter_upwards [ae_pos_marginalPairMeasure_expPosPDF ν_true hψStar] with y ⟨hy₁, hy₀⟩
      exact fderiv_lam_fderiv_psi_expGammaFitted hψ hρ hy₁.le hy₀.le),
    integral_add (hr1_int.smul_const L0) (hr2_int.smul_const L1),
    integral_smul_const, integral_smul_const, integral_neg]

/-- Exact characterization of parameter `m`-orthogonality `IsMOrthogonalAt` for
`expGammaFittedLogLik` for `0 < ψ`, `0 < lam 1`, and arbitrary `lam 0 : ℝ`:
`𝔼_m[∇²_{ψλ} ℓ(ψ, λ)] = 0` holds if and only if `ψ = ψStar`. -/
theorem isMOrthogonalAt_expGammaFitted_iff (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψ ψStar : ℝ} (hψ : 0 < ψ) (hψStar : 0 < ψStar)
    {lam : EuclideanSpace ℝ (Fin 2)} (hρ : 0 < lam 1) :
    IsMOrthogonalAt
      (marginalPairMeasure ν_true (fun ψ' γ y ↦ expPosPDF (gExpRate ψ' • γ) y)
        (fun ψ' γ y ↦ expPosPDF ((gExpRate ψ')⁻¹ • γ) y) ψStar)
      expGammaFittedLogLik ψ lam ↔ ψ = ψStar := by
  change IsMOrthogonalAt (expPairMeas ν_true ψStar) expGammaFittedLogLik ψ lam ↔ ψ = ψStar
  rw [isMOrthogonalAt_iff, expectedCrossDeriv_expGammaFitted_eq ν_true hψ hψStar hρ]
  constructor
  · intro h0
    have hval := congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ →L[ℝ] ℝ) ↦
      (M (EuclideanSpace.single 0 1)) 1) h0
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_apply,
      one_apply_eq_self, smul_eq_mul, mul_one, EuclideanSpace.proj, EuclideanSpace.single,
      Fin.isValue] at hval
    exact (expGammaRatio_integral_eq_zero_iff ν_true hψ hψStar hρ).mp (by simpa using hval)
  · rintro rfl
    have hI2 : ∫ y, (lam 0 + 2) * expGammaRatio ψ (lam 1) y / (y.1 * ψ + y.2 / ψ + lam 1)
        ∂(expPairMeas ν_true ψ) = 0 := by
      have hm : Measurable (fun y : ℝ × ℝ ↦
          (lam 0 + 2) * expGammaRatio ψ (lam 1) y / (y.1 * ψ + y.2 / ψ + lam 1)) :=
        (((measurable_fst.sub (measurable_snd.div_const _)).div (((measurable_fst.mul_const ψ).add
          (measurable_snd.div_const ψ)).add_const (lam 1))).const_mul (lam 0 + 2)).div
          (((measurable_fst.mul_const ψ).add (measurable_snd.div_const ψ)).add_const (lam 1))
      let K₂ : PosRate × (ℝ × ℝ) → ℝ := fun q ↦ if 0 < q.2.1 ∧ 0 < q.2.2 then
        (lam 0 + 2) * q.1.1 * (q.2.1 - q.2.2) / (ψ * (q.2.1 + q.2.2 + q.1.1 * lam 1) ^ 2) else 0
      have hswap := (measurePreserving_swapPosRateEquiv ν_true).integral_comp' K₂
      have hanti : (fun q ↦ K₂ (swapPosRateEquiv q)) = fun q ↦ -K₂ q := by
        ext q; change K₂ (q.1, q.2.2, q.2.1) = -K₂ q; dsimp [K₂]
        by_cases hq : 0 < q.2.1 ∧ 0 < q.2.2
        · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hq.2, hq.1⟩).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hq).elim]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ (hq ⟨h.2, h.1⟩).elim,
            ite_eq_right_iff.mpr fun h ↦ (hq h).elim, neg_zero]
      have hcongr_K2 : (fun q ↦ (lam 0 + 2) * expGammaRatio ψ (lam 1) (symPairPhi ψ q) /
          ((symPairPhi ψ q).1 * ψ + (symPairPhi ψ q).2 / ψ + lam 1)) =ᵐ[symPairProd ν_true]
          K₂ := by
        filter_upwards [ae_pos_expProd ν_true] with q ⟨hu₁, hu₀⟩
        dsimp [symPairPhi, K₂, expGammaRatio]
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hu₁, hu₀⟩).elim]
        have := q.1.2
        field_simp [q.1.2.ne', hψ.ne', (by positivity :
          q.2.1 / (ψ * q.1.1) * ψ + q.2.2 / (q.1.1 / ψ) / ψ + lam 1 ≠ 0),
          (by positivity : q.2.1 + q.2.2 + q.1.1 * lam 1 ≠ 0)]
      have hK2_zero : ∫ q, K₂ q ∂(symPairProd ν_true) = 0 := by
        rw [hanti, integral_neg] at hswap; linarith
      rw [marginalPairMeasure_expPosPDF_eq_map ν_true hψ,
        integral_map (measurable_symPairPhi ψ).aemeasurable hm.aestronglyMeasurable,
        integral_congr_ae hcongr_K2, hK2_zero]
    rw [(expGammaRatio_integral_eq_zero_iff ν_true hψ hψ hρ).mpr rfl, hI2, neg_zero]
    simp only [zero_smul, add_zero]

/-- Local parameter `m`-orthogonality `ψStar ⊥_m Λ` of `expGammaFittedLogLik` across
`Λ = {lam | 0 < lam 0 ∧ 0 < lam 1}` under any true random-effects probability measure `ν_true`. -/
theorem isLocalMOrthogonalPsi_expGammaFitted (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψStar : ℝ} (hψStar : 0 < ψStar) :
    IsLocalMOrthogonalPsi
      (marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
        (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar)
      expGammaFittedLogLik ψStar
      {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1} := by
  rw [isLocalMOrthogonalPsi_iff]; intro lam hlam
  exact (isMOrthogonalAt_expGammaFitted_iff ν_true hψStar hψStar hlam.2).mpr rfl

/-- Failure of global parameter `m`-orthogonality `Ψ ⊥_m Λ` for `expGammaFittedLogLik` on
`Ψ = (0, ∞)` and `Λ = (0, ∞)²` under every true probability measure `ν_true` on `PosRate`
(including a correctly specified gamma random-effects law). -/
theorem not_isGlobalMOrthogonal_expGammaFitted (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψStar : ℝ} (hψStar : 0 < ψStar) :
    ¬ IsGlobalMOrthogonal
      (marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
        (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar)
      expGammaFittedLogLik (Ioi 0)
      {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1} := by
  rw [isGlobalMOrthogonal_iff]; intro hall
  let lam₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have h2 : 0 < 2 * ψStar := by linarith
  have heq := (isMOrthogonalAt_expGammaFitted_iff ν_true h2 hψStar one_pos).mp
    (hall (2 * ψStar) h2 lam₁ ⟨one_pos, one_pos⟩)
  linarith

/-- Continuation of the running exponential matched-pairs example (`exExpMP`, `main.tex:450-452`):
under any true random-effects probability measure `ν_true` on `PosRate`, `ψStar ⊥_m Λ`, the
expected `ψ`-score vanishes across `Λ`, and any score limit `(ψ₀, lam₀)` satisfies `ψ₀ = ψStar`.
Here consistency holds unconditionally from `expGammaFitted_scoreLimit_consistent` without the
strict-concavity assumption invoked by `propConsistencyPairs_real` (which fails for
`expGammaFittedLogLik`; see `not_strictConcaveOn_expGammaFittedLogLik`). -/
theorem exExpMP_propConsistencyPairs (ν_true : Measure PosRate) [IsProbabilityMeasure ν_true]
    {ψ₀ ψStar : ℝ} {lam₀ : EuclideanSpace ℝ (Fin 2)} (hψStar : 0 < ψStar)
    (hlim : IsScoreLimit
      (marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
        (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar)
      expGammaFittedLogLik (Ioi 0)
      {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1} ψ₀ lam₀) :
    let μ_pair := marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
      (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar
    let Λ := {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1}
    IsLocalMOrthogonalPsi μ_pair expGammaFittedLogLik ψStar Λ ∧
      (∀ lam ∈ Λ, expectedScorePsi μ_pair expGammaFittedLogLik ψStar lam = 0) ∧
      ψ₀ = ψStar :=
  ⟨isLocalMOrthogonalPsi_expGammaFitted ν_true hψStar,
   fun _ hlam ↦ expectedScorePsi_expGammaFitted_eq_zero ν_true hψStar hlam.1 hlam.2,
   expGammaFitted_scoreLimit_consistent ν_true hψStar hlim⟩

private lemma expGammaFittedLogLik_at_one_one (t : ℝ) (y : ℝ × ℝ) :
    expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y =
      Real.log 2 + Real.log t - 3 * Real.log (y.1 + y.2 + t) := by
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  rw [expGammaFittedLogLik_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.Gamma_one, Real.log_one,
    sub_zero, one_mul, mul_one, div_one, show (1 : ℝ) + 2 = 3 by norm_num, hG3]

private lemma expGammaFittedLogLik_midpoint_diff_eq {M : ℝ} (hM : 0 < M) {y : ℝ × ℝ}
    (hs_nonneg : 0 ≤ y.1 + y.2) :
    expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 5 / 2 * M]) y -
        ((1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, M]) y +
          (1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 4 * M]) y) =
      Real.log (5 / 4) -
        (3 / 2) * Real.log ((y.1 + y.2 + 5 / 2 * M) ^ 2 /
          ((y.1 + y.2 + M) * (y.1 + y.2 + 4 * M))) := by
  set s := y.1 + y.2
  have hs1 : 0 < s + M := by linarith
  have hs4 : 0 < s + 4 * M := by linarith
  have hsMid : 0 < s + 5 / 2 * M := by linarith
  have hlog_num : Real.log (5 / 2 * M) - (1 / 2) * Real.log M - (1 / 2) * Real.log (4 * M) =
      Real.log (5 / 4) := by
    rw [Real.log_mul (by norm_num) hM.ne', Real.log_mul (by norm_num) hM.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (pow_ne_zero 2 two_ne_zero), Real.log_pow]
    push_cast; ring
  have hlog_den : Real.log ((s + 5 / 2 * M) ^ 2 / ((s + M) * (s + 4 * M))) =
      2 * Real.log (s + 5 / 2 * M) - (Real.log (s + M) + Real.log (s + 4 * M)) := by
    rw [Real.log_div (pow_pos hsMid 2).ne' (mul_pos hs1 hs4).ne', Real.log_pow,
      Real.log_mul hs1.ne' hs4.ne']
    push_cast; ring
  rw [expGammaFittedLogLik_at_one_one, expGammaFittedLogLik_at_one_one,
    expGammaFittedLogLik_at_one_one, hlog_den]
  linarith [hlog_num]

private lemma expGammaFittedLogLik_midpoint_diff_le {M : ℝ} (hM : 0 < M) {y : ℝ × ℝ}
    (hs_nonneg : 0 ≤ y.1 + y.2) :
    expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 5 / 2 * M]) y -
        ((1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, M]) y +
          (1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 4 * M]) y) ≤
      Real.log (5 / 4) ∧
    (y.1 + y.2 ≤ M →
      expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 5 / 2 * M]) y -
        ((1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, M]) y +
          (1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 4 * M]) y) ≤
        Real.log (5 / 4) - (3 / 2) * Real.log (49 / 40)) := by
  set s := y.1 + y.2
  have hs1 : 0 < s + M := by linarith
  have hs4 : 0 < s + 4 * M := by linarith
  have hden_pos : 0 < (s + M) * (s + 4 * M) := mul_pos hs1 hs4
  have hge1 : 1 ≤ (s + 5 / 2 * M) ^ 2 / ((s + M) * (s + 4 * M)) :=
    (one_le_div hden_pos).mpr (by nlinarith [sq_pos_of_pos hM])
  have heq := expGammaFittedLogLik_midpoint_diff_eq hM hs_nonneg
  refine ⟨?_, fun hsM ↦ ?_⟩
  · have hlog_nn : 0 ≤ Real.log ((s + 5 / 2 * M) ^ 2 / ((s + M) * (s + 4 * M))) :=
      Real.log_nonneg hge1
    linarith
  · have hge49 : (49 / 40 : ℝ) ≤ (s + 5 / 2 * M) ^ 2 / ((s + M) * (s + 4 * M)) :=
      (le_div_iff₀ hden_pos).mpr
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hsM) (by linarith : 0 ≤ 6 * M + s)])
    have hlog49 : Real.log (49 / 40) ≤
        Real.log ((s + 5 / 2 * M) ^ 2 / ((s + M) * (s + 4 * M))) :=
      Real.log_le_log (by norm_num) hge49
    linarith

private lemma midpoint_toLp2 (M : ℝ) :
    (1 / 2 : ℝ) • ((1 : ℝ), WithLp.toLp 2 ![1, M]) +
        (1 / 2 : ℝ) • ((1 : ℝ), WithLp.toLp 2 ![1, 4 * M]) =
      ((1 : ℝ), WithLp.toLp 2 ![1, 5 / 2 * M]) := by
  ext i
  · simp; norm_num
  · fin_cases i <;> simp <;> ring

private lemma log_5_4_lt_3_2_log_49_40 :
    Real.log (5 / 4) < (3 / 2 : ℝ) * Real.log (49 / 40) := by
  have hpow : ((5 / 4 : ℝ) ^ 2) < ((49 / 40 : ℝ) ^ 3) := by norm_num
  have hlog := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Pointwise non-concavity of `expGammaFittedLogLik` on `(0, ∞) × (0, ∞)²`: for every nonnegative
observation pair `(y₁, y₀)`, `expGammaFittedLogLik` fails to be concave (and hence fails to be
strictly concave) along the rate parameter `ρ = lam 1` at `ψ = 1, κ = 1`. -/
theorem not_concaveOn_expGammaFittedLogLik_pointwise {y : ℝ × ℝ}
    (hy₁ : 0 ≤ y.1) (hy₀ : 0 ≤ y.2) :
    ¬ ConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1})
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ expGammaFittedLogLik p.1 p.2 y) := by
  intro hconc
  let M : ℝ := y.1 + y.2 + 1
  have hM : 0 < M := by dsimp [M]; linarith
  let p₁ : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![1, M])
  let p₂ : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![1, 4 * M])
  have hp₁ : p₁ ∈ Ioi (0 : ℝ) ×ˢ {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1} :=
    ⟨one_pos, one_pos, hM⟩
  have hp₂ : p₂ ∈ Ioi (0 : ℝ) ×ˢ {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1} :=
    ⟨one_pos, one_pos, show 0 < 4 * M by positivity⟩
  have hineq := hconc.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [midpoint_toLp2] at hineq
  have hdiff := (expGammaFittedLogLik_midpoint_diff_le hM (add_nonneg hy₁ hy₀)).2
    (by dsimp [M]; linarith)
  have hlt := log_5_4_lt_3_2_log_49_40
  change (1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, M]) y +
      (1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 4 * M]) y ≤
    expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 5 / 2 * M]) y at hineq
  linarith

/-- Pointwise failure of strict concavity of `expGammaFittedLogLik` on `(0, ∞) × (0, ∞)²` for every
nonnegative observation pair `y`. -/
theorem not_strictConcaveOn_expGammaFittedLogLik_pointwise {y : ℝ × ℝ}
    (hy₁ : 0 ≤ y.1) (hy₀ : 0 ≤ y.2) :
    ¬ StrictConcaveOn ℝ
      (Ioi (0 : ℝ) ×ˢ {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1})
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ expGammaFittedLogLik p.1 p.2 y) :=
  fun hstrict ↦ not_concaveOn_expGammaFittedLogLik_pointwise hy₁ hy₀ hstrict.concaveOn

private lemma integrable_logSum_iff (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y : ℝ × ℝ ∂μ, 0 < y.1 ∧ 0 < y.2) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ × ℝ ↦ Real.log (y.1 + y.2 + t)) μ ↔
      Integrable (fun y : ℝ × ℝ ↦ Real.log (y.1 + y.2 + 1)) μ := by
  have hm : ∀ u : ℝ, Measurable (fun y : ℝ × ℝ ↦ Real.log (y.1 + y.2 + u)) := fun u ↦
    Real.measurable_log.comp ((measurable_fst.add measurable_snd).add_const u)
  have hdiff_int : Integrable (fun y : ℝ × ℝ ↦
      Real.log (y.1 + y.2 + t) - Real.log (y.1 + y.2 + 1)) μ := by
    refine (integrable_const |Real.log t|).mono' ((hm t).sub (hm 1)).aestronglyMeasurable ?_
    filter_upwards [hae] with y ⟨hy₁, hy₀⟩
    set s := y.1 + y.2
    have hs : 0 < s := add_pos hy₁ hy₀
    have hs1 : 0 < s + 1 := by linarith
    have hst : 0 < s + t := by linarith
    rw [Real.norm_eq_abs, abs_le]
    by_cases ht1 : 1 ≤ t
    · have h1 : Real.log (s + 1) ≤ Real.log (s + t) := Real.log_le_log hs1 (by linarith)
      have h2 : Real.log (s + t) ≤ Real.log t + Real.log (s + 1) := by
        rw [← Real.log_mul ht.ne' hs1.ne']
        exact Real.log_le_log hst (by nlinarith)
      exact ⟨by linarith [abs_nonneg (Real.log t)], by linarith [le_abs_self (Real.log t)]⟩
    · have hlt : t < 1 := lt_of_not_ge ht1
      have h1 : Real.log t + Real.log (s + 1) ≤ Real.log (s + t) := by
        rw [← Real.log_mul ht.ne' hs1.ne']
        exact Real.log_le_log (mul_pos ht hs1) (by nlinarith)
      have h2 : Real.log (s + t) ≤ Real.log (s + 1) := Real.log_le_log hst (by linarith)
      exact ⟨by linarith [neg_abs_le (Real.log t)], by linarith [abs_nonneg (Real.log t)]⟩
  constructor
  · intro hint
    exact (hint.sub hdiff_int).congr (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
  · intro hint
    exact (hdiff_int.add hint).congr (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)

private lemma integrable_expGammaFittedLogLik_at_one_iff (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (hae : ∀ᵐ y : ℝ × ℝ ∂μ, 0 < y.1 ∧ 0 < y.2) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ × ℝ ↦ expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y) μ ↔
      Integrable (fun y : ℝ × ℝ ↦ Real.log (y.1 + y.2 + 1)) μ := by
  have heq : (fun y : ℝ × ℝ ↦ expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y) =
      fun y ↦ Real.log 2 + Real.log t - 3 * Real.log (y.1 + y.2 + t) :=
    funext fun y ↦ expGammaFittedLogLik_at_one_one t y
  rw [heq, ← integrable_logSum_iff μ hae ht]
  constructor
  · intro hint
    exact (((integrable_const (Real.log 2 + Real.log t)).sub hint).const_mul (3⁻¹ : ℝ)).congr
      (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
  · intro hint
    exact (integrable_const (Real.log 2 + Real.log t)).sub (hint.const_mul 3)

/-- Failure of strict concavity along the rate coordinate `ρ` for `expGammaFittedLogLik` shifted
by a constant `c₀ : ℝ`, under every true random-effects probability measure `ν_true` on `PosRate`
and `ψStar > 0`. -/
theorem not_strictConcaveOn_expGammaFittedLogLik_rho_add_const (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψStar : ℝ} (hψStar : 0 < ψStar) (c₀ : ℝ) :
    ¬ StrictConcaveOn ℝ (Ioi (0 : ℝ))
      (fun t : ℝ ↦
        ∫ y, (expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y + c₀)
          ∂(marginalPairMeasure ν_true (fun ψ γ y' ↦ expPosPDF (gExpRate ψ • γ) y')
            (fun ψ γ y' ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y') ψStar)) := by
  let μ_pair := expPairMeas ν_true ψStar
  change ¬ StrictConcaveOn ℝ (Ioi (0 : ℝ))
    (fun t : ℝ ↦ ∫ y, (expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y + c₀) ∂μ_pair)
  have : IsProbabilityMeasure μ_pair :=
    isProbabilityMeasure_marginalPairMeasure_expPosPDF ν_true hψStar
  have hae : ∀ᵐ y : ℝ × ℝ ∂μ_pair, 0 < y.1 ∧ 0 < y.2 :=
    ae_pos_marginalPairMeasure_expPosPDF ν_true hψStar
  intro hstrict
  by_cases hint1 : Integrable (fun y : ℝ × ℝ ↦ Real.log (y.1 + y.2 + 1)) μ_pair
  · let E : ℕ → Set (ℝ × ℝ) := fun n ↦ {y : ℝ × ℝ | y.1 + y.2 ≤ (n + 1 : ℝ)}
    have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    have hE_mono : Monotone E := fun m n hmn y hy ↦ by
      have hm : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      exact le_trans (show y.1 + y.2 ≤ (m : ℝ) + 1 from hy) (by linarith)
    have hE_univ : (⋃ n, E n) = univ := eq_univ_of_forall fun y ↦ by
      rcases exists_nat_ge (y.1 + y.2) with ⟨n, hn⟩
      exact mem_iUnion.mpr ⟨n, show y.1 + y.2 ≤ (n + 1 : ℝ) by linarith⟩
    have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ_pair) hE_mono
    rw [hE_univ, measure_univ] at htend
    have h56 : ENNReal.ofReal (5 / 6) < 1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num : (5 / 6 : ℝ) < 1)
    rcases (show ∀ᶠ n in atTop, ENNReal.ofReal (5 / 6) < μ_pair (E n) from
        htend (Ioi_mem_nhds h56)).exists with ⟨n, hn⟩
    have hn_real : (5 / 6 : ℝ) ≤ μ_pair.real (E n) := by
      have htr := ENNReal.toReal_mono (measure_ne_top μ_pair (E n)) (le_of_lt hn)
      rwa [ENNReal.toReal_ofReal (by norm_num), ← Measure.real_def] at htr
    let M : ℝ := (n + 1 : ℝ)
    have hM : 0 < M := by positivity
    have hineq := hstrict.2 hM (by positivity : 0 < 4 * M) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • (4 * M) = 5 / 2 * M by simp; ring] at hineq
    dsimp only at hineq
    have hint : ∀ {t : ℝ}, 0 < t →
        Integrable (fun y ↦ expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y) μ_pair :=
      fun ht ↦ (integrable_expGammaFittedLogLik_at_one_iff μ_pair hae ht).mpr hint1
    have hshift : ∀ {t : ℝ}, 0 < t →
        (∫ y, (expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y + c₀) ∂μ_pair) =
          (∫ y, expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y ∂μ_pair) + c₀ := fun ht ↦ by
      rw [integral_add (hint ht) (integrable_const c₀), integral_const]; simp
    rw [hshift hM, hshift (by positivity : 0 < 4 * M), hshift (by positivity : 0 < 5 / 2 * M)]
      at hineq
    let c : ℝ := -(3 / 2 : ℝ) * Real.log (49 / 40)
    let U : ℝ × ℝ → ℝ := fun y ↦ (E n).indicator (fun _ ↦ c) y + Real.log (5 / 4)
    have hU_ind_int : Integrable ((E n).indicator fun _ ↦ c) μ_pair :=
      (integrableOn_const (hs := measure_ne_top μ_pair (E n))).integrable_indicator (hE_meas n)
    have hM_int := hint hM; have h4_int := hint (by positivity : 0 < 4 * M)
    have hMid_int := hint (by positivity : 0 < 5 / 2 * M)
    have hLHS_eq :
        ∫ y, (expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 5 / 2 * M]) y -
          ((1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, M]) y +
            (1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 4 * M]) y)) ∂μ_pair =
        (∫ y, expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 5 / 2 * M]) y ∂μ_pair) -
          ((1 / 2 : ℝ) * ∫ y, expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, M]) y ∂μ_pair +
            (1 / 2 : ℝ) *
              ∫ y, expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 4 * M]) y ∂μ_pair) :=
      (integral_sub hMid_int ((hM_int.const_mul (1 / 2)).add (h4_int.const_mul (1 / 2)))).trans
        (congrArg (_ - ·)
          ((integral_add (hM_int.const_mul (1 / 2)) (h4_int.const_mul (1 / 2))).trans
            (by rw [integral_const_mul, integral_const_mul])))
    have hmono : ∫ y, (expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 5 / 2 * M]) y -
          ((1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, M]) y +
            (1 / 2 : ℝ) * expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, 4 * M]) y)) ∂μ_pair ≤
        ∫ y, U y ∂μ_pair := by
      refine integral_mono_ae (hMid_int.sub ((hM_int.const_mul _).add (h4_int.const_mul _)))
        (hU_ind_int.add (integrable_const _)) ?_
      filter_upwards [hae] with y ⟨hy₁, hy₀⟩
      have hle := expGammaFittedLogLik_midpoint_diff_le hM (add_nonneg hy₁.le hy₀.le)
      dsimp [U]; by_cases hyE : y ∈ E n
      · rw [Set.indicator_of_mem hyE]; have h2 := hle.2 hyE; dsimp [c]; linarith
      · rw [Set.indicator_of_notMem hyE, zero_add]; exact hle.1
    have hU_val : ∫ y, U y ∂μ_pair = c * μ_pair.real (E n) + Real.log (5 / 4) := by
      dsimp [U]
      rw [integral_add hU_ind_int (integrable_const _), integral_indicator (hE_meas n),
        setIntegral_const, smul_eq_mul, integral_const]
      simp [Measure.real_def, measure_univ, mul_comm]
    have hc_le : c * μ_pair.real (E n) ≤ c * (5 / 6) :=
      mul_le_mul_of_nonpos_left hn_real (by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 49 / 40); dsimp [c]; linarith)
    have hneg_rhs : -(5 / 4 : ℝ) * Real.log (49 / 40) + Real.log (5 / 4) < 0 := by
      have hlog := Real.log_lt_log (by norm_num)
        (by norm_num : ((5 / 4 : ℝ) ^ 4) < ((49 / 40 : ℝ) ^ 5))
      rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
    simp only [smul_eq_mul] at hineq
    linarith [hLHS_eq, hmono, hU_val, show c * (5 / 6) = -(5 / 4) * Real.log (49 / 40) by
      dsimp [c]; ring]
  · have hnot : ∀ {t : ℝ}, 0 < t →
        ¬ Integrable (fun y : ℝ × ℝ ↦ expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y + c₀)
          μ_pair := fun ht hadd ↦
      hint1 ((integrable_expGammaFittedLogLik_at_one_iff μ_pair hae ht).mp
        ((integrable_add_const_iff (c := c₀)).mp hadd))
    have hineq := hstrict.2 one_pos (by norm_num : (0 : ℝ) < 4) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ) = 5 / 2 by simp; norm_num] at hineq
    dsimp only at hineq
    rw [integral_undef (hnot one_pos), integral_undef (hnot (by norm_num)),
      integral_undef (hnot (by norm_num))] at hineq
    simp at hineq

/-- Failure of strict concavity of the expected fitted gamma-mixture log-likelihood on
`(0, ∞) × (0, ∞)²` under every true random-effects probability measure `ν_true` on `PosRate` and
every `ψStar > 0`. In particular, the strict-concavity hypothesis of `propConsistencyPairs_real` is
never satisfied by `expGammaFittedLogLik`, even though score consistency holds unconditionally. -/
theorem not_strictConcaveOn_expGammaFittedLogLik (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true] {ψStar : ℝ} (hψStar : 0 < ψStar) :
    ¬ StrictConcaveOn ℝ
      (Ioi (0 : ℝ) ×ˢ {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1})
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ∫ y, expGammaFittedLogLik p.1 p.2 y
          ∂(marginalPairMeasure ν_true (fun ψ γ y' ↦ expPosPDF (gExpRate ψ • γ) y')
            (fun ψ γ y' ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y') ψStar)) := by
  intro hstrict
  refine not_strictConcaveOn_expGammaFittedLogLik_rho_add_const ν_true hψStar 0 ?_
  refine ⟨convex_Ioi 0, fun t₁ ht₁ t₂ ht₂ hne a b ha hb hab ↦ ?_⟩
  have hineq := hstrict.2 (x := (1, WithLp.toLp 2 ![1, t₁])) ⟨one_pos, one_pos, ht₁⟩
    (y := (1, WithLp.toLp 2 ![1, t₂])) ⟨one_pos, one_pos, ht₂⟩
    (fun heq ↦ hne (by simpa using congrArg (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) heq))
    ha hb hab
  have hmid : a • ((1 : ℝ), WithLp.toLp 2 ![1, t₁]) + b • ((1 : ℝ), WithLp.toLp 2 ![1, t₂]) =
      (1, WithLp.toLp 2 ![1, a • t₁ + b • t₂]) := by
    ext i
    · simp [smul_eq_mul]; linarith
    · fin_cases i
      · simp [smul_eq_mul]; linarith
      · simp [smul_eq_mul]
  rw [hmid] at hineq; simpa using hineq

/-! ### Non-symmetric rates `(γ θ, γ)` (`main.tex:454-456`, Remark 2.1) -/

/-- Marginal joint pair density under the non-symmetric exponential rates `(γ θ, γ)` with
`Gamma(κ, ρ)` random effects: `Γ(κ + 2) ρ^κ θ / (Γ(κ) (y₁ θ + y₀ + ρ)^(κ + 2))`. -/
noncomputable def expNonsymFittedDensity (θ κ ρ y₁ y₀ : ℝ) : ℝ :=
  Real.Gamma (κ + 2) * ρ ^ κ * θ / (Real.Gamma κ * (y₁ * θ + y₀ + ρ) ^ (κ + 2))

/-- Definition lemma for `expNonsymFittedDensity`. -/
theorem expNonsymFittedDensity_def (θ κ ρ y₁ y₀ : ℝ) :
    expNonsymFittedDensity θ κ ρ y₁ y₀ =
      Real.Gamma (κ + 2) * ρ ^ κ * θ / (Real.Gamma κ * (y₁ * θ + y₀ + ρ) ^ (κ + 2)) := by rfl

/-- Single-pair log-likelihood under the non-symmetric rates `(γ θ, γ)` with free nuisance vector
`lam = (κ, ρ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def expNonsymLogLik2 (θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ) : ℝ :=
  Real.log (Real.Gamma (lam 0 + 2)) - Real.log (Real.Gamma (lam 0)) +
    lam 0 * Real.log (lam 1) + Real.log θ - (lam 0 + 2) * Real.log (y.1 * θ + y.2 + lam 1)

/-- Unapplied definition lemma for `expNonsymLogLik2`. -/
theorem expNonsymLogLik2_def :
    expNonsymLogLik2 = fun θ lam y ↦
      Real.log (Real.Gamma (lam 0 + 2)) - Real.log (Real.Gamma (lam 0)) +
        lam 0 * Real.log (lam 1) + Real.log θ - (lam 0 + 2) * Real.log (y.1 * θ + y.2 + lam 1) := by
  rfl

/-- Pointwise evaluation of `expNonsymLogLik2`. -/
@[simp]
theorem expNonsymLogLik2_apply (θ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ) :
    expNonsymLogLik2 θ lam y =
      Real.log (Real.Gamma (lam 0 + 2)) - Real.log (Real.Gamma (lam 0)) +
        lam 0 * Real.log (lam 1) + Real.log θ - (lam 0 + 2) * Real.log (y.1 * θ + y.2 + lam 1) := by
  rfl

/-- Reparametrization identity: for `θ > 0, κ > 0, ρ > 0` and `y₁, y₀ ≥ 0`, the non-symmetric
fitted density with `(θ, κ, ρ)` equals `expGammaFittedDensity (√θ) κ (ρ / √θ) y₁ y₀`, and the
corresponding log-likelihoods match. -/
theorem expNonsymFittedDensity_eq_sym {θ κ ρ y₁ y₀ : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hρ : 0 < ρ) (hy₁ : 0 ≤ y₁) (hy₀ : 0 ≤ y₀) :
    expNonsymFittedDensity θ κ ρ y₁ y₀ =
      expGammaFittedDensity (Real.sqrt θ) κ (ρ / Real.sqrt θ) y₁ y₀ ∧
    expNonsymLogLik2 θ (WithLp.toLp 2 ![κ, ρ]) (y₁, y₀) =
      expGammaFittedLogLik (Real.sqrt θ) (WithLp.toLp 2 ![κ, ρ / Real.sqrt θ]) (y₁, y₀) := by
  set ψ : ℝ := Real.sqrt θ; have hψ : 0 < ψ := Real.sqrt_pos.mpr hθ
  have hψ2 : ψ ^ 2 = θ := Real.sq_sqrt hθ.le
  have hG2 := Real.Gamma_pos_of_pos (show 0 < κ + 2 by linarith)
  have hG0 := Real.Gamma_pos_of_pos hκ
  have hlin : y₁ * θ + y₀ + ρ = ψ * (y₁ * ψ + y₀ / ψ + ρ / ψ) := by
    field_simp [hψ.ne']; rw [hψ2]
  have hs_sym : 0 < y₁ * ψ + y₀ / ψ + ρ / ψ := by positivity
  have hs_ns : 0 < y₁ * θ + y₀ + ρ := by positivity
  have hdens : expNonsymFittedDensity θ κ ρ y₁ y₀ = expGammaFittedDensity ψ κ (ρ / ψ) y₁ y₀ := by
    rw [expNonsymFittedDensity_def, expGammaFittedDensity_def, hlin, Real.mul_rpow hψ.le hs_sym.le,
      Real.div_rpow hρ.le hψ.le, Real.rpow_add hψ, Real.rpow_two, hψ2]
    field_simp [hG0.ne', (Real.rpow_pos_of_pos hψ κ).ne', (Real.rpow_pos_of_pos hs_sym _).ne',
      hθ.ne']
  refine ⟨hdens, ?_⟩
  have hr := Real.rpow_pos_of_pos hρ κ; have hS := Real.rpow_pos_of_pos hs_ns (κ + 2)
  rw [show expNonsymLogLik2 θ (WithLp.toLp 2 ![κ, ρ]) (y₁, y₀) =
      Real.log (expNonsymFittedDensity θ κ ρ y₁ y₀) by
    rw [expNonsymFittedDensity_def,
      Real.log_div (mul_pos (mul_pos hG2 hr) hθ).ne' (mul_pos hG0 hS).ne',
      Real.log_mul (mul_pos hG2 hr).ne' hθ.ne', Real.log_mul hG2.ne' hr.ne',
      Real.log_mul hG0.ne' hS.ne', Real.log_rpow hρ, Real.log_rpow hs_ns, expNonsymLogLik2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring, hdens]
  simpa [ψ] using (expGammaFittedLogLik_eq_log_density (lam := WithLp.toLp 2 ![κ, ρ / ψ])
    (y := (y₁, y₀)) hψ (by simp [hκ]) (by simp [div_pos hρ hψ]) hy₁ hy₀).symm

private lemma prod_expMeasure1_coord_int :
    Integrable (fun u : ℝ × ℝ ↦ u.1) ((expMeasure 1).prod (expMeasure 1)) ∧
    Integrable (fun u : ℝ × ℝ ↦ u.2) ((expMeasure 1).prod (expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hid : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
  exact ⟨by simpa using hid.mul_prod (integrable_const (1 : ℝ)),
    by simpa using (integrable_const (1 : ℝ)).mul_prod hid⟩

private noncomputable def scalePosRate (c : ℝ) (hc : 0 < c) (γ : PosRate) : PosRate :=
  ⟨γ.1 * c, mul_pos γ.2 hc⟩

private lemma marginalPairMeasure_nonsym_eq_sym (ν_true : Measure PosRate)
    {θStar : ℝ} (hθStar : 0 < θStar) :
    marginalPairMeasure ν_true (fun θ γ y ↦ exponentialPDFReal (γ.1 * θ) y)
      (fun _ γ y ↦ exponentialPDFReal γ.1 y) θStar =
      expPairMeas (ν_true.map (scalePosRate (Real.sqrt θStar) (Real.sqrt_pos.mpr hθStar)))
        (Real.sqrt θStar) := by
  have hψS : 0 < Real.sqrt θStar := Real.sqrt_pos.mpr hθStar
  have hsc : Measurable (scalePosRate (Real.sqrt θStar) hψS) :=
    (measurable_subtype_coe.mul_const _).subtype_mk
  rw [expPairMeas, marginalPairMeasure_def, marginalPairMeasure_def]; congr 1; ext p; congr 1
  rw [marginalPairDensity_def, marginalPairDensity_def]
  have hm_p : Measurable (fun γ : PosRate ↦ expPosPDF (gExpRate (Real.sqrt θStar) • γ) p.1 *
      expPosPDF ((gExpRate (Real.sqrt θStar))⁻¹ • γ) p.2) := by
    rw [show (fun γ : PosRate ↦ expPosPDF (gExpRate (Real.sqrt θStar) • γ) p.1 *
        expPosPDF ((gExpRate (Real.sqrt θStar))⁻¹ • γ) p.2) = fun γ ↦
        exponentialPDFReal (Real.sqrt θStar * γ.1) p.1 *
          exponentialPDFReal (γ.1 / Real.sqrt θStar) p.2 from funext fun γ ↦ by
      rw [expPosPDF_def, expPosPDF_def, gExpRate_smul_posRate_coe hψS,
        gExpRate_inv_smul_posRate_coe hψS]]
    exact (measurable_exponentialPDFReal_uncurry.comp
      ((measurable_const.mul measurable_subtype_coe).prodMk measurable_const)).mul
      (measurable_exponentialPDFReal_uncurry.comp
        ((measurable_subtype_coe.div_const _).prodMk measurable_const))
  rw [integral_map hsc.aemeasurable hm_p.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
  dsimp only [scalePosRate]
  rw [expPosPDF_def, expPosPDF_def, gExpRate_smul_posRate_coe hψS,
    gExpRate_inv_smul_posRate_coe hψS, mul_div_cancel_right₀ γ.1 hψS.ne',
    show Real.sqrt θStar * (γ.1 * Real.sqrt θStar) = γ.1 * (Real.sqrt θStar * Real.sqrt θStar)
      by ring, Real.mul_self_sqrt hθStar.le]

private lemma fderiv_expNonsymLogLik2_theta {θ : ℝ} {lam : EuclideanSpace ℝ (Fin 2)} {y : ℝ × ℝ}
    (hθ : 0 < θ) (hρ : 0 < lam 1) (hy₁ : 0 ≤ y.1) (hy₀ : 0 ≤ y.2) :
    fderiv ℝ (fun θ' ↦ expNonsymLogLik2 θ' lam y) θ =
      (1 / θ - (lam 0 + 2) * y.1 / (y.1 * θ + y.2 + lam 1)) • (1 : ℝ →L[ℝ] ℝ) := by
  have hs : y.1 * θ + y.2 + lam 1 ≠ 0 := by positivity
  have hbot : HasDerivAt (fun θ' : ℝ ↦ y.1 * θ' + y.2 + lam 1) y.1 θ := by
    convert (((hasDerivAt_id θ).const_mul y.1).add_const y.2).add_const (lam 1) using 1
    · ext θ'; simp
    · ring
  let c := Real.log (Real.Gamma (lam 0 + 2)) - Real.log (Real.Gamma (lam 0)) +
    lam 0 * Real.log (lam 1)
  have hd : HasDerivAt (fun θ' ↦ expNonsymLogLik2 θ' lam y)
      (1 / θ - (lam 0 + 2) * y.1 / (y.1 * θ + y.2 + lam 1)) θ := by
    convert ((hasDerivAt_const θ c).add (Real.hasDerivAt_log hθ.ne')).sub
      ((hbot.log hs).const_mul (lam 0 + 2)) using 1
    · ext θ'; simp [expNonsymLogLik2_apply, c]
    · ring
  rw [hd.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext fun v ↦ by
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]

private lemma fderiv_expNonsymLogLik2_lam {θ : ℝ} {lam : EuclideanSpace ℝ (Fin 2)} {y : ℝ × ℝ}
    (hθ : 0 < θ) (hκ : 0 < lam 0) (hρ : 0 < lam 1) (hy₁ : 0 ≤ y.1) (hy₀ : 0 ≤ y.2) :
    fderiv ℝ (fun lam' ↦ expNonsymLogLik2 θ lam' y) lam =
      (Real.digamma (lam 0 + 2) - Real.digamma (lam 0) + Real.log (lam 1) -
          Real.log (y.1 * θ + y.2 + lam 1)) • EuclideanSpace.proj (0 : Fin 2) +
        (lam 0 / lam 1 - (lam 0 + 2) / (y.1 * θ + y.2 + lam 1)) •
          EuclideanSpace.proj (1 : Fin 2) := by
  let p0 := EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)
  let p1 := EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)
  have hs : y.1 * θ + y.2 + lam 1 ≠ 0 := by positivity
  have hg2 : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (lam 0 + 2)) (p0 lam + 2) :=
    Real.hasDerivAt_log_Gamma fun m ↦ by
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m; change lam 0 + 2 ≠ -(m : ℝ); linarith
  have hg0 : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (lam 0)) (p0 lam) :=
    Real.hasDerivAt_log_Gamma fun m ↦ by
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m; change lam 0 ≠ -(m : ℝ); linarith
  let hlogG2 := hg2.comp_hasFDerivAt lam (p0.hasFDerivAt.add_const 2)
  let hlogG0 := hg0.comp_hasFDerivAt lam p0.hasFDerivAt
  let hlogρ := (Real.hasDerivAt_log hρ.ne').comp_hasFDerivAt lam p1.hasFDerivAt
  let hlogDen := (Real.hasDerivAt_log hs).comp_hasFDerivAt lam
    (p1.hasFDerivAt.const_add (y.1 * θ + y.2))
  let hall := (((hlogG2.fun_sub hlogG0).fun_add (p0.hasFDerivAt.fun_mul hlogρ)).fun_add
    (hasFDerivAt_const (Real.log θ) lam)).fun_sub
    ((p0.hasFDerivAt.add_const 2).fun_mul hlogDen)
  have hall' : HasFDerivAt (fun lam' ↦ expNonsymLogLik2 θ lam' y) _ lam :=
    hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam' ↦ by
      simp [expNonsymLogLik2_apply, p0, p1])
  rw [hall'.fderiv]
  ext w; simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
  change (Real.digamma (lam 0 + 2) * w 0 - Real.digamma (lam 0) * w 0 +
      (lam 0 * ((lam 1)⁻¹ * w 1) + Real.log (lam 1) * w 0) + 0) -
      ((lam 0 + 2) * ((y.1 * θ + y.2 + lam 1)⁻¹ * w 1) +
        Real.log (y.1 * θ + y.2 + lam 1) * w 0) =
    (Real.digamma (lam 0 + 2) - Real.digamma (lam 0) + Real.log (lam 1) -
        Real.log (y.1 * θ + y.2 + lam 1)) * w 0 +
      (lam 0 / lam 1 - (lam 0 + 2) / (y.1 * θ + y.2 + lam 1)) * w 1
  field_simp [hρ.ne', hs]; ring

private lemma integrable_log_nonsym (ν : Measure PosRate) [IsProbabilityMeasure ν]
    (hlog : Integrable (fun γ : PosRate ↦ Real.log γ.1) ν)
    {θ ψStar ρ : ℝ} (hθ : 0 < θ) (hψS : 0 < ψStar) (hρ : 0 < ρ) :
    Integrable (fun y : ℝ × ℝ ↦ Real.log (y.1 * θ + y.2 + ρ))
      ((symPairProd ν).map (symPairPhi ψStar)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (symPairProd ν) := isProbabilityMeasure_symPairProd ν
  have hm : Measurable (fun y : ℝ × ℝ ↦ Real.log (y.1 * θ + y.2 + ρ)) :=
    Real.measurable_log.comp (((measurable_fst.mul_const θ).add measurable_snd).add_const ρ)
  rw [integrable_map_measure hm.aestronglyMeasurable (measurable_symPairPhi ψStar).aemeasurable]
  have hu1 : Integrable (fun q : PosRate × (ℝ × ℝ) ↦ q.2.1) (symPairProd ν) := by
    simpa [symPairProd] using (integrable_const (1 : ℝ)).mul_prod prod_expMeasure1_coord_int.1
  have hu0 : Integrable (fun q : PosRate × (ℝ × ℝ) ↦ q.2.2) (symPairProd ν) := by
    simpa [symPairProd] using (integrable_const (1 : ℝ)).mul_prod prod_expMeasure1_coord_int.2
  have hlog_prod : Integrable (fun q : PosRate × (ℝ × ℝ) ↦ |Real.log q.1.1|) (symPairProd ν) := by
    simpa [symPairProd] using hlog.abs.mul_prod (integrable_const (1 : ℝ))
  refine (((integrable_const |Real.log ρ|).add
    (((hu1.const_mul (θ / ψStar)).add (hu0.const_mul ψStar)).div_const ρ)).add hlog_prod).mono'
    (hm.comp (measurable_symPairPhi ψStar)).aestronglyMeasurable ?_
  filter_upwards [ae_pos_expProd ν] with q ⟨hq1, hq0⟩
  dsimp [Function.comp, symPairPhi]; have hγ := q.1.2
  let u := θ / ψStar * q.2.1 + ψStar * q.2.2
  let t := q.2.1 / (ψStar * q.1.1) * θ + q.2.2 / (q.1.1 / ψStar) + ρ; let m := min q.1.1 1
  have hm_pos : 0 < m := lt_min hγ zero_lt_one
  have ht_ge : ρ ≤ t := by
    dsimp [t]
    linarith [show 0 ≤ q.2.1 / (ψStar * q.1.1) * θ + q.2.2 / (q.1.1 / ψStar) by positivity]
  have hlin_t : t = u / q.1.1 + ρ := by dsimp [t, u]; field_simp [hψS.ne', hγ.ne']
  have h1pos : 0 < 1 + u / ρ := by dsimp [u]; positivity
  have hu0_nn : 0 ≤ u := by dsimp [u]; positivity
  have ht_le : t ≤ (ρ / m) * (1 + u / ρ) := by
    rw [hlin_t, show (ρ / m) * (1 + u / ρ) = u / m + ρ / m by field_simp [hρ.ne', hm_pos.ne']; ring]
    exact add_le_add (div_le_div_of_nonneg_left hu0_nn hm_pos (min_le_left _ _))
      (le_div_self hρ.le hm_pos (min_le_right _ _))
  have hlogm_neg : -Real.log m ≤ |Real.log q.1.1| := by
    by_cases hγ1 : 1 ≤ q.1.1
    · rw [show m = 1 from min_eq_right hγ1, Real.log_one, neg_zero]; exact abs_nonneg _
    · rw [show m = q.1.1 from min_eq_left (le_of_not_ge hγ1),
        ← abs_of_nonpos (Real.log_nonpos hγ.le (le_of_not_ge hγ1))]
  have hlow : Real.log ρ ≤ Real.log t := Real.log_le_log hρ ht_ge
  have hup : Real.log t ≤ Real.log ρ + u / ρ + |Real.log q.1.1| := calc
    Real.log t ≤ Real.log ((ρ / m) * (1 + u / ρ)) := Real.log_le_log (lt_of_lt_of_le hρ ht_ge) ht_le
    _ = Real.log ρ - Real.log m + Real.log (1 + u / ρ) := by
        rw [Real.log_mul (div_pos hρ hm_pos).ne' h1pos.ne', Real.log_div hρ.ne' hm_pos.ne']
    _ ≤ Real.log ρ + u / ρ + |Real.log q.1.1| := by linarith [Real.log_le_sub_one_of_pos h1pos]
  change |Real.log t| ≤ |Real.log ρ| + u / ρ + |Real.log q.1.1|; rw [abs_le]
  exact ⟨by
      linarith [neg_abs_le (Real.log ρ), div_nonneg hu0_nn hρ.le, abs_nonneg (Real.log q.1.1)],
    by linarith [le_abs_self (Real.log ρ)]⟩

/-- Reparametrization consistency for free two-parameter gamma mixing under non-symmetric true
rates `(γ θStar, γ)`: when `ν_true` has finite logarithmic moment `Integrable (log ∘ Subtype.val)`
(ensuring the `κ`-component of `expectedScoreLambda` is Bochner-integrable), every score limit
`(θ₀, lam₀)` of `expNonsymLogLik2` on `(0, ∞) × (0, ∞)²` satisfies `θ₀ = θStar`. -/
theorem expNonsymLogLik2_scoreLimit_consistent (ν_true : Measure PosRate)
    [IsProbabilityMeasure ν_true]
    (hlog : Integrable (fun γ : PosRate ↦ Real.log γ.1) ν_true)
    {θ₀ θStar : ℝ} {lam₀ : EuclideanSpace ℝ (Fin 2)} (hθStar : 0 < θStar)
    (hlim : IsScoreLimit
      (marginalPairMeasure ν_true (fun θ γ y ↦ exponentialPDFReal (γ.1 * θ) y)
        (fun _ γ y ↦ exponentialPDFReal γ.1 y) θStar)
      expNonsymLogLik2 (Ioi 0)
      {lam : EuclideanSpace ℝ (Fin 2) | 0 < lam 0 ∧ 0 < lam 1} θ₀ lam₀) :
    θ₀ = θStar := by
  let ψStar := Real.sqrt θStar; have hψStar : 0 < ψStar := Real.sqrt_pos.mpr hθStar
  have hsc : Measurable (scalePosRate ψStar hψStar) :=
    (measurable_subtype_coe.mul_const _).subtype_mk
  let ν' := ν_true.map (scalePosRate ψStar hψStar)
  have : IsProbabilityMeasure ν' := ⟨by rw [Measure.map_apply hsc MeasurableSet.univ]; simp⟩
  let μ_pair := expPairMeas ν' ψStar
  rw [marginalPairMeasure_nonsym_eq_sym ν_true hθStar] at hlim
  rcases (isScoreLimit_iff _ _ _ _ _ _).mp hlim with ⟨hθ₀_mem, ⟨hκ₀, hρ₀⟩, hscoreθ, hscoreLam⟩
  have hθ₀ : 0 < θ₀ := hθ₀_mem
  have : IsProbabilityMeasure μ_pair := isProbabilityMeasure_marginalPairMeasure_expPosPDF ν' hψStar
  have hlog' : Integrable (fun γ : PosRate ↦ Real.log γ.1) ν' := by
    refine (integrable_map_measure (Real.measurable_log.comp
      measurable_subtype_coe).aestronglyMeasurable hsc.aemeasurable).mpr ?_
    change Integrable ((fun γ : PosRate ↦ Real.log γ.1) ∘ scalePosRate ψStar hψStar) ν_true
    rw [show ((fun γ : PosRate ↦ Real.log γ.1) ∘ scalePosRate ψStar hψStar) =
      fun γ ↦ Real.log γ.1 + Real.log ψStar from funext fun γ ↦ Real.log_mul γ.2.ne' hψStar.ne']
    exact hlog.add (integrable_const _)
  have hlog_y : Integrable (fun y : ℝ × ℝ ↦ Real.log (y.1 * θ₀ + y.2 + lam₀ 1)) μ_pair := by
    dsimp [μ_pair]; rw [marginalPairMeasure_expPosPDF_eq_map ν' hψStar]
    exact integrable_log_nonsym ν' hlog' hθ₀ hψStar hρ₀
  have hden_meas : Measurable (fun y : ℝ × ℝ ↦ y.1 * θ₀ + y.2 + lam₀ 1) :=
    ((measurable_fst.mul_const θ₀).add measurable_snd).add_const (lam₀ 1)
  have hg1_int : Integrable (fun y : ℝ × ℝ ↦
      1 / θ₀ - (lam₀ 0 + 2) * y.1 / (y.1 * θ₀ + y.2 + lam₀ 1)) μ_pair := by
    refine (integrable_const (1 / θ₀ + (lam₀ 0 + 2) / θ₀)).mono'
      (measurable_const.sub ((measurable_fst.const_mul _).div hden_meas)).aestronglyMeasurable ?_
    filter_upwards [ae_pos_marginalPairMeasure_expPosPDF ν' hψStar] with y ⟨hy₁, hy₀⟩
    have hden : 0 < y.1 * θ₀ + y.2 + lam₀ 1 := by positivity
    have h1 : (lam₀ 0 + 2) * y.1 / (y.1 * θ₀ + y.2 + lam₀ 1) ≤ (lam₀ 0 + 2) / θ₀ := by
      rw [div_le_div_iff₀ hden hθ₀]; nlinarith
    have h0 : 0 ≤ (lam₀ 0 + 2) * y.1 / (y.1 * θ₀ + y.2 + lam₀ 1) :=
      div_nonneg (mul_nonneg (by linarith) hy₁.le) hden.le
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [one_div_pos.mpr hθ₀]
  have hIθ : ∫ y, (1 / θ₀ - (lam₀ 0 + 2) * y.1 / (y.1 * θ₀ + y.2 + lam₀ 1)) ∂μ_pair = 0 := by
    have hfd_θ : (fun y ↦ fderiv ℝ (fun θ' ↦ expNonsymLogLik2 θ' lam₀ y) θ₀) =ᵐ[μ_pair]
        fun y ↦ (1 / θ₀ - (lam₀ 0 + 2) * y.1 / (y.1 * θ₀ + y.2 + lam₀ 1)) •
          (1 : ℝ →L[ℝ] ℝ) := by
      filter_upwards [ae_pos_marginalPairMeasure_expPosPDF ν' hψStar] with y ⟨hy₁, hy₀⟩
      exact fderiv_expNonsymLogLik2_theta hθ₀ hρ₀ hy₁.le hy₀.le
    rw [expectedScorePsi_def, integral_congr_ae hfd_θ, integral_smul_const] at hscoreθ
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hscoreθ
  let gκ : ℝ × ℝ → ℝ := fun y ↦ Real.digamma (lam₀ 0 + 2) - Real.digamma (lam₀ 0) +
    Real.log (lam₀ 1) - Real.log (y.1 * θ₀ + y.2 + lam₀ 1)
  let gρ : ℝ × ℝ → ℝ := fun y ↦ lam₀ 0 / lam₀ 1 - (lam₀ 0 + 2) / (y.1 * θ₀ + y.2 + lam₀ 1)
  have hgρ_int : Integrable gρ μ_pair := by
    refine (integrable_const (lam₀ 0 / lam₀ 1 + (lam₀ 0 + 2) / lam₀ 1)).mono'
      (measurable_const.sub (measurable_const.div hden_meas)).aestronglyMeasurable ?_
    filter_upwards [ae_pos_marginalPairMeasure_expPosPDF ν' hψStar] with y ⟨hy₁, hy₀⟩
    have hs : lam₀ 1 ≤ y.1 * θ₀ + y.2 + lam₀ 1 := by
      linarith [show 0 ≤ y.1 * θ₀ + y.2 by positivity]
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ lam₀ 0 + 2 by linarith) hρ₀ hs
    have h0 : 0 ≤ (lam₀ 0 + 2) / (y.1 * θ₀ + y.2 + lam₀ 1) :=
      div_nonneg (by linarith) (lt_of_lt_of_le hρ₀ hs).le
    change |gρ y| ≤ _; dsimp [gρ]; rw [abs_le]; constructor <;> linarith [div_pos hκ₀ hρ₀]
  have hIρ : ∫ y, gρ y ∂μ_pair = 0 := by
    let p0 := EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)
    let p1 := EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)
    have hκ_int : Integrable gκ μ_pair := (integrable_const _).sub hlog_y
    have hfd_eq : (fun y ↦ fderiv ℝ (fun lam' ↦ expNonsymLogLik2 θ₀ lam' y) lam₀) =ᵐ[μ_pair]
        fun y ↦ gκ y • p0 + gρ y • p1 := by
      filter_upwards [ae_pos_marginalPairMeasure_expPosPDF ν' hψStar] with y ⟨hy₁, hy₀⟩
      exact fderiv_expNonsymLogLik2_lam hθ₀ hκ₀ hρ₀ hy₁.le hy₀.le
    rw [expectedScoreLambda_def, integral_congr_ae hfd_eq,
      integral_add (hκ_int.smul_const p0) (hgρ_int.smul_const p1),
      integral_smul_const, integral_smul_const] at hscoreLam
    simpa [p0, p1, EuclideanSpace.proj, EuclideanSpace.single] using
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single 1 1))
        hscoreLam
  let ψ₀ := Real.sqrt θ₀; have hψ₀ : 0 < ψ₀ := Real.sqrt_pos.mpr hθ₀
  have hψ₀_sq : ψ₀ ^ 2 = θ₀ := Real.sq_sqrt hθ₀.le
  have hrat_zero : ∫ y, expGammaRatio ψ₀ (lam₀ 1 / ψ₀) y ∂μ_pair = 0 := by
    have hlin_congr :
        (fun y ↦ -(lam₀ 0 + 2) * ψ₀ * expGammaRatio ψ₀ (lam₀ 1 / ψ₀) y) =ᵐ[μ_pair]
          fun y ↦ 2 * θ₀ * (1 / θ₀ - (lam₀ 0 + 2) * y.1 / (y.1 * θ₀ + y.2 + lam₀ 1)) +
            lam₀ 1 * gρ y := by
      filter_upwards [ae_pos_marginalPairMeasure_expPosPDF ν' hψStar] with y ⟨hy₁, hy₀⟩
      dsimp [expGammaRatio, gρ]
      have hs1 : y.1 * ψ₀ + y.2 / ψ₀ + lam₀ 1 / ψ₀ ≠ 0 := by positivity
      rw [show y.1 * θ₀ + y.2 + lam₀ 1 = ψ₀ * (y.1 * ψ₀ + y.2 / ψ₀ + lam₀ 1 / ψ₀) by
        field_simp [hψ₀.ne']; rw [hψ₀_sq]]
      field_simp [hθ₀.ne', hρ₀.ne', hψ₀.ne', hs1, mul_ne_zero hψ₀.ne' hs1]
      rw [hψ₀_sq]; ring
    have hsum_int :
        ∫ y, (2 * θ₀ * (1 / θ₀ - (lam₀ 0 + 2) * y.1 / (y.1 * θ₀ + y.2 + lam₀ 1)) +
          lam₀ 1 * gρ y) ∂μ_pair = 0 := by
      rw [integral_add (hg1_int.const_mul (2 * θ₀)) (hgρ_int.const_mul (lam₀ 1)),
        integral_const_mul, integral_const_mul, hIθ, hIρ]; ring
    have hlin : ∫ y, -(lam₀ 0 + 2) * ψ₀ * expGammaRatio ψ₀ (lam₀ 1 / ψ₀) y ∂μ_pair = 0 :=
      (integral_congr_ae hlin_congr).trans hsum_int
    rw [integral_const_mul] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by linarith) hψ₀.ne')
  have hψ_eq := (expGammaRatio_integral_eq_zero_iff ν' hψ₀ hψStar (div_pos hρ₀ hψ₀)).mp hrat_zero
  calc θ₀ = ψ₀ ^ 2 := hψ₀_sq.symm
    _ = ψStar ^ 2 := by rw [hψ_eq]
    _ = θStar := Real.sq_sqrt hθStar.le

/-- Constrained single-pair log-likelihood under non-symmetric rates `(γ θ, γ)` with unit-mean
`Gamma(κ, κ)` random effects (`ρ = κ`). -/
noncomputable def expNonsymUnitMeanLogLik (θ κ : ℝ) (y : ℝ × ℝ) : ℝ :=
  Real.log (Real.Gamma (κ + 2)) - Real.log (Real.Gamma κ) +
    κ * Real.log κ + Real.log θ - (κ + 2) * Real.log (y.1 * θ + y.2 + κ)

/-- Unapplied definition lemma for `expNonsymUnitMeanLogLik`. -/
theorem expNonsymUnitMeanLogLik_def :
    expNonsymUnitMeanLogLik = fun θ κ y ↦
      Real.log (Real.Gamma (κ + 2)) - Real.log (Real.Gamma κ) +
        κ * Real.log κ + Real.log θ - (κ + 2) * Real.log (y.1 * θ + y.2 + κ) := by rfl

/-- Pointwise evaluation of `expNonsymUnitMeanLogLik`. -/
@[simp]
theorem expNonsymUnitMeanLogLik_apply (θ κ : ℝ) (y : ℝ × ℝ) :
    expNonsymUnitMeanLogLik θ κ y =
      Real.log (Real.Gamma (κ + 2)) - Real.log (Real.Gamma κ) +
        κ * Real.log κ + Real.log θ - (κ + 2) * Real.log (y.1 * θ + y.2 + κ) := by rfl

/-- True random-effects probability measure on `PosRate` supported on `(2, 3]`, pushing forward
`TauCeti.Probability.uniformMeasure 2 3` into `PosRate`. -/
noncomputable def unifPosRate23 : Measure PosRate :=
  (TauCeti.Probability.uniformMeasure 2 3).map
    (fun γ : ℝ ↦ ⟨if 0 < γ then γ else 1, by split_ifs with h <;> linarith⟩)

private lemma measurable_unifClamp :
    Measurable (fun γ : ℝ ↦
      (⟨if 0 < γ then γ else 1, by split_ifs with h <;> linarith⟩ : PosRate)) :=
  (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id
    measurable_const).subtype_mk

/-- `unifPosRate23` is a probability measure on `PosRate`. -/
instance isProbabilityMeasure_unifPosRate23 : IsProbabilityMeasure unifPosRate23 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 2 3) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact ⟨by rw [unifPosRate23, Measure.map_apply measurable_unifClamp MeasurableSet.univ]; simp⟩

private lemma expMeasure1_prod_u1_add_u0_sub_two_mean :
    ∫ u : ℝ × ℝ, (u.1 + u.2 - 2) ∂((expMeasure 1).prod (expMeasure 1)) = 0 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm1 : ∫ u : ℝ × ℝ, u.1 ∂((expMeasure 1).prod (expMeasure 1)) = 1 := by
    simpa using (integral_prod_mul (μ := expMeasure 1) (ν := expMeasure 1)
      (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ))).trans
      (by rw [TauCeti.Probability.integral_id_expMeasure one_pos]; simp)
  have hm2 : ∫ u : ℝ × ℝ, u.2 ∂((expMeasure 1).prod (expMeasure 1)) = 1 := by
    simpa using (integral_prod_mul (μ := expMeasure 1) (ν := expMeasure 1)
      (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ x)).trans
      (by rw [TauCeti.Probability.integral_id_expMeasure one_pos]; simp)
  have hadd_int : Integrable (fun u : ℝ × ℝ ↦ u.1 + u.2) ((expMeasure 1).prod (expMeasure 1)) :=
    prod_expMeasure1_coord_int.1.add prod_expMeasure1_coord_int.2
  have hadd : ∫ u : ℝ × ℝ, (u.1 + u.2) ∂((expMeasure 1).prod (expMeasure 1)) = 2 := by
    rw [integral_add prod_expMeasure1_coord_int.1 prod_expMeasure1_coord_int.2, hm1, hm2]
    norm_num
  rw [integral_sub hadd_int (integrable_const 2), hadd, integral_const]; simp

/-- Strict positive bias of the interest score at the true parameter `θStar = 1` across every
shape `κ > 0` under `expNonsymUnitMeanLogLik` when the true random-effects law is `unifPosRate23`
(where `γ ∈ (2, 3]` has mean `5 / 2 ≠ 1`). -/
theorem expectedScorePsi_expNonsymUnitMean_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < expectedScorePsi
      (marginalPairMeasure unifPosRate23 (fun θ γ y ↦ exponentialPDFReal (γ.1 * θ) y)
        (fun _ γ y ↦ exponentialPDFReal γ.1 y) 1)
      expNonsymUnitMeanLogLik 1 κ 1 := by
  have hμ_eq : marginalPairMeasure unifPosRate23 (fun θ γ y ↦ exponentialPDFReal (γ.1 * θ) y)
      (fun _ γ y ↦ exponentialPDFReal γ.1 y) 1 =
      (symPairProd unifPosRate23).map (symPairPhi 1) := by
    have h1 := marginalPairMeasure_nonsym_eq_sym unifPosRate23 one_pos
    have hid : scalePosRate (Real.sqrt 1) (Real.sqrt_pos.mpr one_pos) = id := by
      ext γ; simp [scalePosRate]
    rw [hid, Measure.map_id, Real.sqrt_one] at h1
    rw [h1, marginalPairMeasure_expPosPDF_eq_map unifPosRate23 one_pos]
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (symPairProd unifPosRate23) :=
    isProbabilityMeasure_symPairProd unifPosRate23
  have hcongr_fd : (fun y : ℝ × ℝ ↦ fderiv ℝ (fun θ' ↦ expNonsymUnitMeanLogLik θ' κ y) 1) =ᵐ[
      (symPairProd unifPosRate23).map (symPairPhi 1)]
      fun y ↦ (1 - (κ + 2) * y.1 / (y.1 + y.2 + κ)) • (1 : ℝ →L[ℝ] ℝ) := by
    have hae : ∀ᵐ y : ℝ × ℝ ∂((symPairProd unifPosRate23).map (symPairPhi 1)),
        0 < y.1 ∧ 0 < y.2 := by
      rw [← marginalPairMeasure_expPosPDF_eq_map unifPosRate23 one_pos]
      exact ae_pos_marginalPairMeasure_expPosPDF unifPosRate23 one_pos
    filter_upwards [hae] with y ⟨hy₁, hy₀⟩
    have heq_ll : (fun θ' ↦ expNonsymUnitMeanLogLik θ' κ y) =
        fun θ' ↦ expNonsymLogLik2 θ' (WithLp.toLp 2 ![κ, κ]) y := by
      ext θ'; simp [expNonsymUnitMeanLogLik_apply, expNonsymLogLik2_apply]
    rw [heq_ll, fderiv_expNonsymLogLik2_theta one_pos (by simp [hκ]) hy₁.le hy₀.le]; simp
  have hm : Measurable (fun y : ℝ × ℝ ↦ 1 - (κ + 2) * y.1 / (y.1 + y.2 + κ)) :=
    measurable_const.sub ((measurable_fst.const_mul _).div
      ((measurable_fst.add measurable_snd).add_const κ))
  let S : PosRate × (ℝ × ℝ) → ℝ := fun q ↦
    if 0 < q.2.1 ∧ 0 < q.2.2 then 1 - (κ + 2) * q.2.1 / (q.2.1 + q.2.2 + κ * q.1.1) else 0
  have hS_meas : Measurable S := Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_const measurable_snd.snd))
    (measurable_const.sub ((measurable_snd.fst.const_mul _).div
      ((measurable_snd.fst.add measurable_snd.snd).add
        ((measurable_subtype_coe.comp measurable_fst).const_mul κ)))) measurable_const
  have hS_int : Integrable S (symPairProd unifPosRate23) := by
    refine (integrable_const (1 + (κ + 2))).mono' hS_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    change |S q| ≤ 1 + (κ + 2); dsimp [S]; split_ifs with hq
    · rcases hq with ⟨hu₁, _⟩
      have hd : 0 < q.2.1 + q.2.2 + κ * q.1.1 := by have := q.1.2; positivity
      have h1 : (κ + 2) * q.2.1 / (q.2.1 + q.2.2 + κ * q.1.1) ≤ κ + 2 := by
        rw [div_le_iff₀ hd]; nlinarith [mul_pos hκ q.1.2]
      have h0 : 0 ≤ (κ + 2) * q.2.1 / (q.2.1 + q.2.2 + κ * q.1.1) :=
        div_nonneg (mul_nonneg (by linarith) hu₁.le) hd.le
      rw [abs_le]; constructor <;> linarith
    · rw [abs_zero]; linarith
  have hcongrS : (fun q ↦ 1 - (κ + 2) * (symPairPhi 1 q).1 /
      ((symPairPhi 1 q).1 + (symPairPhi 1 q).2 + κ)) =ᵐ[symPairProd unifPosRate23] S := by
    filter_upwards [ae_pos_expProd unifPosRate23] with q ⟨hu₁, hu₀⟩
    dsimp [symPairPhi, S]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hu₁, hu₀⟩).elim]; have := q.1.2
    field_simp [q.1.2.ne', (by positivity : q.2.1 / (1 * q.1.1) + q.2.2 / (q.1.1 / 1) + κ ≠ 0),
      (by positivity : q.2.1 + q.2.2 + κ * q.1.1 ≠ 0)]
  have hswap_int : Integrable (fun q ↦ S (swapPosRateEquiv q)) (symPairProd unifPosRate23) :=
    ((measurePreserving_swapPosRateEquiv unifPosRate23).integrable_comp_emb
      swapPosRateEquiv.measurableEmbedding).mpr hS_int
  have htwo := symPairProd_symmetrize unifPosRate23 hS_int
  have hae_γ_unif : ∀ᵐ γ : PosRate ∂unifPosRate23, (2 : ℝ) ≤ γ.1 := by
    rw [unifPosRate23, ae_map_iff measurable_unifClamp.aemeasurable
      (measurableSet_le measurable_const measurable_subtype_coe)]
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 2) (b := 3)] with x hx
    have hxpos : 0 < x := by linarith [hx.1]
    change (2 : ℝ) ≤ if 0 < x then x else 1
    rw [ite_eq_left_iff.mpr fun h ↦ (h hxpos).elim]; exact hx.1.le
  have hae_γ : ∀ᵐ q : PosRate × (ℝ × ℝ) ∂(symPairProd unifPosRate23), 2 ≤ q.1.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := unifPosRate23)
      (ν := (expMeasure 1).prod (expMeasure 1))).ae hae_γ_unif
  have hc_int : Integrable (fun γ : PosRate ↦ κ * γ.1 / (2 + κ * γ.1) ^ 2) unifPosRate23 := by
    refine (integrable_const (1 / 4 : ℝ)).mono' ((measurable_subtype_coe.const_mul κ).div
      (((measurable_subtype_coe.const_mul κ).const_add 2).pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ ↦ ?_)
    have := γ.2
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (κ * γ.1 - 2)]
  have hterm_int : Integrable (fun q : PosRate × (ℝ × ℝ) ↦
      (κ * q.1.1 / (2 + κ * q.1.1) ^ 2) * (q.2.1 + q.2.2 - 2)) (symPairProd unifPosRate23) :=
    hc_int.mul_prod ((prod_expMeasure1_coord_int.1.add prod_expMeasure1_coord_int.2).sub
      (integrable_const 2))
  let B : PosRate × (ℝ × ℝ) → ℝ := fun q ↦ 2 * κ / (2 * κ + 2) -
    (κ + 2) * ((κ * q.1.1 / (2 + κ * q.1.1) ^ 2) * (q.2.1 + q.2.2 - 2))
  have hint_le : ∫ q, B q ∂(symPairProd unifPosRate23) ≤
      ∫ q, (S q + S (swapPosRateEquiv q)) ∂(symPairProd unifPosRate23) := by
    refine integral_mono_ae ((integrable_const _).sub (hterm_int.const_mul (κ + 2)))
      (hS_int.add hswap_int) ?_
    filter_upwards [ae_pos_expProd unifPosRate23, hae_γ] with q ⟨hu₁, hu₀⟩ hγ2
    change B q ≤ S q + S (q.1, q.2.2, q.2.1); dsimp [B, S]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hu₁, hu₀⟩).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hu₀, hu₁⟩).elim]
    set u := q.2.1 + q.2.2; set c := κ * q.1.1
    have hu_pos : 0 < u := add_pos hu₁ hu₀; have hc_pos : 0 < c := mul_pos hκ q.1.2
    rw [show (1 - (κ + 2) * q.2.1 / (q.2.1 + q.2.2 + c)) +
        (1 - (κ + 2) * q.2.2 / (q.2.2 + q.2.1 + c)) = 2 - (κ + 2) * (u / (u + c)) by
      have hcomm : q.2.2 + q.2.1 + c = u + c := by dsimp [u]; ring
      rw [show q.2.1 + q.2.2 + c = u + c from rfl, hcomm]
      field_simp [(add_pos hu_pos hc_pos).ne']; dsimp [u]; ring]
    have hconc : u / (u + c) ≤ 2 / (2 + c) + (c / (2 + c) ^ 2) * (u - 2) := by
      have hid : (2 / (2 + c) + (c / (2 + c) ^ 2) * (u - 2)) - u / (u + c) =
          c * (u - 2) ^ 2 / ((2 + c) ^ 2 * (u + c)) := by
        field_simp [(by positivity : 2 + c ≠ 0), (add_pos hu_pos hc_pos).ne']; ring
      linarith [show 0 ≤ c * (u - 2) ^ 2 / ((2 + c) ^ 2 * (u + c)) by positivity]
    have hc_ge : 2 * κ ≤ c := by dsimp [c]; nlinarith
    have hconst_le : (κ + 2) * (2 / (2 + c)) ≤ 2 * (κ + 2) / (2 * κ + 2) := by
      rw [show (κ + 2) * (2 / (2 + c)) = 2 * (κ + 2) / (2 + c) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have htwo_sub : 2 - 2 * (κ + 2) / (2 * κ + 2) = 2 * κ / (2 * κ + 2) := by
      field_simp [(by positivity : 2 * κ + 2 ≠ 0)]; ring
    nlinarith
  have hB_val : ∫ q, B q ∂(symPairProd unifPosRate23) = 2 * κ / (2 * κ + 2) := by
    dsimp [B]
    rw [integral_sub (integrable_const _) (hterm_int.const_mul (κ + 2)), integral_const_mul]
    dsimp [symPairProd]
    rw [integral_prod_mul (fun γ : PosRate ↦ κ * γ.1 / (2 + κ * γ.1) ^ 2)
        (fun u : ℝ × ℝ ↦ u.1 + u.2 - 2), expMeasure1_prod_u1_add_u0_sub_two_mean, mul_zero]; simp
  rw [expectedScorePsi_def, hμ_eq, integral_congr_ae hcongr_fd, integral_smul_const, smul_apply,
    one_apply_eq_self, smul_eq_mul, mul_one,
    integral_map (measurable_symPairPhi 1).aemeasurable hm.aestronglyMeasurable,
    integral_congr_ae hcongrS]
  rw [hB_val, ← htwo] at hint_le; linarith [show (0 : ℝ) < 2 * κ / (2 * κ + 2) by positivity]

/-- Inconsistency of score limits under the constrained unit-mean `Gamma(κ, κ)` random-effects
specification (`expNonsymUnitMeanLogLik`) when the true random-effects law is `unifPosRate23` and
`θStar = 1`: no score limit `(θ₀, κ₀)` on `(0, ∞) × (0, ∞)` can equal the true parameter `1`. -/
theorem expNonsymUnitMean_scoreLimit_inconsistent {θ₀ κ₀ : ℝ}
    (hlim : IsScoreLimit
      (marginalPairMeasure unifPosRate23 (fun θ γ y ↦ exponentialPDFReal (γ.1 * θ) y)
        (fun _ γ y ↦ exponentialPDFReal γ.1 y) 1)
      expNonsymUnitMeanLogLik (Ioi 0) (Ioi 0) θ₀ κ₀) :
    θ₀ ≠ 1 := by
  rintro rfl
  rcases (isScoreLimit_iff _ _ _ _ _ _).mp hlim with ⟨_, hκ₀, hscore, _⟩
  have hpos := expectedScorePsi_expNonsymUnitMean_pos (κ := κ₀) hκ₀
  rw [hscore, zero_apply] at hpos; exact lt_irrefl 0 hpos

end MatchedPairsConsistencyAndOrthogonality

end

end Papers.arxiv_2402_05708
