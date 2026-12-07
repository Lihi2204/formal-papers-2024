module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2403_19959.DeterministicIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian Linear SDEs and Second-Order Langevin Equations

Formalization of Section 2 (Lemma 1 and Lemma 2) of Adjibi et al.,
*Exact Solutions of Stochastic Burgers-KdV Equation with Variable Coefficients*
(`arXiv:2403.19959v1`), together with pathwise differentiability and
`ProbabilityTheory.IsItoProcess` bridges for downstream stochastic KdV–Burgers reductions.

## Main declarations

* `Papers.arxiv_2403_19959.isItoProcess_deterministicItoIntegral_zero`
* `Papers.arxiv_2403_19959.linearAdditiveSDE`,
  `Papers.arxiv_2403_19959.isItoProcess_linearAdditiveSDE_zero`,
  `Papers.arxiv_2403_19959.linearAdditiveSDE_isGaussianProcess`,
  `Papers.arxiv_2403_19959.linearAdditiveSDE_mean`,
  `Papers.arxiv_2403_19959.linearAdditiveSDE_variance`,
  `Papers.arxiv_2403_19959.linearAdditiveSDE_covariance_brownian`,
  `Papers.arxiv_2403_19959.linearAdditiveSDE_condDistrib`
* `Papers.arxiv_2403_19959.langevinKernelWeight`,
  `Papers.arxiv_2403_19959.langevinVelocity`,
  `Papers.arxiv_2403_19959.langevinPosition`,
  `Papers.arxiv_2403_19959.langevinPositionPath`,
  `Papers.arxiv_2403_19959.langevinPosition_ae_eq_integral_velocity`,
  `Papers.arxiv_2403_19959.langevinPosition_ae_eq_langevinPositionPath`,
  `Papers.arxiv_2403_19959.ae_hasDerivWithinAt_langevinPositionPath_Ici`,
  `Papers.arxiv_2403_19959.ae_hasDerivAt_langevinPositionPath`,
  `Papers.arxiv_2403_19959.isItoProcess_langevinPositionPath_zero`,
  `Papers.arxiv_2403_19959.langevinVelocity_ae_eq_sde`,
  `Papers.arxiv_2403_19959.langevinPosition_isGaussianProcess`,
  `Papers.arxiv_2403_19959.langevinVelocity_isGaussianProcess`,
  `Papers.arxiv_2403_19959.langevinPosition_mean`,
  `Papers.arxiv_2403_19959.langevinVelocity_mean`,
  `Papers.arxiv_2403_19959.langevinPosition_variance`,
  `Papers.arxiv_2403_19959.langevinVelocity_variance`,
  `Papers.arxiv_2403_19959.langevinPosition_covariance_brownian`,
  `Papers.arxiv_2403_19959.langevinVelocity_covariance_brownian`,
  `Papers.arxiv_2403_19959.langevinPosition_condDistrib`,
  `Papers.arxiv_2403_19959.langevinVelocity_condDistrib`

## Source correspondence

* `main.tex` (`arXiv:2403.19959v1`, Section 2):
  Lemma 1 (lines 203–228) and Lemma 2 (lines 261–307).

## Formalization Notes

* Section 2 (Lemmas 1–2) assumes coefficients are Lebesgue measurable and bounded on `[t₀, T]`.
  Because `TauCeti.BrownianIntegrable` requires predictability with respect to the raw filtration
  `ℱ` (without completion assumptions) and defines increments via `∫_0^t - ∫_0^{t₀}`, the Itô,
  Gaussian, moment, covariance, and conditional-law theorems here use Borel-measurable
  (`Measurable`) coefficients bounded on `(0, T]` for each `T : ℝ≥0`. Pathwise velocity continuity
  and differentiability retain `Continuous B` (and `ContDiff ℝ 1 B` for the velocity SDE).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19959

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory

/-! ### Section 1: Half-Line Measure & Deterministic Itô Process Helpers -/

section ItoHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma setIntegral_nnvolume_Ioc_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b)
    (f : ℝ≥0 → ℝ) :
    ∫ s in Ioc a b, f s ∂nnvolume = ∫ r in (a : ℝ)..(b : ℝ), f r.toNNReal := by
  symm; rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hmap : (nnvolume.restrict (Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
    ext s hs
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
      Measure.restrict_apply hs, Measure.restrict_apply (NNReal.continuous_coe.measurable hs),
      nnvolume_def, Measure.comap_apply ((↑) : ℝ≥0 → ℝ) NNReal.isClosedEmbedding_coe.injective
        (fun t ht ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr ht)
        _ ((NNReal.continuous_coe.measurable hs).inter measurableSet_Ioc)]
    congr 1; ext r; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    exact ⟨fun ⟨x, ⟨hxs, hxa, hxb⟩, hx⟩ ↦ hx ▸ ⟨hxs, hxa, hxb⟩,
      fun ⟨hrs, hra, hrb⟩ ↦ ⟨⟨r, (NNReal.coe_nonneg a).trans hra.le⟩, ⟨hrs, hra, hrb⟩, rfl⟩⟩
  rw [← hmap, NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  exact integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

private lemma integrableOn_nnvolume_Ioc_of_measurable_bdd {f : ℝ≥0 → ℝ} (hf : Measurable f)
    (hf_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |f t| ≤ M) (S : ℝ≥0) :
    IntegrableOn f (Ioc 0 S) nnvolume := by
  obtain ⟨M, hM⟩ := hf_bdd S
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) := ⟨by simp [nnvolume_Ioc]⟩
  refine (integrable_const (max M 0)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simpa [Real.norm_eq_abs] using (hM s hs).trans (le_max_left M 0)

private lemma intervalIntegrable_toNNReal_of_measurable_bdd {f : ℝ≥0 → ℝ}
    (hf : Measurable f) (hf_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |f t| ≤ M)
    (a b : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ ↦ f s.toNNReal) volume (a : ℝ) (b : ℝ) := by
  obtain ⟨M, hM⟩ := hf_bdd (max a b)
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc (a : ℝ) (b : ℝ))) := ⟨by simp⟩
  refine (integrable_const (max M 0)).mono'
    ((hf.comp measurable_real_toNNReal).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  have hs_pos : 0 < s := by
    rcases mem_uIoc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact a.coe_nonneg.trans_lt h1
    · exact b.coe_nonneg.trans_lt h1
  have hs_le : s ≤ ((max a b : ℝ≥0) : ℝ) := by
    rcases mem_uIoc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.trans (NNReal.coe_le_coe.mpr (le_max_right a b))
    · exact h2.trans (NNReal.coe_le_coe.mpr (le_max_left a b))
  have hs_mem : s.toNNReal ∈ Ioc 0 (max a b) :=
    ⟨Real.toNNReal_pos.mpr hs_pos, Real.toNNReal_le_iff_le_coe.mpr hs_le⟩
  simpa [Real.norm_eq_abs] using (hM s.toNNReal hs_mem).trans (le_max_left M 0)

/-- Starting at `t₀ = 0`, `deterministicItoIntegral hW K 0` is a continuous Brownian Itô process
with zero drift and deterministic diffusion `K`. -/
theorem isItoProcess_deterministicItoIntegral_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {K : ℝ≥0 → ℝ} (hK : Measurable K)
    (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M) :
    IsItoProcess ℱ W P (deterministicItoIntegral hW K 0) 0 (fun t _ ↦ K t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hK_bi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hK hK_bdd
  refine ⟨hW, hc, isStronglyPredictable_deterministicItoIntegral_zero hW hc hK hK_bdd,
    ae_continuous_deterministicItoIntegral hW hc hK hK_bdd 0, stronglyMeasurable_const,
    .of_forall fun _ _ ↦ integrableOn_zero, hK_bi.locallyBrownianIntegrable, ?_⟩
  filter_upwards [hW.localItoIntegral_eq_itoIntegral_indist hc hK_bi,
    hW.itoIntegral_zero_ae_eq hc hK_bi] with ω hloc h0 t
  simp only [deterministicItoIntegral_self, Pi.zero_apply, integral_zero, zero_add, hloc t]
  rw [deterministicItoIntegral_apply, h0, Pi.zero_apply, sub_zero]

private lemma isItoProcess_deterministic_drift
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {C : ℝ≥0 → ℝ} (hC : Measurable C)
    (hC_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |C t| ≤ M) :
    IsItoProcess ℱ W P (fun t _ ↦ ∫ s in (0 : ℝ)..(t : ℝ), C s.toNNReal)
      (fun t _ ↦ C t) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hC_bi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hC hC_bdd
  have hA_cont : Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), C s.toNNReal) := by
    have hcont := continuous_integral_Ioc_of_forall_integrable
      (fun S ↦ integrableOn_nnvolume_Ioc_of_measurable_bdd hC hC_bdd S)
    have heq : (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), C s.toNNReal) =
        fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, C s ∂nnvolume := by
      ext t; exact (setIntegral_nnvolume_Ioc_eq_intervalIntegral zero_le C).symm
    rw [heq]; exact hcont
  refine ⟨hW, hc, (hA_cont.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    .of_forall fun _ ↦ hA_cont,
    (hC.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    hC_bi.locallyBrownianIntegrable.ae_integrableOn,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, zero_add, h0 t, Pi.zero_apply,
    add_zero]
  exact (setIntegral_nnvolume_Ioc_eq_intervalIntegral zero_le C).symm

end ItoHelpers

/-! ### Section 2: Lemma 1 — Linear Additive-Noise SDE -/

section Lemma0

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Solution process `X_t = X₀ + ∫_{t₀}^t C(s) ds + ∫_{t₀}^t E(s) dW_s` to the linear SDE
`dX_t = C(t) dt + E(t) dW_t` with initial condition `X_{t₀} = X₀`. -/
@[nolint defsWithUnderscore]
def linearAdditiveSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (C E : ℝ≥0 → ℝ) (X₀ : Ω → ℝ) (t₀ t : ℝ≥0) (ω : Ω) : ℝ :=
  X₀ ω + (∫ s in (t₀ : ℝ)..(t : ℝ), C s.toNNReal) + deterministicItoIntegral hW E t₀ t ω

/-- Unapplied definitional equality for `linearAdditiveSDE`. -/
theorem linearAdditiveSDE_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (C E : ℝ≥0 → ℝ) (X₀ : Ω → ℝ) (t₀ : ℝ≥0) :
    linearAdditiveSDE hW C E X₀ t₀ =
      fun (t : ℝ≥0) ω ↦ X₀ ω + (∫ s in (t₀ : ℝ)..(t : ℝ), C s.toNNReal) +
        deterministicItoIntegral hW E t₀ t ω := by rfl

/-- Pointwise formula for `linearAdditiveSDE`. -/
theorem linearAdditiveSDE_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (C E : ℝ≥0 → ℝ) (X₀ : Ω → ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    linearAdditiveSDE hW C E X₀ t₀ t ω =
      X₀ ω + (∫ s in (t₀ : ℝ)..(t : ℝ), C s.toNNReal) +
        deterministicItoIntegral hW E t₀ t ω := by rfl

/-- At `t = t₀`, `linearAdditiveSDE` equals the initial state `X₀`. -/
@[simp]
theorem linearAdditiveSDE_self (hW : IsFilteredPreBrownianReal ℱ W P)
    (C E : ℝ≥0 → ℝ) (X₀ : Ω → ℝ) (t₀ : ℝ≥0) (ω : Ω) :
    linearAdditiveSDE hW C E X₀ t₀ t₀ ω = X₀ ω := by
  simp [linearAdditiveSDE]

/-- Starting at `t₀ = 0` from an `ℱ 0`-strongly measurable initial state `X₀`,
`linearAdditiveSDE hW C E X₀ 0` is a continuous Brownian Itô process with drift `C` and
diffusion `E`. -/
theorem isItoProcess_linearAdditiveSDE_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {C E : ℝ≥0 → ℝ} (hC : Measurable C)
    (hC_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |C t| ≤ M)
    (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ M)
    {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    IsItoProcess ℱ W P (linearAdditiveSDE hW C E X₀ 0)
      (fun t _ ↦ C t) (fun t _ ↦ E t) := by
  have hsum := ((IsItoProcess.const hW hc hX₀).add
    (isItoProcess_deterministic_drift hW hc hC hC_bdd)).add
    (isItoProcess_deterministicItoIntegral_zero hW hc hE hE_bdd)
  convert hsum using 1 <;> ext t ω <;> simp [linearAdditiveSDE]

/-- The linear additive-noise SDE solution `X_t` is a Gaussian process on `{t : ℝ≥0 // t₀ ≤ t}`. -/
theorem linearAdditiveSDE_isGaussianProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (C : ℝ≥0 → ℝ) {E : ℝ≥0 → ℝ}
    (hE : Measurable E) (hE_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ M)
    {X₀ : Ω → ℝ} {x₀ : ℝ} {σ₀sq : ℝ≥0} (hX₀ : HasLaw X₀ (gaussianReal x₀ σ₀sq) P)
    (hX₀_indep : IndepFun X₀ (fun ω t ↦ W t ω) P) (t₀ : ℝ≥0) :
    IsGaussianProcess (fun t : {t : ℝ≥0 // t₀ ≤ t} ↦ linearAdditiveSDE hW C E X₀ t₀ t.1) P where
  hasGaussianLaw I := by
    classical
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    let μ (i : I) : ℝ := ∫ s in (t₀ : ℝ)..(i.1.1 : ℝ), C s.toNNReal
    have hfam := hasGaussianLaw_init_prod_deterministicIto_finset (ι := I × Bool) hW hc hX₀
      hX₀_indep (fun _ ↦ E) (fun _ ↦ hE) (fun _ ↦ hE_bdd)
      (fun p ↦ bif p.2 then p.1.1.1 else t₀)
    let L : (ℝ × ((I × Bool) → ℝ)) →L[ℝ] (I → ℝ) :=
      { toFun p i := p.1 + (p.2 (i, true) - p.2 (i, false))
        map_add' p q := by ext i; simp; ring
        map_smul' c p := by ext i; simp; ring }
    have heq :
        (fun ω ↦ I.restrict (fun t : {t : ℝ≥0 // t₀ ≤ t} ↦ linearAdditiveSDE hW C E X₀ t₀ t.1 ω)) =
        fun ω ↦ L (X₀ ω, fun p ↦ hW.itoIntegral (fun s _ ↦ E s) (bif p.2 then p.1.1.1 else t₀) ω) +
          μ := by
      ext ω i; simp [L, μ, linearAdditiveSDE, deterministicItoIntegral_apply]; ring
    rw [heq]; exact hasGaussianLaw_add_const (hfam.map L) μ

/-- Expectation `P[X_t] = x₀ + ∫_{t₀}^t C(s) ds` of `linearAdditiveSDE`. -/
theorem linearAdditiveSDE_mean (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (C : ℝ≥0 → ℝ) {E : ℝ≥0 → ℝ}
    (hE : Measurable E) (hE_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ M)
    {X₀ : Ω → ℝ} {x₀ : ℝ} {σ₀sq : ℝ≥0} (hX₀ : HasLaw X₀ (gaussianReal x₀ σ₀sq) P)
    (t₀ t : ℝ≥0) :
    P[linearAdditiveSDE hW C E X₀ t₀ t] = x₀ + ∫ s in (t₀ : ℝ)..(t : ℝ), C s.toNNReal := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ : ℝ := ∫ s in (t₀ : ℝ)..(t : ℝ), C s.toNNReal
  have hX₀_int : Integrable X₀ P := hX₀.hasGaussianLaw.integrable
  have hmX₀ : P[X₀] = x₀ := by
    have hm := integral_map hX₀.aemeasurable (measurable_id' (α := ℝ)).aestronglyMeasurable
    rw [hX₀.map_eq, integral_id_gaussianReal] at hm
    exact hm.symm
  have heq : linearAdditiveSDE hW C E X₀ t₀ t =
      (X₀ + fun _ ↦ μ) + deterministicItoIntegral hW E t₀ t := rfl
  rw [heq, integral_add' (hX₀_int.add (integrable_const μ))
      (integrable_deterministicItoIntegral hW hc hE hE_bdd t₀ t),
    integral_add' hX₀_int (integrable_const μ),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_deterministicItoIntegral hW hc hE hE_bdd t₀ t, hmX₀, add_zero]

/-- Variance `Var[X_t; P] = σ₀² + ∫_{t₀}^t E(s)² ds` of `linearAdditiveSDE`. -/
theorem linearAdditiveSDE_variance (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (C : ℝ≥0 → ℝ) {E : ℝ≥0 → ℝ}
    (hE : Measurable E) (hE_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ M)
    {X₀ : Ω → ℝ} {x₀ : ℝ} {σ₀sq : ℝ≥0} (hX₀ : HasLaw X₀ (gaussianReal x₀ σ₀sq) P)
    (hX₀_indep : IndepFun X₀ (fun ω t ↦ W t ω) P) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    Var[linearAdditiveSDE hW C E X₀ t₀ t; P] =
      (σ₀sq : ℝ) + ∫ s in (t₀ : ℝ)..(t : ℝ), (E s.toNNReal) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ : ℝ := ∫ s in (t₀ : ℝ)..(t : ℝ), C s.toNNReal
  have hX₀_lp : MemLp X₀ 2 P := hX₀.hasGaussianLaw.memLp_two
  have hI_lp : MemLp (deterministicItoIntegral hW E t₀ t) 2 P :=
    memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t
  have hcov0 : cov[X₀, deterministicItoIntegral hW E t₀ t; P] = 0 :=
    covariance_indep_deterministicItoIntegral hW hc hE hE_bdd hX₀_lp hX₀_indep t₀ t
  have hvX₀ : Var[X₀; P] = σ₀sq := by
    rw [← variance_id_map hX₀.aemeasurable, hX₀.map_eq, variance_id_gaussianReal]
  rw [show linearAdditiveSDE hW C E X₀ t₀ t =
        fun ω ↦ ((X₀ + deterministicItoIntegral hW E t₀ t) ω) + μ by
      ext ω; simp [linearAdditiveSDE, μ]; ring,
    variance_add_const ((hX₀_lp.add hI_lp).aestronglyMeasurable) μ,
    variance_add hX₀_lp hI_lp, hcov0, hvX₀,
    variance_deterministicItoIntegral hW hc hE hE_bdd ht]
  ring

/-- Covariance `cov[X_t, W_t; P] = ∫_{t₀}^t E(s) ds` between `linearAdditiveSDE` and `W_t`. -/
theorem linearAdditiveSDE_covariance_brownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (C : ℝ≥0 → ℝ) {E : ℝ≥0 → ℝ}
    (hE : Measurable E) (hE_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ M)
    {X₀ : Ω → ℝ} {x₀ : ℝ} {σ₀sq : ℝ≥0} (hX₀ : HasLaw X₀ (gaussianReal x₀ σ₀sq) P)
    (hX₀_indep : IndepFun X₀ (fun ω t ↦ W t ω) P) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    cov[linearAdditiveSDE hW C E X₀ t₀ t, W t; P] = ∫ s in (t₀ : ℝ)..(t : ℝ), E s.toNNReal := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ : ℝ := ∫ s in (t₀ : ℝ)..(t : ℝ), C s.toNNReal
  have hX₀_lp : MemLp X₀ 2 P := hX₀.hasGaussianLaw.memLp_two
  have hI_lp : MemLp (deterministicItoIntegral hW E t₀ t) 2 P :=
    memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t
  have hW_lp : MemLp (W t) 2 P := (hW.hasLaw_eval t).hasGaussianLaw.memLp_two
  have hInd_Wt : IndepFun X₀ (W t) P := hX₀_indep.comp measurable_id (measurable_pi_apply t)
  rw [show linearAdditiveSDE hW C E X₀ t₀ t =
        fun ω ↦ ((X₀ + deterministicItoIntegral hW E t₀ t) ω) + μ by
      ext ω; simp [linearAdditiveSDE, μ]; ring,
    covariance_add_const_left ((hX₀_lp.integrable one_le_two).add (hI_lp.integrable one_le_two)) μ,
    covariance_add_left hX₀_lp hI_lp hW_lp,
    hInd_Wt.covariance_eq_zero hX₀_lp hW_lp, zero_add,
    covariance_deterministicItoIntegral_brownian hW hc hE hE_bdd ht]

/-- Conditional distribution of `linearAdditiveSDE` given `W_t = w` for `0 < t`. -/
theorem linearAdditiveSDE_condDistrib [IsFiniteMeasure P] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (C : ℝ≥0 → ℝ) {E : ℝ≥0 → ℝ}
    (hE : Measurable E) (hE_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ M)
    {X₀ : Ω → ℝ} {x₀ : ℝ} {σ₀sq : ℝ≥0} (hX₀ : HasLaw X₀ (gaussianReal x₀ σ₀sq) P)
    (hX₀_indep : IndepFun X₀ (fun ω t ↦ W t ω) P) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (ht_pos : 0 < t) :
    ProbabilityTheory.condDistrib (linearAdditiveSDE hW C E X₀ t₀ t) (W t) P =ᵐ[P.map (W t)]
      fun w ↦ ProbabilityTheory.gaussianReal
        (x₀ + (∫ s in (t₀ : ℝ)..(t : ℝ), C s.toNNReal) +
          w * (∫ s in (t₀ : ℝ)..(t : ℝ), E s.toNNReal) / (t : ℝ))
        ((σ₀sq : ℝ) + (∫ s in (t₀ : ℝ)..(t : ℝ), (E s.toNNReal) ^ 2) -
          (∫ s in (t₀ : ℝ)..(t : ℝ), E s.toNNReal) ^ 2 / (t : ℝ)).toNNReal := by
  let μ : ℝ := ∫ s in (t₀ : ℝ)..(t : ℝ), C s.toNNReal
  have hfam := hasGaussianLaw_init_prod_deterministicIto_finset (ι := Fin 3) hW hc hX₀ hX₀_indep
    ![fun _ ↦ 1, E, E]
    (fun i ↦ by fin_cases i <;> [exact measurable_const; exact hE; exact hE])
    (fun i ↦ by
      fin_cases i <;> [exact locallyBounded_of_continuous continuous_const; exact hE_bdd;
        exact hE_bdd])
    ![t, t, t₀]
  let L : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ × ℝ :=
    { toFun p := (p.2 0, p.1 + (p.2 1 - p.2 2))
      map_add' p q := by ext <;> simp; ring
      map_smul' c p := by ext <;> simp; ring }
  have hjoint : HasGaussianLaw (fun ω ↦ (W t ω, linearAdditiveSDE hW C E X₀ t₀ t ω)) P := by
    have heq : (fun ω ↦ (W t ω, linearAdditiveSDE hW C E X₀ t₀ t ω)) =ᵐ[P]
        fun ω ↦ L (X₀ ω, fun i : Fin 3 ↦ hW.itoIntegral
          (fun s _ ↦ (![fun _ ↦ 1, E, E] : Fin 3 → ℝ≥0 → ℝ) i s) (![t, t, t₀] i) ω) + (0, μ) := by
      filter_upwards [(hW.itoIntegral_one_indist hc).ae_eq_eval t] with ω h1ω
      have h1_eq : (1 : ℝ≥0 → Ω → ℝ) = fun _ _ ↦ (1 : ℝ) := rfl
      rw [h1_eq] at h1ω
      ext
      · simpa [L] using h1ω.symm
      · simp [L, linearAdditiveSDE, deterministicItoIntegral_apply, μ]; ring
    exact (hasGaussianLaw_add_const (hfam.map L) (0, μ)).congr heq.symm
  exact condDistrib_gaussianReal_of_jointGaussian hjoint (integral_brownian_eval hW t)
    (variance_brownian_eval hW t) (NNReal.coe_pos.mpr ht_pos)
    (linearAdditiveSDE_mean hW hc C hE hE_bdd hX₀ t₀ t)
    (linearAdditiveSDE_variance hW hc C hE hE_bdd hX₀ hX₀_indep ht)
    (linearAdditiveSDE_covariance_brownian hW hc C hE hE_bdd hX₀ hX₀_indep ht)

end Lemma0

/-! ### Section 3: Lemma 2 — Second-Order Langevin SDE -/

section Lemma1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Kernel weight `\bar{B}_t(s) = ∫_s^t B(r) dr` appearing in the position representation of the
second-order Langevin SDE. -/
@[nolint defsWithUnderscore]
def langevinKernelWeight (B : ℝ≥0 → ℝ) (t s : ℝ≥0) : ℝ :=
  ∫ r in (s : ℝ)..(t : ℝ), B r.toNNReal

/-- Unapplied definitional equality for `langevinKernelWeight`. -/
theorem langevinKernelWeight_def (B : ℝ≥0 → ℝ) (t : ℝ≥0) :
    langevinKernelWeight B t = fun (s : ℝ≥0) ↦ ∫ r in (s : ℝ)..(t : ℝ), B r.toNNReal := by rfl

/-- Pointwise formula for `langevinKernelWeight`. -/
theorem langevinKernelWeight_apply (B : ℝ≥0 → ℝ) (t s : ℝ≥0) :
    langevinKernelWeight B t s = ∫ r in (s : ℝ)..(t : ℝ), B r.toNNReal := by rfl

/-- At `s = t`, `langevinKernelWeight B t t = 0`. -/
@[simp]
theorem langevinKernelWeight_self (B : ℝ≥0 → ℝ) (t : ℝ≥0) :
    langevinKernelWeight B t t = 0 :=
  intervalIntegral.integral_same

private lemma continuous_langevinKernelWeight_of_measurable_bdd {B : ℝ≥0 → ℝ} (hB : Measurable B)
    (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M) (t : ℝ≥0) :
    Continuous (langevinKernelWeight B t) := by
  have hf_cont : Continuous (fun u : ℝ≥0 ↦ ∫ r in Ioc 0 u, B r ∂nnvolume) :=
    continuous_integral_Ioc_of_forall_integrable
      (fun S ↦ integrableOn_nnvolume_Ioc_of_measurable_bdd hB hB_bdd S)
  have heq : langevinKernelWeight B t =
      fun s : ℝ≥0 ↦ (∫ r in Ioc 0 t, B r ∂nnvolume) -
        (∫ r in Ioc 0 s, B r ∂nnvolume) := by
    ext s
    rw [langevinKernelWeight_apply,
      setIntegral_nnvolume_Ioc_eq_intervalIntegral zero_le B,
      setIntegral_nnvolume_Ioc_eq_intervalIntegral zero_le B,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_toNNReal_of_measurable_bdd hB hB_bdd 0 s)
        (intervalIntegrable_toNNReal_of_measurable_bdd hB hB_bdd s t)]
    ring
  rw [heq]; exact continuous_const.sub hf_cont

private lemma measurable_langevinIntegrand {B K : ℝ≥0 → ℝ} (hB : Measurable B)
    (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M) (hK : Measurable K)
    (t : ℝ≥0) : Measurable (fun s ↦ langevinKernelWeight B t s * K s) :=
  (continuous_langevinKernelWeight_of_measurable_bdd hB hB_bdd t).measurable.mul hK

private lemma locallyBounded_langevinIntegrand {B K : ℝ≥0 → ℝ} (hB : Measurable B)
    (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M)
    (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M) (t : ℝ≥0) :
    ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ∈ Ioc 0 T, |langevinKernelWeight B t s * K s| ≤ M := by
  intro T
  obtain ⟨M₁, hM₁⟩ :=
    locallyBounded_of_continuous (continuous_langevinKernelWeight_of_measurable_bdd hB hB_bdd t) T
  obtain ⟨M₂, hM₂⟩ := hK_bdd T
  refine ⟨max M₁ 0 * max M₂ 0, fun s hs ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hM₁ s hs).trans (le_max_left _ _)) ((hM₂ s hs).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

/-- Velocity process `\dot{Z}_t = B(t) ∫_{t₀}^t K(r) dW_r` in the second-order Langevin SDE. -/
@[nolint defsWithUnderscore]
def langevinVelocity (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (t₀ t : ℝ≥0) (ω : Ω) : ℝ :=
  B t * deterministicItoIntegral hW K t₀ t ω

/-- Unapplied definitional equality for `langevinVelocity`. -/
theorem langevinVelocity_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (t₀ : ℝ≥0) :
    langevinVelocity hW B K t₀ = fun t ω ↦ B t * deterministicItoIntegral hW K t₀ t ω := by rfl

/-- Pointwise formula for `langevinVelocity`. -/
theorem langevinVelocity_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    langevinVelocity hW B K t₀ t ω = B t * deterministicItoIntegral hW K t₀ t ω := by rfl

/-- At `t = t₀`, `langevinVelocity` vanishes identically. -/
@[simp]
theorem langevinVelocity_self (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (ω : Ω) :
    langevinVelocity hW B K t₀ t₀ ω = 0 := by
  simp [langevinVelocity]

/-- Almost every sample path `t ↦ langevinVelocity hW B K t₀ t ω` is continuous on `ℝ≥0`. -/
theorem ae_continuous_langevinVelocity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B K : ℝ≥0 → ℝ}
    (hB : Continuous B) (hK : Measurable K)
    (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ langevinVelocity hW B K t₀ t ω) :=
  (ae_continuous_deterministicItoIntegral hW hc hK hK_bdd t₀).mono fun _ hω ↦ hB.mul hω

/-- Position process `Z_t = z + ∫_{t₀}^t \bar{B}_t(s) K(s) dW_s` in the second-order Langevin SDE,
where `\bar{B}_t(s) = ∫_s^t B(r) dr`. -/
@[nolint defsWithUnderscore]
def langevinPosition (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (z : ℝ) (t₀ t : ℝ≥0) (ω : Ω) : ℝ :=
  z + deterministicItoIntegral hW (fun s ↦ langevinKernelWeight B t s * K s) t₀ t ω

/-- Unapplied definitional equality for `langevinPosition`. -/
theorem langevinPosition_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (z : ℝ) (t₀ : ℝ≥0) :
    langevinPosition hW B K z t₀ =
      fun t ω ↦ z +
        deterministicItoIntegral hW (fun s ↦ langevinKernelWeight B t s * K s) t₀ t ω := by rfl

/-- Pointwise formula for `langevinPosition`. -/
theorem langevinPosition_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (z : ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    langevinPosition hW B K z t₀ t ω =
      z + deterministicItoIntegral hW (fun s ↦ langevinKernelWeight B t s * K s) t₀ t ω := by rfl

/-- At `t = t₀`, `langevinPosition` equals `z`. -/
@[simp]
theorem langevinPosition_self (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (z : ℝ) (t₀ : ℝ≥0) (ω : Ω) :
    langevinPosition hW B K z t₀ t₀ ω = z := by
  simp [langevinPosition]

/-- Pathwise-continuous Langevin position process
`Z_t^{\mathrm{path}} = z + ∫_{t₀}^t \dot{Z}_s ds`. -/
@[nolint defsWithUnderscore]
def langevinPositionPath (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (z : ℝ) (t₀ t : ℝ≥0) (ω : Ω) : ℝ :=
  z + ∫ s in (t₀ : ℝ)..(t : ℝ), langevinVelocity hW B K t₀ s.toNNReal ω

/-- Unapplied definitional equality for `langevinPositionPath`. -/
theorem langevinPositionPath_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (z : ℝ) (t₀ : ℝ≥0) :
    langevinPositionPath hW B K z t₀ =
      fun (t : ℝ≥0) ω ↦
        z + ∫ s in (t₀ : ℝ)..(t : ℝ), langevinVelocity hW B K t₀ s.toNNReal ω := by rfl

/-- Pointwise formula for `langevinPositionPath`. -/
theorem langevinPositionPath_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (z : ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    langevinPositionPath hW B K z t₀ t ω =
      z + ∫ s in (t₀ : ℝ)..(t : ℝ), langevinVelocity hW B K t₀ s.toNNReal ω := by rfl

/-- At `t = t₀`, `langevinPositionPath` equals `z`. -/
@[simp]
theorem langevinPositionPath_self (hW : IsFilteredPreBrownianReal ℱ W P)
    (B K : ℝ≥0 → ℝ) (z : ℝ) (t₀ : ℝ≥0) (ω : Ω) :
    langevinPositionPath hW B K z t₀ t₀ ω = z := by
  simp [langevinPositionPath]

/-- Almost surely, `r ↦ langevinPositionPath hW B K z t₀ r.toNNReal ω` has right derivative
`langevinVelocity hW B K t₀ t ω` within `Ici (0 : ℝ)` at every `t : ℝ≥0`. -/
theorem ae_hasDerivWithinAt_langevinPositionPath_Ici
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {B K : ℝ≥0 → ℝ} (hB : Continuous B) (hK : Measurable K)
    (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M) (z : ℝ) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasDerivWithinAt (fun r : ℝ ↦ langevinPositionPath hW B K z t₀ r.toNNReal ω)
        (langevinVelocity hW B K t₀ t ω) (Ici 0) (t : ℝ) := by
  filter_upwards [ae_continuous_langevinVelocity hW hc hB hK hK_bdd t₀] with ω hv t
  have hf : Continuous (fun s : ℝ ↦ langevinVelocity hW B K t₀ s.toNNReal ω) :=
    hv.comp continuous_real_toNNReal
  have hd : HasDerivAt
      (fun r : ℝ ↦ z + ∫ s in (t₀ : ℝ)..r, langevinVelocity hW B K t₀ s.toNNReal ω)
      (langevinVelocity hW B K t₀ t ω) (t : ℝ) := by
    simpa [Real.toNNReal_coe] using
      (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (t₀ : ℝ) (t : ℝ))
        (hf.stronglyMeasurableAtFilter volume (𝓝 (t : ℝ))) hf.continuousAt).const_add z
  exact hd.hasDerivWithinAt.congr
    (fun r (hr : 0 ≤ r) ↦ by simp [langevinPositionPath, Real.coe_toNNReal r hr])
    (by simp [langevinPositionPath, Real.toNNReal_coe])

/-- Almost surely, `r ↦ langevinPositionPath hW B K z t₀ r.toNNReal ω` is classically
differentiable at every `t > 0` with derivative `langevinVelocity hW B K t₀ t.toNNReal ω`. -/
theorem ae_hasDerivAt_langevinPositionPath
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {B K : ℝ≥0 → ℝ} (hB : Continuous B) (hK : Measurable K)
    (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M) (z : ℝ) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun r : ℝ ↦ langevinPositionPath hW B K z t₀ r.toNNReal ω)
        (langevinVelocity hW B K t₀ t.toNNReal ω) t := by
  filter_upwards [ae_hasDerivWithinAt_langevinPositionPath_Ici hW hc hB hK hK_bdd z t₀] with
    ω hd t ht
  have ht_eq : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
  have hd_within := hd t.toNNReal
  rw [ht_eq] at hd_within
  exact hd_within.hasDerivAt (Ici_mem_nhds ht)

/-- Starting at `t₀ = 0`, `langevinPositionPath hW B K z 0` is a continuous Brownian Itô process
with drift `langevinVelocity hW B K 0` and zero diffusion. -/
theorem isItoProcess_langevinPositionPath_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {B K : ℝ≥0 → ℝ} (hB : Measurable B)
    (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M)
    (hK : Measurable K)
    (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M) (z : ℝ) :
    IsItoProcess ℱ W P (langevinPositionPath hW B K z 0) (langevinVelocity hW B K 0) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hV_pred : IsStronglyPredictable ℱ (langevinVelocity hW B K 0) :=
    ((hB.comp ℱ.measurable_fst_predictable).stronglyMeasurable).mul
      (isStronglyPredictable_deterministicItoIntegral_zero hW hc hK hK_bdd)
  have hZ_eq : langevinPositionPath hW B K z 0 =
      fun t ω ↦ z + ∫ s in Ioc 0 t, langevinVelocity hW B K 0 s ω ∂nnvolume := by
    ext t ω
    simp only [langevinPositionPath,
      setIntegral_nnvolume_Ioc_eq_intervalIntegral zero_le (langevinVelocity hW B K 0 · ω)]
  have hZ_pred : IsStronglyPredictable ℱ (langevinPositionPath hW B K z 0) := by
    rw [hZ_eq]
    exact stronglyMeasurable_const.add (isStronglyPredictable_integral_Ioc hV_pred)
  have hV_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ langevinVelocity hW B K 0 s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [ae_continuous_deterministicItoIntegral hW hc hK hK_bdd 0] with ω hcI T
    obtain ⟨M_B, hM_B⟩ := hB_bdd T
    obtain ⟨M_I, hM_I⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hcI.continuousOn
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) := ⟨by simp [nnvolume_Ioc]⟩
    refine (integrable_const (max M_B 0 * max M_I 0)).mono'
      (hB.mul hcI.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hI_s : |deterministicItoIntegral hW K 0 s ω| ≤ M_I := by
      simpa [Real.norm_eq_abs] using hM_I s (Ioc_subset_Icc_self hs)
    rw [Real.norm_eq_abs, langevinVelocity_apply, abs_mul]
    exact mul_le_mul ((hM_B s hs).trans (le_max_left _ _)) (hI_s.trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ langevinPositionPath hW B K z 0 t ω) := by
    filter_upwards [hV_int] with ω hi
    have hcont : Continuous
        (fun t : ℝ≥0 ↦ z + ∫ s in Ioc 0 t, langevinVelocity hW B K 0 s ω ∂nnvolume) :=
      continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)
    exact hcont.congr fun t ↦ (congrFun (congrFun hZ_eq t) ω).symm
  refine ⟨hW, hc, hZ_pred, hZ_cont, hV_pred, hV_int,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  rw [langevinPositionPath_self, h0 t, Pi.zero_apply, Pi.zero_apply, add_zero,
    setIntegral_nnvolume_Ioc_eq_intervalIntegral zero_le (langevinVelocity hW B K 0 · ω),
    ← langevinPositionPath_apply]

private lemma weighted_integral_deterministicItoIntegral_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {w K : ℝ≥0 → ℝ} (hw : Measurable w)
    (hw_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |w t| ≤ M)
    (hK : Measurable K)
    (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    (fun ω ↦ ∫ s in (t₀ : ℝ)..(t : ℝ),
        w s.toNNReal * deterministicItoIntegral hW K t₀ s.toNNReal ω) =ᵐ[P]
      deterministicItoIntegral hW
        (fun u ↦ (∫ r in (u : ℝ)..(t : ℝ), w r.toNNReal) * K u) t₀ t := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hK_bi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hK hK_bdd
  obtain ⟨C, hC⟩ := hw_bdd t
  have hfub := hW.weighted_stochastic_fubini_Ioc_ae_eq hc hK_bi ht hw.aestronglyMeasurable
    ⟨C, fun s hs ↦ hC s ⟨zero_le.trans_lt hs.1, hs.2⟩⟩
  let G : ℝ≥0 → ℝ := fun u ↦ (∫ r in (u : ℝ)..(t : ℝ), w r.toNNReal) * K u
  have hG_meas : Measurable G := measurable_langevinIntegrand hw hw_bdd hK t
  have hG_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ∈ Ioc 0 T, |G s| ≤ M :=
    locallyBounded_langevinIntegrand hw hw_bdd hK_bdd t
  have hG_bi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hG_meas hG_bdd
  let G_cut : ℝ≥0 → Ω → ℝ := fun u _ ↦ if u ≤ t₀ then G u else 0
  have hcut_bi : BrownianIntegrable ℱ P G_cut := hG_bi.ite_le_const t₀
  let H₂ : ℝ≥0 → Ω → ℝ := (fun u _ ↦ G u) - G_cut
  have hH₂_bi : BrownianIntegrable ℱ P H₂ := hG_bi.sub hcut_bi
  have hH_eq : (fun u (_ : Ω) ↦
      (if u ∈ Ioc t₀ t then ∫ s in Ioc u t, w s ∂nnvolume else 0) * K u) =
      fun u ω ↦ if u ≤ t then H₂ u ω else 0 := by
    ext u ω; dsimp [H₂, G_cut]
    by_cases hut : u ≤ t
    · by_cases hut₀ : u ≤ t₀
      · have hnot : u ∉ Ioc t₀ t := fun h ↦ hut₀.not_gt h.1
        simp [hut, hut₀, hnot]
      · have hin : u ∈ Ioc t₀ t := ⟨lt_of_not_ge hut₀, hut⟩
        simp [hut, hut₀, hin, G, setIntegral_nnvolume_Ioc_eq_intervalIntegral hut]
    · have hnot : u ∉ Ioc t₀ t := fun h ↦ hut h.2
      simp [hut, hnot]
  have hstop_t := (hW.itoIntegral_indicator_Iic_indist hc hH₂_bi t).ae_eq_eval t
  rw [min_self] at hstop_t
  have hstop_t₀ : hW.itoIntegral G_cut t =ᵐ[P] hW.itoIntegral (fun u _ ↦ G u) t₀ := by
    have h := (hW.itoIntegral_indicator_Iic_indist hc hG_bi t₀).ae_eq_eval t
    rwa [min_eq_right ht] at h
  filter_upwards [hfub, hstop_t, (hW.itoIntegral_sub_indist hc hG_bi hcut_bi).ae_eq_eval t,
    hstop_t₀] with ω h1 h2 h3 h4
  have hlhs := (setIntegral_nnvolume_Ioc_eq_intervalIntegral ht
    (fun s ↦ w s * deterministicItoIntegral hW K t₀ s ω)).symm
  rw [hlhs]
  simp_rw [deterministicItoIntegral_apply]
  rw [h1, hH_eq, h2, h3, Pi.sub_apply, Pi.sub_apply, h4]

/-- Stochastic Fubini position-velocity relation `Z_t = z + ∫_{t₀}^t \dot{Z}_s ds` a.s. for
`t₀ ≤ t`. -/
theorem langevinPosition_ae_eq_integral_velocity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B K : ℝ≥0 → ℝ}
    (hB : Measurable B) (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M)
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (z : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    langevinPosition hW B K z t₀ t =ᵐ[P]
      fun ω ↦ z + ∫ s in (t₀ : ℝ)..(t : ℝ), langevinVelocity hW B K t₀ s.toNNReal ω :=
  (weighted_integral_deterministicItoIntegral_ae_eq hW hc hB hB_bdd hK hK_bdd ht).symm.mono
    fun _ hω ↦ by dsimp only [langevinPosition, langevinVelocity, langevinKernelWeight]; rw [hω]

/-- For `t₀ ≤ t`, `langevinPosition` agrees `P`-almost everywhere with `langevinPositionPath`. -/
theorem langevinPosition_ae_eq_langevinPositionPath (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B K : ℝ≥0 → ℝ}
    (hB : Measurable B) (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M)
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (z : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    langevinPosition hW B K z t₀ t =ᵐ[P] langevinPositionPath hW B K z t₀ t :=
  langevinPosition_ae_eq_integral_velocity hW hc hB hB_bdd hK hK_bdd z ht

/-- Second-order Langevin velocity SDE
`\dot{Z}_t = ∫_{t₀}^t (B'(s)/B(s)) \dot{Z}_s ds + ∫_{t₀}^t B(s) K(s) dW_s` almost surely for
`t₀ ≤ t`, for any `C¹` coefficient `B : ℝ → ℝ` nonvanishing on `[t₀, t]`. -/
theorem langevinVelocity_ae_eq_sde (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B : ℝ → ℝ} (hB : ContDiff ℝ 1 B)
    {t₀ t : ℝ≥0} (hB_ne : ∀ s ∈ Set.Icc (t₀ : ℝ) (t : ℝ), B s ≠ 0) {K : ℝ≥0 → ℝ}
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (ht : t₀ ≤ t) :
    langevinVelocity hW (fun s ↦ B (s : ℝ)) K t₀ t =ᵐ[P] fun ω ↦
      (∫ s in (t₀ : ℝ)..(t : ℝ),
        (deriv B s / B s) *
          langevinVelocity hW (fun r ↦ B (r : ℝ)) K t₀ s.toNNReal ω) +
      deterministicItoIntegral hW (fun s ↦ B (s : ℝ) * K s) t₀ t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hB_nn_cont : Continuous (fun s : ℝ≥0 ↦ B (s : ℝ)) :=
    hB.continuous.comp NNReal.continuous_coe
  have hB_diff : Differentiable ℝ B := hB.differentiable one_ne_zero
  have hB'_cont : Continuous (deriv B) := hB.continuous_deriv le_rfl
  let w : ℝ≥0 → ℝ := fun s ↦ deriv B (s : ℝ)
  have hw_cont : Continuous w := hB'_cont.comp NNReal.continuous_coe
  have hK_bi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hK hK_bdd
  have hBK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ∈ Ioc 0 T, |B (s : ℝ) * K s| ≤ M := by
    intro T
    obtain ⟨M₁, hM₁⟩ := locallyBounded_of_continuous hB_nn_cont T
    obtain ⟨M₂, hM₂⟩ := hK_bdd T
    refine ⟨max M₁ 0 * max M₂ 0, fun s hs ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hM₁ s hs).trans (le_max_left _ _)) ((hM₂ s hs).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hBK_bi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P)
    (hB_nn_cont.measurable.mul hK) hBK_bdd
  have hfub := weighted_integral_deterministicItoIntegral_ae_eq hW hc hw_cont.measurable
    (locallyBounded_of_continuous hw_cont) hK hK_bdd ht
  have hftc_eq (u : ℝ≥0) : (∫ r in (u : ℝ)..(t : ℝ), w r.toNNReal) * K u =
      B (t : ℝ) * K u - B (u : ℝ) * K u := by
    by_cases hut : u ≤ t
    · have h1 : ∫ r in (u : ℝ)..(t : ℝ), w r.toNNReal =
          ∫ r in (u : ℝ)..(t : ℝ), deriv B r := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hut)] at hr
        change deriv B (r.toNNReal : ℝ) = deriv B r
        rw [Real.coe_toNNReal r ((NNReal.coe_nonneg u).trans hr.1)]
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := B) (f' := deriv B) (a := (u : ℝ)) (b := (t : ℝ))
        (fun r _ ↦ (hB_diff r).hasDerivAt) (hB'_cont.intervalIntegrable _ _)
      rw [h1, h2, sub_mul]
    · have htu : t ≤ u := le_of_not_ge hut
      have h1 : ∫ r in (u : ℝ)..(t : ℝ), w r.toNNReal =
          -(∫ r in (t : ℝ)..(u : ℝ), deriv B r) := by
        rw [intervalIntegral.integral_symm]
        congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr htu)] at hr
        change deriv B (r.toNNReal : ℝ) = deriv B r
        rw [Real.coe_toNNReal r ((NNReal.coe_nonneg t).trans hr.1)]
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := B) (f' := deriv B) (a := (t : ℝ)) (b := (u : ℝ))
        (fun r _ ↦ (hB_diff r).hasDerivAt) (hB'_cont.intervalIntegrable _ _)
      rw [h1, h2]; ring
  have hfun_eq : (fun (s : ℝ≥0) (_ : Ω) ↦ (∫ r in (s : ℝ)..(t : ℝ), w r.toNNReal) * K s) =
      ((fun (s : ℝ≥0) (_ : Ω) ↦ B (t : ℝ) * K s) -
        (fun (s : ℝ≥0) (_ : Ω) ↦ B (s : ℝ) * K s)) := by
    ext s ω; exact hftc_eq s
  filter_upwards [hfub,
    (hW.itoIntegral_sub_indist hc (hK_bi.const_mul (B (t : ℝ))) hBK_bi).ae_eq_eval t,
    (hW.itoIntegral_sub_indist hc (hK_bi.const_mul (B (t : ℝ))) hBK_bi).ae_eq_eval t₀,
    (hW.itoIntegral_const_mul_indist hc hK_bi (B (t : ℝ))).ae_eq_eval t,
    (hW.itoIntegral_const_mul_indist hc hK_bi (B (t : ℝ))).ae_eq_eval t₀] with ω h1 h2 h3 h4 h5
  have hint_eq : ∫ s in (t₀ : ℝ)..(t : ℝ),
      (deriv B s / B s) * langevinVelocity hW (fun r ↦ B (r : ℝ)) K t₀ s.toNNReal ω =
      ∫ s in (t₀ : ℝ)..(t : ℝ),
        w s.toNNReal * deterministicItoIntegral hW K t₀ s.toNNReal ω := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr ht)] at hs
    have hs_eq : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s ((NNReal.coe_nonneg t₀).trans hs.1)
    have hb_ne : B s ≠ 0 := hB_ne s hs
    dsimp only [w, langevinVelocity]
    rw [hs_eq]
    field_simp [hb_ne]
  rw [hint_eq, h1]
  simp only [langevinVelocity, deterministicItoIntegral_apply]
  have h2' : hW.itoIntegral
      ((fun (s : ℝ≥0) _ ↦ B (t : ℝ) * K s) - (fun (s : ℝ≥0) _ ↦ B (s : ℝ) * K s)) t ω =
      hW.itoIntegral (fun (s : ℝ≥0) _ ↦ B (t : ℝ) * K s) t ω -
        hW.itoIntegral (fun (s : ℝ≥0) _ ↦ B (s : ℝ) * K s) t ω := h2
  have h3' : hW.itoIntegral
      ((fun (s : ℝ≥0) _ ↦ B (t : ℝ) * K s) - (fun (s : ℝ≥0) _ ↦ B (s : ℝ) * K s)) t₀ ω =
      hW.itoIntegral (fun (s : ℝ≥0) _ ↦ B (t : ℝ) * K s) t₀ ω -
        hW.itoIntegral (fun (s : ℝ≥0) _ ↦ B (s : ℝ) * K s) t₀ ω := h3
  have h4' : hW.itoIntegral (fun (s : ℝ≥0) _ ↦ B (t : ℝ) * K s) t ω =
      B (t : ℝ) * hW.itoIntegral (fun (s : ℝ≥0) _ ↦ K s) t ω := h4
  have h5' : hW.itoIntegral (fun (s : ℝ≥0) _ ↦ B (t : ℝ) * K s) t₀ ω =
      B (t : ℝ) * hW.itoIntegral (fun (s : ℝ≥0) _ ↦ K s) t₀ ω := h5
  rw [hfun_eq, h2', h3', h4', h5']
  ring

/-- The Langevin position process `Z_t` is a Gaussian process on `{t : ℝ≥0 // t₀ ≤ t}`. -/
theorem langevinPosition_isGaussianProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B K : ℝ≥0 → ℝ}
    (hB : Measurable B) (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M)
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (z : ℝ) (t₀ : ℝ≥0) :
    IsGaussianProcess (fun t : {t : ℝ≥0 // t₀ ≤ t} ↦ langevinPosition hW B K z t₀ t.1) P where
  hasGaussianLaw I := by
    classical
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    let E_fam : I × Bool → ℝ≥0 → ℝ := fun p s ↦ langevinKernelWeight B p.1.1 s * K s
    have hfam := hasGaussianLaw_itoIntegral_deterministic_finset hW hc E_fam
      (fun p ↦ measurable_langevinIntegrand hB hB_bdd hK p.1.1)
      (fun p ↦ locallyBounded_langevinIntegrand hB hB_bdd hK_bdd p.1.1)
      (fun p ↦ bif p.2 then p.1.1 else t₀)
    let L : ((I × Bool) → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x i := x (i, true) - x (i, false)
        map_add' x y := by ext i; simp; ring
        map_smul' c x := by ext i; simp; ring }
    have heq :
        (fun ω ↦ I.restrict (fun t : {t : ℝ≥0 // t₀ ≤ t} ↦ langevinPosition hW B K z t₀ t.1 ω)) =
        fun ω ↦ L (fun p ↦ hW.itoIntegral (fun s _ ↦ E_fam p s) (bif p.2 then p.1.1 else t₀) ω) +
          fun _ ↦ z := by
      ext ω i; simp [L, E_fam, langevinPosition, deterministicItoIntegral_apply]; ring
    rw [heq]; exact hasGaussianLaw_add_const (hfam.map L) (fun _ ↦ z)

/-- The Langevin velocity process `\dot{Z}_t` is a Gaussian process on `{t : ℝ≥0 // t₀ ≤ t}`. -/
theorem langevinVelocity_isGaussianProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (B : ℝ≥0 → ℝ) {K : ℝ≥0 → ℝ}
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (t₀ : ℝ≥0) :
    IsGaussianProcess (fun t : {t : ℝ≥0 // t₀ ≤ t} ↦ langevinVelocity hW B K t₀ t.1) P :=
  ((isGaussianProcess_deterministicItoIntegral hW hc hK hK_bdd t₀).comp_right Subtype.val).smul
    (fun t : {t : ℝ≥0 // t₀ ≤ t} ↦ B t.1)

/-- Expectation `P[Z_t] = z` of `langevinPosition`. -/
theorem langevinPosition_mean (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B K : ℝ≥0 → ℝ}
    (hB : Measurable B) (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M)
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (z : ℝ) (t₀ t : ℝ≥0) :
    P[langevinPosition hW B K z t₀ t] = z := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm := measurable_langevinIntegrand hB hB_bdd hK t
  have hbdd := locallyBounded_langevinIntegrand hB hB_bdd hK_bdd t
  rw [show langevinPosition hW B K z t₀ t =
        (fun _ ↦ z) + deterministicItoIntegral hW (fun s ↦ langevinKernelWeight B t s * K s) t₀ t
        from rfl,
    integral_add' (integrable_const z) (integrable_deterministicItoIntegral hW hc hm hbdd t₀ t),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_deterministicItoIntegral hW hc hm hbdd t₀ t, add_zero]

/-- Expectation `P[\dot{Z}_t] = 0` of `langevinVelocity`. -/
theorem langevinVelocity_mean (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (B : ℝ≥0 → ℝ) {K : ℝ≥0 → ℝ}
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (t₀ t : ℝ≥0) :
    P[langevinVelocity hW B K t₀ t] = 0 := by
  rw [show langevinVelocity hW B K t₀ t =
        fun ω ↦ B t * deterministicItoIntegral hW K t₀ t ω from rfl,
    integral_const_mul, integral_deterministicItoIntegral hW hc hK hK_bdd t₀ t, mul_zero]

/-- Variance `Var[Z_t; P] = ∫_{t₀}^t (\bar{B}_t(s) K(s))² ds` of `langevinPosition`. -/
theorem langevinPosition_variance (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B K : ℝ≥0 → ℝ}
    (hB : Measurable B) (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M)
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (z : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    Var[langevinPosition hW B K z t₀ t; P] =
      ∫ s in (t₀ : ℝ)..(t : ℝ), (langevinKernelWeight B t s.toNNReal * K s.toNNReal) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm := measurable_langevinIntegrand hB hB_bdd hK t
  have hbdd := locallyBounded_langevinIntegrand hB hB_bdd hK_bdd t
  have hmeas := (memLp_deterministicItoIntegral hW hc hm hbdd t₀ t).aestronglyMeasurable
  rw [show langevinPosition hW B K z t₀ t =
        fun ω ↦ z + deterministicItoIntegral hW (fun s ↦ langevinKernelWeight B t s * K s) t₀ t ω
        from rfl,
    variance_const_add hmeas z, variance_deterministicItoIntegral hW hc hm hbdd ht]

/-- Variance `Var[\dot{Z}_t; P] = B(t)² ∫_{t₀}^t K(s)² ds` of `langevinVelocity`. -/
theorem langevinVelocity_variance (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (B : ℝ≥0 → ℝ) {K : ℝ≥0 → ℝ}
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    Var[langevinVelocity hW B K t₀ t; P] =
      (B t) ^ 2 * ∫ s in (t₀ : ℝ)..(t : ℝ), (K s.toNNReal) ^ 2 := by
  rw [show langevinVelocity hW B K t₀ t =
        fun ω ↦ B t * deterministicItoIntegral hW K t₀ t ω from rfl,
    variance_const_mul, variance_deterministicItoIntegral hW hc hK hK_bdd ht]

/-- Covariance `cov[Z_t, W_t; P] = ∫_{t₀}^t \bar{B}_t(s) K(s) ds` between `langevinPosition`
and `W_t`. -/
theorem langevinPosition_covariance_brownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B K : ℝ≥0 → ℝ}
    (hB : Measurable B) (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M)
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (z : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    cov[langevinPosition hW B K z t₀ t, W t; P] =
      ∫ s in (t₀ : ℝ)..(t : ℝ), langevinKernelWeight B t s.toNNReal * K s.toNNReal := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm := measurable_langevinIntegrand hB hB_bdd hK t
  have hbdd := locallyBounded_langevinIntegrand hB hB_bdd hK_bdd t
  rw [show langevinPosition hW B K z t₀ t =
        fun ω ↦ z + deterministicItoIntegral hW (fun s ↦ langevinKernelWeight B t s * K s) t₀ t ω
        from rfl,
    covariance_const_add_left (integrable_deterministicItoIntegral hW hc hm hbdd t₀ t) z,
    covariance_deterministicItoIntegral_brownian hW hc hm hbdd ht]

/-- Covariance `cov[\dot{Z}_t, W_t; P] = B(t) ∫_{t₀}^t K(s) ds` between `langevinVelocity`
and `W_t`. -/
theorem langevinVelocity_covariance_brownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (B : ℝ≥0 → ℝ) {K : ℝ≥0 → ℝ}
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    cov[langevinVelocity hW B K t₀ t, W t; P] =
      B t * ∫ s in (t₀ : ℝ)..(t : ℝ), K s.toNNReal := by
  rw [show langevinVelocity hW B K t₀ t =
        fun ω ↦ B t * deterministicItoIntegral hW K t₀ t ω from rfl,
    covariance_const_mul_left, covariance_deterministicItoIntegral_brownian hW hc hK hK_bdd ht]

/-- Conditional distribution of `langevinPosition` given `W_t = w` for `0 < t`. -/
theorem langevinPosition_condDistrib [IsFiniteMeasure P] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {B K : ℝ≥0 → ℝ}
    (hB : Measurable B) (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M)
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    (z : ℝ) {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (ht_pos : 0 < t) :
    ProbabilityTheory.condDistrib (langevinPosition hW B K z t₀ t) (W t) P =ᵐ[P.map (W t)]
      fun w ↦ ProbabilityTheory.gaussianReal
        (z + w * (∫ s in (t₀ : ℝ)..(t : ℝ), langevinKernelWeight B t s.toNNReal * K s.toNNReal) /
          (t : ℝ))
        ((∫ s in (t₀ : ℝ)..(t : ℝ), (langevinKernelWeight B t s.toNNReal * K s.toNNReal) ^ 2) -
          (∫ s in (t₀ : ℝ)..(t : ℝ), langevinKernelWeight B t s.toNNReal * K s.toNNReal) ^ 2 /
            (t : ℝ)).toNNReal := by
  let G : ℝ≥0 → ℝ := fun s ↦ langevinKernelWeight B t s * K s
  have hbase := hasGaussianLaw_brownian_prod_deterministicItoIntegral hW hc
    (measurable_langevinIntegrand hB hB_bdd hK t)
    (locallyBounded_langevinIntegrand hB hB_bdd hK_bdd t) t₀ t
  have hjoint : HasGaussianLaw (fun ω ↦ (W t ω, langevinPosition hW B K z t₀ t ω)) P := by
    have heq : (fun ω ↦ (W t ω, langevinPosition hW B K z t₀ t ω)) =
        fun ω ↦ (W t ω, deterministicItoIntegral hW G t₀ t ω) + (0, z) := by
      ext ω <;> simp [langevinPosition, G, add_comm]
    rw [heq]; exact hasGaussianLaw_add_const hbase (0, z)
  exact condDistrib_gaussianReal_of_jointGaussian hjoint (integral_brownian_eval hW t)
    (variance_brownian_eval hW t) (NNReal.coe_pos.mpr ht_pos)
    (langevinPosition_mean hW hc hB hB_bdd hK hK_bdd z t₀ t)
    (langevinPosition_variance hW hc hB hB_bdd hK hK_bdd z ht)
    (langevinPosition_covariance_brownian hW hc hB hB_bdd hK hK_bdd z ht)

/-- Conditional distribution of `langevinVelocity` given `W_t = w` for `0 < t`. -/
theorem langevinVelocity_condDistrib [IsFiniteMeasure P] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (B : ℝ≥0 → ℝ) {K : ℝ≥0 → ℝ}
    (hK : Measurable K) (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (ht_pos : 0 < t) :
    ProbabilityTheory.condDistrib (langevinVelocity hW B K t₀ t) (W t) P =ᵐ[P.map (W t)]
      fun w ↦ ProbabilityTheory.gaussianReal
        (w * (B t * ∫ s in (t₀ : ℝ)..(t : ℝ), K s.toNNReal) / (t : ℝ))
        ((B t) ^ 2 * ((∫ s in (t₀ : ℝ)..(t : ℝ), (K s.toNNReal) ^ 2) -
          (∫ s in (t₀ : ℝ)..(t : ℝ), K s.toNNReal) ^ 2 / (t : ℝ))).toNNReal := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((B t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hjoint : HasGaussianLaw (fun ω ↦ (W t ω, langevinVelocity hW B K t₀ t ω)) P :=
    (hasGaussianLaw_brownian_prod_deterministicItoIntegral hW hc hK hK_bdd t₀ t).map L
  have hres := condDistrib_gaussianReal_of_jointGaussian hjoint (integral_brownian_eval hW t)
    (variance_brownian_eval hW t) (NNReal.coe_pos.mpr ht_pos)
    (langevinVelocity_mean hW hc B hK hK_bdd t₀ t)
    (langevinVelocity_variance hW hc B hK hK_bdd ht)
    (langevinVelocity_covariance_brownian hW hc B hK hK_bdd ht)
  filter_upwards [hres] with w hw
  rw [hw]; congr 1
  · ring
  · congr 1; ring

end Lemma1

end Papers.arxiv_2403_19959
end
end
