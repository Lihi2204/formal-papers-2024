module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2409_09498.RenewalTechnical
public import Papers.arxiv_2409_09498.SampledCovarianceBase

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Renewal-Sampled Covariance-Stationary Long-Memory Processes

Formalizes the moments, weak stationarity, and uniform-integrability negative-moment bridge for
renewal-sampled covariance-stationary processes from Section 2 of Ould-Haye and Philippe
(`arXiv:2409.09498`) in Lean with standard axioms, re-exporting
`Papers.«arxiv-2409.09498».SampledCovarianceBase`:
the exact conditional-average autocovariance formulas and two-sided weakly stationary realizations
for continuous-time (`IsContCovStationary`) and discrete-time
(`ProbabilityTheory.IsWeaklyStationary`) renewal-sampled processes $Y_k = X_{T_k}$, together with
negative-power moment convergence under weak convergence and uniform higher negative-moment
boundedness.

## Main declarations

- `Papers.«arxiv-2409.09498».IsContCovStationary.sampledContProcess_moments`,
  `Papers.«arxiv-2409.09498».sampledDiscProcess_moments`.
- `Papers.«arxiv-2409.09498».IsContCovStationary.isWeaklyStationary_sampledContProcess`,
  `Papers.«arxiv-2409.09498».isWeaklyStationary_sampledDiscProcess`.
- `Papers.«arxiv-2409.09498».tendsto_integral_rpow_neg_of_tendstoInDistribution`.

## Source correspondence

In `subsampling.tex` (Section 2, lines 88–277):
- `\label{exact1}`, `\label{sampled1}`: `IsContCovStationary.sampledContProcess_moments`,
  `sampledDiscProcess_moments`, `IsContCovStationary.isWeaklyStationary_sampledContProcess`,
  `isWeaklyStationary_sampledDiscProcess`.
- Uniform integrability bridge (`\label{PropSigmaY}`, Billingsley Theorem 25.12):
  `tendsto_integral_rpow_neg_of_tendstoInDistribution`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2409_09498

/-! ### 1. Moments and Weak Stationarity of Renewal-Sampled Processes (`\label{exact1}`,
`\label{sampled1}`) -/

section CovarianceStationaryProcesses

private abbrev SubSigmaCarrier (Ω : Type*) := { _x : Ω // True }

private abbrev toSubSigma {Ω : Type*} (ω : Ω) : SubSigmaCarrier Ω := ⟨ω, trivial⟩

@[instance_reducible]
private noncomputable def chosenProcessSubSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Δ : ℕ → Ω → ℝ} (h : IndepContProcessSeq P X Δ) : MeasurableSpace Ω :=
  Classical.choose h

@[instance_reducible]
private noncomputable def subSigmaMeas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Δ : ℕ → Ω → ℝ} (h : IndepContProcessSeq P X Δ) :
    MeasurableSpace (SubSigmaCarrier Ω) :=
  @Subtype.instMeasurableSpace Ω (fun _ ↦ True) (chosenProcessSubSigma h)

private lemma measurable_toSubSigma {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Δ : ℕ → Ω → ℝ} (hindep : IndepContProcessSeq P X Δ) :
    @Measurable Ω (SubSigmaCarrier Ω) mΩ (subSigmaMeas hindep) toSubSigma := by
  rcases Classical.choose_spec hindep with ⟨hmX, _, _⟩
  exact fun _ ⟨t, ht, heq⟩ ↦ heq ▸ hmX t ht

private lemma isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩

private lemma map_prod_subSigma_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {Δ : ℕ → Ω → ℝ}
    (hindep : IndepContProcessSeq P X Δ) (hΔ_meas : ∀ j, Measurable (Δ j)) :
    let _mS : MeasurableSpace (SubSigmaCarrier Ω) := subSigmaMeas hindep
    P.map (fun ω ↦ (toSubSigma ω, fun i ↦ Δ i ω)) =
      (P.map toSubSigma).prod (P.map fun ω i ↦ Δ i ω) := by
  let mS : MeasurableSpace (SubSigmaCarrier Ω) := subSigmaMeas hindep
  let Z : Ω → ℕ → ℝ := fun ω i ↦ Δ i ω
  have htoS_meas : Measurable (toSubSigma : Ω → SubSigmaCarrier Ω) := measurable_toSubSigma hindep
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr hΔ_meas
  have hind_SZ : IndepFun (toSubSigma : Ω → SubSigmaCarrier Ω) Z P := by
    rcases Classical.choose_spec hindep with ⟨_, _, hind⟩
    change ProbabilityTheory.Indep (MeasurableSpace.comap toSubSigma mS)
      (MeasurableSpace.comap Z MeasurableSpace.pi) P
    have hcomap : MeasurableSpace.comap toSubSigma mS = chosenProcessSubSigma hindep := by
      ext s
      refine ⟨fun ⟨_, ⟨t, ht, h1⟩, h2⟩ ↦ ?_, fun hs ↦ ⟨Subtype.val ⁻¹' s, ⟨s, hs, rfl⟩, rfl⟩⟩
      have heq : t = s := by
        rw [← h2, ← h1]; rfl
      exact heq ▸ ht
    rwa [hcomap]
  exact hind_SZ.map_prod_eq_prod_map_map htoS_meas.aemeasurable hZ_meas.aemeasurable

private lemma measurable_uncurry_subSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Δ : ℕ → Ω → ℝ} (hindep : IndepContProcessSeq P X Δ) :
    let _mS : MeasurableSpace (SubSigmaCarrier Ω) := subSigmaMeas hindep
    Measurable (fun p : ℝ × SubSigmaCarrier Ω ↦ X p.1 p.2.val) := by
  let mS : MeasurableSpace (SubSigmaCarrier Ω) := subSigmaMeas hindep
  rcases Classical.choose_spec hindep with ⟨_, hX_mX, _⟩
  have hval_sub : @Measurable (SubSigmaCarrier Ω) Ω mS (chosenProcessSubSigma hindep)
      Subtype.val := Measurable.of_comap_le le_rfl
  exact @Measurable.comp (ℝ × SubSigmaCarrier Ω) (ℝ × Ω) ℝ
    (@MeasurableSpace.prod ℝ (SubSigmaCarrier Ω) inferInstance mS)
    (@MeasurableSpace.prod ℝ Ω inferInstance (chosenProcessSubSigma hindep))
    inferInstance (Function.uncurry X) (fun p ↦ (p.1, p.2.val)) hX_mX
    (@Measurable.prodMk (ℝ × SubSigmaCarrier Ω)
      (@MeasurableSpace.prod ℝ (SubSigmaCarrier Ω) inferInstance mS) ℝ Ω
      inferInstance (chosenProcessSubSigma hindep) Prod.fst (fun p ↦ p.2.val)
      measurable_fst (hval_sub.comp measurable_snd))

private lemma measurable_eval_subSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Δ : ℕ → Ω → ℝ} (hindep : IndepContProcessSeq P X Δ) (t : ℝ) :
    let _ : MeasurableSpace (SubSigmaCarrier Ω) := subSigmaMeas hindep
    Measurable (fun s : SubSigmaCarrier Ω ↦ X t s.val) :=
  (measurable_uncurry_subSigma hindep).comp (measurable_const.prodMk measurable_id)

private lemma cov_sampledCont_const_time {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ} (hX : IsContCovStationary P X σ_X) {Δ : ℕ → Ω → ℝ}
    (hindep_XΔ : IndepContProcessSeq P X Δ) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hY_lp : ∀ k, MemLp (sampledContProcess X Δ k) 2 P)
    (hY_mean : ∀ k, ∫ ω, sampledContProcess X Δ k ω ∂P = ∫ ω, X 0 ω ∂P) (m : ℕ) (c : ℝ) :
    cov[sampledContProcess X Δ m, X c; P] = ∫ ω, σ_X |renewalWalk Δ m ω - c| ∂P := by
  have := hX.isProbabilityMeasure
  let _ : MeasurableSpace (SubSigmaCarrier Ω) := subSigmaMeas hindep_XΔ
  let toS : Ω → SubSigmaCarrier Ω := toSubSigma
  let Z : Ω → ℕ → ℝ := fun ω i ↦ Δ i ω
  have htoS_meas : Measurable toS := measurable_toSubSigma hindep_XΔ
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr hΔ_meas
  have hPS_prob := isProbabilityMeasure_map P htoS_meas
  have hPZ_prob := isProbabilityMeasure_map P hZ_meas
  have hprod_map := map_prod_subSigma_eq hindep_XΔ hΔ_meas
  let m₀ : ℝ := ∫ ω, X 0 ω ∂P
  let H : SubSigmaCarrier Ω × (ℕ → ℝ) → ℝ := fun q ↦
    (X (∑ j ∈ Finset.range m, q.2 j) q.1.val - m₀) * (X c q.1.val - m₀)
  have hH_meas : Measurable H :=
    (((measurable_uncurry_subSigma hindep_XΔ).comp
      ((Finset.measurable_sum (Finset.range m) fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst)).sub
        measurable_const).mul
      (((measurable_eval_subSigma hindep_XΔ c).comp measurable_fst).sub measurable_const)
  have hH_int : Integrable H ((P.map toS).prod (P.map Z)) := by
    rw [← hprod_map, integrable_map_measure hH_meas.aestronglyMeasurable
      (htoS_meas.prodMk hZ_meas).aemeasurable]
    exact ((hY_lp m).sub (memLp_const m₀)).integrable_mul ((hX.memLp_two c).sub (memLp_const m₀))
  rw [covariance, hY_mean m, hX.integral_eq c,
    show ∫ ω, (sampledContProcess X Δ m ω - m₀) * (X c ω - m₀) ∂P =
      ∫ q, H q ∂((P.map toS).prod (P.map Z)) by
      rw [← hprod_map, integral_map (htoS_meas.prodMk hZ_meas).aemeasurable
        hH_meas.aestronglyMeasurable]; rfl, integral_prod_symm H hH_int]
  have hinner (d : ℕ → ℝ) :
      ∫ s : SubSigmaCarrier Ω, H (s, d) ∂(P.map toS) = σ_X |(∑ j ∈ Finset.range m, d j) - c| := by
    let g : SubSigmaCarrier Ω → ℝ := fun s ↦
      (X (∑ j ∈ Finset.range m, d j) s.val - m₀) * (X c s.val - m₀)
    have hg_meas : Measurable g :=
      ((measurable_eval_subSigma hindep_XΔ _).sub measurable_const).mul
        ((measurable_eval_subSigma hindep_XΔ _).sub measurable_const)
    rw [show ∫ s : SubSigmaCarrier Ω, H (s, d) ∂(P.map toS) = ∫ s, g s ∂(P.map toS) from rfl,
      integral_map htoS_meas.aemeasurable hg_meas.aestronglyMeasurable]
    simpa only [g, covariance, hX.integral_eq _, m₀] using
      hX.covariance_eq_sub_abs (∑ j ∈ Finset.range m, d j) c
  simp_rw [hinner]
  let φ : (ℕ → ℝ) → ℝ := fun y ↦ σ_X |(∑ j ∈ Finset.range m, y j) - c|
  have hφ_meas : Measurable φ :=
    hX.measurable_autocov_abs.comp
      ((Finset.measurable_sum (Finset.range m) fun j _ ↦ measurable_pi_apply j).sub
        measurable_const)
  rw [show ∫ y : ℕ → ℝ, σ_X |(∑ j ∈ Finset.range m, y j) - c| ∂(P.map Z) =
      ∫ y, φ y ∂(P.map Z) from rfl,
    integral_map hZ_meas.aemeasurable hφ_meas.aestronglyMeasurable]; rfl

/-- Square-integrability, constant expectation, and exact conditional-average autocovariance
formula `cov[Y (k + h), Y k; P] = ∫ ω, σ_X(T_h(ω)) ∂P` for a renewal-sampled continuous-time
covariance-stationary process. -/
theorem IsContCovStationary.sampledContProcess_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ} (hX : IsContCovStationary P X σ_X)
    {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hindep_XΔ : IndepContProcessSeq P X Δ) (hindep_Δ : iIndepFun Δ P)
    (hΔ_meas : ∀ j, Measurable (Δ j)) (hlaw : ∀ j, HasLaw (Δ j) μ P)
    (hμ_nn : μ (Set.Iio 0) = 0) :
    (∀ k : ℕ, MemLp (sampledContProcess X Δ k) 2 P) ∧
      (∀ k : ℕ, ∫ ω, sampledContProcess X Δ k ω ∂P = ∫ ω, X 0 ω ∂P) ∧
      ∀ k h : ℕ, cov[sampledContProcess X Δ (k + h), sampledContProcess X Δ k; P] =
        sampledContAutocov P σ_X Δ h := by
  have := hX.isProbabilityMeasure
  let _ : MeasurableSpace (SubSigmaCarrier Ω) := subSigmaMeas hindep_XΔ
  have hPS_prob := isProbabilityMeasure_map P (measurable_toSubSigma hindep_XΔ)
  have hPZ_prob := isProbabilityMeasure_map P (measurable_pi_iff.mpr hΔ_meas)
  have hprod_map := map_prod_subSigma_eq hindep_XΔ hΔ_meas
  have hXS_meas := measurable_uncurry_subSigma hindep_XΔ
  let m : ℝ := ∫ ω, X 0 ω ∂P
  have h_slice_sq (t : ℝ) : ∫⁻ s : SubSigmaCarrier Ω, ‖X t s.val‖ₑ ^ 2 ∂(P.map toSubSigma) =
      ENNReal.ofReal (σ_X 0 + m ^ 2) := by
    rw [lintegral_map ((measurable_eval_subSigma hindep_XΔ t).eNorm.pow_const 2)
      (measurable_toSubSigma hindep_XΔ)]
    have hv := hX.variance_eq t
    rw [variance_eq_sub (hX.memLp_two t), hX.integral_eq t] at hv
    have hval : ∫ ω, (X t ω) ^ 2 ∂P = σ_X 0 + m ^ 2 := by
      change ∫ ω, (X t ω) ^ 2 ∂P - m ^ 2 = σ_X 0 at hv; linarith
    rw [← hval, ofReal_integral_eq_lintegral_ofReal (hX.memLp_two t).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]
  have h_memLp (k : ℕ) : MemLp (sampledContProcess X Δ k) 2 P := by
    have hY_meas : Measurable (sampledContProcess X Δ k) :=
      hX.measurable_uncurry.comp ((measurable_renewalWalk hΔ_meas k).prodMk measurable_id)
    refine (memLp_two_iff_integrable_sq hY_meas.aestronglyMeasurable).mpr
      ⟨(hY_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let F : SubSigmaCarrier Ω × (ℕ → ℝ) → ℝ≥0∞ :=
      fun q ↦ ‖X (∑ j ∈ Finset.range k, q.2 j) q.1.val‖ₑ ^ 2
    have hF_meas : Measurable F :=
      ((hXS_meas.comp ((Finset.measurable_sum (Finset.range k) fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst)).eNorm).pow_const 2
    rw [show ∫⁻ ω, ‖(sampledContProcess X Δ k ω) ^ 2‖ₑ ∂P =
        ∫⁻ q, F q ∂((P.map toSubSigma).prod (P.map fun ω i ↦ Δ i ω)) by
      rw [← hprod_map, lintegral_map hF_meas
        ((measurable_toSubSigma hindep_XΔ).prodMk (measurable_pi_iff.mpr hΔ_meas))]
      exact lintegral_congr fun _ ↦ by rw [eNorm_pow]; rfl,
      lintegral_prod_symm _ hF_meas.aemeasurable]
    dsimp only [F]
    simp_rw [show ∀ d : ℕ → ℝ, ∫⁻ s : SubSigmaCarrier Ω, ‖X (∑ j ∈ Finset.range k, d j) s.val‖ₑ ^ 2
        ∂(P.map toSubSigma) = ENNReal.ofReal (σ_X 0 + m ^ 2) from fun d ↦ h_slice_sq _,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have h_mean (k : ℕ) : ∫ ω, sampledContProcess X Δ k ω ∂P = m := by
    let G : SubSigmaCarrier Ω × (ℕ → ℝ) → ℝ := fun q ↦ X (∑ j ∈ Finset.range k, q.2 j) q.1.val
    have hG_meas : Measurable G := hXS_meas.comp
      ((Finset.measurable_sum (Finset.range k) fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst)
    have hG_int : Integrable G ((P.map toSubSigma).prod (P.map fun ω i ↦ Δ i ω)) := by
      rw [← hprod_map, integrable_map_measure hG_meas.aestronglyMeasurable
        ((measurable_toSubSigma hindep_XΔ).prodMk (measurable_pi_iff.mpr hΔ_meas)).aemeasurable]
      exact (h_memLp k).integrable one_le_two
    rw [show ∫ ω, sampledContProcess X Δ k ω ∂P =
        ∫ q, G q ∂((P.map toSubSigma).prod (P.map fun ω i ↦ Δ i ω)) by
      rw [← hprod_map, integral_map ((measurable_toSubSigma hindep_XΔ).prodMk
        (measurable_pi_iff.mpr hΔ_meas)).aemeasurable hG_meas.aestronglyMeasurable]; rfl,
      integral_prod_symm G hG_int]
    have hslice (d : ℕ → ℝ) : ∫ s : SubSigmaCarrier Ω, G (s, d) ∂(P.map toSubSigma) = m := by
      dsimp only [G]
      rw [integral_map (measurable_toSubSigma hindep_XΔ).aemeasurable
        (measurable_eval_subSigma hindep_XΔ (∑ j ∈ Finset.range k, d j)).aestronglyMeasurable]
      exact hX.integral_eq _
    simp_rw [hslice, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨h_memLp, h_mean, fun k h ↦ ?_⟩
  let H : SubSigmaCarrier Ω × (ℕ → ℝ) → ℝ := fun q ↦
    (X (∑ j ∈ Finset.range (k + h), q.2 j) q.1.val - m) *
      (X (∑ j ∈ Finset.range k, q.2 j) q.1.val - m)
  have hH_meas : Measurable H :=
    ((hXS_meas.comp ((Finset.measurable_sum (Finset.range (k + h)) fun j _ ↦
      (measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst)).sub
        measurable_const).mul
      ((hXS_meas.comp ((Finset.measurable_sum (Finset.range k) fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst)).sub measurable_const)
  have hH_int : Integrable H ((P.map toSubSigma).prod (P.map fun ω i ↦ Δ i ω)) := by
    rw [← hprod_map, integrable_map_measure hH_meas.aestronglyMeasurable
      ((measurable_toSubSigma hindep_XΔ).prodMk (measurable_pi_iff.mpr hΔ_meas)).aemeasurable]
    exact ((h_memLp (k + h)).sub (memLp_const m)).integrable_mul ((h_memLp k).sub (memLp_const m))
  rw [covariance, h_mean (k + h), h_mean k,
    show ∫ ω, (sampledContProcess X Δ (k + h) ω - m) * (sampledContProcess X Δ k ω - m) ∂P =
      ∫ q, H q ∂((P.map toSubSigma).prod (P.map fun ω i ↦ Δ i ω)) by
      rw [← hprod_map, integral_map ((measurable_toSubSigma hindep_XΔ).prodMk
        (measurable_pi_iff.mpr hΔ_meas)).aemeasurable hH_meas.aestronglyMeasurable]; rfl,
      integral_prod_symm H hH_int]
  have hslice_cov (d : ℕ → ℝ) : ∫ s : SubSigmaCarrier Ω, H (s, d) ∂(P.map toSubSigma) =
      σ_X |(∑ j ∈ Finset.range (k + h), d j) - (∑ j ∈ Finset.range k, d j)| := by
    let t₁ := ∑ j ∈ Finset.range (k + h), d j
    let t₂ := ∑ j ∈ Finset.range k, d j
    let g : SubSigmaCarrier Ω → ℝ := fun s ↦ (X t₁ s.val - m) * (X t₂ s.val - m)
    have hg_meas : Measurable g :=
      ((measurable_eval_subSigma hindep_XΔ t₁).sub measurable_const).mul
        ((measurable_eval_subSigma hindep_XΔ t₂).sub measurable_const)
    rw [show ∫ s : SubSigmaCarrier Ω, H (s, d) ∂(P.map toSubSigma) =
        ∫ s, g s ∂(P.map toSubSigma) from rfl,
      integral_map (measurable_toSubSigma hindep_XΔ).aemeasurable hg_meas.aestronglyMeasurable]
    simpa only [g, covariance, hX.integral_eq t₁, hX.integral_eq t₂, m] using
      hX.covariance_eq_sub_abs t₁ t₂
  simp_rw [hslice_cov]
  let φ : (ℕ → ℝ) → ℝ := fun y ↦
    σ_X |(∑ j ∈ Finset.range (k + h), y j) - (∑ j ∈ Finset.range k, y j)|
  have hφ_meas : Measurable φ :=
    hX.measurable_autocov_abs.comp
      ((Finset.measurable_sum (Finset.range (k + h)) fun j _ ↦ measurable_pi_apply j).sub
        (Finset.measurable_sum (Finset.range k) fun j _ ↦ measurable_pi_apply j))
  rw [show ∫ y : ℕ → ℝ, σ_X |(∑ j ∈ Finset.range (k + h), y j) - (∑ j ∈ Finset.range k, y j)|
        ∂(P.map fun ω i ↦ Δ i ω) = ∫ y, φ y ∂(P.map fun ω i ↦ Δ i ω) from rfl,
    integral_map (measurable_pi_iff.mpr hΔ_meas).aemeasurable hφ_meas.aestronglyMeasurable]
  have hZ_eq : ∫ ω, σ_X |(∑ j ∈ Finset.range (k + h), Δ j ω) - (∑ j ∈ Finset.range k, Δ j ω)| ∂P =
      ∫ ω, σ_X |∑ j ∈ Finset.Ico k (k + h), Δ j ω| ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      have hsub := renewalWalk_sub_eq_sum_Ico Δ (Nat.le_add_right k h) ω
      simp only [renewalWalk_apply] at hsub ⊢; rw [hsub])
  rw [hZ_eq]
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have h0 : (P.map (Δ j)) (Set.Iio 0) = 0 := (hlaw j).map_eq ▸ hμ_nn
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iio, measure_eq_zero_iff_ae_notMem] at h0
    exact h0.mono fun _ hω ↦ not_lt.mp hω
  have h_id_abs := (identDistrib_sum_Ico_renewalWalk hindep_Δ hlaw k h).comp
    hX.measurable_autocov_abs
  simp only [Function.comp_def] at h_id_abs
  rw [h_id_abs.integral_eq, sampledContAutocov_apply]
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range h))).mpr fun j _ ↦ hΔ_nn j
  exact integral_congr_ae (hall.mono fun ω hω ↦ by
    dsimp only
    rw [abs_of_nonneg (by rw [renewalWalk_apply]; exact Finset.sum_nonneg fun j hj ↦ hω j hj)])

private noncomputable def discMeasVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) (z : ℤ) : Ω → ℝ :=
  (hX.memLp z).aestronglyMeasurable.mk (X z)

private lemma measurable_discMeasVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) (z : ℤ) :
    Measurable (discMeasVersion hX z) :=
  (hX.memLp z).aestronglyMeasurable.stronglyMeasurable_mk.measurable

private lemma measurable_discMeasPi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) :
    Measurable (fun ω z ↦ discMeasVersion hX z ω) :=
  measurable_pi_iff.mpr (measurable_discMeasVersion hX)

private lemma discMeasVersion_ae_eq_all {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) :
    ∀ᵐ ω ∂P, ∀ z : ℤ, discMeasVersion hX z ω = X z ω :=
  ae_all_iff.mpr fun z ↦ (hX.memLp z).aestronglyMeasurable.ae_eq_mk.symm

private lemma memLp_discMeasVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) (z : ℤ) :
    MemLp (discMeasVersion hX z) 2 P :=
  (hX.memLp z).ae_eq (hX.memLp z).aestronglyMeasurable.ae_eq_mk

private lemma integral_discMeasVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) (z : ℤ) :
    ∫ ω, discMeasVersion hX z ω ∂P = ∫ ω, X 0 ω ∂P :=
  (integral_congr_ae (hX.memLp z).aestronglyMeasurable.ae_eq_mk.symm).trans (hX.integral_eq z)

private lemma lintegral_enorm_sq_discMeasVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) (z : ℤ) :
    ∫⁻ ω, ‖discMeasVersion hX z ω‖ₑ ^ 2 ∂P =
      ENNReal.ofReal (autocovariance X P 0 + (∫ ω, X 0 ω ∂P) ^ 2) := by
  have hv := (variance_congr (hX.memLp z).aestronglyMeasurable.ae_eq_mk.symm).trans
    (hX.autocovariance_zero_eq_variance z).symm
  change Var[discMeasVersion hX z; P] = autocovariance X P 0 at hv
  rw [variance_eq_sub (memLp_discMeasVersion hX z), integral_discMeasVersion hX z] at hv
  have hval : ∫ ω, (discMeasVersion hX z ω) ^ 2 ∂P =
      autocovariance X P 0 + (∫ ω, X 0 ω ∂P) ^ 2 := by
    change ∫ ω, (discMeasVersion hX z ω) ^ 2 ∂P - (∫ ω, X 0 ω ∂P) ^ 2 =
      autocovariance X P 0 at hv
    linarith
  rw [← hval, ofReal_integral_eq_lintegral_ofReal (memLp_discMeasVersion hX z).integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun _ ↦ by rw [← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]

private lemma measurable_eval_int_pi : Measurable (fun p : ℤ × (ℤ → ℝ) ↦ p.2 p.1) := by
  intro s hs
  rw [show (fun p : ℤ × (ℤ → ℝ) ↦ p.2 p.1) ⁻¹' s =
      ⋃ z : ℤ, ({z} : Set ℤ) ×ˢ ((fun f : ℤ → ℝ ↦ f z) ⁻¹' s) by ext ⟨z, f⟩; simp]
  exact MeasurableSet.iUnion fun z ↦ (measurableSet_singleton z).prod ((measurable_pi_apply z) hs)

private lemma map_prod_discMeasVersion_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) {τ : ℕ → Ω → ℕ}
    (hindep_Xτ : IndepFun (fun ω (t : ℤ) ↦ X t ω) (fun ω (i : ℕ) ↦ τ i ω) P)
    (hτ_meas : ∀ i, Measurable (τ i)) :
    P.map (fun ω ↦ ((fun z ↦ discMeasVersion hX z ω), (fun i ↦ τ i ω))) =
      (P.map (fun ω z ↦ discMeasVersion hX z ω)).prod (P.map (fun ω i ↦ τ i ω)) :=
  (hindep_Xτ.congr ((discMeasVersion_ae_eq_all hX).mono fun _ hω ↦ funext fun z ↦
    (hω z).symm) EventuallyEq.rfl).map_prod_eq_prod_map_map
      (measurable_discMeasPi hX).aemeasurable (measurable_pi_iff.mpr hτ_meas).aemeasurable

/-- Square-integrability, constant expectation, and exact conditional-average autocovariance
formula `cov[Y (k + h), Y k; P] = ∫ ω, σ_X(T_h(ω)) ∂P` for a renewal-sampled discrete-time
weakly stationary process. -/
theorem sampledDiscProcess_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) {τ : ℕ → Ω → ℕ}
    (hindep_Xτ : IndepFun (fun ω (t : ℤ) ↦ X t ω) (fun ω (i : ℕ) ↦ τ i ω) P)
    (hindep_τ : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) :
    (∀ k : ℕ, MemLp (sampledDiscProcess X τ k) 2 P) ∧
      (∀ k : ℕ, ∫ ω, sampledDiscProcess X τ k ω ∂P = ∫ ω, X 0 ω ∂P) ∧
      ∀ k h : ℕ, cov[sampledDiscProcess X τ (k + h), sampledDiscProcess X τ k; P] =
        sampledDiscAutocov P (autocovariance X P) τ h := by
  let σ_X : ℤ → ℝ := autocovariance X P
  let ZX : Ω → ℤ → ℝ := fun ω z ↦ discMeasVersion hX z ω
  let Zτ : Ω → ℕ → ℕ := fun ω i ↦ τ i ω
  have hZX_meas : Measurable ZX := measurable_discMeasPi hX
  have hZτ_meas : Measurable Zτ := measurable_pi_iff.mpr hτ_meas
  have hprod_map := map_prod_discMeasVersion_eq hX hindep_Xτ hτ_meas
  have hPZX_prob := isProbabilityMeasure_map P hZX_meas
  have hPZτ_prob := isProbabilityMeasure_map P hZτ_meas
  let m : ℝ := ∫ ω, X 0 ω ∂P
  have h_slice_sq (z : ℤ) : ∫⁻ f : ℤ → ℝ, ‖f z‖ₑ ^ 2 ∂(P.map ZX) =
      ENNReal.ofReal (σ_X 0 + m ^ 2) := by
    rw [lintegral_map (((measurable_pi_apply z).eNorm).pow_const 2) hZX_meas]
    exact lintegral_enorm_sq_discMeasVersion hX z
  have hYmk_ae (k : ℕ) : (fun ω ↦ discMeasVersion hX (linearRenewalTime τ k ω : ℤ) ω) =ᵐ[P]
      sampledDiscProcess X τ k := (discMeasVersion_ae_eq_all hX).mono fun ω hω ↦ hω _
  have h_memLp (k : ℕ) : MemLp (sampledDiscProcess X τ k) 2 P := by
    let Y' : Ω → ℝ := fun ω ↦ discMeasVersion hX (linearRenewalTime τ k ω : ℤ) ω
    have hY'_meas : Measurable Y' := measurable_eval_int_pi.comp
      (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℤ))).comp
        (Finset.measurable_sum (Finset.range k) fun i _ ↦ hτ_meas i)).prodMk hZX_meas)
    refine (((memLp_two_iff_integrable_sq hY'_meas.aestronglyMeasurable).mpr
      ⟨(hY'_meas.pow_const 2).aestronglyMeasurable, ?_⟩).ae_eq (hYmk_ae k))
    rw [hasFiniteIntegral_iff_eNorm]
    let F : (ℤ → ℝ) × (ℕ → ℕ) → ℝ≥0∞ :=
      fun q ↦ ‖q.1 ((∑ i ∈ Finset.range k, q.2 i : ℕ) : ℤ)‖ₑ ^ 2
    have hF_meas : Measurable F := ((measurable_eval_int_pi.comp
      (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℤ))).comp
        (Finset.measurable_sum (Finset.range k) fun i _ ↦
          (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_fst)).eNorm).pow_const 2
    rw [show ∫⁻ ω, ‖(Y' ω) ^ 2‖ₑ ∂P = ∫⁻ q, F q ∂((P.map ZX).prod (P.map Zτ)) by
      rw [← hprod_map, lintegral_map hF_meas (hZX_meas.prodMk hZτ_meas)]
      exact lintegral_congr fun _ ↦ by rw [eNorm_pow]; rfl,
      lintegral_prod_symm _ hF_meas.aemeasurable]
    dsimp only [F]
    simp_rw [show ∀ d : ℕ → ℕ,
        ∫⁻ f : ℤ → ℝ, ‖f ((∑ i ∈ Finset.range k, d i : ℕ) : ℤ)‖ₑ ^ 2 ∂(P.map ZX) =
        ENNReal.ofReal (σ_X 0 + m ^ 2) from fun d ↦ h_slice_sq _,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have h_mean (k : ℕ) : ∫ ω, sampledDiscProcess X τ k ω ∂P = m := by
    rw [← integral_congr_ae (hYmk_ae k)]
    let G : (ℤ → ℝ) × (ℕ → ℕ) → ℝ := fun q ↦ q.1 ((∑ i ∈ Finset.range k, q.2 i : ℕ) : ℤ)
    have hG_meas : Measurable G := measurable_eval_int_pi.comp
      (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℤ))).comp
        (Finset.measurable_sum (Finset.range k) fun i _ ↦
          (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_fst)
    have hG_int : Integrable G ((P.map ZX).prod (P.map Zτ)) := by
      rw [← hprod_map, integrable_map_measure hG_meas.aestronglyMeasurable
        (hZX_meas.prodMk hZτ_meas).aemeasurable]
      exact ((h_memLp k).ae_eq (hYmk_ae k).symm).integrable one_le_two
    rw [show ∫ ω, discMeasVersion hX (linearRenewalTime τ k ω : ℤ) ω ∂P =
        ∫ q, G q ∂((P.map ZX).prod (P.map Zτ)) by
      rw [← hprod_map, integral_map (hZX_meas.prodMk hZτ_meas).aemeasurable
        hG_meas.aestronglyMeasurable]; rfl, integral_prod_symm G hG_int]
    have hslice (d : ℕ → ℕ) : ∫ f : ℤ → ℝ, G (f, d) ∂(P.map ZX) = m := by
      dsimp only [G]
      rw [integral_map hZX_meas.aemeasurable (measurable_pi_apply _).aestronglyMeasurable]
      exact integral_discMeasVersion hX _
    simp_rw [hslice, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨h_memLp, h_mean, fun k h ↦ ?_⟩
  let H : (ℤ → ℝ) × (ℕ → ℕ) → ℝ := fun q ↦
    (q.1 ((∑ i ∈ Finset.range (k + h), q.2 i : ℕ) : ℤ) - m) *
      (q.1 ((∑ i ∈ Finset.range k, q.2 i : ℕ) : ℤ) - m)
  have hH_meas : Measurable H :=
    ((measurable_eval_int_pi.comp (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℤ))).comp
      (Finset.measurable_sum (Finset.range (k + h)) fun i _ ↦
        (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_fst)).sub
          measurable_const).mul
      ((measurable_eval_int_pi.comp (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℤ))).comp
        (Finset.measurable_sum (Finset.range k) fun i _ ↦
          (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_fst)).sub
            measurable_const)
  have hYmk_prod_ae : (fun ω ↦
      (discMeasVersion hX (linearRenewalTime τ (k + h) ω : ℤ) ω - m) *
        (discMeasVersion hX (linearRenewalTime τ k ω : ℤ) ω - m)) =ᵐ[P]
      fun ω ↦ (sampledDiscProcess X τ (k + h) ω - m) * (sampledDiscProcess X τ k ω - m) :=
    ((hYmk_ae (k + h)).and (hYmk_ae k)).mono fun ω ⟨h1, h2⟩ ↦ by
      dsimp only at h1 h2 ⊢; rw [h1, h2]
  have hH_int : Integrable H ((P.map ZX).prod (P.map Zτ)) := by
    rw [← hprod_map, integrable_map_measure hH_meas.aestronglyMeasurable
      (hZX_meas.prodMk hZτ_meas).aemeasurable]
    exact (((h_memLp (k + h)).sub (memLp_const m)).integrable_mul
      ((h_memLp k).sub (memLp_const m))).congr hYmk_prod_ae.symm
  rw [covariance, h_mean (k + h), h_mean k, ← integral_congr_ae hYmk_prod_ae,
    show ∫ ω, (discMeasVersion hX (linearRenewalTime τ (k + h) ω : ℤ) ω - m) *
        (discMeasVersion hX (linearRenewalTime τ k ω : ℤ) ω - m) ∂P =
      ∫ q, H q ∂((P.map ZX).prod (P.map Zτ)) by
      rw [← hprod_map, integral_map (hZX_meas.prodMk hZτ_meas).aemeasurable
        hH_meas.aestronglyMeasurable]; rfl, integral_prod_symm H hH_int]
  have hslice_cov (d : ℕ → ℕ) : ∫ f : ℤ → ℝ, H (f, d) ∂(P.map ZX) =
      σ_X (((∑ i ∈ Finset.Ico k (k + h), d i : ℕ) : ℤ)) := by
    let z₁ : ℤ := ((∑ i ∈ Finset.range (k + h), d i : ℕ) : ℤ)
    let z₂ : ℤ := ((∑ i ∈ Finset.range k, d i : ℕ) : ℤ)
    let g : (ℤ → ℝ) → ℝ := fun f ↦ (f z₁ - m) * (f z₂ - m)
    have hg_meas : Measurable g :=
      ((measurable_pi_apply z₁).sub measurable_const).mul
        ((measurable_pi_apply z₂).sub measurable_const)
    rw [show ∫ f : ℤ → ℝ, H (f, d) ∂(P.map ZX) = ∫ f, g f ∂(P.map ZX) from rfl,
      integral_map hZX_meas.aemeasurable hg_meas.aestronglyMeasurable,
      show ∫ ω, g (ZX ω) ∂P = ∫ ω, (X z₁ ω - m) * (X z₂ ω - m) ∂P from
        integral_congr_ae ((discMeasVersion_ae_eq_all hX).mono fun _ hω ↦ by simp [g, ZX, hω])]
    have hc := hX.cov_eq_autocovariance z₁ z₂
    simp only [covariance, hX.integral_eq z₁, hX.integral_eq z₂] at hc
    change ∫ ω, (X z₁ ω - m) * (X z₂ ω - m) ∂P = σ_X (z₁ - z₂) at hc
    have hsplit := Finset.sum_range_add_sum_Ico d (Nat.le_add_right k h)
    rw [hc]; congr 1; dsimp only [z₁, z₂]; rw [← hsplit]; push_cast; ring
  simp_rw [hslice_cov]
  let φ : (ℕ → ℕ) → ℝ := fun d ↦ σ_X (((∑ i ∈ Finset.Ico k (k + h), d i : ℕ) : ℤ))
  have hφ_meas : Measurable φ :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ σ_X (n : ℤ))).comp
      (Finset.measurable_sum (Finset.Ico k (k + h)) fun i _ ↦ measurable_pi_apply i)
  rw [show ∫ d : ℕ → ℕ, σ_X (((∑ i ∈ Finset.Ico k (k + h), d i : ℕ) : ℤ)) ∂(P.map Zτ) =
      ∫ d, φ d ∂(P.map Zτ) from rfl,
    integral_map hZτ_meas.aemeasurable hφ_meas.aestronglyMeasurable, sampledDiscAutocov_apply]
  let Δreal : ℕ → Ω → ℝ := fun i ω ↦ (τ i ω : ℝ)
  have hΔ_indep : iIndepFun Δreal P :=
    hindep_τ.comp (fun _ n ↦ (n : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hΔ_law : ∀ i, HasLaw (Δreal i) (P.map (Δreal 0)) P := fun i ↦
    ⟨((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp (hτ_meas i)).aemeasurable,
      ((hτ_ident i).comp Measurable.of_discrete).map_eq⟩
  have hid_sum := identDistrib_sum_Ico_renewalWalk hΔ_indep hΔ_law k h
  let g_nat : ℝ → ℝ := fun x ↦ σ_X (⌊x⌋₊ : ℤ)
  have hg_meas : Measurable g_nat :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ σ_X (n : ℤ))).comp Nat.measurable_floor
  have hid_g := (hid_sum.comp hg_meas).integral_eq
  simp only [Function.comp_def, g_nat, Δreal, renewalWalk_apply] at hid_g
  simpa only [← Nat.cast_sum, Nat.floor_natCast, linearRenewalTime_apply] using hid_g

private lemma identDistrib_comp_measurePreserving {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {f : Ω₁ → Ω₂} (hf : MeasurePreserving f P₁ P₂) {g : Ω₂ → α} (hg : AEMeasurable g P₂) :
    IdentDistrib (fun ω ↦ g (f ω)) g P₁ P₂ :=
  ⟨hg.comp_quasiMeasurePreserving hf.quasiMeasurePreserving, hg, by
    change P₁.map (g ∘ f) = P₂.map g
    rw [← AEMeasurable.map_map_of_aemeasurable (by rwa [hf.map_eq]) hf.aemeasurable, hf.map_eq]⟩

private lemma identDistrib_prod_sum_convolutionPower {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {S₁ : Ω₁ → ℝ} {S₂ : Ω₂ → ℝ} {S : Ω₁ → ℝ} {a b : ℕ}
    (h1 : HasLaw S₁ (μ.convolutionPower a) P₁) (h2 : HasLaw S₂ (μ.convolutionPower b) P₂)
    (hS : HasLaw S (μ.convolutionPower (a + b)) P₁) :
    IdentDistrib (fun ω' : Ω₁ × Ω₂ ↦ S₁ ω'.1 + S₂ ω'.2) S (P₁.prod P₂) P₁ := by
  have hid1 := identDistrib_comp_measurePreserving
    (measurePreserving_fst (μ := P₁) (ν := P₂)) h1.aemeasurable
  have hid2 := identDistrib_comp_measurePreserving
    (measurePreserving_snd (μ := P₁) (ν := P₂)) h2.aemeasurable
  have h1' : HasLaw (fun ω' : Ω₁ × Ω₂ ↦ S₁ ω'.1) (μ.convolutionPower a) (P₁.prod P₂) :=
    ⟨hid1.aemeasurable_fst, hid1.map_eq.trans h1.map_eq⟩
  have h2' : HasLaw (fun ω' : Ω₁ × Ω₂ ↦ S₂ ω'.2) (μ.convolutionPower b) (P₁.prod P₂) :=
    ⟨hid2.aemeasurable_fst, hid2.map_eq.trans h2.map_eq⟩
  have hind : IndepFun (fun ω' : Ω₁ × Ω₂ ↦ S₁ ω'.1) (fun ω' : Ω₁ × Ω₂ ↦ S₂ ω'.2) (P₁.prod P₂) := by
    have hind_proj : IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) Prod.snd (P₁.prod P₂) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod]
      simp
    refine (hind_proj.comp h1.aemeasurable.measurable_mk h2.aemeasurable.measurable_mk).congr ?_ ?_
    · exact (measurePreserving_fst (μ := P₁) (ν := P₂)).quasiMeasurePreserving.ae
        h1.aemeasurable.ae_eq_mk.symm
    · exact (measurePreserving_snd (μ := P₁) (ν := P₂)).quasiMeasurePreserving.ae
        h2.aemeasurable.ae_eq_mk.symm
  have hsum := hind.hasLaw_fun_add h1' h2'
  rw [← Measure.convolutionPower_add] at hsum
  exact hsum.identDistrib hS

private lemma cov_sampledDisc_const_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) {τ : ℕ → Ω → ℕ}
    (hindep_Xτ : IndepFun (fun ω (t : ℤ) ↦ X t ω) (fun ω (i : ℕ) ↦ τ i ω) P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hY_lp : ∀ k, MemLp (sampledDiscProcess X τ k) 2 P)
    (hY_mean : ∀ k, ∫ ω, sampledDiscProcess X τ k ω ∂P = ∫ ω, X 0 ω ∂P) (m : ℕ) (z₂ : ℤ) :
    cov[sampledDiscProcess X τ m, X z₂; P] =
      ∫ ω, autocovariance X P ((linearRenewalTime τ m ω : ℤ) - z₂) ∂P := by
  let σ_X : ℤ → ℝ := autocovariance X P
  let m₀ : ℝ := ∫ ω, X 0 ω ∂P
  have hPZX_prob := isProbabilityMeasure_map P (measurable_discMeasPi hX)
  have hPZτ_prob := isProbabilityMeasure_map P (measurable_pi_iff.mpr hτ_meas)
  have hprod_P := map_prod_discMeasVersion_eq hX hindep_Xτ hτ_meas
  let H : (ℤ → ℝ) × (ℕ → ℕ) → ℝ := fun q ↦
    (q.1 ((∑ i ∈ Finset.range m, q.2 i : ℕ) : ℤ) - m₀) * (q.1 z₂ - m₀)
  have hH_meas : Measurable H :=
    ((measurable_eval_int_pi.comp (((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℤ))).comp
      (Finset.measurable_sum (Finset.range m) fun i _ ↦
        (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_fst)).sub
          measurable_const).mul
      (((measurable_pi_apply z₂).comp measurable_fst).sub measurable_const)
  have hae_prod : (fun ω ↦
      (discMeasVersion hX (linearRenewalTime τ m ω : ℤ) ω - m₀) *
        (discMeasVersion hX z₂ ω - m₀)) =ᵐ[P]
      fun ω ↦ (sampledDiscProcess X τ m ω - m₀) * (X z₂ ω - m₀) :=
    (discMeasVersion_ae_eq_all hX).mono fun ω hω ↦ by dsimp only; rw [hω _, hω _]; rfl
  have hH_int : Integrable H
      ((P.map fun ω z ↦ discMeasVersion hX z ω).prod (P.map fun ω i ↦ τ i ω)) := by
    rw [← hprod_P, integrable_map_measure hH_meas.aestronglyMeasurable
      ((measurable_discMeasPi hX).prodMk (measurable_pi_iff.mpr hτ_meas)).aemeasurable]
    exact (((hY_lp m).sub (memLp_const m₀)).integrable_mul
      ((hX.memLp z₂).sub (memLp_const m₀))).congr hae_prod.symm
  rw [covariance, hY_mean m, hX.integral_eq z₂, ← integral_congr_ae hae_prod,
    show ∫ ω, (discMeasVersion hX (linearRenewalTime τ m ω : ℤ) ω - m₀) *
        (discMeasVersion hX z₂ ω - m₀) ∂P =
      ∫ q, H q ∂((P.map fun ω z ↦ discMeasVersion hX z ω).prod (P.map fun ω i ↦ τ i ω)) by
      rw [← hprod_P, integral_map
        ((measurable_discMeasPi hX).prodMk (measurable_pi_iff.mpr hτ_meas)).aemeasurable
        hH_meas.aestronglyMeasurable]; rfl, integral_prod_symm H hH_int]
  have hinner (d : ℕ → ℕ) :
      ∫ f : ℤ → ℝ, H (f, d) ∂(P.map fun ω z ↦ discMeasVersion hX z ω) =
        σ_X (((∑ i ∈ Finset.range m, d i : ℕ) : ℤ) - z₂) := by
    let z₁ : ℤ := ((∑ i ∈ Finset.range m, d i : ℕ) : ℤ)
    have hmeas_p : Measurable (fun f : ℤ → ℝ ↦ (f z₁ - m₀) * (f z₂ - m₀)) :=
      ((measurable_pi_apply z₁).sub measurable_const).mul
        ((measurable_pi_apply z₂).sub measurable_const)
    rw [show ∫ f : ℤ → ℝ, H (f, d) ∂(P.map fun ω z ↦ discMeasVersion hX z ω) =
        ∫ f : ℤ → ℝ, (f z₁ - m₀) * (f z₂ - m₀) ∂(P.map fun ω z ↦ discMeasVersion hX z ω)
        from rfl,
      integral_map (measurable_discMeasPi hX).aemeasurable hmeas_p.aestronglyMeasurable]
    have hcongr : (fun ω ↦ (discMeasVersion hX z₁ ω - m₀) * (discMeasVersion hX z₂ ω - m₀)) =ᵐ[P]
        fun ω ↦ (X z₁ ω - m₀) * (X z₂ ω - m₀) :=
      (discMeasVersion_ae_eq_all hX).mono fun _ hω ↦ by simp [hω]
    rw [integral_congr_ae hcongr]
    have hc := hX.cov_eq_autocovariance z₁ z₂
    simpa only [covariance, hX.integral_eq z₁, hX.integral_eq z₂, m₀] using hc
  simp_rw [hinner]
  have hmeas_out : Measurable (fun d : ℕ → ℕ ↦ σ_X (((∑ i ∈ Finset.range m, d i : ℕ) : ℤ) - z₂)) :=
    (Measurable.of_discrete (f := fun z : ℤ ↦ σ_X z)).comp
      (((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℤ))).comp
        (Finset.measurable_sum (Finset.range m) fun i _ ↦ measurable_pi_apply i)).sub_const z₂)
  rw [integral_map (measurable_pi_iff.mpr hτ_meas).aemeasurable hmeas_out.aestronglyMeasurable]; rfl

private lemma weaklyStationary_of_prod_split {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {Y_pos : ℕ → Ω₁ → ℝ} {Y_neg : ℕ → Ω₁ × Ω₂ → ℝ} {γ : ℕ → ℝ}
    {m₀ : ℝ} (hpos_lp : ∀ n, MemLp (Y_pos n) 2 P₁)
    (hpos_mean : ∀ n, ∫ ω, Y_pos n ω ∂P₁ = m₀)
    (hpos_cov : ∀ k h, cov[Y_pos (k + h), Y_pos k; P₁] = γ h)
    (hneg_lp : ∀ n, MemLp (Y_neg n) 2 (P₁.prod P₂))
    (hneg_mean : ∀ n, ∫ ω', Y_neg n ω' ∂(P₁.prod P₂) = m₀)
    (hmix_cov : ∀ m n, cov[fun ω' : Ω₁ × Ω₂ ↦ Y_pos m ω'.1, Y_neg n; P₁.prod P₂] = γ (m + n + 1))
    (hneg_cov : ∀ m n, m ≤ n → cov[Y_neg m, Y_neg n; P₁.prod P₂] = γ (n - m)) :
    let Y : ℤ → Ω₁ × Ω₂ → ℝ := fun z ω' ↦ match z with
      | Int.ofNat n => Y_pos n ω'.1
      | Int.negSucc n => Y_neg n ω'
    IsWeaklyStationary Y (P₁.prod P₂) ∧
      (∀ k : ℕ, IdentDistrib (Y (k : ℤ)) (Y_pos k) (P₁.prod P₂) P₁) ∧
      (∀ h : ℕ, autocovariance Y (P₁.prod P₂) (h : ℤ) = γ h) := by
  intro Y
  have hfst := measurePreserving_fst (μ := P₁) (ν := P₂)
  have hlp : ∀ t : ℤ, MemLp (Y t) 2 (P₁.prod P₂)
    | Int.ofNat n => (hpos_lp n).comp_measurePreserving hfst
    | Int.negSucc n => hneg_lp n
  have hmean : ∀ t : ℤ, ∫ ω', Y t ω' ∂(P₁.prod P₂) = m₀
    | Int.ofNat n =>
        ((identDistrib_comp_measurePreserving hfst (hpos_lp n).aemeasurable).integral_eq).trans
          (hpos_mean n)
    | Int.negSucc n => hneg_mean n
  have hcov_ge (t s : ℤ) (hst : s ≤ t) : cov[Y t, Y s; P₁.prod P₂] = γ (t - s).toNat := by
    cases t with
    | ofNat m =>
        cases s with
        | ofNat n =>
            have hnm : n ≤ m := Int.ofNat_le.mp hst
            have hto : (Int.ofNat m - Int.ofNat n).toNat = m - n := by
              simp only [Int.ofNat_eq_natCast]; omega
            have hm_eq : m = n + (m - n) := by omega
            change cov[fun ω' ↦ Y_pos m ω'.1, fun ω' ↦ Y_pos n ω'.1; P₁.prod P₂] = _
            have hprod_id := identDistrib_comp_measurePreserving hfst
              (((hpos_lp m).sub (memLp_const (∫ x, Y_pos m x ∂P₁))).integrable_mul
                ((hpos_lp n).sub (memLp_const (∫ x,
                  Y_pos n x ∂P₁)))).aestronglyMeasurable.aemeasurable
            have hprod_eq : ∫ ω : Ω₁ × Ω₂,
                (Y_pos m ω.1 - ∫ x, Y_pos m x ∂P₁) * (Y_pos n ω.1 - ∫ x, Y_pos n x ∂P₁)
                  ∂(P₁.prod P₂) =
                ∫ x : Ω₁, (Y_pos m x - ∫ x, Y_pos m x ∂P₁) * (Y_pos n x - ∫ x, Y_pos n x ∂P₁)
                  ∂P₁ := hprod_id.integral_eq
            rw [covariance,
              (identDistrib_comp_measurePreserving hfst (hpos_lp m).aemeasurable).integral_eq,
              (identDistrib_comp_measurePreserving hfst (hpos_lp n).aemeasurable).integral_eq,
              hprod_eq, hto, ← covariance, hm_eq, hpos_cov n (m - n)]
            congr 1; omega
        | negSucc n =>
            have hto : (Int.ofNat m - Int.negSucc n).toNat = m + n + 1 := by
              simp only [Int.ofNat_eq_natCast]; omega
            rw [hto]; exact hmix_cov m n
    | negSucc m =>
        cases s with
        | ofNat n =>
            exfalso; simp only [Int.ofNat_eq_natCast] at hst; omega
        | negSucc n =>
            have hto : (Int.negSucc m - Int.negSucc n).toNat = n - m := by omega
            rw [hto]; exact hneg_cov m n (by omega)
  have hcov_all (t s : ℤ) : cov[Y t, Y s; P₁.prod P₂] = γ (t - s).natAbs := by
    rcases le_total s t with hst | hts
    · rw [hcov_ge t s hst]; congr 1; omega
    · rw [covariance_comm, hcov_ge s t hts]; congr 1; omega
  exact ⟨⟨hlp, fun t ↦ (hmean t).trans (hmean 0).symm, fun t s ↦ by
      rw [hcov_all t s, hcov_all (t - s) 0, sub_zero]⟩,
    fun k ↦ identDistrib_comp_measurePreserving hfst (hpos_lp k).aemeasurable,
    fun h ↦ by rw [autocovariance_apply, hcov_all (h : ℤ) 0, sub_zero, Int.natAbs_natCast]⟩

/-- Weak stationarity (`\label{sampled1}`) of the renewal-sampled continuous-time process:
under the standing hypotheses of `IsContCovStationary.sampledContProcess_moments`, there exists a
two-sided weakly stationary realization `Y : ℤ → Ω' → ℝ` whose nonnegative coordinates
`(Y k)_{k ∈ ℕ}` have the same marginals and autocovariance sequence as `sampledContProcess X Δ`. -/
theorem IsContCovStationary.isWeaklyStationary_sampledContProcess.{u} {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ} {σ_X : ℝ → ℝ}
    (hX : IsContCovStationary P X σ_X) {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hindep_XΔ : IndepContProcessSeq P X Δ) (hindep_Δ : iIndepFun Δ P)
    (hΔ_meas : ∀ j, Measurable (Δ j)) (hlaw : ∀ j, HasLaw (Δ j) μ P)
    (hμ_nn : μ (Set.Iio 0) = 0) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (Y : ℤ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ IsWeaklyStationary Y P' ∧
        (∀ k : ℕ, IdentDistrib (Y (k : ℤ)) (sampledContProcess X Δ k) P' P) ∧
        (∀ h : ℕ, autocovariance Y P' (h : ℤ) = sampledContAutocov P σ_X Δ h) := by
  have := hX.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
  have hmom := hX.sampledContProcess_moments hindep_XΔ hindep_Δ hΔ_meas hlaw hμ_nn
  let P_neg : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let P' : Measure (Ω × (ℕ → ℝ)) := P.prod P_neg
  let m₀ : ℝ := ∫ ω, X 0 ω ∂P
  let W : ℕ → (ℕ → ℝ) → ℝ := fun n δ ↦ ∑ i ∈ Finset.range (n + 1), δ i
  let Y_neg : ℕ → Ω × (ℕ → ℝ) → ℝ := fun n ω' ↦ X (-W n ω'.2) ω'.1
  have hW_meas (n : ℕ) : Measurable (W n) :=
    Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦ measurable_pi_apply i
  have hYn_meas (n : ℕ) : Measurable (Y_neg n) :=
    hX.measurable_uncurry.comp (((hW_meas n).neg.comp measurable_snd).prodMk measurable_fst)
  have hYn_lp (n : ℕ) : MemLp (Y_neg n) 2 P' := by
    refine (memLp_two_iff_integrable_sq (hYn_meas n).aestronglyMeasurable).mpr
      ⟨((hYn_meas n).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      show (fun ω' : Ω × (ℕ → ℝ) ↦ ‖(Y_neg n ω') ^ 2‖ₑ) = fun ω' ↦ ‖Y_neg n ω'‖ₑ ^ 2 from
        funext fun _ ↦ eNorm_pow _ 2,
      lintegral_prod_symm _ ((hYn_meas n).eNorm.pow_const 2).aemeasurable]
    have hslice (δ : ℕ → ℝ) : ∫⁻ ω, ‖X (-W n δ) ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (σ_X 0 + m₀ ^ 2) := by
      have hv := hX.variance_eq (-W n δ)
      rw [variance_eq_sub (hX.memLp_two (-W n δ)), hX.integral_eq (-W n δ)] at hv
      have hval : ∫ ω, (X (-W n δ) ω) ^ 2 ∂P = σ_X 0 + m₀ ^ 2 := by
        change ∫ ω, (X (-W n δ) ω) ^ 2 ∂P - m₀ ^ 2 = σ_X 0 at hv; linarith
      rw [← hval, ofReal_integral_eq_lintegral_ofReal (hX.memLp_two (-W n δ)).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ by rw [← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]
    dsimp only [Y_neg]
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  have hYn_mean (n : ℕ) : ∫ ω', Y_neg n ω' ∂P' = m₀ := by
    rw [integral_prod_symm _ ((hYn_lp n).integrable one_le_two)]
    dsimp only [Y_neg]
    simp_rw [hX.integral_eq _, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rfl
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have h0 : (P.map (Δ j)) (Set.Iio 0) = 0 := (hlaw j).map_eq ▸ hμ_nn
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iio, measure_eq_zero_iff_ae_notMem] at h0
    exact h0.mono fun _ hω ↦ not_lt.mp hω
  have hT_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ renewalWalk Δ n ω :=
    ((ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hΔ_nn j).mono
      fun ω hω ↦ by rw [renewalWalk_apply]; exact Finset.sum_nonneg fun j hj ↦ hω j hj
  have hT_law (n : ℕ) : HasLaw (renewalWalk Δ n) (μ.convolutionPower n) P := by
    have h1 := hindep_Δ.hasLaw_finset_sum_convolutionPower hlaw (Finset.range n)
    have heq : (∑ i ∈ Finset.range n, Δ i) = renewalWalk Δ n := by
      ext ω; rw [Finset.sum_apply, renewalWalk_apply]
    rw [Finset.card_range, heq] at h1
    exact h1
  have hneg_indep : iIndepFun (fun (i : ℕ) (δ : ℕ → ℝ) ↦ δ i) P_neg :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ (id : ℝ → ℝ))
      (fun _ ↦ measurable_id)
  have hneg_law (i : ℕ) : HasLaw (fun δ : ℕ → ℝ ↦ δ i) μ P_neg :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).hasLaw
  have hW_law (n : ℕ) : HasLaw (W n) (μ.convolutionPower (n + 1)) P_neg := by
    have h1 := hneg_indep.hasLaw_finset_sum_convolutionPower hneg_law (Finset.range (n + 1))
    have heq : (∑ i ∈ Finset.range (n + 1), fun δ : ℕ → ℝ ↦ δ i) = W n := by
      ext δ; rw [Finset.sum_apply]
    rw [Finset.card_range, heq] at h1
    exact h1
  have hW_nn (n : ℕ) : ∀ᵐ δ ∂P_neg, 0 ≤ W n δ :=
    ((hW_law n).identDistrib (hT_law (n + 1))).symm.ae_snd measurableSet_Ici (hT_nn (n + 1))
  have hmix (m n : ℕ) :
      cov[fun ω' : Ω × (ℕ → ℝ) ↦ sampledContProcess X Δ m ω'.1, Y_neg n; P'] =
        sampledContAutocov P σ_X Δ (m + n + 1) := by
    have hfst := measurePreserving_fst (μ := P) (ν := P_neg)
    let F : Ω × (ℕ → ℝ) → ℝ := fun ω' ↦ (sampledContProcess X Δ m ω'.1 - m₀) * (Y_neg n ω' - m₀)
    have hF_int : Integrable F (P.prod P_neg) :=
      ((hmom.1 m).comp_measurePreserving hfst).sub (memLp_const m₀) |>.integrable_mul
        ((hYn_lp n).sub (memLp_const m₀))
    rw [covariance,
      (identDistrib_comp_measurePreserving hfst (hmom.1 m).aemeasurable).integral_eq,
      hmom.2.1 m, hYn_mean n]
    dsimp only [P']
    rw [show ∫ ω : Ω × (ℕ → ℝ), (sampledContProcess X Δ m ω.1 - m₀) * (Y_neg n ω - m₀)
          ∂(P.prod P_neg) = ∫ q, F q ∂(P.prod P_neg) from rfl, integral_prod_symm F hF_int]
    have hslice (δ : ℕ → ℝ) :
        ∫ ω, F (ω, δ) ∂P = ∫ ω, σ_X |renewalWalk Δ m ω - -W n δ| ∂P := by
      have hc := cov_sampledCont_const_time hX hindep_XΔ hΔ_meas hmom.1 hmom.2.1 m (-W n δ)
      simpa only [F, Y_neg, covariance, hmom.2.1 m, hX.integral_eq _, m₀] using hc
    simp_rw [hslice]
    have hm_all : Measurable (fun ω' : Ω × (ℕ → ℝ) ↦ σ_X |renewalWalk Δ m ω'.1 - -W n ω'.2|) :=
      hX.measurable_autocov_abs.comp
        (((measurable_renewalWalk hΔ_meas m).comp measurable_fst).sub
          ((hW_meas n).neg.comp measurable_snd))
    rw [← integral_prod_symm _ (Integrable.of_bound hm_all.aestronglyMeasurable (σ_X 0)
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hX.abs_autocov_abs_le _))]
    have hid := identDistrib_prod_sum_convolutionPower (hT_law m) (hW_law n) (hT_law (m + n + 1))
    have hae : (fun ω' : Ω × (ℕ → ℝ) ↦ σ_X |renewalWalk Δ m ω'.1 - -W n ω'.2|) =ᵐ[P']
        fun ω' ↦ σ_X |renewalWalk Δ m ω'.1 + W n ω'.2| :=
      Eventually.of_forall fun ω' ↦ by simp only [sub_neg_eq_add]
    have hid_eq := (hid.comp hX.measurable_autocov_abs).integral_eq
    simp only [Function.comp_def] at hid_eq
    rw [integral_congr_ae hae, hid_eq, sampledContAutocov_apply]
    exact integral_congr_ae ((hT_nn (m + n + 1)).mono fun ω hω ↦ by
      dsimp only; rw [abs_of_nonneg hω])
  have hneg_cov (m n : ℕ) (hmn : m ≤ n) :
      cov[Y_neg m, Y_neg n; P'] = sampledContAutocov P σ_X Δ (n - m) := by
    let F : Ω × (ℕ → ℝ) → ℝ := fun ω' ↦ (Y_neg m ω' - m₀) * (Y_neg n ω' - m₀)
    have hF_int : Integrable F (P.prod P_neg) :=
      ((hYn_lp m).sub (memLp_const m₀)).integrable_mul ((hYn_lp n).sub (memLp_const m₀))
    rw [covariance, hYn_mean m, hYn_mean n]
    dsimp only [P']
    rw [show ∫ ω : Ω × (ℕ → ℝ), (Y_neg m ω - m₀) * (Y_neg n ω - m₀) ∂(P.prod P_neg) =
        ∫ q, F q ∂(P.prod P_neg) from rfl, integral_prod_symm F hF_int]
    simp_rw [show ∀ δ, ∫ ω, F (ω, δ) ∂P = σ_X |-W m δ - -W n δ| from
      fun δ ↦ by simpa only [F, Y_neg, covariance, hX.integral_eq _, m₀] using
        hX.covariance_eq_sub_abs (-W m δ) (-W n δ)]
    have hsum_ico : HasLaw (fun δ : ℕ → ℝ ↦ ∑ i ∈ Finset.Ico (m + 1) (n + 1), δ i)
        (μ.convolutionPower (n - m)) P_neg := by
      have h1 := hneg_indep.hasLaw_finset_sum_convolutionPower hneg_law (Finset.Ico (m + 1) (n + 1))
      have hcard : (Finset.Ico (m + 1) (n + 1)).card = n - m := by simp [Nat.card_Ico]
      have heq : (∑ i ∈ Finset.Ico (m + 1) (n + 1), fun δ : ℕ → ℝ ↦ δ i) =
          fun δ : ℕ → ℝ ↦ ∑ i ∈ Finset.Ico (m + 1) (n + 1), δ i := by
        ext δ; rw [Finset.sum_apply]
      rw [hcard, heq] at h1; exact h1
    have hae : (fun δ : ℕ → ℝ ↦ σ_X |-W m δ - -W n δ|) =ᵐ[P_neg]
        fun δ ↦ σ_X |∑ i ∈ Finset.Ico (m + 1) (n + 1), δ i| :=
      Eventually.of_forall fun δ ↦ by
        have hdiff : -W m δ - -W n δ = ∑ i ∈ Finset.Ico (m + 1) (n + 1), δ i := by
          dsimp only [W]
          rw [neg_sub_neg, ← Finset.sum_range_add_sum_Ico δ (by omega : m + 1 ≤ n + 1),
            add_sub_cancel_left]
        dsimp only; rw [hdiff]
    have hid_eq := ((hsum_ico.identDistrib (hT_law (n - m))).comp
      hX.measurable_autocov_abs).integral_eq
    simp only [Function.comp_def] at hid_eq
    rw [integral_congr_ae hae, hid_eq, sampledContAutocov_apply]
    exact integral_congr_ae ((hT_nn (n - m)).mono fun ω hω ↦ by
      dsimp only; rw [abs_of_nonneg hω])
  obtain ⟨hws, hid, hac⟩ := weaklyStationary_of_prod_split hmom.1 hmom.2.1 hmom.2.2 hYn_lp hYn_mean
    hmix hneg_cov
  exact ⟨Ω × (ℕ → ℝ), inferInstance, P', _, inferInstance, hws, hid, hac⟩

/-- Weak stationarity (`\label{sampled1}`) of the renewal-sampled discrete-time process: under the
standing hypotheses of `sampledDiscProcess_moments`, there exists a two-sided weakly stationary
realization `Y : ℤ → Ω' → ℝ` whose nonnegative coordinates `(Y k)_{k ∈ ℕ}` have the same marginals
and autocovariance sequence as `sampledDiscProcess X τ`. -/
theorem isWeaklyStationary_sampledDiscProcess.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P) {τ : ℕ → Ω → ℕ}
    (hindep_Xτ : IndepFun (fun ω (t : ℤ) ↦ X t ω) (fun ω (i : ℕ) ↦ τ i ω) P)
    (hindep_τ : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (Y : ℤ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ IsWeaklyStationary Y P' ∧
        (∀ k : ℕ, IdentDistrib (Y (k : ℤ)) (sampledDiscProcess X τ k) P' P) ∧
        (∀ h : ℕ, autocovariance Y P' (h : ℤ) = sampledDiscAutocov P (autocovariance X P) τ h) := by
  have hmom := sampledDiscProcess_moments hX hindep_Xτ hindep_τ hτ_meas hτ_ident
  let σ_X : ℤ → ℝ := autocovariance X P
  let ν : Measure ℕ := P.map (τ 0)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (hτ_meas 0) MeasurableSet.univ]; simp⟩
  let P_neg : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P' : Measure (Ω × (ℕ → ℕ)) := P.prod P_neg
  let m₀ : ℝ := ∫ ω, X 0 ω ∂P
  let W : ℕ → (ℕ → ℕ) → ℕ := fun n δ ↦ ∑ i ∈ Finset.range (n + 1), δ i
  let Y_neg : ℕ → Ω × (ℕ → ℕ) → ℝ := fun n ω' ↦ X (-(W n ω'.2 : ℤ)) ω'.1
  let Y_neg_mk : ℕ → Ω × (ℕ → ℕ) → ℝ := fun n ω' ↦ discMeasVersion hX (-(W n ω'.2 : ℤ)) ω'.1
  have hW_meas (n : ℕ) : Measurable (W n) :=
    Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦ measurable_pi_apply i
  have hYn_ae (n : ℕ) : Y_neg_mk n =ᵐ[P'] Y_neg n :=
    (measurePreserving_fst (μ := P) (ν := P_neg)).quasiMeasurePreserving.ae
      (discMeasVersion_ae_eq_all hX) |>.mono fun _ hω' ↦ hω' _
  have hYn_mk_meas (n : ℕ) : Measurable (Y_neg_mk n) :=
    measurable_eval_int_pi.comp ((((Measurable.of_discrete (f := fun k : ℕ ↦ -(k : ℤ))).comp
      (hW_meas n)).comp measurable_snd).prodMk ((measurable_discMeasPi hX).comp measurable_fst))
  have hYn_lp (n : ℕ) : MemLp (Y_neg n) 2 P' := by
    refine (((memLp_two_iff_integrable_sq (hYn_mk_meas n).aestronglyMeasurable).mpr
      ⟨((hYn_mk_meas n).pow_const 2).aestronglyMeasurable, ?_⟩).ae_eq (hYn_ae n))
    rw [hasFiniteIntegral_iff_eNorm,
      show (fun ω' : Ω × (ℕ → ℕ) ↦ ‖(Y_neg_mk n ω') ^ 2‖ₑ) = fun ω' ↦ ‖Y_neg_mk n ω'‖ₑ ^ 2 from
        funext fun _ ↦ eNorm_pow _ 2,
      lintegral_prod_symm _ ((hYn_mk_meas n).eNorm.pow_const 2).aemeasurable]
    dsimp only [Y_neg_mk]
    simp_rw [show ∀ δ : ℕ → ℕ,
        ∫⁻ ω, ‖discMeasVersion hX (-(W n δ : ℤ)) ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (σ_X 0 + m₀ ^ 2)
      from fun δ ↦ lintegral_enorm_sq_discMeasVersion hX (-(W n δ : ℤ)),
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hYn_mean (n : ℕ) : ∫ ω', Y_neg n ω' ∂P' = m₀ := by
    rw [← integral_congr_ae (hYn_ae n),
      integral_prod_symm _ (((hYn_lp n).ae_eq (hYn_ae n).symm).integrable one_le_two)]
    dsimp only [Y_neg_mk]
    simp_rw [integral_discMeasVersion hX _, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rfl
  let Δreal : ℕ → Ω → ℝ := fun i ω ↦ (τ i ω : ℝ)
  let μ : Measure ℝ := P.map (Δreal 0)
  have hΔ_meas : ∀ i, Measurable (Δreal i) := fun i ↦
    (Measurable.of_discrete : Measurable fun n : ℕ ↦ (n : ℝ)).comp (hτ_meas i)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (hΔ_meas 0) MeasurableSet.univ]; simp⟩
  have hΔ_indep : iIndepFun Δreal P :=
    hindep_τ.comp (fun _ n ↦ (n : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hΔ_law : ∀ i, HasLaw (Δreal i) μ P := fun i ↦
    ⟨(hΔ_meas i).aemeasurable, ((hτ_ident i).comp Measurable.of_discrete).map_eq⟩
  have hT_law (n : ℕ) : HasLaw (fun ω ↦ (linearRenewalTime τ n ω : ℝ))
    (μ.convolutionPower n) P := by
    have h1 := hΔ_indep.hasLaw_finset_sum_convolutionPower hΔ_law (Finset.range n)
    have heq : (∑ i ∈ Finset.range n, Δreal i) = fun ω ↦ (linearRenewalTime τ n ω : ℝ) := by
      ext ω; rw [Finset.sum_apply, linearRenewalTime_apply, Nat.cast_sum]
    rw [Finset.card_range, heq] at h1
    exact h1
  have hneg_indep : iIndepFun (fun (i : ℕ) (δ : ℕ → ℕ) ↦ (δ i : ℝ)) P_neg :=
    (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ (id : ℕ → ℕ))
      (fun _ ↦ measurable_id)).comp (fun _ n ↦ (n : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hneg_law (i : ℕ) : HasLaw (fun δ : ℕ → ℕ ↦ (δ i : ℝ)) μ P_neg :=
    ⟨((Measurable.of_discrete : Measurable fun n : ℕ ↦ (n : ℝ)).comp
      (measurable_pi_apply i)).aemeasurable, by
      have hcast : Measurable (fun n : ℕ ↦ (n : ℝ)) := Measurable.of_discrete
      change P_neg.map ((fun n : ℕ ↦ (n : ℝ)) ∘ fun δ : ℕ → ℕ ↦ δ i) =
        P.map ((fun n : ℕ ↦ (n : ℝ)) ∘ τ 0)
      rw [← Measure.map_map hcast (measurable_pi_apply i),
        ← Measure.map_map hcast (hτ_meas 0),
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).map_eq]⟩
  have hW_law (n : ℕ) :
      HasLaw (fun δ : ℕ → ℕ ↦ (W n δ : ℝ)) (μ.convolutionPower (n + 1)) P_neg := by
    have h1 := hneg_indep.hasLaw_finset_sum_convolutionPower hneg_law (Finset.range (n + 1))
    have heq : (∑ i ∈ Finset.range (n + 1), fun δ : ℕ → ℕ ↦ (δ i : ℝ)) =
        fun δ : ℕ → ℕ ↦ (W n δ : ℝ) := by
      ext δ; rw [Finset.sum_apply]; simp only [W, Nat.cast_sum]
    rw [Finset.card_range, heq] at h1
    exact h1
  have hmix (m n : ℕ) :
      cov[fun ω' : Ω × (ℕ → ℕ) ↦ sampledDiscProcess X τ m ω'.1, Y_neg n; P'] =
        sampledDiscAutocov P σ_X τ (m + n + 1) := by
    have hfst := measurePreserving_fst (μ := P) (ν := P_neg)
    let F : Ω × (ℕ → ℕ) → ℝ := fun ω' ↦ (sampledDiscProcess X τ m ω'.1 - m₀) * (Y_neg n ω' - m₀)
    have hF_int : Integrable F (P.prod P_neg) :=
      ((hmom.1 m).comp_measurePreserving hfst).sub (memLp_const m₀) |>.integrable_mul
        ((hYn_lp n).sub (memLp_const m₀))
    rw [covariance,
      (identDistrib_comp_measurePreserving hfst (hmom.1 m).aemeasurable).integral_eq,
      hmom.2.1 m, hYn_mean n]
    dsimp only [P']
    rw [show ∫ ω : Ω × (ℕ → ℕ), (sampledDiscProcess X τ m ω.1 - m₀) * (Y_neg n ω - m₀)
          ∂(P.prod P_neg) = ∫ q, F q ∂(P.prod P_neg) from rfl, integral_prod_symm F hF_int]
    have hslice (δ : ℕ → ℕ) :
        ∫ ω, F (ω, δ) ∂P = ∫ ω, σ_X (((linearRenewalTime τ m ω + W n δ : ℕ) : ℤ)) ∂P := by
      have hc := cov_sampledDisc_const_time hX hindep_Xτ hτ_meas hmom.1 hmom.2.1 m (-(W n δ : ℤ))
      simp only [covariance, hmom.2.1 m, hX.integral_eq _] at hc
      rw [show ∫ ω, F (ω, δ) ∂P =
          ∫ ω, (sampledDiscProcess X τ m ω - m₀) * (X (-(W n δ : ℤ)) ω - m₀) ∂P from rfl, hc]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [σ_X]; congr 1; push_cast; ring
    simp_rw [hslice]
    have hm_all : Measurable (fun ω' : Ω × (ℕ → ℕ) ↦
        σ_X (((linearRenewalTime τ m ω'.1 + W n ω'.2 : ℕ) : ℤ))) :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ σ_X (k : ℤ))).comp
        (((Finset.measurable_sum (Finset.range m) fun i _ ↦ hτ_meas i).comp measurable_fst).add
          ((hW_meas n).comp measurable_snd))
    rw [← integral_prod_symm _ (Integrable.of_bound hm_all.aestronglyMeasurable (σ_X 0)
      (ae_of_all _ fun ω' ↦ by rw [Real.norm_eq_abs]; exact hX.abs_autocovariance_le _))]
    have hid := identDistrib_prod_sum_convolutionPower (hT_law m) (hW_law n) (hT_law (m + n + 1))
    let g_nat : ℝ → ℝ := fun x ↦ σ_X (⌊x⌋₊ : ℤ)
    have hg_meas : Measurable g_nat :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ σ_X (k : ℤ))).comp Nat.measurable_floor
    have hid_g := (hid.comp hg_meas).integral_eq
    simp only [Function.comp_def, g_nat] at hid_g
    simpa only [← Nat.cast_add, Nat.floor_natCast, sampledDiscAutocov_apply] using hid_g
  have hneg_cov (m n : ℕ) (hmn : m ≤ n) :
      cov[Y_neg m, Y_neg n; P'] = sampledDiscAutocov P σ_X τ (n - m) := by
    let F : Ω × (ℕ → ℕ) → ℝ := fun ω' ↦ (Y_neg m ω' - m₀) * (Y_neg n ω' - m₀)
    have hF_int : Integrable F (P.prod P_neg) :=
      ((hYn_lp m).sub (memLp_const m₀)).integrable_mul ((hYn_lp n).sub (memLp_const m₀))
    rw [covariance, hYn_mean m, hYn_mean n]
    dsimp only [P']
    rw [show ∫ ω : Ω × (ℕ → ℕ), (Y_neg m ω - m₀) * (Y_neg n ω - m₀) ∂(P.prod P_neg) =
        ∫ q, F q ∂(P.prod P_neg) from rfl, integral_prod_symm F hF_int]
    have hslice (δ : ℕ → ℕ) :
        ∫ ω, F (ω, δ) ∂P = σ_X (((∑ i ∈ Finset.Ico (m + 1) (n + 1), δ i : ℕ) : ℤ)) := by
      have hc := hX.cov_eq_autocovariance (-(W m δ : ℤ)) (-(W n δ : ℤ))
      simp only [covariance, hX.integral_eq _] at hc
      rw [show ∫ ω, F (ω, δ) ∂P =
          ∫ ω, (X (-(W m δ : ℤ)) ω - m₀) * (X (-(W n δ : ℤ)) ω - m₀) ∂P from rfl, hc]
      dsimp only [σ_X]; congr 1; dsimp only [W]
      rw [← Finset.sum_range_add_sum_Ico δ (by omega : m + 1 ≤ n + 1)]; push_cast; ring
    simp_rw [hslice]
    have hsum_ico : HasLaw (fun δ : ℕ → ℕ ↦ ((∑ i ∈ Finset.Ico (m + 1) (n + 1), δ i : ℕ) : ℝ))
        (μ.convolutionPower (n - m)) P_neg := by
      have h1 := hneg_indep.hasLaw_finset_sum_convolutionPower hneg_law (Finset.Ico (m + 1) (n + 1))
      have hcard : (Finset.Ico (m + 1) (n + 1)).card = n - m := by simp [Nat.card_Ico]
      have heq : (∑ i ∈ Finset.Ico (m + 1) (n + 1), fun δ : ℕ → ℕ ↦ (δ i : ℝ)) =
          fun δ : ℕ → ℕ ↦ ((∑ i ∈ Finset.Ico (m + 1) (n + 1), δ i : ℕ) : ℝ) := by
        ext δ; rw [Finset.sum_apply]; simp only [Nat.cast_sum]
      rw [hcard, heq] at h1; exact h1
    let g_nat : ℝ → ℝ := fun x ↦ σ_X (⌊x⌋₊ : ℤ)
    have hg_meas : Measurable g_nat :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ σ_X (k : ℤ))).comp Nat.measurable_floor
    have hid_g := ((hsum_ico.identDistrib (hT_law (n - m))).comp hg_meas).integral_eq
    simp only [Function.comp_def, g_nat] at hid_g
    simpa only [Nat.floor_natCast, sampledDiscAutocov_apply] using hid_g
  obtain ⟨hws, hid, hac⟩ := weaklyStationary_of_prod_split hmom.1 hmom.2.1 hmom.2.2 hYn_lp hYn_mean
    hmix hneg_cov
  exact ⟨Ω × (ℕ → ℕ), inferInstance, P', _, inferInstance, hws, hid, hac⟩

end CovarianceStationaryProcesses

/-! ### 2. Sampled Autocovariance Asymptotics (`\label{PropSigmaY}`, `\label{exact12}`,
`\label{less1}`) -/

section SampledAutocovarianceAsymptotics

private lemma abs_rpow_neg_sub_clamp_le {a p δ A x : ℝ} (ha : 0 < a) (hap : a < p)
    (hδ : 0 < δ) (hδA : δ ≤ A) (hx : 0 < x) :
    |x ^ (-a) - (max δ (min A x)) ^ (-a)| ≤ δ ^ (p - a) * x ^ (-p) + A ^ (-a) := by
  have hA_pos : 0 < A := hδ.trans_le hδA
  have h_nn1 : 0 ≤ δ ^ (p - a) * x ^ (-p) := by positivity
  have h_nn2 : 0 ≤ A ^ (-a) := by positivity
  have h_nn3 : 0 ≤ δ ^ (-a) := by positivity
  rcases lt_or_ge x δ with hxδ | hδx
  · have hcl : max δ (min A x) = δ := by
      rw [min_eq_right (hxδ.le.trans hδA), max_eq_left hxδ.le]
    rw [hcl]
    have hle : δ ^ (-a) ≤ x ^ (-a) := Real.rpow_le_rpow_of_nonpos hx hxδ.le (neg_nonpos.mpr ha.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have h1 : x ^ (-a) ≤ δ ^ (p - a) * x ^ (-p) := by
      have hrat : 1 ≤ (δ / x) ^ (p - a) :=
        Real.one_le_rpow ((one_le_div hx).mpr hxδ.le) (sub_pos.mpr hap).le
      have hmul := mul_le_mul_of_nonneg_right hrat (Real.rpow_nonneg hx.le (-a))
      rw [one_mul, Real.div_rpow hδ.le hx.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hx.le,
        ← Real.rpow_add hx, show -(p - a) + -a = -p by ring] at hmul
      exact hmul
    linarith only [h1, h_nn2, h_nn3]
  · rcases le_or_gt x A with hxA | hAx
    · rw [min_eq_right hxA, max_eq_right hδx, sub_self, abs_zero]; positivity
    · rw [min_eq_left hAx.le, max_eq_right hδA]
      have hle : x ^ (-a) ≤ A ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hA_pos hAx.le (neg_nonpos.mpr ha.le)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      have : 0 ≤ x ^ (-a) := Real.rpow_nonneg hx.le _
      linarith

private lemma rpow_neg_le_one_add_rpow_neg {a p x : ℝ} (ha : 0 < a) (hap : a < p) (hx : 0 < x) :
    x ^ (-a) ≤ 1 + x ^ (-p) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · have h1 : x ^ (-a) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hx1 (neg_nonpos.mpr ha.le)
    linarith [Real.rpow_nonneg hx.le (-p)]
  · have h1 : x ^ (-a) ≤ x ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith)
    linarith

/-- Negative-power moment convergence under weak convergence and uniform higher negative-moment
boundedness (Billingsley Theorem 25.12 applied to $Z_n^{-a}$ for $0 < a < p$). -/
theorem tendsto_integral_rpow_neg_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} {W : Ω' → ℝ} {a p C : ℝ} {n₀ : ℕ}
    (ha : 0 < a) (hap : a < p)
    (hZ_meas : ∀ n, Measurable (Z n)) (hW_meas : Measurable W)
    (hd : TendstoInDistribution Z atTop W (fun _ ↦ P) P')
    (hZ_pos : ∀ n ≥ n₀, ∀ᵐ ω ∂P, (0 : ℝ) < Z n ω)
    (hZ_int_p : ∀ n ≥ n₀, Integrable (fun ω ↦ (Z n ω) ^ (-p)) P)
    (hZ_bd : ∀ n ≥ n₀, ∫ ω, (Z n ω) ^ (-p) ∂P ≤ C)
    (hW_pos : ∀ᵐ ω' ∂P', (0 : ℝ) < W ω')
    (hW_int_p : Integrable (fun ω' ↦ (W ω') ^ (-p)) P') :
    Tendsto (fun n : ℕ ↦ ∫ ω, (Z n ω) ^ (-a) ∂P) atTop (𝓝 (∫ ω', (W ω') ^ (-a) ∂P')) := by
  have hpa : 0 < p - a := sub_pos.mpr hap
  have hZ_int_a : ∀ n ≥ n₀, Integrable (fun ω ↦ (Z n ω) ^ (-a)) P := fun n hn ↦
    ((integrable_const (1 : ℝ)).add (hZ_int_p n hn)).mono'
      ((hZ_meas n).pow_const (-a)).aestronglyMeasurable
      ((hZ_pos n hn).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.le _)]
        exact rpow_neg_le_one_add_rpow_neg ha hap hω)
  have hW_int_a : Integrable (fun ω' ↦ (W ω') ^ (-a)) P' :=
    ((integrable_const (1 : ℝ)).add hW_int_p).mono'
      (hW_meas.pow_const (-a)).aestronglyMeasurable
      (hW_pos.mono fun ω' hω' ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hω'.le _)]
        exact rpow_neg_le_one_add_rpow_neg ha hap hω')
  let CW : ℝ := ∫ ω', (W ω') ^ (-p) ∂P'
  have hCW_nn : 0 ≤ CW := integral_nonneg_of_ae (hW_pos.mono fun _ h ↦ Real.rpow_nonneg h.le _)
  let M : ℝ := max 0 C + CW + 1
  have hM_pos : 0 < M := by linarith [le_max_left (0 : ℝ) C]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min 1 ((ε / (4 * M)) ^ (1 / (p - a)))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_err : δ ^ (p - a) * M ≤ ε / 4 := by
    have hle : δ ≤ (ε / (4 * M)) ^ (1 / (p - a)) := min_le_right _ _
    have hp : δ ^ (p - a) ≤ ε / (4 * M) := by
      calc δ ^ (p - a) ≤ ((ε / (4 * M)) ^ (1 / (p - a))) ^ (p - a) :=
            Real.rpow_le_rpow hδ_pos.le hle hpa.le
        _ = ε / (4 * M) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpa.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right hp hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  let A : ℝ := max δ ((8 / ε) ^ (1 / a))
  have hδA : δ ≤ A := le_max_left _ _
  have hA_pos : 0 < A := hδ_pos.trans_le hδA
  have hA_err : A ^ (-a) ≤ ε / 8 := by
    have hle : (8 / ε) ^ (1 / a) ≤ A := le_max_right _ _
    have hp : A ^ (-a) ≤ ((8 / ε) ^ (1 / a)) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hle
        (neg_nonpos.mpr ha.le)
    have heval : ((8 / ε) ^ (1 / a)) ^ (-a) = ε / 8 := by
      rw [← Real.rpow_mul (by positivity), show (1 / a) * (-a) = -1 by field_simp [ha.ne'],
        Real.rpow_neg_one, inv_div]
    exact hp.trans_eq heval
  let g_fun : ℝ → ℝ := fun x ↦ (max δ (min A x)) ^ (-a)
  have hg_cont : Continuous g_fun :=
    Continuous.rpow_const (continuous_const.max (continuous_const.min continuous_id))
      fun x ↦ Or.inl (lt_of_lt_of_le hδ_pos (le_max_left _ _)).ne'
  have hg_bdd : ∀ x y : ℝ, dist (g_fun x) (g_fun y) ≤ 2 * δ ^ (-a) := fun x y ↦ by
    have h_in : ∀ z : ℝ, 0 ≤ g_fun z ∧ g_fun z ≤ δ ^ (-a) := fun z ↦
      ⟨Real.rpow_nonneg (lt_of_lt_of_le hδ_pos (le_max_left _ _)).le _,
        Real.rpow_le_rpow_of_nonpos hδ_pos (le_max_left _ _) (neg_nonpos.mpr ha.le)⟩
    have hx0 := (h_in x).1; have hx1 := (h_in x).2
    have hy0 := (h_in y).1; have hy1 := (h_in y).2
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  let g_bcf : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨g_fun, hg_cont⟩ (2 * δ ^ (-a)) hg_bdd
  have h_bcf_lim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hZ_meas n).aemeasurable) hW_meas.aemeasurable).mp hd g_bcf
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (h_bcf_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))
  refine ⟨max n₀ N₁, fun n hn ↦ ?_⟩
  have hn₀' : n₀ ≤ n := (le_max_left _ _).trans hn
  have hN₁' : N₁ ≤ n := (le_max_right _ _).trans hn
  have h_diff_Z : |∫ ω, (Z n ω) ^ (-a) ∂P - ∫ ω, g_bcf (Z n ω) ∂P| ≤
      δ ^ (p - a) * max 0 C + A ^ (-a) := by
    have hgZ_int : Integrable (fun ω ↦ g_bcf (Z n ω)) P :=
      Integrable.of_bound (g_bcf.continuous.measurable.comp (hZ_meas n)).aestronglyMeasurable
        (δ ^ (-a)) (ae_of_all _ fun ω ↦ by
          change ‖g_fun (Z n ω)‖ ≤ δ ^ (-a); dsimp only [g_fun]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hδ_pos (le_max_left _ _)).le _)]
          exact Real.rpow_le_rpow_of_nonpos hδ_pos (le_max_left _ _) (neg_nonpos.mpr ha.le))
    rw [← integral_sub (hZ_int_a n hn₀') hgZ_int]
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt_int : Integrable (fun ω ↦ δ ^ (p - a) * (Z n ω) ^ (-p) + A ^ (-a)) P :=
      ((hZ_int_p n hn₀').const_mul _).add (integrable_const _)
    refine (integral_mono_ae ((hZ_int_a n hn₀').sub hgZ_int).abs hpt_int ?_).trans ?_
    · filter_upwards [hZ_pos n hn₀'] with ω hω
      exact abs_rpow_neg_sub_clamp_le ha hap hδ_pos hδA hω
    · rw [integral_add ((hZ_int_p n hn₀').const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hC_le : ∫ ω, (Z n ω) ^ (-p) ∂P ≤ max 0 C := (hZ_bd n hn₀').trans (le_max_right _ _)
      exact add_le_add_left (mul_le_mul_of_nonneg_left hC_le (Real.rpow_nonneg hδ_pos.le _)) _
  have h_diff_W : |∫ ω', (W ω') ^ (-a) ∂P' - ∫ ω', g_bcf (W ω') ∂P'| ≤
      δ ^ (p - a) * CW + A ^ (-a) := by
    have hgW_int : Integrable (fun ω' ↦ g_bcf (W ω')) P' :=
      Integrable.of_bound (g_bcf.continuous.measurable.comp hW_meas).aestronglyMeasurable
        (δ ^ (-a)) (ae_of_all _ fun ω' ↦ by
          change ‖g_fun (W ω')‖ ≤ δ ^ (-a); dsimp only [g_fun]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hδ_pos (le_max_left _ _)).le _)]
          exact Real.rpow_le_rpow_of_nonpos hδ_pos (le_max_left _ _) (neg_nonpos.mpr ha.le))
    rw [← integral_sub hW_int_a hgW_int]
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt_int : Integrable (fun ω' ↦ δ ^ (p - a) * (W ω') ^ (-p) + A ^ (-a)) P' :=
      (hW_int_p.const_mul _).add (integrable_const _)
    refine (integral_mono_ae (hW_int_a.sub hgW_int).abs hpt_int ?_).trans ?_
    · filter_upwards [hW_pos] with ω' hω'
      exact abs_rpow_neg_sub_clamp_le ha hap hδ_pos hδA hω'
    · rw [integral_add (hW_int_p.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h_mid : |∫ ω, g_bcf (Z n ω) ∂P - ∫ ω', g_bcf (W ω') ∂P'| < ε / 4 := by
    simpa [Real.dist_eq] using hN₁ n hN₁'
  have h_sum_err : (δ ^ (p - a) * max 0 C + A ^ (-a)) +
      (δ ^ (p - a) * CW + A ^ (-a)) ≤ ε / 2 := by
    have h1 : δ ^ (p - a) * max 0 C + δ ^ (p - a) * CW ≤ δ ^ (p - a) * M := by
      dsimp only [M]; nlinarith [Real.rpow_nonneg hδ_pos.le (p - a)]
    linarith [hδ_err, hA_err]
  rw [Real.dist_eq]
  have htri : |∫ ω, (Z n ω) ^ (-a) ∂P - ∫ ω', (W ω') ^ (-a) ∂P'| ≤
      |∫ ω, (Z n ω) ^ (-a) ∂P - ∫ ω, g_bcf (Z n ω) ∂P| +
        |∫ ω, g_bcf (Z n ω) ∂P - ∫ ω', g_bcf (W ω') ∂P'| +
        |∫ ω', (W ω') ^ (-a) ∂P' - ∫ ω', g_bcf (W ω') ∂P'| := by
    have h_id : ∫ ω, (Z n ω) ^ (-a) ∂P - ∫ ω', (W ω') ^ (-a) ∂P' =
        (∫ ω, (Z n ω) ^ (-a) ∂P - ∫ ω, g_bcf (Z n ω) ∂P) +
        (∫ ω, g_bcf (Z n ω) ∂P - ∫ ω', g_bcf (W ω') ∂P') -
        (∫ ω', (W ω') ^ (-a) ∂P' - ∫ ω', g_bcf (W ω') ∂P') := by ring
    rw [h_id]
    linarith [abs_sub ((∫ ω, (Z n ω) ^ (-a) ∂P - ∫ ω, g_bcf (Z n ω) ∂P) +
        (∫ ω, g_bcf (Z n ω) ∂P - ∫ ω', g_bcf (W ω') ∂P'))
        (∫ ω', (W ω') ^ (-a) ∂P' - ∫ ω', g_bcf (W ω') ∂P'),
      abs_add_le (∫ ω, (Z n ω) ^ (-a) ∂P - ∫ ω, g_bcf (Z n ω) ∂P)
        (∫ ω, g_bcf (Z n ω) ∂P - ∫ ω', g_bcf (W ω') ∂P')]
  linarith

end SampledAutocovarianceAsymptotics

end Papers.arxiv_2409_09498

end
