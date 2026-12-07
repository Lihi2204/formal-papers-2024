module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhan Zhang, Meiyu Zhong, Ravi Tandon,
   Marwan Krunz, "Filtered Randomized Smoothing: A New Defense for Robust Modulation
   Classification", arXiv:2410.06339, https://arxiv.org/abs/2410.06339v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06339.Defs


/-!
# Gaussian Randomized Smoothing Certified Radius

This module proves the randomized smoothing certified radius guarantee of Cohen, Rosenfeld, and
Kolter (ICML 2019), cited as Theorem 1 in Zhang, Zhong, Tandon, and Krunz
(`arXiv:2410.06339v1`, Section IV), directly from standard Lean axioms:

- `shiftedGaussian` and `shiftedGaussian_eq_withDensity`: Lebesgue density of `𝒩(c, σ² I)` on any
  finite-dimensional real inner product space `E`;
- `shiftedGaussianDensityReal_add_eq`: exact likelihood ratio
  `p_{x + δ}(z) / p_x(z) = exp((2 ⟪z - x, δ⟫ - ‖δ‖²) / (2 σ²))`;
- `stdGaussian_map_inner_unit` and half-space probability formulas in terms of `Φ`;
- `neymanPearson_lower_halfspace` and `neymanPearson_upper_halfspace`: Neyman–Pearson likelihood
  ratio dominance for randomized tests `φ : E → [0, 1]`;
- `randomized_smoothing_certified_radius`: for any measurable deterministic or stochastic base
  classifier `f` and `pA_lo, pB_hi ∈ [0, 1]` with
  `ℙ(f(x + ε) = cA) ≥ pA_lo ≥ pB_hi ≥ max_{c ≠ cA} ℙ(f(x + ε) = c)`,
  the smoothed classifier satisfies `g(x + δ) = cA` whenever
  `‖δ‖ < (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))` (in `EReal`).
-/

namespace Papers.arxiv_2410_06339

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set
open scoped ENNReal

public section

/-! ### Shifted Isotropic Gaussian Measure and Lebesgue Density -/

/-- Isotropic Gaussian measure `𝒩(c, σ² I)` on a finite-dimensional real inner product space `E`. -/
@[expose] noncomputable def shiftedGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (c : E) (σ : ℝ) : Measure E :=
  (stdGaussian E).map (fun u => c + σ • u)

scoped instance isProbabilityMeasure_shiftedGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (c : E) (σ : ℝ) : IsProbabilityMeasure (shiftedGaussian E c σ) where
  measure_univ := by
    have hmeas : Measurable (fun u : E => c + σ • u) :=
      (measurable_const_add c).comp (measurable_const_smul σ)
    rw [shiftedGaussian, Measure.map_apply hmeas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

lemma shiftedGaussian_eq_map_isotropicGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (c : E) (σ : ℝ) :
    shiftedGaussian E c σ = (isotropicGaussian E σ).map (fun ε => c + ε) := by
  rw [shiftedGaussian, isotropicGaussian_def,
    Measure.map_map (measurable_const_add c) (measurable_const_smul σ)]
  rfl

/-- Real-valued Lebesgue density of `𝒩(c, σ² I)` on `E`. -/
@[expose] noncomputable def shiftedGaussianDensityReal (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) (σ : ℝ) (z : E) : ℝ :=
  (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    σ ^ (-(Module.finrank ℝ E : ℝ)) *
    Real.exp (-‖z - c‖ ^ 2 / (2 * σ ^ 2))

lemma shiftedGaussianDensityReal_pos (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) {σ : ℝ} (hσ : 0 < σ) (z : E) :
    0 < shiftedGaussianDensityReal E c σ z := by
  unfold shiftedGaussianDensityReal
  refine mul_pos (mul_pos ?_ ?_) (Real.exp_pos _)
  · exact Real.rpow_pos_of_pos (by positivity) _
  · exact Real.rpow_pos_of_pos hσ _

lemma shiftedGaussianDensityReal_nonneg (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) {σ : ℝ} (hσ : 0 < σ) (z : E) :
    0 ≤ shiftedGaussianDensityReal E c σ z :=
  le_of_lt (shiftedGaussianDensityReal_pos E c hσ z)

lemma measurable_shiftedGaussianDensityReal (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (c : E) (σ : ℝ) :
    Measurable (shiftedGaussianDensityReal E c σ) := by
  unfold shiftedGaussianDensityReal
  fun_prop

/-- `𝒩(c, σ² I)` has density `shiftedGaussianDensityReal E c σ` with respect to `volume`
for `σ > 0`. -/
theorem shiftedGaussian_eq_withDensity (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (c : E) {σ : ℝ} (hσ : 0 < σ) :
    shiftedGaussian E c σ =
      volume.withDensity (fun z => ENNReal.ofReal (shiftedGaussianDensityReal E c σ z)) := by
  have hmeas : Measurable (fun u : E => c + σ • u) :=
    (measurable_const_add c).comp (measurable_const_smul σ)
  ext S hS
  rw [shiftedGaussian, Measure.map_apply hmeas hS,
    withDensity_apply _ hS, stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ (hmeas hS)]
  have hpre : (fun u : E => c + σ • u) ⁻¹' S =
      (fun u : E => σ • u) ⁻¹' ((fun y : E => c + y) ⁻¹' S) := rfl
  rw [hpre]
  let f₀ : E → ℝ≥0∞ := fun u =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2))
  have hf₀_meas : Measurable f₀ := by
    dsimp [f₀]
    fun_prop
  have hsmul_map : (volume : Measure E).map (fun u : E => σ • u) =
      ENNReal.ofReal |(σ ^ Module.finrank ℝ E)⁻¹| • (volume : Measure E) :=
    Measure.map_addHaar_smul volume hσ.ne'
  have hadd_map : (volume : Measure E).map (fun y : E => c + y) = (volume : Measure E) :=
    map_add_left_eq_self volume c
  have hstep1 :
      ∫⁻ u in (fun u : E => σ • u) ⁻¹' ((fun y : E => c + y) ⁻¹' S), f₀ u ∂volume =
      ENNReal.ofReal |(σ ^ Module.finrank ℝ E)⁻¹| *
        ∫⁻ y in (fun y : E => c + y) ⁻¹' S, f₀ (σ⁻¹ • y) ∂volume := by
    have h1 :
        ∫⁻ y in (fun y : E => c + y) ⁻¹' S, f₀ (σ⁻¹ • y) ∂(volume.map (fun u : E => σ • u)) =
        ∫⁻ u in (fun u : E => σ • u) ⁻¹' ((fun y : E => c + y) ⁻¹' S),
          f₀ (σ⁻¹ • (σ • u)) ∂volume :=
      setLIntegral_map (((measurable_const_add c) hS))
        (hf₀_meas.comp (measurable_const_smul σ⁻¹)) (measurable_const_smul σ)
    simp_rw [inv_smul_smul₀ hσ.ne'] at h1
    rw [← h1, hsmul_map, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hstep2 :
      ∫⁻ y in (fun y : E => c + y) ⁻¹' S, f₀ (σ⁻¹ • y) ∂volume =
      ∫⁻ z in S, f₀ (σ⁻¹ • (z - c)) ∂volume := by
    have h2 :
        ∫⁻ z in S, f₀ (σ⁻¹ • (z - c)) ∂(volume.map (fun y : E => c + y)) =
        ∫⁻ y in (fun y : E => c + y) ⁻¹' S, f₀ (σ⁻¹ • ((c + y) - c)) ∂volume :=
      setLIntegral_map hS
        ((hf₀_meas.comp (measurable_const_smul σ⁻¹)).comp (measurable_sub_const c))
        (measurable_const_add c)
    simp_rw [add_sub_cancel_left] at h2
    rw [← h2, hadd_map]
  have hf₀_shift : Measurable (fun z : E => f₀ (σ⁻¹ • (z - c))) :=
    (hf₀_meas.comp (measurable_const_smul σ⁻¹)).comp (measurable_sub_const c)
  rw [hstep1, hstep2, ← lintegral_const_mul _ hf₀_shift]
  refine setLIntegral_congr_fun hS fun z _ => ?_
  dsimp [f₀, shiftedGaussianDensityReal]
  have habs : |(σ ^ Module.finrank ℝ E)⁻¹| = σ⁻¹ ^ Module.finrank ℝ E := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hσ _)), inv_pow]
  rw [habs, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (le_of_lt hσ)) _)]
  congr 1
  have hrpow : (σ⁻¹) ^ Module.finrank ℝ E = σ ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [inv_pow, Real.rpow_neg (le_of_lt hσ), Real.rpow_natCast]
  have hnorm : -‖σ⁻¹ • (z - c)‖ ^ 2 / 2 = -‖z - c‖ ^ 2 / (2 * σ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ, mul_pow, inv_pow]
    field_simp [hσ.ne']
  rw [hrpow, hnorm]
  ring

/-- Likelihood ratio identity between `𝒩(x + δ, σ² I)` and `𝒩(x, σ² I)`:
`p_{x + δ}(z) = exp((2 ⟪z - x, δ⟫ - ‖δ‖²) / (2 σ²)) * p_x(z)`. -/
theorem shiftedGaussianDensityReal_add_eq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x δ : E) {σ : ℝ} (hσ : 0 < σ) (z : E) :
    shiftedGaussianDensityReal E (x + δ) σ z =
      Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) *
        shiftedGaussianDensityReal E x σ z := by
  unfold shiftedGaussianDensityReal
  have hsub : z - (x + δ) = (z - x) - δ := sub_add_eq_sub_sub z x δ
  have hnorm_sq : ‖z - (x + δ)‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * inner ℝ (z - x) δ + ‖δ‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real]
  have hexp :
      Real.exp (-‖z - (x + δ)‖ ^ 2 / (2 * σ ^ 2)) =
        Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) *
          Real.exp (-‖z - x‖ ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, hnorm_sq]
    congr 1
    field_simp [hσ.ne']
    ring
  rw [hexp]
  ring

/-! ### One-Dimensional Gaussian Projections and Half-Space Probabilities -/

/-- Under `U ~ stdGaussian E`, the inner product `⟪e, U⟫` with a unit vector `e` has law
`𝒩(0, 1)`. -/
theorem stdGaussian_map_inner_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {e : E} (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun u => inner ℝ e u) = gaussianReal 0 1 := by
  let L : StrongDual ℝ E := innerSL ℝ e
  have hL_norm : ‖L‖ = 1 := by
    rw [innerSL_apply_norm]
    exact he
  have hmap : (stdGaussian E).map (fun u => inner ℝ e u) = (stdGaussian E).map L := rfl
  rw [hmap]
  refine Measure.ext_of_charFun (funext fun t : ℝ => ?_)
  rw [charFun_map_eq_charFunDual_smul L t, charFunDual_stdGaussian, charFun_gaussianReal]
  rw [norm_smul, Real.norm_eq_abs, hL_norm, mul_one]
  norm_cast
  simp [sq_abs, div_eq_mul_inv]

/-- Half-space probability `ℙ_{Z ~ 𝒩(x, σ² I)}(⟪Z - x, δ⟫ ≤ θ) = Φ(θ / (σ ‖δ‖))`. -/
theorem shiftedGaussian_halfspace_le_measureReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x : E) {δ : E} (hδ : δ ≠ 0) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    (shiftedGaussian E x σ).real {z | inner ℝ (z - x) δ ≤ θ} =
      stdGaussianCDF (θ / (σ * ‖δ‖)) := by
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
  have hscale_pos : 0 < σ * ‖δ‖ := mul_pos hσ hδ_pos
  let e : E := (‖δ‖)⁻¹ • δ
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ_pos, inv_mul_cancel₀ hδ_pos.ne']
  have hset_pre :
      (fun u : E => x + σ • u) ⁻¹' {z | inner ℝ (z - x) δ ≤ θ} =
        {u : E | inner ℝ e u ≤ θ / (σ * ‖δ‖)} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, add_sub_cancel_left, e]
    rw [real_inner_comm, inner_smul_right, inner_smul_left, le_div_iff₀ hscale_pos]
    simp only [RCLike.conj_to_real]
    constructor
    · intro h
      have h1 : (‖δ‖)⁻¹ * inner ℝ δ u * (σ * ‖δ‖) = σ * inner ℝ δ u := by
        field_simp [hδ_pos.ne']
      linarith
    · intro h
      have h1 : (‖δ‖)⁻¹ * inner ℝ δ u * (σ * ‖δ‖) = σ * inner ℝ δ u := by
        field_simp [hδ_pos.ne']
      linarith
  have hmap_meas : Measurable (fun u : E => x + σ • u) :=
    (measurable_const_add x).comp (measurable_const_smul σ)
  have hset_meas : MeasurableSet {z : E | inner ℝ (z - x) δ ≤ θ} :=
    measurableSet_le ((continuous_inner.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).measurable)
      measurable_const
  rw [shiftedGaussian, Measure.real, Measure.map_apply hmap_meas hset_meas, hset_pre]
  have hproj := stdGaussian_map_inner_unit he
  have hcdf : stdGaussianCDF (θ / (σ * ‖δ‖)) =
      (gaussianReal 0 1).real (Set.Iic (θ / (σ * ‖δ‖))) := by
    rw [stdGaussianCDF_apply, cdf_eq_real]
  have hinner_meas : Measurable (fun u : E => inner ℝ e u) :=
    (innerSL ℝ e).continuous.measurable
  rw [hcdf, ← hproj, Measure.real, Measure.map_apply hinner_meas measurableSet_Iic]
  rfl

/-- Shifted half-space probability
`ℙ_{Z ~ 𝒩(x + δ, σ² I)}(⟪Z - x, δ⟫ ≤ θ) = Φ((θ - ‖δ‖²) / (σ ‖δ‖))`. -/
theorem shiftedGaussian_add_halfspace_le_measureReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x : E) {δ : E} (hδ : δ ≠ 0) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    (shiftedGaussian E (x + δ) σ).real {z | inner ℝ (z - x) δ ≤ θ} =
      stdGaussianCDF ((θ - ‖δ‖ ^ 2) / (σ * ‖δ‖)) := by
  have heq : {z : E | inner ℝ (z - x) δ ≤ θ} =
      {z : E | inner ℝ (z - (x + δ)) δ ≤ θ - ‖δ‖ ^ 2} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    have hsplit : z - x = (z - (x + δ)) + δ := by abel
    rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact shiftedGaussian_halfspace_le_measureReal (x + δ) hδ hσ (θ - ‖δ‖ ^ 2)

/-- Upper half-space probability `ℙ_{Z ~ 𝒩(x, σ² I)}(θ < ⟪Z - x, δ⟫) = 1 - Φ(θ / (σ ‖δ‖))`. -/
theorem shiftedGaussian_halfspace_gt_measureReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x : E) {δ : E} (hδ : δ ≠ 0) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    (shiftedGaussian E x σ).real {z | θ < inner ℝ (z - x) δ} =
      1 - stdGaussianCDF (θ / (σ * ‖δ‖)) := by
  have hcomp : {z : E | θ < inner ℝ (z - x) δ} = {z : E | inner ℝ (z - x) δ ≤ θ}ᶜ := by
    ext z
    simp
  have hmeas : MeasurableSet {z : E | inner ℝ (z - x) δ ≤ θ} :=
    measurableSet_le ((continuous_inner.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).measurable)
      measurable_const
  rw [hcomp, Measure.real, prob_compl_eq_one_sub hmeas,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
    ← Measure.real, shiftedGaussian_halfspace_le_measureReal x hδ hσ θ]

/-- Shifted upper half-space probability
`ℙ_{Z ~ 𝒩(x + δ, σ² I)}(θ < ⟪Z - x, δ⟫) = 1 - Φ((θ - ‖δ‖²) / (σ ‖δ‖))`. -/
theorem shiftedGaussian_add_halfspace_gt_measureReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x : E) {δ : E} (hδ : δ ≠ 0) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    (shiftedGaussian E (x + δ) σ).real {z | θ < inner ℝ (z - x) δ} =
      1 - stdGaussianCDF ((θ - ‖δ‖ ^ 2) / (σ * ‖δ‖)) := by
  have hcomp : {z : E | θ < inner ℝ (z - x) δ} = {z : E | inner ℝ (z - x) δ ≤ θ}ᶜ := by
    ext z
    simp
  have hmeas : MeasurableSet {z : E | inner ℝ (z - x) δ ≤ θ} :=
    measurableSet_le ((continuous_inner.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).measurable)
      measurable_const
  rw [hcomp, Measure.real, prob_compl_eq_one_sub hmeas,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
    ← Measure.real, shiftedGaussian_add_halfspace_le_measureReal x hδ hσ θ]

/-! ### Neyman–Pearson Dominance on Half-Spaces -/

private lemma integrable_shiftedGaussianDensityReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (c : E) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (shiftedGaussianDensityReal E c σ) volume := by
  have hfin : (shiftedGaussian E c σ) Set.univ < ⊤ := measure_lt_top _ _
  rw [shiftedGaussian_eq_withDensity E c hσ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hfin
  refine ⟨(measurable_shiftedGaussianDensityReal E c σ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h_eq :
      (∫⁻ z, (‖shiftedGaussianDensityReal E c σ z‖ₑ) ∂volume) =
        ∫⁻ z, ENNReal.ofReal (shiftedGaussianDensityReal E c σ z) ∂volume := by
    refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (shiftedGaussianDensityReal_nonneg E c hσ z)]
  rwa [h_eq]

private lemma integral_shiftedGaussian_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (c : E) {σ : ℝ} (hσ : 0 < σ) {φ : E → ℝ} :
    ∫ z, φ z ∂(shiftedGaussian E c σ) =
      ∫ z, φ z * shiftedGaussianDensityReal E c σ z ∂volume := by
  rw [shiftedGaussian_eq_withDensity E c hσ,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_shiftedGaussianDensityReal E c σ).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) φ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (shiftedGaussianDensityReal_nonneg E c hσ z), smul_eq_mul, mul_comm]

/-- Neyman–Pearson lower half-space dominance: if a randomized test `φ : E → [0, 1]` has
expected value at least `P₀(A)` under `P₀ = 𝒩(x, σ² I)`, where
`A = {z | ⟪z - x, δ⟫ ≤ θ}`, then its expected value under `P₁ = 𝒩(x + δ, σ² I)` is at least
`P₁(A)`. -/
theorem neymanPearson_lower_halfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x δ : E) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ)
    {φ : E → ℝ} (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∀ z, φ z ≤ 1)
    (hP0 : (shiftedGaussian E x σ).real {z | inner ℝ (z - x) δ ≤ θ} ≤
      ∫ z, φ z ∂(shiftedGaussian E x σ)) :
    (shiftedGaussian E (x + δ) σ).real {z | inner ℝ (z - x) δ ≤ θ} ≤
      ∫ z, φ z ∂(shiftedGaussian E (x + δ) σ) := by
  let A : Set E := {z | inner ℝ (z - x) δ ≤ θ}
  have hA_meas : MeasurableSet A :=
    measurableSet_le ((continuous_inner.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).measurable)
      measurable_const
  let t : ℝ := Real.exp ((2 * θ - ‖δ‖ ^ 2) / (2 * σ ^ 2))
  have ht_pos : 0 < t := Real.exp_pos _
  have hφ_abs : ∀ z, |φ z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [hφ0 z], hφ1 z⟩
  have hA_abs : ∀ z, |A.indicator (1 : E → ℝ) z| ≤ 1 := fun z => by
    by_cases hz : z ∈ A <;> simp [hz]
  have hp0_int := integrable_shiftedGaussianDensityReal x hσ
  have hp1_int := integrable_shiftedGaussianDensityReal (x + δ) hσ
  have hφp0_int : Integrable (fun z => φ z * shiftedGaussianDensityReal E x σ z) volume :=
    hp0_int.bdd_mul hφ_meas.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hφ_abs z)
  have hφp1_int : Integrable (fun z => φ z * shiftedGaussianDensityReal E (x + δ) σ z) volume :=
    hp1_int.bdd_mul hφ_meas.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hφ_abs z)
  have hAp0_int : Integrable (fun z => A.indicator (1 : E → ℝ) z *
      shiftedGaussianDensityReal E x σ z) volume :=
    hp0_int.bdd_mul ((measurable_const.indicator hA_meas).aestronglyMeasurable)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hA_abs z)
  have hAp1_int : Integrable (fun z => A.indicator (1 : E → ℝ) z *
      shiftedGaussianDensityReal E (x + δ) σ z) volume :=
    hp1_int.bdd_mul ((measurable_const.indicator hA_meas).aestronglyMeasurable)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hA_abs z)
  have hpointwise : ∀ z : E,
      t * ((φ z - A.indicator (1 : E → ℝ) z) * shiftedGaussianDensityReal E x σ z) ≤
        (φ z - A.indicator (1 : E → ℝ) z) * shiftedGaussianDensityReal E (x + δ) σ z := by
    intro z
    rw [shiftedGaussianDensityReal_add_eq E x δ hσ z]
    have hp0_nonneg := shiftedGaussianDensityReal_nonneg E x hσ z
    by_cases hz : z ∈ A
    · have hinner : inner ℝ (z - x) δ ≤ θ := hz
      have hexp_le : Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) ≤ t := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hind : A.indicator (1 : E → ℝ) z = 1 := Set.indicator_of_mem hz _
      rw [hind]
      have hdiff_nonpos : φ z - 1 ≤ 0 := sub_nonpos.mpr (hφ1 z)
      calc
        t * ((φ z - 1) * shiftedGaussianDensityReal E x σ z)
            = (φ z - 1) * (t * shiftedGaussianDensityReal E x σ z) := by ring
        _ ≤ (φ z - 1) *
              (Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) *
                shiftedGaussianDensityReal E x σ z) :=
            mul_le_mul_of_nonpos_left
              (mul_le_mul_of_nonneg_right hexp_le hp0_nonneg) hdiff_nonpos
    · have hinner : θ < inner ℝ (z - x) δ := lt_of_not_ge hz
      have hexp_ge : t ≤ Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hind : A.indicator (1 : E → ℝ) z = 0 := Set.indicator_of_notMem hz _
      rw [hind, sub_zero]
      calc
        t * (φ z * shiftedGaussianDensityReal E x σ z)
            = φ z * (t * shiftedGaussianDensityReal E x σ z) := by ring
        _ ≤ φ z *
              (Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) *
                shiftedGaussianDensityReal E x σ z) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp_ge hp0_nonneg) (hφ0 z)
  have hpointwise' :
      (fun z => t * (φ z * shiftedGaussianDensityReal E x σ z -
        A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z)) ≤
      (fun z => φ z * shiftedGaussianDensityReal E (x + δ) σ z -
        A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z) := by
    intro z
    dsimp only
    have h1 : t * (φ z * shiftedGaussianDensityReal E x σ z -
        A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z) =
        t * ((φ z - A.indicator (1 : E → ℝ) z) * shiftedGaussianDensityReal E x σ z) := by ring
    have h2 : φ z * shiftedGaussianDensityReal E (x + δ) σ z -
        A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z =
        (φ z - A.indicator (1 : E → ℝ) z) * shiftedGaussianDensityReal E (x + δ) σ z := by ring
    rw [h1, h2]
    exact hpointwise z
  have hint_mono := integral_mono ((hφp0_int.sub hAp0_int).const_mul t)
    (hφp1_int.sub hAp1_int) hpointwise'
  rw [integral_const_mul] at hint_mono
  have hsub0 : ∫ a, ((fun z => φ z * shiftedGaussianDensityReal E x σ z) -
      (fun z => A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z)) a ∂volume =
      (∫ z, φ z * shiftedGaussianDensityReal E x σ z ∂volume) -
        (∫ z, A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z ∂volume) :=
    integral_sub hφp0_int hAp0_int
  have hsub1 : ∫ a, ((fun z => φ z * shiftedGaussianDensityReal E (x + δ) σ z) -
      (fun z => A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z)) a ∂volume =
      (∫ z, φ z * shiftedGaussianDensityReal E (x + δ) σ z ∂volume) -
        (∫ z, A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z ∂volume) :=
    integral_sub hφp1_int hAp1_int
  rw [hsub0, hsub1] at hint_mono
  have hmeas_A0 : (shiftedGaussian E x σ).real A =
      ∫ z, A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z ∂volume := by
    have h : ∫ z, A.indicator (1 : E → ℝ) z ∂(shiftedGaussian E x σ) =
        ∫ z, A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z ∂volume :=
      integral_shiftedGaussian_eq x hσ
    rwa [integral_indicator_one hA_meas] at h
  have hmeas_A1 : (shiftedGaussian E (x + δ) σ).real A =
      ∫ z, A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z ∂volume := by
    have h : ∫ z, A.indicator (1 : E → ℝ) z ∂(shiftedGaussian E (x + δ) σ) =
        ∫ z, A.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z ∂volume :=
      integral_shiftedGaussian_eq (x + δ) hσ
    rwa [integral_indicator_one hA_meas] at h
  rw [← integral_shiftedGaussian_eq x hσ, ← hmeas_A0,
    ← integral_shiftedGaussian_eq (x + δ) hσ, ← hmeas_A1] at hint_mono
  have hdiff0 : 0 ≤ (∫ z, φ z ∂(shiftedGaussian E x σ)) - (shiftedGaussian E x σ).real A :=
    sub_nonneg.mpr hP0
  have hprod_nonneg : 0 ≤ t * ((∫ z, φ z ∂(shiftedGaussian E x σ)) -
      (shiftedGaussian E x σ).real A) := mul_nonneg (le_of_lt ht_pos) hdiff0
  linarith

/-- Neyman–Pearson upper half-space dominance: if a randomized test `φ : E → [0, 1]` has
expected value at most `P₀(B)` under `P₀ = 𝒩(x, σ² I)`, where
`B = {z | θ < ⟪z - x, δ⟫}`, then its expected value under `P₁ = 𝒩(x + δ, σ² I)` is at most
`P₁(B)`. -/
theorem neymanPearson_upper_halfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x δ : E) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ)
    {φ : E → ℝ} (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∀ z, φ z ≤ 1)
    (hP0 : ∫ z, φ z ∂(shiftedGaussian E x σ) ≤
      (shiftedGaussian E x σ).real {z | θ < inner ℝ (z - x) δ}) :
    ∫ z, φ z ∂(shiftedGaussian E (x + δ) σ) ≤
      (shiftedGaussian E (x + δ) σ).real {z | θ < inner ℝ (z - x) δ} := by
  let B : Set E := {z | θ < inner ℝ (z - x) δ}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt measurable_const ((continuous_inner.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).measurable)
  let t : ℝ := Real.exp ((2 * θ - ‖δ‖ ^ 2) / (2 * σ ^ 2))
  have ht_pos : 0 < t := Real.exp_pos _
  have hφ_abs : ∀ z, |φ z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [hφ0 z], hφ1 z⟩
  have hB_abs : ∀ z, |B.indicator (1 : E → ℝ) z| ≤ 1 := fun z => by
    by_cases hz : z ∈ B <;> simp [hz]
  have hp0_int := integrable_shiftedGaussianDensityReal x hσ
  have hp1_int := integrable_shiftedGaussianDensityReal (x + δ) hσ
  have hφp0_int : Integrable (fun z => φ z * shiftedGaussianDensityReal E x σ z) volume :=
    hp0_int.bdd_mul hφ_meas.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hφ_abs z)
  have hφp1_int : Integrable (fun z => φ z * shiftedGaussianDensityReal E (x + δ) σ z) volume :=
    hp1_int.bdd_mul hφ_meas.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hφ_abs z)
  have hBp0_int : Integrable (fun z => B.indicator (1 : E → ℝ) z *
      shiftedGaussianDensityReal E x σ z) volume :=
    hp0_int.bdd_mul ((measurable_const.indicator hB_meas).aestronglyMeasurable)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB_abs z)
  have hBp1_int : Integrable (fun z => B.indicator (1 : E → ℝ) z *
      shiftedGaussianDensityReal E (x + δ) σ z) volume :=
    hp1_int.bdd_mul ((measurable_const.indicator hB_meas).aestronglyMeasurable)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB_abs z)
  have hpointwise : ∀ z : E,
      (φ z - B.indicator (1 : E → ℝ) z) * shiftedGaussianDensityReal E (x + δ) σ z ≤
        t * ((φ z - B.indicator (1 : E → ℝ) z) * shiftedGaussianDensityReal E x σ z) := by
    intro z
    rw [shiftedGaussianDensityReal_add_eq E x δ hσ z]
    have hp0_nonneg := shiftedGaussianDensityReal_nonneg E x hσ z
    by_cases hz : z ∈ B
    · have hinner : θ < inner ℝ (z - x) δ := hz
      have hexp_ge : t ≤ Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hind : B.indicator (1 : E → ℝ) z = 1 := Set.indicator_of_mem hz _
      rw [hind]
      have hdiff_nonpos : φ z - 1 ≤ 0 := sub_nonpos.mpr (hφ1 z)
      calc
        (φ z - 1) *
            (Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) *
              shiftedGaussianDensityReal E x σ z)
            ≤ (φ z - 1) * (t * shiftedGaussianDensityReal E x σ z) :=
          mul_le_mul_of_nonpos_left
            (mul_le_mul_of_nonneg_right hexp_ge hp0_nonneg) hdiff_nonpos
        _ = t * ((φ z - 1) * shiftedGaussianDensityReal E x σ z) := by ring
    · have hinner : inner ℝ (z - x) δ ≤ θ := le_of_not_gt hz
      have hexp_le : Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) ≤ t := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hind : B.indicator (1 : E → ℝ) z = 0 := Set.indicator_of_notMem hz _
      rw [hind, sub_zero]
      calc
        φ z *
            (Real.exp ((2 * inner ℝ (z - x) δ - ‖δ‖ ^ 2) / (2 * σ ^ 2)) *
              shiftedGaussianDensityReal E x σ z)
            ≤ φ z * (t * shiftedGaussianDensityReal E x σ z) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_le hp0_nonneg) (hφ0 z)
        _ = t * (φ z * shiftedGaussianDensityReal E x σ z) := by ring
  have hpointwise' :
      (fun z => φ z * shiftedGaussianDensityReal E (x + δ) σ z -
        B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z) ≤
      (fun z => t * (φ z * shiftedGaussianDensityReal E x σ z -
        B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z)) := by
    intro z
    dsimp only
    have h1 : φ z * shiftedGaussianDensityReal E (x + δ) σ z -
        B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z =
        (φ z - B.indicator (1 : E → ℝ) z) * shiftedGaussianDensityReal E (x + δ) σ z := by ring
    have h2 : t * (φ z * shiftedGaussianDensityReal E x σ z -
        B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z) =
        t * ((φ z - B.indicator (1 : E → ℝ) z) * shiftedGaussianDensityReal E x σ z) := by ring
    rw [h1, h2]
    exact hpointwise z
  have hint_mono := integral_mono (hφp1_int.sub hBp1_int)
    ((hφp0_int.sub hBp0_int).const_mul t) hpointwise'
  rw [integral_const_mul] at hint_mono
  have hsub1 : ∫ a, ((fun z => φ z * shiftedGaussianDensityReal E (x + δ) σ z) -
      (fun z => B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z)) a ∂volume =
      (∫ z, φ z * shiftedGaussianDensityReal E (x + δ) σ z ∂volume) -
        (∫ z, B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z ∂volume) :=
    integral_sub hφp1_int hBp1_int
  have hsub0 : ∫ a, ((fun z => φ z * shiftedGaussianDensityReal E x σ z) -
      (fun z => B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z)) a ∂volume =
      (∫ z, φ z * shiftedGaussianDensityReal E x σ z ∂volume) -
        (∫ z, B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z ∂volume) :=
    integral_sub hφp0_int hBp0_int
  rw [hsub1, hsub0] at hint_mono
  have hmeas_B0 : (shiftedGaussian E x σ).real B =
      ∫ z, B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z ∂volume := by
    have h : ∫ z, B.indicator (1 : E → ℝ) z ∂(shiftedGaussian E x σ) =
        ∫ z, B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E x σ z ∂volume :=
      integral_shiftedGaussian_eq x hσ
    rwa [integral_indicator_one hB_meas] at h
  have hmeas_B1 : (shiftedGaussian E (x + δ) σ).real B =
      ∫ z, B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z ∂volume := by
    have h : ∫ z, B.indicator (1 : E → ℝ) z ∂(shiftedGaussian E (x + δ) σ) =
        ∫ z, B.indicator (1 : E → ℝ) z * shiftedGaussianDensityReal E (x + δ) σ z ∂volume :=
      integral_shiftedGaussian_eq (x + δ) hσ
    rwa [integral_indicator_one hB_meas] at h
  rw [← integral_shiftedGaussian_eq x hσ, ← hmeas_B0,
    ← integral_shiftedGaussian_eq (x + δ) hσ, ← hmeas_B1] at hint_mono
  have hdiff0 : (∫ z, φ z ∂(shiftedGaussian E x σ)) - (shiftedGaussian E x σ).real B ≤ 0 :=
    sub_nonpos.mpr hP0
  have hprod_nonpos : t * ((∫ z, φ z ∂(shiftedGaussian E x σ)) -
      (shiftedGaussian E x σ).real B) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hdiff0
  linarith

/-! ### Cohen–Rosenfeld–Kolter Certified Radius Theorem -/

/-- Randomized smoothing certified radius for a measurable test-point class conditional
probability family `φ : 𝒴 → E → ℝ` (with `0 ≤ φ c z ≤ 1` for all `c, z`): if `pA_lo, pB_hi ∈ (0, 1)`
satisfy `𝔼_{Z ~ 𝒩(x, σ² I)}[φ cA Z] ≥ pA_lo ≥ pB_hi ≥ max_{c ≠ cA} 𝔼_{Z ~ 𝒩(x, σ² I)}[φ c Z]`,
then for every `δ` with `‖δ‖ < (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))` and every `c ≠ cA`,
`𝔼_{Z ~ 𝒩(x + δ, σ² I)}[φ c Z] < 𝔼_{Z ~ 𝒩(x + δ, σ² I)}[φ cA Z]`. -/
theorem randomized_smoothing_strict_margin {E 𝒴 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {σ : ℝ} (hσ : 0 < σ)
    (φ : 𝒴 → E → ℝ) (hφ_meas : ∀ c, Measurable (φ c))
    (hφ0 : ∀ c z, 0 ≤ φ c z) (hφ1 : ∀ c z, φ c z ≤ 1)
    (x : E) (cA : 𝒴) {pA_lo pB_hi : ℝ}
    (hpA_mem : pA_lo ∈ Set.Ioo (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Ioo (0 : ℝ) 1)
    (hpA : pA_lo ≤ ∫ z, φ cA z ∂(shiftedGaussian E x σ))
    (hpAB : pB_hi ≤ pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA → ∫ z, φ c z ∂(shiftedGaussian E x σ) ≤ pB_hi)
    {δ : E} (hδ_rad : ‖δ‖ < (σ / 2) * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi)) :
    ∀ c : 𝒴, c ≠ cA →
      ∫ z, φ c z ∂(shiftedGaussian E (x + δ) σ) <
        ∫ z, φ cA z ∂(shiftedGaussian E (x + δ) σ) := by
  have hinv_le : stdGaussianCDFInv pB_hi ≤ stdGaussianCDFInv pA_lo :=
    (stdGaussianCDFInv_le_stdGaussianCDFInv_iff hpB_mem hpA_mem).mpr hpAB
  have hrad_nonneg : 0 ≤ (σ / 2) * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hinv_le)
  have hrad_pos : 0 < (σ / 2) * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi) :=
    lt_of_le_of_lt (norm_nonneg δ) hδ_rad
  have hinv_lt : stdGaussianCDFInv pB_hi < stdGaussianCDFInv pA_lo := by
    by_contra hle
    have heq : stdGaussianCDFInv pA_lo = stdGaussianCDFInv pB_hi :=
      le_antisymm (not_lt.mp hle) hinv_le
    rw [heq, sub_self, mul_zero] at hrad_pos
    exact lt_irrefl 0 hrad_pos
  by_cases hδ0 : δ = 0
  · subst hδ0
    simp only [add_zero]
    intro c hc
    have hp_lt : pB_hi < pA_lo :=
      (stdGaussianCDFInv_lt_stdGaussianCDFInv_iff hpB_mem hpA_mem).mp hinv_lt
    linarith [hpB c hc]
  · have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
    have hscale_pos : 0 < σ * ‖δ‖ := mul_pos hσ hδ_pos
    let θA : ℝ := σ * ‖δ‖ * stdGaussianCDFInv pA_lo
    let θB : ℝ := σ * ‖δ‖ * stdGaussianCDFInv (1 - pB_hi)
    have h1pB_mem : 1 - pB_hi ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hpB_mem.2], by linarith [hpB_mem.1]⟩
    have hPA0 : (shiftedGaussian E x σ).real {z | inner ℝ (z - x) δ ≤ θA} = pA_lo := by
      rw [shiftedGaussian_halfspace_le_measureReal x hδ0 hσ θA]
      have hdiv : θA / (σ * ‖δ‖) = stdGaussianCDFInv pA_lo := by
        dsimp [θA]
        field_simp [hscale_pos.ne']
      rw [hdiv, stdGaussianCDF_stdGaussianCDFInv hpA_mem]
    have hPB0 : (shiftedGaussian E x σ).real {z | θB < inner ℝ (z - x) δ} = pB_hi := by
      rw [shiftedGaussian_halfspace_gt_measureReal x hδ0 hσ θB]
      have hdiv : θB / (σ * ‖δ‖) = stdGaussianCDFInv (1 - pB_hi) := by
        dsimp [θB]
        field_simp [hscale_pos.ne']
      rw [hdiv, stdGaussianCDF_stdGaussianCDFInv h1pB_mem]
      ring
    have hPA1 : (shiftedGaussian E (x + δ) σ).real {z | inner ℝ (z - x) δ ≤ θA} =
        stdGaussianCDF (stdGaussianCDFInv pA_lo - ‖δ‖ / σ) := by
      rw [shiftedGaussian_add_halfspace_le_measureReal x hδ0 hσ θA]
      congr 1
      dsimp [θA]
      field_simp [hσ.ne', hδ_pos.ne']
    have hPB1 : (shiftedGaussian E (x + δ) σ).real {z | θB < inner ℝ (z - x) δ} =
        stdGaussianCDF (stdGaussianCDFInv pB_hi + ‖δ‖ / σ) := by
      rw [shiftedGaussian_add_halfspace_gt_measureReal x hδ0 hσ θB]
      have hdiv : (θB - ‖δ‖ ^ 2) / (σ * ‖δ‖) = -(stdGaussianCDFInv pB_hi + ‖δ‖ / σ) := by
        dsimp [θB]
        rw [stdGaussianCDFInv_one_sub hpB_mem]
        field_simp [hσ.ne', hδ_pos.ne']
        ring
      rw [hdiv, stdGaussianCDF_neg]
      ring
    have harg_lt : stdGaussianCDFInv pB_hi + ‖δ‖ / σ < stdGaussianCDFInv pA_lo - ‖δ‖ / σ := by
      have h1 : 2 * (‖δ‖ / σ) < stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi := by
        have h2 : 2 * ‖δ‖ < σ * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi) := by
          linarith
        rw [mul_div_assoc', div_lt_iff₀ hσ]
        linarith
      linarith
    have hcdf_lt :
        stdGaussianCDF (stdGaussianCDFInv pB_hi + ‖δ‖ / σ) <
          stdGaussianCDF (stdGaussianCDFInv pA_lo - ‖δ‖ / σ) :=
      strictMono_stdGaussianCDF harg_lt
    have hA_np := neymanPearson_lower_halfspace x δ hσ θA (hφ_meas cA) (hφ0 cA) (hφ1 cA)
      (by rwa [hPA0])
    intro c hc
    have hB_np := neymanPearson_upper_halfspace x δ hσ θB (hφ_meas c) (hφ0 c) (hφ1 c)
      (by rw [hPB0]; exact hpB c hc)
    linarith

private lemma integral_finset_sum_local {E ι : Type*} [MeasurableSpace E] (ν : Measure E)
    (s : Finset ι) (g : ι → E → ℝ) (hg : ∀ i ∈ s, Integrable (g i) ν) :
    ∫ z, ∑ i ∈ s, g i z ∂ν = ∑ i ∈ s, ∫ z, g i z ∂ν := by
  classical
  suffices h : ∀ t : Finset ι, (∀ i ∈ t, Integrable (g i) ν) →
      Integrable (fun z => ∑ i ∈ t, g i z) ν ∧
        ∫ z, ∑ i ∈ t, g i z ∂ν = ∑ i ∈ t, ∫ z, g i z ∂ν from
    (h s hg).2
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a t ha ih =>
    intro ht
    have ha_int : Integrable (g a) ν := ht a (Finset.mem_insert_self a t)
    have ⟨ht_int, ht_eq⟩ := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact ha_int.add ht_int
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int ht_int, ht_eq]

private lemma randomized_smoothing_strict_margin_of_other_zero {E 𝒴 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype 𝒴] {σ : ℝ} (hσ : 0 < σ)
    (φ : 𝒴 → E → ℝ) (hφ_meas : ∀ c, Measurable (φ c))
    (hφ0 : ∀ c z, 0 ≤ φ c z) (hφ1 : ∀ c z, φ c z ≤ 1)
    (hφ_sum : ∀ z, ∑ c : 𝒴, φ c z = 1)
    (x : E) (cA : 𝒴)
    (hother : ∀ c : 𝒴, c ≠ cA → ∫ z, φ c z ∂(shiftedGaussian E x σ) = 0)
    (δ : E) :
    ∀ c : 𝒴, c ≠ cA →
      ∫ z, φ c z ∂(shiftedGaussian E (x + δ) σ) <
        ∫ z, φ cA z ∂(shiftedGaussian E (x + δ) σ) := by
  have hzero : ∀ c' : 𝒴, c' ≠ cA → ∫ z, φ c' z ∂(shiftedGaussian E (x + δ) σ) = 0 := by
    intro c' hc'
    have hint0 : ∫ z, φ c' z * shiftedGaussianDensityReal E x σ z ∂volume = 0 := by
      rw [← integral_shiftedGaussian_eq x hσ]
      exact hother c' hc'
    have hnn : 0 ≤ᵐ[volume] fun z => φ c' z * shiftedGaussianDensityReal E x σ z :=
      ae_of_all _ fun z => mul_nonneg (hφ0 c' z) (shiftedGaussianDensityReal_nonneg E x hσ z)
    have hint_int : Integrable (fun z => φ c' z * shiftedGaussianDensityReal E x σ z) volume :=
      (integrable_shiftedGaussianDensityReal x hσ).bdd_mul
        (hφ_meas c').aestronglyMeasurable (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hφ0 c' z], hφ1 c' z⟩)
    have hae : (fun z => φ c' z * shiftedGaussianDensityReal E x σ z) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint_int).mp hint0
    have hae_φ : (fun z => φ c' z) =ᵐ[volume] 0 :=
      hae.mono fun z hz => by
        dsimp only at hz
        exact (mul_eq_zero.mp hz).resolve_right (shiftedGaussianDensityReal_pos E x hσ z).ne'
    have hae_δ : (fun z => φ c' z * shiftedGaussianDensityReal E (x + δ) σ z) =ᵐ[volume] 0 :=
      hae_φ.mono fun z hz => by simp [hz]
    rw [integral_shiftedGaussian_eq (x + δ) hσ, integral_congr_ae hae_δ]
    simp
  have hint_φ : ∀ c' : 𝒴, Integrable (φ c') (shiftedGaussian E (x + δ) σ) := fun c' =>
    Integrable.of_mem_Icc 0 1 (hφ_meas c').aemeasurable
      (ae_of_all _ fun z => ⟨hφ0 c' z, hφ1 c' z⟩)
  have hsum_int : ∑ c' : 𝒴, ∫ z, φ c' z ∂(shiftedGaussian E (x + δ) σ) = 1 := by
    rw [← integral_finset_sum_local (shiftedGaussian E (x + δ) σ) Finset.univ φ
      (fun c' _ => hint_φ c')]
    simp_rw [hφ_sum]
    simp
  have hsum_eq :
      ∑ c' : 𝒴, ∫ z, φ c' z ∂(shiftedGaussian E (x + δ) σ) =
        ∫ z, φ cA z ∂(shiftedGaussian E (x + δ) σ) :=
    Finset.sum_eq_single cA (fun c' _ hc' => hzero c' hc')
      (fun h => absurd (Finset.mem_univ cA) h)
  have hcA_one : ∫ z, φ cA z ∂(shiftedGaussian E (x + δ) σ) = 1 := hsum_eq.symm.trans hsum_int
  intro c hc
  rw [hzero c hc, hcA_one]
  exact zero_lt_one

/-- **Cohen–Rosenfeld–Kolter Randomized Smoothing Theorem** (ICML 2019; cited in Section IV,
Theorem 1): let `f : Ω → E → 𝒴` be any jointly measurable deterministic or stochastic classifier
on a probability space `(Ω, μ)`, and let `g` be the smoothed classifier under independent
isotropic Gaussian noise `ε ~ 𝒩(0, σ² I)` (`σ > 0`). If `pA_lo, pB_hi ∈ [0, 1]` satisfy
`ℙ(f(x + ε) = cA) ≥ pA_lo ≥ pB_hi ≥ max_{c ≠ cA} ℙ(f(x + ε) = c)`, then `g(x + δ) = cA` for all
`‖δ‖ < (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))` (evaluated in `EReal` with `Φ⁻¹(0) = -∞` and
`Φ⁻¹(1) = +∞`). -/
theorem randomized_smoothing_certified_radius {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {σ : ℝ} (hσ : 0 < σ)
    (f : Ω → E → 𝒴) (hf : Measurable (Function.uncurry f))
    (x : E) (cA : 𝒴) {pA_lo pB_hi : ℝ}
    (hpA_mem : pA_lo ∈ Set.Icc (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Icc (0 : ℝ) 1)
    (hpA : pA_lo ≤ classSmoothingProb (μ.prod (isotropicGaussian E σ)) Prod.snd
      (fun p z => f p.1 z) x cA)
    (hpAB : pB_hi ≤ pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb (μ.prod (isotropicGaussian E σ)) Prod.snd
        (fun p z => f p.1 z) x c ≤ pB_hi)
    {δ : E}
    (hδ_rad : ((‖δ‖ : ℝ) : EReal) <
      ((σ / 2 : ℝ) : EReal) * (stdGaussianCDFInvEReal pA_lo - stdGaussianCDFInvEReal pB_hi)) :
    smoothedClassifier (μ.prod (isotropicGaussian E σ)) Prod.snd
      (fun p z => f p.1 z) (x + δ) = cA := by
  let φ : 𝒴 → E → ℝ := fun c z => μ.real {ω | f ω z = c}
  have hφ_meas : ∀ c : 𝒴, Measurable (φ c) := fun c =>
    ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_right (hf (measurableSet_singleton c)))
  have hφ0 : ∀ c z, 0 ≤ φ c z := fun _ _ => measureReal_nonneg
  have hφ1 : ∀ c z, φ c z ≤ 1 := fun c z => by
    calc
      φ c z ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [Measure.real]
  have hφ_sum : ∀ z : E, ∑ c : 𝒴, φ c z = 1 := by
    intro z
    have hmeas_z : ∀ c : 𝒴, MeasurableSet {ω : Ω | f ω z = c} := fun c =>
      (hf.comp (measurable_id.prodMk measurable_const)) (measurableSet_singleton c)
    have hdisj : ((Finset.univ : Finset 𝒴) : Set 𝒴).PairwiseDisjoint
        (fun c => {ω : Ω | f ω z = c}) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have hunion : (⋃ c ∈ (Finset.univ : Finset 𝒴), {ω : Ω | f ω z = c}) = Set.univ := by
      ext ω
      simp
    have hsum_eq :
        ∑ c : 𝒴, μ.real {ω : Ω | f ω z = c} =
          μ.real (⋃ c ∈ (Finset.univ : Finset 𝒴), {ω : Ω | f ω z = c}) :=
      (measureReal_biUnion_finset hdisj (fun c _ => hmeas_z c)).symm
    rw [hsum_eq, hunion]
    simp [Measure.real]
  have hprob_eq : ∀ (y : E) (c : 𝒴),
      classSmoothingProb (μ.prod (isotropicGaussian E σ)) Prod.snd
        (fun p z => f p.1 z) y c =
      ∫ z, φ c z ∂(shiftedGaussian E y σ) := by
    intro y c
    let S : Set (Ω × E) := {p | f p.1 (y + p.2) = c}
    have hS_meas : MeasurableSet S := by
      have hcomp : (fun p : Ω × E => f p.1 (y + p.2)) =
          Function.uncurry f ∘ (fun p : Ω × E => (p.1, y + p.2)) := rfl
      rw [show S = (fun p : Ω × E => f p.1 (y + p.2)) ⁻¹' {c} from rfl, hcomp]
      exact (hf.comp (measurable_fst.prodMk
        ((measurable_const_add y).comp measurable_snd))) (measurableSet_singleton c)
    rw [classSmoothingProb_apply, Measure.real, Measure.prod_apply_symm hS_meas,
      shiftedGaussian_eq_map_isotropicGaussian E y σ,
      integral_map (measurable_const_add y).aemeasurable (hφ_meas c).aestronglyMeasurable]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ε => hφ0 c (y + ε))
      ((hφ_meas c).comp (measurable_const_add y)).aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (ae_of_all _ fun ε => ?_)
    dsimp [φ, Measure.real]
    have hpre : (fun ω : Ω => (ω, ε)) ⁻¹' S = {ω : Ω | f ω (y + ε) = c} := rfl
    rw [hpre]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  apply smoothedClassifier_eq_of_strict_max
  intro c hc
  rw [hprob_eq (x + δ) c, hprob_eq (x + δ) cA]
  by_cases hpB0 : pB_hi = 0
  · subst hpB0
    by_cases hpA0 : pA_lo = 0
    · subst hpA0
      simp only [stdGaussianCDFInvEReal_zero] at hδ_rad
      have hbot : ((σ / 2 : ℝ) : EReal) * (⊥ - ⊥ : EReal) = ⊥ := by
        rw [show (⊥ - ⊥ : EReal) = ⊥ from rfl,
          EReal.coe_mul_bot_of_pos (by positivity)]
      rw [hbot] at hδ_rad
      exact False.elim (not_lt_bot hδ_rad)
    · have hother : ∀ c' : 𝒴, c' ≠ cA → ∫ z, φ c' z ∂(shiftedGaussian E x σ) = 0 := by
        intro c' hc'
        have hle := hpB c' hc'
        rw [hprob_eq x c'] at hle
        have hge : 0 ≤ ∫ z, φ c' z ∂(shiftedGaussian E x σ) :=
          integral_nonneg (hφ0 c')
        linarith
      exact randomized_smoothing_strict_margin_of_other_zero hσ φ hφ_meas hφ0 hφ1 hφ_sum
        x cA hother δ c hc
  · have hpB_pos : 0 < pB_hi := lt_of_le_of_ne hpB_mem.1 (Ne.symm hpB0)
    have hpA_pos : 0 < pA_lo := lt_of_lt_of_le hpB_pos hpAB
    by_cases hpA1 : pA_lo = 1
    · subst hpA1
      by_cases hpB1 : pB_hi = 1
      · subst hpB1
        simp only [stdGaussianCDFInvEReal_one] at hδ_rad
        have hbot : ((σ / 2 : ℝ) : EReal) * (⊤ - ⊤ : EReal) = ⊥ := by
          rw [show (⊤ - ⊤ : EReal) = ⊥ from rfl, EReal.coe_mul_bot_of_pos (by positivity)]
        rw [hbot] at hδ_rad
        exact False.elim (not_lt_bot hδ_rad)
      · classical
        have hint_φ : ∀ c' : 𝒴, Integrable (φ c') (shiftedGaussian E x σ) := fun c' =>
          Integrable.of_mem_Icc 0 1 (hφ_meas c').aemeasurable
            (ae_of_all _ fun z => ⟨hφ0 c' z, hφ1 c' z⟩)
        have hcA_ge : 1 ≤ ∫ z, φ cA z ∂(shiftedGaussian E x σ) := by
          rwa [← hprob_eq x cA]
        have hcA_le : ∫ z, φ cA z ∂(shiftedGaussian E x σ) ≤ 1 := by
          calc
            ∫ z, φ cA z ∂(shiftedGaussian E x σ)
                ≤ ∫ z, (1 : ℝ) ∂(shiftedGaussian E x σ) :=
              integral_mono (hint_φ cA) (integrable_const 1) (hφ1 cA)
            _ = 1 := by simp
        have hcA_one : ∫ z, φ cA z ∂(shiftedGaussian E x σ) = 1 := le_antisymm hcA_le hcA_ge
        have hsum_int : ∑ c' : 𝒴, ∫ z, φ c' z ∂(shiftedGaussian E x σ) = 1 := by
          rw [← integral_finset_sum_local (shiftedGaussian E x σ) Finset.univ φ
            (fun c' _ => hint_φ c')]
          simp_rw [hφ_sum]
          simp
        have hsum_erase :
            ∑ c' ∈ Finset.univ.erase cA, ∫ z, φ c' z ∂(shiftedGaussian E x σ) = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ
            (fun c' => ∫ z, φ c' z ∂(shiftedGaussian E x σ)) (Finset.mem_univ cA)
          linarith
        have hother : ∀ c' : 𝒴, c' ≠ cA → ∫ z, φ c' z ∂(shiftedGaussian E x σ) = 0 := by
          intro c' hc'
          have hmem : c' ∈ Finset.univ.erase cA := Finset.mem_erase.mpr ⟨hc', Finset.mem_univ c'⟩
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun d _ =>
            integral_nonneg (hφ0 d))).mp hsum_erase c' hmem
        exact randomized_smoothing_strict_margin_of_other_zero hσ φ hφ_meas hφ0 hφ1 hφ_sum
          x cA hother δ c hc
    · have hpA_lt : pA_lo < 1 := lt_of_le_of_ne hpA_mem.2 hpA1
      have hpB_lt : pB_hi < 1 := lt_of_le_of_lt hpAB hpA_lt
      have hpA_ioo : pA_lo ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpA_pos, hpA_lt⟩
      have hpB_ioo : pB_hi ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpB_pos, hpB_lt⟩
      rw [stdGaussianCDFInvEReal_of_mem_Ioo hpA_ioo,
        stdGaussianCDFInvEReal_of_mem_Ioo hpB_ioo,
        ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hδ_rad
      exact randomized_smoothing_strict_margin hσ φ hφ_meas hφ0 hφ1 x cA
        hpA_ioo hpB_ioo
        (by rwa [← hprob_eq x cA])
        hpAB
        (fun c' hc' => by
          have hB' := hpB c' hc'
          rwa [← hprob_eq x c'])
        hδ_rad c hc

/-- Specialization of `randomized_smoothing_certified_radius` to open-interval bounds
`pA_lo, pB_hi ∈ (0, 1)` with real-valued certified radius. -/
theorem randomized_smoothing_certified_radius_Ioo {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {σ : ℝ} (hσ : 0 < σ)
    (f : Ω → E → 𝒴) (hf : Measurable (Function.uncurry f))
    (x : E) (cA : 𝒴) {pA_lo pB_hi : ℝ}
    (hpA_mem : pA_lo ∈ Set.Ioo (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Ioo (0 : ℝ) 1)
    (hpA : pA_lo ≤ classSmoothingProb (μ.prod (isotropicGaussian E σ)) Prod.snd
      (fun p z => f p.1 z) x cA)
    (hpAB : pB_hi ≤ pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb (μ.prod (isotropicGaussian E σ)) Prod.snd
        (fun p z => f p.1 z) x c ≤ pB_hi)
    {δ : E} (hδ_rad : ‖δ‖ < (σ / 2) * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi)) :
    smoothedClassifier (μ.prod (isotropicGaussian E σ)) Prod.snd
      (fun p z => f p.1 z) (x + δ) = cA := by
  refine randomized_smoothing_certified_radius μ hσ f hf x cA
    (Set.Ioo_subset_Icc_self hpA_mem) (Set.Ioo_subset_Icc_self hpB_mem) hpA hpAB hpB ?_
  rw [stdGaussianCDFInvEReal_of_mem_Ioo hpA_mem, stdGaussianCDFInvEReal_of_mem_Ioo hpB_mem,
    ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  exact hδ_rad

/-- Deterministic base classifier specialization of `randomized_smoothing_certified_radius`
for `pA_lo, pB_hi ∈ [0, 1]`. -/
theorem det_randomized_smoothing_certified_radius {E 𝒴 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {σ : ℝ} (hσ : 0 < σ)
    (f : E → 𝒴) (hf : Measurable f)
    (x : E) (cA : 𝒴) {pA_lo pB_hi : ℝ}
    (hpA_mem : pA_lo ∈ Set.Icc (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Icc (0 : ℝ) 1)
    (hpA : pA_lo ≤ classSmoothingProb (isotropicGaussian E σ) id (fun _ => f) x cA)
    (hpAB : pB_hi ≤ pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb (isotropicGaussian E σ) id (fun _ => f) x c ≤ pB_hi)
    {δ : E}
    (hδ_rad : ((‖δ‖ : ℝ) : EReal) <
      ((σ / 2 : ℝ) : EReal) * (stdGaussianCDFInvEReal pA_lo - stdGaussianCDFInvEReal pB_hi)) :
    detSmoothedClassifier f σ (x + δ) = cA := by
  have hprob : ∀ (y : E) (c : 𝒴),
      classSmoothingProb ((Measure.dirac ()).prod (isotropicGaussian E σ)) Prod.snd
        (fun _ z => f z) y c =
      classSmoothingProb (isotropicGaussian E σ) id (fun _ => f) y c := by
    intro y c
    simp only [classSmoothingProb_apply, Measure.real]
    have hset : {p : Unit × E | f (y + p.2) = c} = Set.univ ×ˢ {ε : E | f (y + ε) = c} := by
      ext ⟨u, ε⟩
      simp
    rw [hset]
    simp only [Measure.prod_prod, measure_univ, one_mul]
    rfl
  have hunit := randomized_smoothing_certified_radius (Measure.dirac ()) hσ
    (fun _ z => f z) (hf.comp measurable_snd) x cA hpA_mem hpB_mem
    (by rwa [hprob])
    hpAB
    (fun c hc => by rw [hprob]; exact hpB c hc)
    hδ_rad
  have hcls : ∀ y : E,
      smoothedClassifier ((Measure.dirac ()).prod (isotropicGaussian E σ)) Prod.snd
        (fun _ z => f z) y = detSmoothedClassifier f σ y := by
    intro y
    rw [detSmoothedClassifier_apply]
    exact smoothedClassifier_congr _ _ _ _ _ _ y (hprob y)
  rwa [hcls] at hunit

/-- Open-interval specialization of `det_randomized_smoothing_certified_radius` for
`pA_lo, pB_hi ∈ (0, 1)`. -/
theorem det_randomized_smoothing_certified_radius_Ioo {E 𝒴 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {σ : ℝ} (hσ : 0 < σ)
    (f : E → 𝒴) (hf : Measurable f)
    (x : E) (cA : 𝒴) {pA_lo pB_hi : ℝ}
    (hpA_mem : pA_lo ∈ Set.Ioo (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Ioo (0 : ℝ) 1)
    (hpA : pA_lo ≤ classSmoothingProb (isotropicGaussian E σ) id (fun _ => f) x cA)
    (hpAB : pB_hi ≤ pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb (isotropicGaussian E σ) id (fun _ => f) x c ≤ pB_hi)
    {δ : E} (hδ_rad : ‖δ‖ < (σ / 2) * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi)) :
    detSmoothedClassifier f σ (x + δ) = cA := by
  refine det_randomized_smoothing_certified_radius hσ f hf x cA
    (Set.Ioo_subset_Icc_self hpA_mem) (Set.Ioo_subset_Icc_self hpB_mem) hpA hpAB hpB ?_
  rw [stdGaussianCDFInvEReal_of_mem_Ioo hpA_mem, stdGaussianCDFInvEReal_of_mem_Ioo hpB_mem,
    ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  exact hδ_rad

end

end Papers.arxiv_2410_06339
