module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18359.BayesOptimalDenoiser

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Radial Clamping Projection and Strict Loss Descent

Radial clamping projection onto the closed ball $\{v \in E \mid \|v\| \le M\}$ in a real inner
product space, variational projection inequality, $1$-Lipschitzness, non-increase of the
conditional denoising loss, and strict loss reduction under nondegenerate Gaussian noise (used in
`DenoiserStability.lean` for the unconditional stability proposition `prop:denoiser-est`).

## Main declarations

* `Papers.arxiv_2409_18359.radialClamp`, `Papers.arxiv_2409_18359.radialClamp_def`,
  `Papers.arxiv_2409_18359.radialClamp_eq_self`,
  `Papers.arxiv_2409_18359.norm_radialClamp_le`: radial clamping projection onto
  $\{v \mid \|v\| \le M\}$.
* `Papers.arxiv_2409_18359.inner_sub_radialClamp_radialClamp_sub_nonneg`,
  `Papers.arxiv_2409_18359.norm_radialClamp_sub_sq_add_le`,
  `Papers.arxiv_2409_18359.norm_radialClamp_sub_le`,
  `Papers.arxiv_2409_18359.lipschitzWith_radialClamp`: inner-product variational inequality,
  strict Pythagorean gap outside the ball, and $1$-Lipschitzness.
* `Papers.arxiv_2409_18359.denoisingLoss_radialClamp_le`,
  `Papers.arxiv_2409_18359.uncondDenoisingLoss_radialClamp_strict_lt`: non-increase of
  conditional denoising loss and strict reduction of unconditional denoising loss under
  nondegenerate Gaussian noise $\mathcal{N}(0, \sigma^2 I)$ ($\sigma \ne 0$).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_18359

/-! ### Radial Clamping Projection onto the Closed Ball -/

section RadialClamp

variable {E X : Type*}

/-- Radial clamping projection onto the closed ball $\{v \in E \mid \|v\| \le M\}$:
$\mathrm{radialClamp}\ M\ v = v$ when $\|v\| \le M$ and $(M / \|v\|) \cdot v$ otherwise. -/
def radialClamp [NormedAddCommGroup E] [NormedSpace ℝ E] (M : ℝ) (v : E) : E :=
  if ‖v‖ ≤ M then v else (M / ‖v‖) • v

theorem radialClamp_def [NormedAddCommGroup E] [NormedSpace ℝ E] (M : ℝ) (v : E) :
    radialClamp M v = if ‖v‖ ≤ M then v else (M / ‖v‖) • v :=
  rfl

@[simp, grind =]
theorem radialClamp_eq_self [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℝ} {v : E}
    (hv : ‖v‖ ≤ M) :
    radialClamp M v = v := by
  simp [radialClamp_def, hv]

theorem norm_radialClamp_le [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℝ} (hM : 0 ≤ M)
    (v : E) :
    ‖radialClamp M v‖ ≤ M := by
  rw [radialClamp_def]
  split_ifs with h
  · exact h
  · have hv : 0 < ‖v‖ := hM.trans_lt (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM hv.le), div_mul_cancel₀ _ hv.ne']

private lemma sub_smul_div_norm [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℝ} {v : E}
    (hv : ‖v‖ ≠ 0) :
    v - (M / ‖v‖) • v = ((‖v‖ - M) / ‖v‖) • v := by
  rw [show v - (M / ‖v‖) • v = (1 - M / ‖v‖) • v by rw [sub_smul, one_smul]]
  congr 1; field_simp [hv]

/-- Variational inequality for radial projection onto $\{u \mid \|u\| \le M\}$ in a real inner
product space: $\langle v - \mathrm{radialClamp}\ M\ v, \mathrm{radialClamp}\ M\ v - u \rangle \ge
0$ whenever $0 \le M$ and $\|u\| \le M$. -/
theorem inner_sub_radialClamp_radialClamp_sub_nonneg
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : ℝ} (hM : 0 ≤ M) {u : E}
    (hu : ‖u‖ ≤ M) (v : E) :
    0 ≤ ⟪v - radialClamp M v, radialClamp M v - u⟫ := by
  rw [radialClamp_def]
  split_ifs with hv
  · simp
  · have hv_pos : 0 < ‖v‖ := hM.trans_lt (lt_of_not_ge hv)
    rw [sub_smul_div_norm hv_pos.ne', real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hvu : ⟪v, u⟫ ≤ M * ‖v‖ := (real_inner_le_norm v u).trans
      ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hvv : (M / ‖v‖) * ‖v‖ ^ 2 = M * ‖v‖ := by field_simp [hv_pos.ne']
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (le_of_not_ge hv)) hv_pos.le) (by linarith)

/-- Strict Pythagorean gap under radial clamping when $M < \|v\|$ and $\|u\| \le M$:
$\|\mathrm{radialClamp}\ M\ v - u\|^2 + (\|v\| - M)^2 \le \|v - u\|^2$. -/
theorem norm_radialClamp_sub_sq_add_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ} (hM : 0 ≤ M) {u v : E} (hu : ‖u‖ ≤ M) (hv : M < ‖v‖) :
    ‖radialClamp M v - u‖ ^ 2 + (‖v‖ - M) ^ 2 ≤ ‖v - u‖ ^ 2 := by
  have hv_pos : 0 < ‖v‖ := hM.trans_lt hv
  have hvar := inner_sub_radialClamp_radialClamp_sub_nonneg hM hu v
  have hnorm_diff : ‖v - radialClamp M v‖ = ‖v‖ - M := by
    simp only [radialClamp_def, not_le_of_gt hv, ↓reduceIte]
    rw [sub_smul_div_norm hv_pos.ne', norm_smul,
      Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hv.le) hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  rw [show v - u = (v - radialClamp M v) + (radialClamp M v - u) by abel,
    norm_add_sq_real, hnorm_diff]
  linarith

/-- Radial clamping does not increase the distance to any point $u$ with $\|u\| \le M$. -/
theorem norm_radialClamp_sub_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ} (hM : 0 ≤ M) {u : E} (hu : ‖u‖ ≤ M) (v : E) :
    ‖radialClamp M v - u‖ ≤ ‖v - u‖ := by
  by_cases hv : ‖v‖ ≤ M
  · rw [radialClamp_eq_self hv]
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [norm_radialClamp_sub_sq_add_le hM hu (lt_of_not_ge hv), sq_nonneg (‖v‖ - M)])

/-- Radial clamping onto $\{v \mid \|v\| \le M\}$ ($0 \le M$) is $1$-Lipschitz in any real inner
product space. -/
theorem lipschitzWith_radialClamp [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith 1 (radialClamp (E := E) M) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set px := radialClamp M x; set py := radialClamp M y
  have hx := inner_sub_radialClamp_radialClamp_sub_nonneg hM (norm_radialClamp_le hM y) x
  have hy := inner_sub_radialClamp_radialClamp_sub_nonneg hM (norm_radialClamp_le hM x) y
  have hid : ⟪x - y, px - py⟫ - ‖px - py‖ ^ 2 = ⟪x - px, px - py⟫ + ⟪y - py, py - px⟫ := by
    rw [show x - y = (x - px) - (y - py) + (px - py) by abel, show py - px = -(px - py) by abel,
      inner_add_left, inner_sub_left, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  by_cases h0 : px = py
  · simp [h0]
  · exact (mul_le_mul_iff_left₀ (norm_sub_pos_iff.mpr h0)).mp
      ((sq ‖px - py‖ ▸ (by linarith : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫)).trans
        (real_inner_le_norm _ _))

theorem continuous_radialClamp [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ} (hM : 0 ≤ M) :
    Continuous (radialClamp (E := E) M) :=
  (lipschitzWith_radialClamp hM).continuous

theorem measurable_radialClamp [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {M : ℝ} (hM : 0 ≤ M) :
    Measurable (radialClamp (E := E) M) :=
  (continuous_radialClamp hM).measurable

/-- Radial clamping never increases the conditional denoising loss when $\|u\| \le M$ holds
$\mu$-a.e. -/
theorem denoisingLoss_radialClamp_le [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure (E × X)} [SFinite μ] {γ : Measure E} [SFinite γ]
    {M : ℝ} (hM : 0 ≤ M) (hsupp : ∀ᵐ p ∂μ, ‖p.1‖ ≤ M) {D : E × X → E}
    (hD_meas : Measurable D)
    (hD_int : Integrable (fun q : (E × X) × E ↦ ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2)
      (μ.prod γ)) :
    denoisingLoss μ γ (fun w ↦ radialClamp M (D w)) ≤ denoisingLoss μ γ D := by
  have hc_meas : Measurable (fun q : (E × X) × E ↦
      ‖radialClamp M (D (q.1.1 + q.2, q.1.2)) - q.1.1‖ ^ 2) :=
    (((measurable_radialClamp hM).comp hD_meas).comp
      ((measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd)
      |>.sub measurable_fst.fst).norm.pow_const 2
  have hc_le : ∀ᵐ q ∂(μ.prod γ),
      ‖‖radialClamp M (D (q.1.1 + q.2, q.1.2)) - q.1.1‖ ^ 2‖ ≤
        ‖D (q.1.1 + q.2, q.1.2) - q.1.1‖ ^ 2 :=
    (Measure.quasiMeasurePreserving_fst.ae hsupp).mono fun q hq ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_radialClamp_sub_le hM hq _) 2
  have hc_int := hD_int.mono' hc_meas.aestronglyMeasurable hc_le
  rw [denoisingLoss_def, denoisingLoss_def, ← integral_prod _ hc_int, ← integral_prod _ hD_int]
  exact integral_mono_ae hc_int hD_int
    (hc_le.mono fun _ h ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using h)

private instance isGaussian_gaussianNoiseMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (σ : ℝ) :
    ProbabilityTheory.IsGaussian (gaussianNoiseMeasure E σ) := by
  rw [gaussianNoiseMeasure_def]
  exact ProbabilityTheory.isGaussian_map (σ • ContinuousLinearMap.id ℝ E)

/-- **Strict loss reduction of radial clamping under nondegenerate Gaussian noise**: for a
probability measure $\nu$ supported in $\{u \mid \|u\| \le M\}$ ($0 \le M$), $\sigma \ne 0$, and a
continuous $L^2$-integrable denoiser $D : E \to E$ escaping the closed ball $\{v \mid \|v\| \le M\}$
at some point $w_0$, radial clamping strictly reduces the unconditional denoising loss:
$$\mathcal{J}_{\mathrm{uncond}}(\mathrm{radialClamp}\ M \circ D) <
  \mathcal{J}_{\mathrm{uncond}}(D).$$ -/
theorem uncondDenoisingLoss_radialClamp_strict_lt [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {M : ℝ} (hM : 0 ≤ M)
    (hsupp : ∀ᵐ u ∂ν, ‖u‖ ≤ M) {σ : ℝ} (hσ : σ ≠ 0) {D : E → E} (hD_cont : Continuous D)
    (hD_int : Integrable (fun q : E × E ↦ ‖D (q.1 + q.2) - q.1‖ ^ 2)
      (ν.prod (gaussianNoiseMeasure E σ)))
    (hw₀ : ∃ w₀ : E, M < ‖D w₀‖) :
    uncondDenoisingLoss ν (gaussianNoiseMeasure E σ) (fun w ↦ radialClamp M (D w)) <
      uncondDenoisingLoss ν (gaussianNoiseMeasure E σ) D := by
  obtain ⟨w₀, hw₀⟩ := hw₀
  let γ := gaussianNoiseMeasure E σ
  let D_c : E → E := fun w ↦ radialClamp M (D w)
  have hDc_cont : Continuous D_c := (continuous_radialClamp hM).comp hD_cont
  have hfc_int : Integrable (fun q : E × E ↦ ‖D_c (q.1 + q.2) - q.1‖ ^ 2) (ν.prod γ) :=
    hD_int.mono'
      (((hDc_cont.comp (continuous_fst.add continuous_snd)).sub continuous_fst).norm.pow 2
        |>.aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_fst.ae hsupp).mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_radialClamp_sub_le hM hq _) 2)
  let g : E → ℝ := fun u ↦
    (∫ η, ‖D (u + η) - u‖ ^ 2 ∂γ) - ∫ η, ‖D_c (u + η) - u‖ ^ 2 ∂γ
  have hg_pos_ae : ∀ᵐ u ∂ν, 0 < g u := by
    filter_upwards [hsupp, hD_int.prod_right_ae, hfc_int.prod_right_ae] with u hu hu_i huc_i
    let f_u : E → ℝ := fun η ↦ ‖D (u + η) - u‖ ^ 2 - ‖D_c (u + η) - u‖ ^ 2
    have hf_cont : Continuous f_u :=
      (((hD_cont.comp (continuous_const.add continuous_id)).sub continuous_const).norm.pow 2).sub
      (((hDc_cont.comp (continuous_const.add continuous_id)).sub continuous_const).norm.pow 2)
    have hf_ae : AEStronglyMeasurable f_u
        ((ProbabilityTheory.stdGaussian E).map (fun z : E ↦ σ • z)) :=
      hf_cont.aestronglyMeasurable
    have hΔ_int : Integrable (fun z ↦ f_u (σ • z)) (ProbabilityTheory.stdGaussian E) :=
      (integrable_map_measure hf_ae (measurable_const_smul σ).aemeasurable).mp (hu_i.sub huc_i)
    have hΔ_nn : ∀ z : E, 0 ≤ f_u (σ • z) := fun z ↦ sub_nonneg.mpr (pow_le_pow_left₀
      (norm_nonneg _) (norm_radialClamp_sub_le hM hu (D (u + σ • z))) 2)
    have hg_eq : g u = ∫ z, f_u (σ • z) ∂(ProbabilityTheory.stdGaussian E) := by
      dsimp only [g, γ]; rw [← integral_sub hu_i huc_i, gaussianNoiseMeasure_def]
      exact integral_map (measurable_const_smul σ).aemeasurable hf_ae
    let S : Set E := {z : E | M < ‖D (u + σ • z)‖}
    have hS_open : IsOpen S := isOpen_lt continuous_const
      (hD_cont.comp (continuous_const.add (continuous_const_smul σ))).norm
    have hz₀ : σ⁻¹ • (w₀ - u) ∈ S := by
      change M < ‖D (u + σ • (σ⁻¹ • (w₀ - u)))‖
      rwa [smul_smul, mul_inv_cancel₀ hσ, one_smul, add_sub_cancel]
    have hS_pos := (Measure.mem_support_iff_forall _).mp
      (by rw [TauCeti.Probability.support_stdGaussian E]; exact Set.mem_univ _)
      S (hS_open.mem_nhds hz₀)
    have hS_sub : S ⊆ Function.support (fun z ↦ f_u (σ • z)) := fun z hz ↦ ne_of_gt (by
      have := norm_radialClamp_sub_sq_add_le hM hu hz
      have := sq_pos_of_pos (sub_pos.mpr hz)
      dsimp only [f_u, D_c]; linarith)
    rw [hg_eq, integral_pos_iff_support_of_nonneg hΔ_nn hΔ_int]
    exact hS_pos.trans_le (measure_mono hS_sub)
  have hsupp_pos : 0 < ν (Function.support g) := by
    by_contra! h0
    have huniv : ν Set.univ ≤ ν {u | ¬ 0 < g u} + ν (Function.support g) :=
      (measure_mono fun u _ ↦ if h : 0 < g u then Or.inr h.ne' else Or.inl h).trans
        (measure_union_le _ _)
    rw [ae_iff.mp hg_pos_ae, le_antisymm h0 bot_le, add_zero, measure_univ] at huniv
    exact one_ne_zero (le_antisymm huniv zero_le_one)
  have hpos := (integral_pos_iff_support_of_nonneg_ae (hg_pos_ae.mono fun _ h ↦ h.le)
    (hD_int.integral_prod_left.sub hfc_int.integral_prod_left)).mpr hsupp_pos
  have hint_diff : ∫ u, g u ∂ν = uncondDenoisingLoss ν γ D - uncondDenoisingLoss ν γ D_c := by
    rw [uncondDenoisingLoss_def, uncondDenoisingLoss_def]
    exact integral_sub hD_int.integral_prod_left hfc_int.integral_prod_left
  linarith

end RadialClamp

end Papers.arxiv_2409_18359

end
