module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ParabolicDissipation

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Volterra Dissipation Integrability and Integral-Averaging Barbălat Toolkit

Shared `L²`/Sobolev integrability, `Lp` quotient continuity, and sliding-window integral-averaging
Barbălat lemmas used in the global endemic stability proofs of Sections 6 and 7.2.2 of
`arXiv:2405.15532v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».intervalIntegrable_spatialIntegral_of_memLp`: interval integrability
  of spatial averages of `L²(0, b; L²(𝒰))` trajectories.
- `Papers.«arxiv-2405.15532».norm_spatialL2_le_const_mul_sqrt_vol`: `L^∞`-to-`L²` norm bound on
  bounded planar domains.
- `Papers.«arxiv-2405.15532».tendsto_intervalIntegral_zero_of_integrableOn_Ici`,
  `tendsto_intervalIntegral_zero_of_tendsto_zero`,
  `tendsto_zero_of_intervalIntegral_tendsto_and_upper_lip`: sliding-window integral-averaging
  Barbălat lemmas under one-sided upper Lipschitz bounds.
- `Papers.«arxiv-2405.15532».integrable_volterra_forcing_spatial`,
  `intervalIntegrable_volterra_forcing`,
  `continuousOn_norm_sq_div_sq_of_continuousOn`: spatial and temporal integrability and `Lp`
  quotient continuity for parabolic Volterra dissipation integrals.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Section 6 (`\label{S6}`) and
  Section 7.2.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_va (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- Interval integrability of the spatial integral `τ ↦ ∫_𝒰 f τ` for `f ∈ L²(0, b; L²(𝒰))`. -/
theorem intervalIntegrable_spatialIntegral_of_memLp
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {b : ℝ} (hb : 0 ≤ b) {f : ℝ → SpatialL2 𝒰}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 b))) :
    IntervalIntegrable (fun τ ↦ ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), f τ x)
      volume 0 b := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have h1 := (innerSL ℝ (Lp.const 2 μ (1 : ℝ))).comp_memLp' hf
  rw [show ⇑(innerSL ℝ (Lp.const 2 μ (1 : ℝ))) ∘ f = fun τ ↦ ∫ x in ↑𝒰, f τ x from
    funext fun τ ↦ inner_spatialL2_const_one (f τ)] at h1
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mpr (h1.integrable one_le_two)

/-- `L^∞`-to-`L²` spatial norm bound on a finite-measure planar domain. -/
theorem norm_spatialL2_le_const_mul_sqrt_vol
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {v : SpatialL2 𝒰} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), |v x| ≤ B) :
    ‖v‖ ≤ B * Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hconst : ∫ _ in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), B ^ 2 =
      (B * Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm]
  have hsq : ‖v‖ ^ 2 ≤
      (B * Real.sqrt (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq v, ← hconst]
    exact integral_mono_ae ((Lp.memLp v).integrable_norm_pow two_ne_zero) (integrable_const _)
      (hv.mono fun _ hx ↦ by
        dsimp only; rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  nlinarith [norm_nonneg v,
    mul_nonneg hB (Real.sqrt_nonneg (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))))]

/-! ### Integral-Averaging Barbălat Helpers -/

/-- Any function integrable on `[t₀, ∞)` has vanishing fixed-width sliding integrals
`∫ t..(t + h), g τ → 0` as `t → ∞` for every `h > 0`. -/
theorem tendsto_intervalIntegral_zero_of_integrableOn_Ici
    {g : ℝ → ℝ} {t₀ : ℝ} (hg : IntegrableOn g (Ici t₀) volume) :
    ∀ h : ℝ, 0 < h → Tendsto (fun t ↦ ∫ τ in t..(t + h), g τ) atTop (𝓝 0) := by
  intro h hh
  have htend : Tendsto (fun b ↦ ∫ τ in t₀..b, g τ) atTop (𝓝 (∫ τ in Ioi t₀, g τ)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi t₀
      (hg.mono_set Ioi_subset_Ici_self) tendsto_id
  have hdiff : Tendsto (fun t ↦ (∫ τ in t₀..(t + h), g τ) - ∫ τ in t₀..t, g τ)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, sub_self] using
      (htend.comp (tendsto_id.atTop_add tendsto_const_nhds)).sub htend
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hi1 : IntervalIntegrable g volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (hg.mono_set fun _ hτ ↦ mem_Ici.mpr hτ.1.le)
  have hi2 : IntervalIntegrable g volume t (t + h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hg.mono_set fun _ hτ ↦ mem_Ici.mpr (ht.trans hτ.1.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]

/-- Any non-negative locally integrable function tending to `0` has vanishing fixed-width sliding
integrals `∫ t..(t + h), φ τ → 0` as `t → ∞`. -/
theorem tendsto_intervalIntegral_zero_of_tendsto_zero
    {φ : ℝ → ℝ} {t₀ : ℝ} (hφ_nn : ∀ t ≥ t₀, 0 ≤ φ t)
    (hφ_int : ∀ a b : ℝ, t₀ ≤ a → a ≤ b → IntervalIntegrable φ volume a b)
    (hφ_tend : Tendsto φ atTop (𝓝 0)) :
    ∀ h : ℝ, 0 < h → Tendsto (fun t ↦ ∫ τ in t..(t + h), φ τ) atTop (𝓝 0) := by
  intro h hh; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hφ_tend (ε / (h + 1)) (by positivity)
  refine ⟨max t₀ T₁, fun t ht ↦ ?_⟩
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : T₁ ≤ t := (le_max_right _ _).trans ht
  have hint_nn : 0 ≤ ∫ τ in t..(t + h), φ τ :=
    intervalIntegral.integral_nonneg (by linarith) fun τ hτ ↦ hφ_nn τ (ht0.trans hτ.1)
  have hint_le : ∫ τ in t..(t + h), φ τ ≤ h * (ε / (h + 1)) := by
    rw [← (show ∫ _ in t..(t + h), (ε / (h + 1)) = h * (ε / (h + 1)) by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left])]
    refine intervalIntegral.integral_mono_on (by linarith) (hφ_int t (t + h) ht0 (by linarith))
      intervalIntegrable_const fun τ hτ ↦ ?_
    have hlt := hT₁ τ (ht1.trans hτ.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nn τ (ht0.trans hτ.1))] at hlt
    exact hlt.le
  have hlt : h * (ε / (h + 1)) < ε := by
    have h1 : h / (h + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc h * (ε / (h + 1)) = (h / (h + 1)) * ε := by ring
      _ < 1 * ε := mul_le_mul_of_nonneg_right h1.le hε.le |>.lt_of_ne'
          (by have := mul_lt_mul_of_pos_right h1 hε; linarith)
      _ = ε := one_mul ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]; exact hint_le.trans_lt hlt

/-- One-sided upper Lipschitz integral-averaging Barbălat lemma: if `0 ≤ f t` for `t ≥ t₀`,
`f` is locally interval-integrable on `[t₀, ∞)`, `f t - f s ≤ M * (t - s)` for `t₀ ≤ s ≤ t`,
and `∫ t..(t + h), f τ → 0` for every `h > 0`, then `f t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_intervalIntegral_tendsto_and_upper_lip
    {f : ℝ → ℝ} {t₀ M : ℝ} (hM : 0 ≤ M)
    (hf_nn : ∀ t ≥ t₀, 0 ≤ f t)
    (hf_int : ∀ a b : ℝ, t₀ ≤ a → a ≤ b → IntervalIntegrable f volume a b)
    (hf_lip : ∀ s t, t₀ ≤ s → s ≤ t → f t - f s ≤ M * (t - s))
    (hf_avg : ∀ h : ℝ, 0 < h → Tendsto (fun t ↦ ∫ τ in t..(t + h), f τ) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let h : ℝ := min 1 (ε / (2 * (M + 1)))
  have hh_pos : 0 < h := lt_min zero_lt_one (div_pos hε (by positivity))
  have hMh_le : M * h ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hM).trans ?_
    calc M * (ε / (2 * (M + 1))) ≤ (M + 1) * (ε / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
  obtain ⟨T₁, hT₁⟩ :=
    Metric.tendsto_atTop.mp (hf_avg h hh_pos) (h * (ε / 2)) (mul_pos hh_pos (half_pos hε))
  refine ⟨max (t₀ + h) (T₁ + h), fun t ht ↦ ?_⟩
  let u : ℝ := t - h
  have hu_t0 : t₀ ≤ u := by have := (le_max_left _ _).trans ht; linarith
  have hu_T1 : T₁ ≤ u := by have := (le_max_right _ _).trans ht; linarith
  have hut : u ≤ t := by dsimp only [u]; linarith
  have havg_lt : ∫ τ in u..(u + h), f τ < h * (ε / 2) := by
    have hlt := hT₁ u hu_T1; rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans_lt hlt
  have hconst : ∫ _ in u..t, (f t - M * h) = h * (f t - M * h) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show t - u = h by dsimp only [u]; ring]
  have hint_le : h * (f t - M * h) ≤ ∫ s in u..(u + h), f s := by
    rw [show u + h = t by dsimp only [u]; ring, ← hconst]
    refine intervalIntegral.integral_mono_on hut intervalIntegrable_const
      (hf_int u t hu_t0 hut) fun s hs ↦ ?_
    have := hf_lip s t (hu_t0.trans hs.1) hs.2
    have := mul_le_mul_of_nonneg_left (by linarith [hs.1] : t - s ≤ h) hM
    linarith
  have hmul_lt : h * f t < h * ε := by
    have := mul_le_mul_of_nonneg_left hMh_le hh_pos.le; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn t (hu_t0.trans hut))]
  exact (mul_lt_mul_iff_right₀ hh_pos).mp hmul_lt

/-! ### Volterra Forcing Integrability and `Lp` Quotient Continuity -/

/-- Spatial integrability of `(1 - zStar / w) * h` when `w ≥ m₁ > 0` a.e. and `h ∈ L²(𝒰)`. -/
theorem integrable_volterra_forcing_spatial
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {zStar m₁ : ℝ} (hz : 0 < zStar) (hm : 0 < m₁)
    (w : W1p volume 𝒰 2) (hf : SpatialL2 𝒰)
    (hw : ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), m₁ ≤ W1p.value w x) :
    Integrable (fun x ↦ (1 - zStar / W1p.value w x) * hf x)
      (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hbd : ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      ‖1 - zStar / W1p.value w x‖ ≤ 1 + zStar / m₁ := by
    filter_upwards [hw] with x hx
    rw [Real.norm_eq_abs]
    have h1 := abs_sub (1 : ℝ) (zStar / W1p.value w x)
    rw [abs_one, abs_div, abs_of_pos hz, abs_of_pos (hm.trans_le hx)] at h1
    linarith [div_le_div_of_nonneg_left hz.le hm hx]
  exact ((Lp.memLp hf).integrable one_le_two).bdd_mul
    (((measurable_const.sub (measurable_const.div measurable_id)).comp_aemeasurable
      (Lp.aestronglyMeasurable (W1p.value w)).aemeasurable).aestronglyMeasurable) hbd

/-- Interval integrability of the Volterra forcing pairing `s ↦ ∫_𝒰 (1 - zStar / u s) h s`. -/
theorem intervalIntegrable_volterra_forcing
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {b zStar m₁ : ℝ} (hb : 0 ≤ b) (hz : 0 < zStar) (hm₁ : 0 < m₁)
    {h : ℝ → SpatialL2 𝒰} {u : ℝ → W1p volume 𝒰 2}
    (hh_mem : MemLp h 2 (volume.restrict (Ioo 0 b))) (hu_cont : ContinuousOn u (Icc 0 b))
    (hlow : ∀ s ∈ Icc 0 b, ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      m₁ ≤ W1p.value (u s) x) :
    IntervalIntegrable (fun s ↦ ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      (1 - zStar / W1p.value (u s) x) * h s x) volume 0 b := by
  have := isFiniteMeasure_restrict_Ioo_va 0 b
  let φ : ℝ → ℝ := fun r ↦ 1 - zStar / max m₁ r
  have hφ_lip : LipschitzWith (zStar / m₁ ^ 2).toNNReal φ := by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hmax : |max m₁ r₁ - max m₁ r₂| ≤ |r₁ - r₂| := by
      rcases le_total m₁ r₁ with hr1 | hr1 <;> rcases le_total m₁ r₂ with hr2 | hr2 <;>
        simp only [max_eq_left, max_eq_right, hr1, hr2, abs_le] <;> constructor <;>
        linarith [le_abs_self (r₁ - r₂), neg_le_abs (r₁ - r₂)]
    have hm1 : 0 < max m₁ r₁ := hm₁.trans_le (le_max_left _ _)
    have hm2 : 0 < max m₁ r₂ := hm₁.trans_le (le_max_left _ _)
    have hsub : φ r₁ - φ r₂ = zStar * (max m₁ r₁ - max m₁ r₂) / (max m₁ r₁ * max m₁ r₂) := by
      dsimp only [φ]; field_simp [hm1.ne', hm2.ne']; ring
    rw [hsub, abs_div, abs_mul, abs_of_pos hz, abs_of_pos (mul_pos hm1 hm2)]
    have hm_sq : m₁ ^ 2 ≤ max m₁ r₁ * max m₁ r₂ := by
      have h1 := le_max_left m₁ r₁; have h2 := le_max_left m₁ r₂; nlinarith
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hz.le) (by positivity)).trans
      ((div_le_div_of_nonneg_left (mul_nonneg hz.le (abs_nonneg _)) (pow_pos hm₁ 2) hm_sq).trans_eq
        (by ring))
  have hw_mem : MemLp (fun s ↦ lipschitzCompLp hφ_lip (W1p.value (u s))) 2
      (volume.restrict (Ioo 0 b)) :=
    ((lipschitzWith_lipschitzCompLp hφ_lip).continuous.comp_continuousOn
      (((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
        hu_cont).congr fun _ _ ↦ (W1p.valueL_apply _).symm)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mpr
    (IntegrableOn.congr_fun (hh_mem.integrable_inner hw_mem) (fun s hs ↦ ?_) measurableSet_Ioo)
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lipschitzCompLp hφ_lip (W1p.value (u s)),
    hlow s (Ioo_subset_Icc_self hs)] with x hcomp hbx
  rw [RCLike.inner_apply, conj_trivial, hcomp]
  dsimp only [φ]; rw [max_eq_right hbx, mul_comm]

/-- Continuity on `[0, b]` of the Fisher-information dissipation integrand
`s ↦ ∫_𝒰 ‖g s x‖² / (w s x)²` when `w ≥ m₁ > 0` a.e. and `w, g` are continuous in `L²(𝒰)`. -/
theorem continuousOn_norm_sq_div_sq_of_continuousOn
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {b m₁ : ℝ} (hm₁ : 0 < m₁)
    {w : ℝ → SpatialL2 𝒰} {g : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))}
    (hw_cont : ContinuousOn w (Icc 0 b)) (hg_cont : ContinuousOn g (Icc 0 b))
    (hlow : ∀ s ∈ Icc 0 b, ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      m₁ ≤ w s x) :
    ContinuousOn (fun s ↦ ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      ‖g s x‖ ^ 2 / (w s x) ^ 2) (Icc 0 b) := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let ψ : ℝ → ℝ := fun r ↦ (max m₁ r)⁻¹
  have hψ_cont : Continuous ψ :=
    (continuous_const.max continuous_id).inv₀ fun r ↦ (hm₁.trans_le (le_max_left _ _)).ne'
  have hψ_nn : ∀ r : ℝ, 0 ≤ ψ r := fun r ↦ inv_nonneg.mpr (hm₁.le.trans (le_max_left _ _))
  have hψ_le : ∀ r : ℝ, ψ r ≤ m₁⁻¹ := fun r ↦ inv_anti₀ hm₁ (le_max_left m₁ r)
  have hmem : ∀ (v : SpatialL2 𝒰) (G : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ),
      MemLp (fun x ↦ ψ (v x) • G x) 2 μ := fun v G ↦ by
    refine ((Lp.memLp G).norm.const_mul m₁⁻¹).mono
      ((hψ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).smul
        (Lp.aestronglyMeasurable G)) (.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hψ_nn _),
      Real.norm_of_nonneg (mul_nonneg (inv_pos.mpr hm₁).le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hψ_le _) (norm_nonneg _)
  let quotLp : SpatialL2 𝒰 → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ →
      Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := fun v G ↦ (hmem v G).toLp _
  let F : Icc (0 : ℝ) b → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ := fun s ↦ quotLp (w s.1) (g s.1)
  have hF_cont : Continuous F := by
    refine continuous_iff_seqContinuous.mpr fun s_seq s hlim ↦ tendsto_of_subseq_tendsto
      fun ns hns ↦ ?_
    have hw_sub := ((continuousOn_iff_continuous_domRestrict.mp hw_cont).tendsto s).comp
      (hlim.comp hns)
    have hg_sub := ((continuousOn_iff_continuous_domRestrict.mp hg_cont).tendsto s).comp
      (hlim.comp hns)
    obtain ⟨ms, hms, hms_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hw_sub).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    let l : ℕ → ℕ := fun j ↦ ns (ms j)
    have hms_ae' : ∀ᵐ x ∂μ, Tendsto (fun j ↦ (w (s_seq (l j)).1) x) atTop (𝓝 ((w s.1) x)) :=
      hms_ae
    have hg_sub' : Tendsto (fun j ↦ g (s_seq (l j)).1) atTop (𝓝 (g s.1)) :=
      hg_sub.comp hms.tendsto_atTop
    have h1_t : Tendsto (fun j ↦ ‖quotLp (w (s_seq (l j)).1) (g (s_seq (l j)).1) -
        quotLp (w (s_seq (l j)).1) (g s.1)‖) atTop (𝓝 0) := by
      have hbd : ∀ j : ℕ, ‖quotLp (w (s_seq (l j)).1) (g (s_seq (l j)).1) -
          quotLp (w (s_seq (l j)).1) (g s.1)‖ ≤ m₁⁻¹ * ‖g (s_seq (l j)).1 - g s.1‖ := fun j ↦ by
        refine (Lp.norm_le_norm_of_ae_le (f := quotLp (w (s_seq (l j)).1) (g (s_seq (l j)).1) -
            quotLp (w (s_seq (l j)).1) (g s.1))
          (g := m₁⁻¹ • (g (s_seq (l j)).1 - g s.1)) ?_).trans_eq
          (by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hm₁).le])
        filter_upwards [Lp.coeFn_sub (quotLp (w (s_seq (l j)).1) (g (s_seq (l j)).1))
            (quotLp (w (s_seq (l j)).1) (g s.1)),
          (hmem (w (s_seq (l j)).1) (g (s_seq (l j)).1)).coeFn_toLp,
          (hmem (w (s_seq (l j)).1) (g s.1)).coeFn_toLp,
          Lp.coeFn_smul m₁⁻¹ (g (s_seq (l j)).1 - g s.1),
          Lp.coeFn_sub (g (s_seq (l j)).1) (g s.1)] with x hsub h1 h2 hsm hgd
        rw [hsub, Pi.sub_apply, h1, h2, ← smul_sub, hsm, Pi.smul_apply, hgd, Pi.sub_apply,
          norm_smul, norm_smul, Real.norm_of_nonneg (hψ_nn _),
          Real.norm_of_nonneg (inv_pos.mpr hm₁).le]
        exact mul_le_mul_of_nonneg_right (hψ_le _) (norm_nonneg _)
      have h0 : Tendsto (fun j ↦ m₁⁻¹ * ‖g (s_seq (l j)).1 - g s.1‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero, mul_zero] using
          (hg_sub'.sub_const (g s.1)).norm.const_mul m₁⁻¹
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hbd)
    have h2_sq : Tendsto (fun j ↦
        ‖quotLp (w (s_seq (l j)).1) (g s.1) - quotLp (w s.1) (g s.1)‖ ^ 2) atTop (𝓝 0) := by
      have heq_int : ∀ j : ℕ, ‖quotLp (w (s_seq (l j)).1) (g s.1) - quotLp (w s.1) (g s.1)‖ ^ 2 =
          ∫ x, ‖(ψ (w (s_seq (l j)).1 x) - ψ (w s.1 x)) • g s.1 x‖ ^ 2 ∂μ := fun j ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (quotLp (w (s_seq (l j)).1) (g s.1))
            (quotLp (w s.1) (g s.1)),
          (hmem (w (s_seq (l j)).1) (g s.1)).coeFn_toLp,
          (hmem (w s.1) (g s.1)).coeFn_toLp] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, sub_smul]
      simp_rw [heq_int]
      have hdom : Tendsto (fun j ↦ ∫ x, ‖(ψ (w (s_seq (l j)).1 x) - ψ (w s.1 x)) •
          g s.1 x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * m₁⁻¹) ^ 2 * ‖g s.1 x‖ ^ 2)
          (fun j ↦ (((hψ_cont.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (w (s_seq (l j)).1))).sub
            (hψ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (w s.1)))).smul
            (Lp.aestronglyMeasurable (g s.1))).norm.pow 2)
          (((Lp.memLp (g s.1)).integrable_norm_pow two_ne_zero).const_mul _)
          (fun j ↦ .of_forall fun x ↦ ?_) ?_
        · rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs]
          have hdiff : |ψ (w (s_seq (l j)).1 x) - ψ (w s.1 x)| ≤ 2 * m₁⁻¹ :=
            (abs_sub _ _).trans (by
              have h1 := (abs_of_nonneg (hψ_nn (w (s_seq (l j)).1 x))).trans_le (hψ_le _)
              have h2 := (abs_of_nonneg (hψ_nn (w s.1 x))).trans_le (hψ_le _)
              linarith)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg _)
        · filter_upwards [hms_ae'] with x hx
          have hsub0 : Tendsto (fun j ↦ ψ (w (s_seq (l j)).1 x) - ψ (w s.1 x)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, sub_self] using
              (hψ_cont.continuousAt.tendsto.comp hx).sub_const (ψ (w s.1 x))
          simpa only [Function.comp_def, zero_smul, norm_zero, zero_pow two_ne_zero] using
            (hsub0.smul_const (g s.1 x)).norm.pow 2
      simpa only [integral_zero] using hdom
    have h2_t : Tendsto (fun j ↦
        ‖quotLp (w (s_seq (l j)).1) (g s.1) - quotLp (w s.1) (g s.1)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp h2_sq).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, F, l, add_zero] using h1_t.add h2_t)
      (.of_forall fun _ ↦ norm_nonneg _)
      (.of_forall fun j ↦
        norm_sub_le_norm_sub_add_norm_sub _ (quotLp (w (s_seq (l j)).1) (g s.1)) _)
  have hF_norm : Continuous ((Icc 0 b).domRestrict fun s ↦ ‖quotLp (w s) (g s)‖ ^ 2) :=
    hF_cont.norm.pow 2
  refine (continuousOn_iff_continuous_domRestrict.mpr hF_norm).congr fun s hs ↦ ?_
  change ∫ x in ↑𝒰, ‖g s x‖ ^ 2 / (w s x) ^ 2 = ‖quotLp (w s) (g s)‖ ^ 2
  rw [← Lp.integral_norm_sq_eq_norm_sq (quotLp (w s) (g s))]
  refine integral_congr_ae ?_
  filter_upwards [(hmem (w s) (g s)).coeFn_toLp, hlow s hs] with x hx hmx
  rw [hx, norm_smul, Real.norm_of_nonneg (hψ_nn _), mul_pow, inv_pow]
  rw [max_eq_right hmx, div_eq_mul_inv, mul_comm]

end Papers.arxiv_2405_15532
