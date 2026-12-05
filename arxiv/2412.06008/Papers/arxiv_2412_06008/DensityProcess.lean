module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bárány, Michał Rams, "Smoothness of
   random self-similar measures on the line and the existence of interior points",
   arXiv:2412.06008, https://arxiv.org/abs/2412.06008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHuntReal
public import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Subset
public import Papers.arxiv_2412_06008.RandomIFS

import PaperLib.Analysis.Bochner.PlancherelDensity
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Smoothed Radial Density Process and Time-Space Carleson Set (`arXiv:2412.06008`, §§2–3)

Measure-theoretic and harmonic-analytic tools from Section 2 (`ll. 298–367`) and the random
density process and Borel time-space Carleson convergence set from Section 3 (`ll. 385–451`) of
Balázs Bárány and Michał Rams, *Smoothness of random self-similar measures on the line and the
existence of interior points* (`internalpoints_revision_M.tex`).

## Main declarations

- **Section 2 tools & Lemma 2.4**:
  `Papers.arxiv_2412_06008.ae_tendsto_angularTruncatedFourierInv_re_charFun_rnDeriv`,
  `Papers.arxiv_2412_06008.ae_tendsto_angularTruncatedFourierInv_re_nat_charFun_rnDeriv`,
  `exists_compact_borel_prob_not_measurable_of_ae_continuous_of_measurable_denseSeq`,
  `Papers.arxiv_2412_06008.exists_measurable_modification_of_ae_continuous_of_measurable_denseSeq`.
- **Symmetric open-ball Lebesgue differentiation**:
  `Papers.arxiv_2412_06008.ae_tendsto_measure_ball_div_two_mul_rnDeriv`.
- **Smoothed radial average $Z_\delta$ and random density $\vartheta_{\underline{\Theta}}$**:
  `Papers.arxiv_2412_06008.isFiniteMeasure_randomProjMeasure`,
  `Papers.arxiv_2412_06008.smoothedBallDensity`,
  `Papers.arxiv_2412_06008.smoothedBallDensity_eq_integral_max`,
  `Papers.arxiv_2412_06008.continuous_smoothedBallDensity_on_Ioo`,
  `Papers.arxiv_2412_06008.continuous_smoothedBallDensity`,
  `Papers.arxiv_2412_06008.continuousOn_smoothedBallDensity_left`,
  `Papers.arxiv_2412_06008.le_smoothedBallDensity_of_mem_Ioo`,
  `Papers.arxiv_2412_06008.smoothedBallDensity_le_of_mem_Ioo`,
  `Papers.arxiv_2412_06008.tendsto_smoothedBallDensity_of_tendsto_ball_div`,
  `Papers.arxiv_2412_06008.randomDensity`, `Papers.arxiv_2412_06008.randomDensity_eq_of_tendsto`,
  `Papers.arxiv_2412_06008.measurable_uncurry_randomDensity`,
  `Papers.arxiv_2412_06008.measurable_randomDensity`,
  `Papers.arxiv_2412_06008.measurable_randomDensity_left`,
  `Papers.arxiv_2412_06008.ae_randomDensity_eq_rnDeriv`.
- **Truncated Fourier inversion, time-space Carleson set $T$, and good spatial set $\mathcal{T}$**:
  `Papers.arxiv_2412_06008.angularTruncatedFourierInv_charFun_conj`,
  `Papers.arxiv_2412_06008.angularTruncatedFourierInv_charFun_im_eq_zero`,
  `Papers.arxiv_2412_06008.angularTruncatedFourierInv_charFun_eq_re`,
  `Papers.arxiv_2412_06008.truncatedProjFourierInv`,
  `Papers.arxiv_2412_06008.ofReal_truncatedProjFourierInv_eq`,
  `Papers.arxiv_2412_06008.continuous_charFun_randomProjMeasure`,
  `Papers.arxiv_2412_06008.continuous_truncatedProjFourierInv`,
  `Papers.arxiv_2412_06008.carlesonDensitySet`,
  `Papers.arxiv_2412_06008.measurableSet_carlesonDensitySet`,
  `Papers.arxiv_2412_06008.tendsto_truncatedProjFourierInv_nat_of_mem_carlesonDensitySet`,
  `Papers.arxiv_2412_06008.carlesonGoodPoints`,
  `Papers.arxiv_2412_06008.measurableSet_carlesonGoodPoints`,
  `Papers.arxiv_2412_06008.ae_tendsto_truncatedProjFourierInv_nat_of_mem_carlesonGoodPoints`,
  `Papers.arxiv_2412_06008.measure_compl_carlesonDensitySet_eq_zero`,
  `Papers.arxiv_2412_06008.volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero`,
  `Papers.arxiv_2412_06008.closure_carlesonGoodPoints_eq_randomSupportInterval`,
  `Papers.arxiv_2412_06008.nonempty_carlesonGoodPoints`,
  `Papers.arxiv_2412_06008.exists_holderModification_randomDensity`,
  `Papers.arxiv_2412_06008.exists_holderModification_randomDensity_closure`.

## Source correspondence

`internalpoints_revision_M.tex`, Sections 2–3 (ll. 298–451):
- Carleson $L^2(\mathbb{R})$ Fourier inversion `\label{thm:carleson}` (ll. 298–303) &
  `\eqref{eqn:carleson}` (ll. 420–423):
  `Papers.arxiv_2412_06008.ae_tendsto_angularTruncatedFourierInv_re_charFun_rnDeriv` and
  `Papers.arxiv_2412_06008.ae_tendsto_angularTruncatedFourierInv_re_nat_charFun_rnDeriv`.
- Kolmogorov's continuity theorem `\label{thm:kolmogorov}` (ll. 309–315): bridged to
  `Papers.arxiv_2412_06008.randomDensity` on `Papers.arxiv_2412_06008.carlesonGoodPoints` in
  `Papers.arxiv_2412_06008.exists_holderModification_randomDensity` and
  `Papers.arxiv_2412_06008.exists_holderModification_randomDensity_closure`.
- Joint measurability `\label{lem:jointmeasurability}` (Lemma 2.4, ll. 337–367):
  `MeasureTheory.nullMeasurable_of_ae_continuous_of_measurable_denseSeq`,
  `Papers.arxiv_2412_06008.exists_measurable_modification_of_ae_continuous_of_measurable_denseSeq`,
  and `exists_compact_borel_prob_not_measurable_of_ae_continuous_of_measurable_denseSeq`.
- Symmetric open-ball differentiation `\eqref{eq:density}` (ll. 386–388):
  `Papers.arxiv_2412_06008.ae_tendsto_measure_ball_div_two_mul_rnDeriv`.
- Smoothed average $Z_r(x, \underline{\Theta})$ and Borel measurability of
  $\vartheta_{\underline{\Theta}}(x)$ (Lemma 3.1, ll. 390–413):
  `Papers.arxiv_2412_06008.smoothedBallDensity`, `Papers.arxiv_2412_06008.randomDensity`,
  `Papers.arxiv_2412_06008.measurable_uncurry_randomDensity`, and
  `Papers.arxiv_2412_06008.ae_randomDensity_eq_rnDeriv`.
- Time-space Carleson set $T = T_1 \cap T_2 \cap T_3$ and good set $\mathcal{T}$
  `\label{lem:timespace}` (Lemma 3.2, ll. 425–451):
  `Papers.arxiv_2412_06008.truncatedProjFourierInv`,
  `Papers.arxiv_2412_06008.carlesonDensitySet`,
  `Papers.arxiv_2412_06008.measurableSet_carlesonDensitySet`,
  `Papers.arxiv_2412_06008.carlesonGoodPoints`,
  `Papers.arxiv_2412_06008.measure_compl_carlesonDensitySet_eq_zero`,
  `Papers.arxiv_2412_06008.volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero`, and
  `Papers.arxiv_2412_06008.closure_carlesonGoodPoints_eq_randomSupportInterval`.

## Formalization notes

- **Lemma 2.4 (`\label{lem:jointmeasurability}`, lines 337–367)**:
  Lemma 2.4 concludes "Then $f$ is measurable" using the classical product-completion measurability
  convention: lines 360–364 decompose $f^{-1}(I) = A' \cup (A \setminus A')$ with $A'$ Borel and
  $A \setminus A' \subseteq X \times N$ ($\nu(N) = 0$) and deduce measurability from
  $(\mu \otimes \nu)(X \times N) = 0$ (matching the invocation in the proof of Theorem 1.1 at
  ll. 589–592, "measurable with respect to $\mathcal{L}|_I \times \mathbb{P}$"). In Lean 4,
  product-completion measurability is formalized as `NullMeasurable f (μ.prod ν)` via
  `MeasureTheory.nullMeasurable_of_ae_continuous_of_measurable_denseSeq`, while
  `Papers.arxiv_2412_06008.exists_measurable_modification_of_ae_continuous_of_measurable_denseSeq`
  yields a product-Borel measurable $g : X \times Y \to \mathbb{R}$ with
  $\forall^{\mathrm{m}} y \;\partial\nu,\; \forall x,\; g(x, y) = f(x, y)$ and
  $g =^{\mathrm{m}}[\mu \otimes \nu] f$. The Cantor-set example
  `exists_compact_borel_prob_not_measurable_of_ae_continuous_of_measurable_denseSeq`
  illustrates why passing to the completion (rather than literal product-Borel `Measurable f`) is
  essential.
-/

public section

open Complex Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2412_06008

/-! ### Section 1: Carleson $L^2$ Inversion Bridges and Repaired Joint Measurability -/

section ToolsAndJointMeasurability

/-- Real-part Carleson $L^2(\mathbb{R})$ Fourier inversion (`R : ℝ` along `atTop`) for any finite
Borel measure `ν` on $\mathbb{R}$ with `ν ≪ volume` and $L^2$ Radon–Nikodym density. -/
theorem ae_tendsto_angularTruncatedFourierInv_re_charFun_rnDeriv {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν ≪ volume)
    (hrn : MemLp (fun x : ℝ ↦ (ν.rnDeriv volume x).toReal) 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun R : ℝ ↦ (angularTruncatedFourierInv R (charFun ν) x).re) atTop
        (𝓝 ((ν.rnDeriv volume x).toReal)) := by
  have hconv := ae_tendsto_angularTruncatedFourierInv_re_charFun_withDensity
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) Measure.integrable_toReal_rnDeriv hrn
  rwa [← eq_withDensity_ofReal_rnDeriv hν] at hconv

/-- Sequential (`n : ℕ`) real-part Carleson $L^2(\mathbb{R})$ Fourier inversion for any finite
Borel measure `ν` on $\mathbb{R}$ with `ν ≪ volume` and $L^2$ Radon–Nikodym density. -/
theorem ae_tendsto_angularTruncatedFourierInv_re_nat_charFun_rnDeriv {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν ≪ volume)
    (hrn : MemLp (fun x : ℝ ↦ (ν.rnDeriv volume x).toReal) 2 volume) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ (angularTruncatedFourierInv (n : ℝ) (charFun ν) x).re) atTop
        (𝓝 ((ν.rnDeriv volume x).toReal)) := by
  filter_upwards [ae_tendsto_angularTruncatedFourierInv_re_charFun_rnDeriv hν hrn] with x hx
  exact hx.comp tendsto_natCast_atTop_atTop

/-- **Compact-Borel-probability counterexample to literal Borel joint measurability. (under standard
  Lean axioms)**
On the compact separable Borel metric probability space `(unitInterval, volume)`, there exists
`f : unitInterval × unitInterval → ℝ` with `volume`-a.e. continuous left slices, Borel-measurable
right slices along a countable dense sequence, and `NullMeasurable f (volume.prod volume)`, yet
`¬ Measurable f`. -/
theorem exists_compact_borel_prob_not_measurable_of_ae_continuous_of_measurable_denseSeq :
    CompactSpace unitInterval ∧ SeparableSpace unitInterval ∧ BorelSpace unitInterval ∧
    IsProbabilityMeasure (volume : Measure unitInterval) ∧
    ∃ f : unitInterval × unitInterval → ℝ,
      (∀ᵐ y ∂(volume : Measure unitInterval), Continuous (fun x : unitInterval ↦ f (x, y))) ∧
      (∃ d : ℕ → unitInterval, DenseRange d ∧
        ∀ i : ℕ, Measurable (fun y : unitInterval ↦ f (d i, y))) ∧
      NullMeasurable f ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) ∧
      ¬ Measurable f :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    MeasureTheory.exists_not_measurable_of_ae_continuous_of_measurable_denseSeq⟩

/-- **Sharp Borel-measurable modification from $\nu$-a.e. spatial continuity and dense-sequence
measurability**: there exists a product-Borel measurable `g : X × Y → ℝ` agreeing with `f` on all
of `X` for `ν`-a.e. `y` and hence agreeing `(μ.prod ν)`-almost everywhere with `f`. -/
theorem exists_measurable_modification_of_ae_continuous_of_measurable_denseSeq {X Y : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) {ν : Measure Y} {f : X × Y → ℝ} {d : ℕ → X}
    (hd : DenseRange d) (hcont : ∀ᵐ y ∂ν, Continuous (fun x : X ↦ f (x, y)))
    (hmeas : ∀ i : ℕ, Measurable (fun y : Y ↦ f (d i, y))) :
    ∃ g : X × Y → ℝ, Measurable g ∧ (∀ᵐ y ∂ν, ∀ x : X, g (x, y) = f (x, y)) ∧
      g =ᵐ[μ.prod ν] f := by
  obtain ⟨g, hg_meas, hgf⟩ :=
    MeasureTheory.exists_measurable_eq_ae_of_ae_continuous_of_measurable_denseSeq hd hcont hmeas
  exact ⟨g, hg_meas, hgf, MeasureTheory.ae_prod_eq_of_ae_forall_eq μ hgf⟩

end ToolsAndJointMeasurability

/-! ### Section 2: Symmetric Open-Ball Lebesgue Differentiation on $\mathbb{R}$ -/

section OpenBallDifferentiation

/-- **Symmetric open-ball Lebesgue differentiation on $\mathbb{R}$**: for any locally finite Borel
measure `ν` on $\mathbb{R}$, `(ν (Metric.ball x δ)).toReal / (2 * δ)` converges as `δ → 0⁺` to
`(ν.rnDeriv volume x).toReal` for Lebesgue-almost every `x : ℝ`. -/
theorem ae_tendsto_measure_ball_div_two_mul_rnDeriv (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun δ : ℝ ↦ (ν (Metric.ball x δ)).toReal / (2 * δ)) (𝓝[>] 0)
        (𝓝 ((ν.rnDeriv volume x).toReal)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν (volume : Measure ℝ),
    Measure.rnDeriv_ne_top ν (volume : Measure ℝ)] with x hx hfin
  set L : ℝ := (ν.rnDeriv volume x).toReal
  have hcl : Tendsto (fun δ : ℝ ↦ (ν (Metric.closedBall x δ)).toReal / (2 * δ)) (𝓝[>] 0) (𝓝 L) :=
    ((ENNReal.tendsto_toReal hfin).comp hx).congr'
      (eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ by
        rw [Function.comp_apply, Real.volume_closedBall, ENNReal.toReal_div,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ)])
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases ha0 : a < 0
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact ha0.trans_le (div_nonneg ENNReal.toReal_nonneg (by positivity))
    · have ha_nn : 0 ≤ a := not_lt.mp ha0
      have hL_pos : 0 < L := ha_nn.trans_lt ha
      set s : ℝ := (a + L) / (2 * L)
      set c : ℝ := (a + L) / 2
      have hs_pos : 0 < s := by positivity
      have hs_lt : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have ha_lt_sc : a < s * c := by
        have hdiff : 0 < (4 * L) * (s * c - a) := by
          have hEq : (4 * L) * (s * c - a) = (L - a) ^ 2 := by
            dsimp [s, c]; field_simp [hL_pos.ne']; ring
          exact hEq ▸ sq_pos_of_pos (sub_pos.mpr ha)
        exact sub_pos.mp (pos_of_mul_pos_right hdiff (by positivity : 0 ≤ 4 * L))
      have hs0 : Tendsto (fun δ : ℝ ↦ s * δ) (𝓝 0) (𝓝 0) := by
        simpa using (by fun_prop : Continuous fun δ : ℝ ↦ s * δ).tendsto 0
      have hscale : Tendsto (fun δ : ℝ ↦ s * δ) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hs0.mono_left nhdsWithin_le_nhds)
          (eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ mul_pos hs_pos hδ)
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_order.mp (hcl.comp hscale)).1 c (by dsimp [c]; linarith)] with δ (hδ : 0 < δ) hgt
      dsimp only [Function.comp_apply] at hgt
      have hsub : Metric.closedBall x (s * δ) ⊆ Metric.ball x δ :=
        Metric.closedBall_subset_ball (mul_lt_of_lt_one_left hδ hs_lt)
      have hball_fin : ν (Metric.ball x δ) ≠ ⊤ :=
        ((measure_mono Metric.ball_subset_closedBall).trans_lt
          (isCompact_closedBall x δ).measure_lt_top).ne
      calc a < s * c := ha_lt_sc
        _ < s * ((ν (Metric.closedBall x (s * δ))).toReal / (2 * (s * δ))) :=
          mul_lt_mul_of_pos_left hgt hs_pos
        _ = (ν (Metric.closedBall x (s * δ))).toReal / (2 * δ) := by
          field_simp [hs_pos.ne', hδ.ne']
        _ ≤ (ν (Metric.ball x δ)).toReal / (2 * δ) :=
          div_le_div_of_nonneg_right (ENNReal.toReal_mono hball_fin (measure_mono hsub))
            (by positivity)
  · filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hcl).2 b hb] with δ (hδ : 0 < δ) hlt
    exact (div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (isCompact_closedBall x δ).measure_lt_top.ne
        (measure_mono Metric.ball_subset_closedBall)) (by positivity)).trans_lt hlt

end OpenBallDifferentiation

/-! ### Section 3: Smoothed Radial Average, Joint Continuity, Sandwich Bounds, and Random Density -/

section SmoothedDensityAndMeasurability
variable {ι : Type*}

/-- Pushing a finite symbolic measure forward along `Dynamics.randomCodingMap` yields a finite
Borel measure on $\mathbb{R}$. -/
instance isFiniteMeasure_randomProjMeasure [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] (Θ : Word ι → ℝ) :
    IsFiniteMeasure (randomProjMeasure r t μ Θ) := by
  rw [randomProjMeasure_def]; infer_instance

/-- The smoothed radial ball-density average: for $\delta \in (0, 1)$,
$(4\delta^3)^{-1} \int_{\delta(1-\delta)}^{\delta(1+\delta)} \nu_{\underline{\Theta}}(B(x, \ell))
\,\mathrm{d}\ell$, extended by $0$ outside $(0, 1)$. -/
noncomputable def smoothedBallDensity [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    {B : ℝ} (δ x : ℝ) (Θ : BoundedPerturbSpace ι B) : ℝ :=
  if 0 < δ ∧ δ < 1 then
    (4 * δ ^ 3)⁻¹ *
      ∫ ℓ in Set.Icc (δ * (1 - δ)) (δ * (1 + δ)),
        (randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x ℓ)).toReal
  else 0

lemma smoothedBallDensity_def [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    {B : ℝ} (δ x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    smoothedBallDensity r t μ δ x Θ =
      if 0 < δ ∧ δ < 1 then
        (4 * δ ^ 3)⁻¹ *
          ∫ ℓ in Set.Icc (δ * (1 - δ)) (δ * (1 + δ)),
            (randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x ℓ)).toReal
      else 0 := by rfl

/-- Evaluation of `Dynamics.smoothedBallDensity` inside `Set.Ioo 0 1`. -/
theorem smoothedBallDensity_of_mem_Ioo [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    {B δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    smoothedBallDensity r t μ δ x Θ =
      (4 * δ ^ 3)⁻¹ *
        ∫ ℓ in Set.Icc (δ * (1 - δ)) (δ * (1 + δ)),
          (randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x ℓ)).toReal := by
  rw [smoothedBallDensity_def, ite_eq_left (Set.mem_Ioo.mp hδ)]

/-- Outside `Set.Ioo 0 1`, `Dynamics.smoothedBallDensity` vanishes. -/
theorem smoothedBallDensity_of_not_mem_Ioo [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) {B δ : ℝ} (hδ : δ ∉ Set.Ioo (0 : ℝ) 1) (x : ℝ)
    (Θ : BoundedPerturbSpace ι B) :
    smoothedBallDensity r t μ δ x Θ = 0 := by
  rw [smoothedBallDensity_def, ite_eq_right (mt Set.mem_Ioo.mpr hδ)]

@[simp, grind =]
lemma smoothedBallDensity_zero_left [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    {B : ℝ} (x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    smoothedBallDensity r t μ 0 x Θ = 0 := by simp [smoothedBallDensity_def]

/-- Nonnegativity of `Dynamics.smoothedBallDensity` for all parameters. -/
theorem smoothedBallDensity_nonneg [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    {B : ℝ} (δ x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    0 ≤ smoothedBallDensity r t μ δ x Θ := by
  rw [smoothedBallDensity_def]
  split_ifs with hδ
  · have hpos : 0 < δ := hδ.1
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ ENNReal.toReal_nonneg)
  · exact le_rfl

private lemma volume_Ioi_inter_Icc_toReal (a b d : ℝ) :
    ((volume : Measure ℝ) (Set.Ioi d ∩ Set.Icc a b)).toReal = max 0 (b - max a d) := by
  have hvol : (volume : Measure ℝ) (Set.Ioi d ∩ Set.Icc a b) =
      ENNReal.ofReal (b - max a d) := by
    by_cases hd : d < a
    · rw [(Set.inter_eq_right (s := Set.Ioi d) (t := Set.Icc a b)).mpr
        fun ℓ hℓ ↦ hd.trans_le hℓ.1, Real.volume_Icc, max_eq_left hd.le]
    · have ha : a ≤ d := not_lt.mp hd
      have hinter : Set.Ioi d ∩ Set.Icc a b = Set.Ioc d b := by
        ext ℓ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ha.trans h.1.le, h.2⟩⟩
      rw [hinter, Real.volume_Ioc, max_eq_right ha]
  rw [hvol]
  by_cases hsub : 0 ≤ b - max a d
  · rw [ENNReal.toReal_ofReal hsub, max_eq_right hsub]
  · have hle : b - max a d ≤ 0 := (not_le.mp hsub).le
    rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle]

/-- **Fubini kernel representation of `Dynamics.smoothedBallDensity`** on $\delta \in (0, 1)$. -/
theorem smoothedBallDensity_eq_integral_max [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (t : ι → ℝ) (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B δ : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    smoothedBallDensity r t μ δ x Θ =
      (4 * δ ^ 3)⁻¹ *
        ∫ ω : ℕ → ι,
          max 0 (δ * (1 + δ) - max (δ * (1 - δ))
            |randomCodingMap r t (coeBoundedPerturb Θ) ω - x|) ∂μ := by
  rw [smoothedBallDensity_of_mem_Ioo r t μ ⟨hδ₀, hδ₁⟩ x Θ]; congr 1
  set a : ℝ := δ * (1 - δ); set b : ℝ := δ * (1 + δ)
  let g : (ℕ → ι) → ℝ := randomCodingMap r t (coeBoundedPerturb Θ)
  have hg : Measurable g := measurable_randomCodingMap_of_bdd hr0 hr1 (abs_coeBoundedPerturb_le Θ)
  let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc a b)
  have hμI_fin : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let E : Set (ℝ × (ℕ → ι)) := {q | |g q.2 - x| < q.1}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (continuous_abs.measurable.comp ((hg.comp measurable_snd).sub
      measurable_const)) measurable_fst
  let K : ℝ × (ℕ → ι) → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hK_int : Integrable K (μI.prod μ) := (integrable_const (1 : ℝ)).indicator hE_meas
  have hslice_left (ℓ : ℝ) : ∫ ω : ℕ → ι, K (ℓ, ω) ∂μ =
      (randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x ℓ)).toReal := by
    have hpre : (fun ω : ℕ → ι ↦ K (ℓ, ω)) =
        (g ⁻¹' Metric.ball x ℓ).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      have hm : (ℓ, ω) ∈ E ↔ ω ∈ g ⁻¹' Metric.ball x ℓ := by simp [E, Metric.mem_ball, Real.dist_eq]
      by_cases h : ω ∈ g ⁻¹' Metric.ball x ℓ <;> simp [K, h, hm]
    rw [hpre, integral_indicator (hg Metric.isOpen_ball.measurableSet), setIntegral_const,
      Measure.real, smul_eq_mul, mul_one, randomProjMeasure_def,
      Measure.map_apply hg Metric.isOpen_ball.measurableSet]
  have hslice_right (ω : ℕ → ι) : ∫ ℓ : ℝ, K (ℓ, ω) ∂μI = max 0 (b - max a |g ω - x|) := by
    have hpre : (fun ℓ : ℝ ↦ K (ℓ, ω)) = (Set.Ioi |g ω - x|).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ℓ; by_cases h : |g ω - x| < ℓ <;> simp [K, E, h]
    rw [hpre, integral_indicator measurableSet_Ioi, setIntegral_const, Measure.real,
      Measure.restrict_apply measurableSet_Ioi, smul_eq_mul, mul_one, volume_Ioi_inter_Icc_toReal]
  calc ∫ ℓ in Set.Icc a b,
        (randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x ℓ)).toReal
      = ∫ ℓ : ℝ, (∫ ω : ℕ → ι, K (ℓ, ω) ∂μ) ∂μI := by dsimp only [μI]; simp_rw [← hslice_left]
    _ = ∫ ω : ℕ → ι, (∫ ℓ : ℝ, K (ℓ, ω) ∂μI) ∂μ :=
        (MeasureTheory.integral_prod K hK_int).symm.trans
          (MeasureTheory.integral_prod_symm K hK_int)
    _ = ∫ ω : ℕ → ι, max 0 (b - max a |g ω - x|) ∂μ := by simp_rw [hslice_right]

/-- **Joint continuity of `Dynamics.smoothedBallDensity`** on
$(0, 1) \times \mathbb{R} \times \mathbb{T}$. -/
theorem continuous_smoothedBallDensity_on_Ioo [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (t : ι → ℝ) (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Continuous (fun p : Set.Ioo (0 : ℝ) 1 × ℝ × BoundedPerturbSpace ι B ↦
      smoothedBallDensity r t μ p.1.1 p.2.1 p.2.2) := by
  let _ : TopologicalSpace ι := ⊥; have _ : DiscreteTopology ι := ⟨rfl⟩
  let F : (Set.Ioo (0 : ℝ) 1 × ℝ × BoundedPerturbSpace ι B) → (ℕ → ι) → ℝ := fun p ω ↦
    max 0 (p.1.1 * (1 + p.1.1) - max (p.1.1 * (1 - p.1.1))
      |randomCodingMap r t (coeBoundedPerturb p.2.2) ω - p.2.1|)
  rw [show (fun p : Set.Ioo (0 : ℝ) 1 × ℝ × BoundedPerturbSpace ι B ↦
      smoothedBallDensity r t μ p.1.1 p.2.1 p.2.2) =
      fun p ↦ (4 * p.1.1 ^ 3)⁻¹ * ∫ ω : ℕ → ι, F p ω ∂μ from
    funext fun p ↦ smoothedBallDensity_eq_integral_max t μ hr0 hr1 p.1.2.1 p.1.2.2 p.2.1 p.2.2]
  have hpre : Continuous (fun p : Set.Ioo (0 : ℝ) 1 × ℝ × BoundedPerturbSpace ι B ↦
      (4 * p.1.1 ^ 3)⁻¹) :=
    (continuous_const.mul ((continuous_subtype_val.comp continuous_fst).pow 3)).inv₀ fun p ↦
      ne_of_gt (mul_pos (by norm_num) (pow_pos p.1.2.1 3))
  refine hpre.mul (MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (2 : ℝ))
    (fun p ↦ ?_) (fun p ↦ .of_forall fun ω ↦ ?_) (integrable_const (2 : ℝ))
    (.of_forall fun ω ↦ ?_))
  · have hg := measurable_randomCodingMap_of_bdd (t := t) hr0 hr1 (abs_coeBoundedPerturb_le p.2.2)
    exact (measurable_const.max (measurable_const.sub (measurable_const.max
      (continuous_abs.measurable.comp (hg.sub measurable_const))))).aestronglyMeasurable
  · have hδ₀ : 0 < p.1.1 := p.1.2.1; have hδ₁ : p.1.1 < 1 := p.1.2.2
    rw [Real.norm_of_nonneg (le_max_left 0 _)]
    have hmax_ge := le_max_left (p.1.1 * (1 - p.1.1))
      |randomCodingMap r t (coeBoundedPerturb p.2.2) ω - p.2.1|
    exact max_le (by norm_num) (by nlinarith)
  · have hcod : Continuous (fun p : Set.Ioo (0 : ℝ) 1 × ℝ × BoundedPerturbSpace ι B ↦
        randomCodingMap r t (coeBoundedPerturb p.2.2) ω) :=
      (continuous_uncurry_randomCodingMap_bounded hr0 hr1).comp
        (continuous_const.prodMk (continuous_snd.comp continuous_snd))
    have hδc : Continuous (fun p : Set.Ioo (0 : ℝ) 1 × ℝ × BoundedPerturbSpace ι B ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    exact continuous_const.max ((hδc.mul (continuous_const.add hδc)).sub
      ((hδc.mul (continuous_const.sub hδc)).max
        (hcod.sub (continuous_fst.comp continuous_snd)).abs))

/-- Joint continuity of `(x, Θ) ↦ smoothedBallDensity r t μ δ x Θ` for every `δ : ℝ`. -/
theorem continuous_smoothedBallDensity [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ι → ℝ} (t : ι → ℝ) (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (δ : ℝ) :
    Continuous (fun q : ℝ × BoundedPerturbSpace ι B ↦ smoothedBallDensity r t μ δ q.1 q.2) := by
  by_cases hδ : δ ∈ Set.Ioo (0 : ℝ) 1
  · exact (continuous_smoothedBallDensity_on_Ioo t μ hr0 hr1).comp
      ((continuous_const (y := (⟨δ, hδ⟩ : Set.Ioo (0 : ℝ) 1))).prodMk continuous_id)
  · rw [show (fun q : ℝ × BoundedPerturbSpace ι B ↦ smoothedBallDensity r t μ δ q.1 q.2) =
        fun _ ↦ 0 from funext fun q ↦ smoothedBallDensity_of_not_mem_Ioo r t μ hδ q.1 q.2]
    exact continuous_const

/-- Continuity of `δ ↦ smoothedBallDensity r t μ δ x Θ` on `Set.Ioo 0 1` for fixed `(x, Θ)`. -/
theorem continuousOn_smoothedBallDensity_left [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (t : ι → ℝ) (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (x : ℝ)
    (Θ : BoundedPerturbSpace ι B) :
    ContinuousOn (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ) (Set.Ioo 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_smoothedBallDensity_on_Ioo t μ hr0 hr1).comp
    (continuous_id.prodMk (continuous_const (y := (x, Θ))))

private lemma monotone_measure_ball_toReal (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) :
    Monotone (fun ℓ : ℝ ↦ (ν (Metric.ball x ℓ)).toReal) := fun _ _ hℓ ↦
  ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Metric.ball_subset_ball hℓ))

/-- **Lower sandwich bound on `Dynamics.smoothedBallDensity`** for $\delta \in (0, 1)$. -/
theorem le_smoothedBallDensity_of_mem_Ioo [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] {B δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    (1 - δ) *
        ((randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x (δ * (1 - δ)))).toReal /
          (2 * (δ * (1 - δ)))) ≤
      smoothedBallDensity r t μ δ x Θ := by
  rw [smoothedBallDensity_of_mem_Ioo r t μ ⟨hδ₀, hδ₁⟩ x Θ]
  have hmono := monotone_measure_ball_toReal (randomProjMeasure r t μ (coeBoundedPerturb Θ)) x
  set a : ℝ := δ * (1 - δ); set b : ℝ := δ * (1 + δ)
  have h1 := setIntegral_mono_on (s := Set.Icc a b)
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
    ((hmono.locallyIntegrable (μ := volume)).integrableOn_isCompact isCompact_Icc)
    measurableSet_Icc fun ℓ hℓ ↦ hmono hℓ.1
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    show b - a = 2 * δ ^ 2 by dsimp [a, b]; ring,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ ^ 2), smul_eq_mul] at h1
  have h1sub : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  calc (1 - δ) * ((randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x a)).toReal /
          (2 * a))
      = (4 * δ ^ 3)⁻¹ * ((2 * δ ^ 2) *
          (randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x a)).toReal) := by
        dsimp [a]; field_simp [hδ₀.ne', h1sub]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Upper sandwich bound on `Dynamics.smoothedBallDensity`** for $\delta \in (0, 1)$. -/
theorem smoothedBallDensity_le_of_mem_Ioo [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] {B δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    smoothedBallDensity r t μ δ x Θ ≤
      (1 + δ) *
        ((randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x (δ * (1 + δ)))).toReal /
          (2 * (δ * (1 + δ)))) := by
  rw [smoothedBallDensity_of_mem_Ioo r t μ ⟨hδ₀, hδ₁⟩ x Θ]
  have hmono := monotone_measure_ball_toReal (randomProjMeasure r t μ (coeBoundedPerturb Θ)) x
  set a : ℝ := δ * (1 - δ); set b : ℝ := δ * (1 + δ)
  have h1 := setIntegral_mono_on (s := Set.Icc a b)
    ((hmono.locallyIntegrable (μ := volume)).integrableOn_isCompact isCompact_Icc)
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
    fun ℓ hℓ ↦ hmono hℓ.2
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    show b - a = 2 * δ ^ 2 by dsimp [a, b]; ring,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ ^ 2), smul_eq_mul] at h1
  have h1add : 1 + δ ≠ 0 := by positivity
  calc (4 * δ ^ 3)⁻¹ * ∫ ℓ in Set.Icc a b,
          (randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x ℓ)).toReal
      ≤ (4 * δ ^ 3)⁻¹ * ((2 * δ ^ 2) *
          (randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x b)).toReal) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by dsimp [b]; field_simp [hδ₀.ne', h1add]; ring

/-- Convergence of open-ball ratios $\nu_{\underline{\Theta}}(B(x, u)) / (2u) \to L$ as
$u \to 0^+$ implies $Z_\delta(x, \underline{\Theta}) \to L$ as $\delta \to 0^+$. -/
theorem tendsto_smoothedBallDensity_of_tendsto_ball_div [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] {B x L : ℝ} {Θ : BoundedPerturbSpace ι B}
    (hlim : Tendsto (fun u : ℝ ↦
        (randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x u)).toReal / (2 * u))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ) (𝓝[>] 0) (𝓝 L) := by
  have hsub_0 : Tendsto (fun δ : ℝ ↦ δ * (1 - δ)) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun δ : ℝ ↦ δ * (1 - δ)).tendsto 0
  have hadd_0 : Tendsto (fun δ : ℝ ↦ δ * (1 + δ)) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun δ : ℝ ↦ δ * (1 + δ)).tendsto 0
  have hsub_map : Tendsto (fun δ : ℝ ↦ δ * (1 - δ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hsub_0.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun δ hδ ↦ mul_pos hδ.1 (sub_pos.mpr hδ.2))
  have hadd_map : Tendsto (fun δ : ℝ ↦ δ * (1 + δ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hadd_0.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ mul_pos hδ (by linarith))
  have hlo : Tendsto (fun δ : ℝ ↦ (1 - δ) *
      ((randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x (δ * (1 - δ)))).toReal /
        (2 * (δ * (1 - δ))))) (𝓝[>] 0) (𝓝 L) := by
    have h1 : Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous fun δ : ℝ ↦ 1 - δ).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa only [one_mul, Function.comp_def] using h1.mul (hlim.comp hsub_map)
  have hhi : Tendsto (fun δ : ℝ ↦ (1 + δ) *
      ((randomProjMeasure r t μ (coeBoundedPerturb Θ) (Metric.ball x (δ * (1 + δ)))).toReal /
        (2 * (δ * (1 + δ))))) (𝓝[>] 0) (𝓝 L) := by
    have h1 : Tendsto (fun δ : ℝ ↦ 1 + δ) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous fun δ : ℝ ↦ 1 + δ).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa only [one_mul, Function.comp_def] using h1.mul (hlim.comp hadd_map)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  · exact le_smoothedBallDensity_of_mem_Ioo r t μ hδ.1 hδ.2 x Θ
  · exact smoothedBallDensity_le_of_mem_Ioo r t μ hδ.1 hδ.2 x Θ

/-- The random density process $\vartheta_{\underline{\Theta}}(x)$: equal to
$\lim_{\delta \to 0^+} Z_\delta(x, \underline{\Theta})$ whenever this right-hand limit exists in
$\mathbb{R}$, and $0$ otherwise. -/
noncomputable def randomDensity [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    {B : ℝ} (Θ : BoundedPerturbSpace ι B) (x : ℝ) : ℝ := by
  classical
  exact if ∃ L : ℝ, Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ) (𝓝[>] 0) (𝓝 L) then
    limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ)
  else 0

lemma randomDensity_def [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    {B : ℝ} (Θ : BoundedPerturbSpace ι B) (x : ℝ) :
    randomDensity r t μ Θ x =
      @ite ℝ (∃ L : ℝ, Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ) (𝓝[>] 0) (𝓝 L))
        (Classical.propDecidable _)
        (limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ)) 0 := by
  classical unfold randomDensity; congr

/-- Evaluation of `Dynamics.randomDensity` when `smoothedBallDensity` converges along `𝓝[>] 0`. -/
theorem randomDensity_eq_of_tendsto [MeasurableSpace ι] {r t : ι → ℝ} {μ : Measure (ℕ → ι)}
    {B x L : ℝ} {Θ : BoundedPerturbSpace ι B}
    (hL : Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ) (𝓝[>] 0) (𝓝 L)) :
    randomDensity r t μ Θ x = L := by
  rw [randomDensity_def, ite_eq_left ⟨L, hL⟩]; exact hL.limUnder_eq

/-- Default value `0` of `Dynamics.randomDensity` when no finite limit exists along `𝓝[>] 0`. -/
theorem randomDensity_eq_zero_of_not_exists_tendsto [MeasurableSpace ι] {r t : ι → ℝ}
    {μ : Measure (ℕ → ι)} {B x : ℝ} {Θ : BoundedPerturbSpace ι B}
    (h : ¬ ∃ L : ℝ, Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ) (𝓝[>] 0) (𝓝 L)) :
    randomDensity r t μ Θ x = 0 := by
  rw [randomDensity_def, ite_eq_right h]

/-- Nonnegativity of `Dynamics.randomDensity` everywhere on $\mathbb{T} \times \mathbb{R}$. -/
theorem randomDensity_nonneg [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    {B : ℝ} (Θ : BoundedPerturbSpace ι B) (x : ℝ) :
    0 ≤ randomDensity r t μ Θ x := by
  by_cases hex : ∃ L : ℝ, Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ) (𝓝[>] 0) (𝓝 L)
  · obtain ⟨L, hL⟩ := hex
    rw [randomDensity_eq_of_tendsto hL]
    exact ge_of_tendsto' hL fun δ ↦ smoothedBallDensity_nonneg r t μ δ x Θ
  · rw [randomDensity_eq_zero_of_not_exists_tendsto hex]

private lemma exists_nat_inv_succ_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ((N : ℝ) + 1)⁻¹ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  exact ⟨N, inv_lt_of_inv_lt₀ hε (hN.trans (by linarith))⟩

/-- Countable rational Cauchy criterion for convergence of a function `g : ℝ → ℝ` along a filter
`l` with a countable open basis `s : ℕ → Set ℝ` on whose union `g` is continuous. -/
private lemma exists_tendsto_iff_rat_cauchy_on_open {l : Filter ℝ} [l.NeBot] {s : ℕ → Set ℝ}
    (hs_open : ∀ m, IsOpen (s m)) (hs_mem : ∀ m, s m ∈ l)
    (hs_basis : ∀ U ∈ l, ∃ m, s m ⊆ U) {g : ℝ → ℝ} (hg : ContinuousOn g (⋃ m, s m)) :
    (∃ L : ℝ, Tendsto g l (𝓝 L)) ↔
      ∀ N : ℕ, ∃ m : ℕ, ∀ q₁ : ℚ, (q₁ : ℝ) ∈ s m →
        ∀ q₂ : ℚ, (q₂ : ℝ) ∈ s m → |g q₁ - g q₂| < ((N : ℝ) + 1)⁻¹ := by
  constructor
  · rintro ⟨L, hL⟩ N
    set ε : ℝ := ((N : ℝ) + 1)⁻¹ / 2
    obtain ⟨m, hm⟩ := hs_basis (g ⁻¹' Metric.ball L ε) (hL (Metric.ball_mem_nhds L (by positivity)))
    refine ⟨m, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    have h1 : dist (g q₁) L < ε := hm hq₁
    have h2 : dist (g q₂) L < ε := hm hq₂
    rw [ ← Real.dist_eq]
    exact (dist_triangle_right (g q₁) (g q₂) L).trans_lt ((add_lt_add h1 h2).trans_eq (by
      dsimp [ε]; ring))
  · intro hcauchy
    refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨N, hN_lt⟩ := exists_nat_inv_succ_lt (by positivity : 0 < ε / 3)
    obtain ⟨m, hm⟩ := hcauchy N
    refine ⟨g '' s m, image_mem_map (hs_mem m), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hopenU : IsOpen (⋃ k, s k) := isOpen_iUnion hs_open
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp
      (hg.continuousAt (hopenU.mem_nhds (Set.mem_iUnion.mpr ⟨m, hu⟩))) (ε / 3) (by positivity)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp
      (hg.continuousAt (hopenU.mem_nhds (Set.mem_iUnion.mpr ⟨m, hv⟩))) (ε / 3) (by positivity)
    obtain ⟨_, ⟨hq₁_s, hq₁_b⟩, q₁, rfl⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty
      (s m ∩ Metric.ball u η₁) ((hs_open m).inter Metric.isOpen_ball)
      ⟨u, hu, Metric.mem_ball_self hη₁_pos⟩
    obtain ⟨_, ⟨hq₂_s, hq₂_b⟩, q₂, rfl⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty
      (s m ∩ Metric.ball v η₂) ((hs_open m).inter Metric.isOpen_ball)
      ⟨v, hv, Metric.mem_ball_self hη₂_pos⟩
    have hd1 : dist (g u) (g q₁) < ε / 3 := by rw [dist_comm]; exact hη₁ hq₁_b
    have hd2 : dist (g q₁) (g q₂) < ε / 3 := by
      rw [Real.dist_eq]; exact (hm q₁ hq₁_s q₂ hq₂_s).trans hN_lt
    exact (dist_triangle4 (g u) (g q₁) (g q₂) (g v)).trans_lt
      ((add_lt_add (add_lt_add hd1 hd2) (hη₂ hq₂_b)).trans_eq (by ring))

private lemma exists_tendsto_nhdsGT_zero_iff_rat_cauchy {Z : ℝ → ℝ}
    (hZ : ContinuousOn Z (Set.Ioo 0 1)) :
    (∃ L : ℝ, Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 L)) ↔
      ∀ N : ℕ, ∃ m : ℕ, ∀ q₁ : ℚ, 0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < ((m : ℝ) + 2)⁻¹ →
        ∀ q₂ : ℚ, 0 < (q₂ : ℝ) ∧ (q₂ : ℝ) < ((m : ℝ) + 2)⁻¹ →
          |Z q₁ - Z q₂| < ((N : ℝ) + 1)⁻¹ := by
  refine exists_tendsto_iff_rat_cauchy_on_open (s := fun m : ℕ ↦ Set.Ioo 0 (((m : ℝ) + 2)⁻¹))
    (fun _ ↦ isOpen_Ioo) (fun _ ↦ Ioo_mem_nhdsGT (by positivity)) (fun U hU ↦ ?_)
    (hZ.mono (Set.iUnion_subset fun m _ hx ↦
      ⟨hx.1, hx.2.trans (inv_lt_one_of_one_lt₀ (by linarith))⟩))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨m, hm⟩ := exists_nat_gt δ₀⁻¹
  refine ⟨m, fun u hu ↦ hδ₀ ⟨?_, hu.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
  exact hu.2.trans (inv_lt_of_inv_lt₀ hδ₀_pos (hm.trans (by linarith)))

/-- **Joint Borel measurability of `Dynamics.randomDensity`** on $\mathbb{R} \times \mathbb{T}$. -/
theorem measurable_uncurry_randomDensity [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Measurable (fun p : ℝ × BoundedPerturbSpace ι B ↦ randomDensity r t μ p.2 p.1) := by
  classical
  let S : Set (ℝ × BoundedPerturbSpace ι B) :=
    {p | ∃ L : ℝ, Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ p.1 p.2) (𝓝[>] 0) (𝓝 L)}
  have hS_eq : S = ⋂ N : ℕ, ⋃ m : ℕ, ⋂ (q₁ : ℚ)
      (_ : 0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < ((m : ℝ) + 2)⁻¹) (q₂ : ℚ)
      (_ : 0 < (q₂ : ℝ) ∧ (q₂ : ℝ) < ((m : ℝ) + 2)⁻¹),
      {p : ℝ × BoundedPerturbSpace ι B |
        |smoothedBallDensity r t μ q₁ p.1 p.2 - smoothedBallDensity r t μ q₂ p.1 p.2| <
          ((N : ℝ) + 1)⁻¹} := by
    ext p; simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    exact exists_tendsto_nhdsGT_zero_iff_rat_cauchy
      (continuousOn_smoothedBallDensity_left t μ hr0 hr1 p.1 p.2)
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun q₂ ↦ MeasurableSet.iInter fun _ ↦
          (isOpen_lt (((continuous_smoothedBallDensity t μ hr0 hr1 q₁).sub
            (continuous_smoothedBallDensity t μ hr0 hr1 q₂)).abs) continuous_const).measurableSet
  let fk : ℕ → ℝ × BoundedPerturbSpace ι B → ℝ := fun k ↦
    S.indicator (fun p ↦ smoothedBallDensity r t μ (((k : ℝ) + 2)⁻¹) p.1 p.2)
  have hfk_meas (k : ℕ) : Measurable (fk k) :=
    (continuous_smoothedBallDensity t μ hr0 hr1 (((k : ℝ) + 2)⁻¹)).measurable.indicator hS_meas
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝[>] 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        dsimp only [Function.comp_apply, one_div]; push_cast; ring
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity))
  refine measurable_of_tendsto_metrizable hfk_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  by_cases hp : p ∈ S
  · rw [show (fun k : ℕ ↦ fk k p) =
        fun k : ℕ ↦ smoothedBallDensity r t μ (((k : ℝ) + 2)⁻¹) p.1 p.2 from
      funext fun _ ↦ Set.indicator_of_mem hp _]
    obtain ⟨L, hL⟩ := hp
    rw [randomDensity_eq_of_tendsto hL]; exact hL.comp hinv
  · rw [show (fun k : ℕ ↦ fk k p) = fun _ : ℕ ↦ (0 : ℝ) from
      funext fun _ ↦ Set.indicator_of_notMem hp _, randomDensity_eq_zero_of_not_exists_tendsto hp]
    exact tendsto_const_nhds

/-- Spatial Borel measurability of `x ↦ randomDensity r t μ Θ x` for fixed `Θ`. -/
theorem measurable_randomDensity [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (Θ : BoundedPerturbSpace ι B) :
    Measurable (randomDensity r t μ Θ) := fun _ hs ↦
  measurable_prodMk_right ((measurable_uncurry_randomDensity (t := t) (B := B) μ hr0 hr1) hs)

/-- Coordinatewise Borel measurability of `Θ ↦ randomDensity r t μ Θ x` for fixed `x : ℝ`. -/
theorem measurable_randomDensity_left [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (x : ℝ) :
    Measurable (fun Θ : BoundedPerturbSpace ι B ↦ randomDensity r t μ Θ x) := fun _ hs ↦
  measurable_prodMk_left ((measurable_uncurry_randomDensity (t := t) (B := B) μ hr0 hr1) hs)

/-- For every `Θ`, `Dynamics.randomDensity r t μ Θ` agrees Lebesgue-almost everywhere on
$\mathbb{R}$ with `x ↦ ((randomProjMeasure r t μ (coeBoundedPerturb Θ)).rnDeriv volume x).toReal`.
-/
theorem ae_randomDensity_eq_rnDeriv [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    [IsFiniteMeasure μ] {B : ℝ} (Θ : BoundedPerturbSpace ι B) :
    ∀ᵐ x : ℝ ∂volume,
      randomDensity r t μ Θ x =
        ((randomProjMeasure r t μ (coeBoundedPerturb Θ)).rnDeriv volume x).toReal := by
  filter_upwards [ae_tendsto_measure_ball_div_two_mul_rnDeriv
    (randomProjMeasure r t μ (coeBoundedPerturb Θ))] with x hx
  exact randomDensity_eq_of_tendsto (tendsto_smoothedBallDensity_of_tendsto_ball_div r t μ hx)

end SmoothedDensityAndMeasurability

/-! ### Section 4: Truncated Fourier Inversion, Time-Space Carleson Set, and Good Spatial Set -/

section CarlesonDensitySet
variable {ι : Type*}

/-- Conjugate invariance of `MeasureTheory.angularTruncatedFourierInv R (charFun ν) x`. -/
theorem angularTruncatedFourierInv_charFun_conj (ν : Measure ℝ) (R x : ℝ) :
    starRingEnd ℂ (angularTruncatedFourierInv R (charFun ν) x) =
      angularTruncatedFourierInv R (charFun ν) x := by
  let g : ℝ → ℂ := fun ξ ↦ Complex.exp (-(↑x * ↑ξ * Complex.I)) * charFun ν ξ
  have hg_conj (ξ : ℝ) : starRingEnd ℂ (g ξ) = g (-ξ) := by
    dsimp only [g]; rw [map_mul, ← Complex.exp_conj, (charFun_neg ξ).symm]; congr 2
    simp only [Complex.ofReal_neg, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hint_conj : starRingEnd ℂ (∫ ξ in -R..R, g ξ) = ∫ ξ in -R..R, starRingEnd ℂ (g ξ) := by
    rcases le_total (-R) R with hR | hR
    · rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR, ← integral_conj]
    · rw [intervalIntegral.integral_of_ge hR, intervalIntegral.integral_of_ge hR,
        map_neg, ← integral_conj]
  rw [angularTruncatedFourierInv_def, map_mul, Complex.conj_ofReal]; congr 1
  change starRingEnd ℂ (∫ ξ in -R..R, g ξ) = ∫ ξ in -R..R, g ξ
  rw [hint_conj]; simp_rw [hg_conj, intervalIntegral.integral_comp_neg, neg_neg]

/-- For every Borel measure `ν` on $\mathbb{R}$ and all `R x : ℝ`, the imaginary part of
`MeasureTheory.angularTruncatedFourierInv R (charFun ν) x` vanishes. -/
@[simp, grind =]
theorem angularTruncatedFourierInv_charFun_im_eq_zero (ν : Measure ℝ) (R x : ℝ) :
    (angularTruncatedFourierInv R (charFun ν) x).im = 0 :=
  Complex.conj_eq_iff_im.mp (angularTruncatedFourierInv_charFun_conj ν R x)

/-- `MeasureTheory.angularTruncatedFourierInv R (charFun ν) x` equals its real part coerced to
$\mathbb{C}$. -/
theorem angularTruncatedFourierInv_charFun_eq_re (ν : Measure ℝ) (R x : ℝ) :
    angularTruncatedFourierInv R (charFun ν) x =
      ((angularTruncatedFourierInv R (charFun ν) x).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (angularTruncatedFourierInv_charFun_conj ν R x)).symm

/-- Real-valued symmetric truncated inverse Fourier integral of $\nu_{\underline{\Theta}}$:
$f(R, x, \underline{\Theta}) = \mathrm{Re}\!\left((2\pi)^{-1} \int_{-R}^R e^{-i x \xi}
\widehat{\nu}_{\underline{\Theta}}(\xi)\,\mathrm{d}\xi\right)$. -/
noncomputable def truncatedProjFourierInv [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) {B : ℝ} (R x : ℝ) (Θ : BoundedPerturbSpace ι B) : ℝ :=
  (angularTruncatedFourierInv R (charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ))) x).re

lemma truncatedProjFourierInv_def [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    {B : ℝ} (R x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    truncatedProjFourierInv r t μ R x Θ =
      (angularTruncatedFourierInv R
        (charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ))) x).re := by rfl

@[simp, grind =]
lemma truncatedProjFourierInv_zero_left [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) {B : ℝ} (x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    truncatedProjFourierInv r t μ 0 x Θ = 0 := by simp [truncatedProjFourierInv_def]

@[simp, grind =]
lemma truncatedProjFourierInv_neg_left [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) {B : ℝ} (R x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    truncatedProjFourierInv r t μ (-R) x Θ = -truncatedProjFourierInv r t μ R x Θ := by
  simp [truncatedProjFourierInv_def]

/-- Coercing `Dynamics.truncatedProjFourierInv` to $\mathbb{C}$ recovers
`MeasureTheory.angularTruncatedFourierInv R (charFun ν_Θ) x`. -/
theorem ofReal_truncatedProjFourierInv_eq [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) {B : ℝ} (R x : ℝ) (Θ : BoundedPerturbSpace ι B) :
    (truncatedProjFourierInv r t μ R x Θ : ℂ) =
      angularTruncatedFourierInv R (charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ))) x := by
  rw [truncatedProjFourierInv_def, ← angularTruncatedFourierInv_charFun_eq_re]

/-- Joint continuity of $(\xi, \underline{\Theta}) \mapsto
\widehat{\nu}_{\underline{\Theta}}(\xi)$ on $\mathbb{R} \times \mathbb{T}$. -/
theorem continuous_charFun_randomProjMeasure [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (t : ι → ℝ) (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Continuous (fun q : ℝ × BoundedPerturbSpace ι B ↦
      charFun (randomProjMeasure r t μ (coeBoundedPerturb q.2)) q.1) := by
  let _ : TopologicalSpace ι := ⊥; have _ : DiscreteTopology ι := ⟨rfl⟩
  let F : (ℝ × BoundedPerturbSpace ι B) → (ℕ → ι) → ℂ := fun q ω ↦
    Complex.exp (↑(q.1 * randomCodingMap r t (coeBoundedPerturb q.2) ω) * Complex.I)
  have heq : (fun q : ℝ × BoundedPerturbSpace ι B ↦
      charFun (randomProjMeasure r t μ (coeBoundedPerturb q.2)) q.1) =
      fun q ↦ ∫ ω : ℕ → ι, F q ω ∂μ := by
    ext q
    have hg := measurable_randomCodingMap_of_bdd (t := t) hr0 hr1 (abs_coeBoundedPerturb_le q.2)
    have hf_meas : AEStronglyMeasurable (fun y : ℝ ↦ Complex.exp (↑q.1 * ↑y * Complex.I))
        (μ.map (randomCodingMap r t (coeBoundedPerturb q.2))) :=
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (↑q.1 * ↑y * Complex.I)).aestronglyMeasurable
    rw [charFun_apply_real, randomProjMeasure_def, integral_map hg.aemeasurable hf_meas]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp [F]; push_cast; rfl)
  rw [heq]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun q ↦ ?_) (fun _ ↦ .of_forall fun _ ↦ ?_) (integrable_const (1 : ℝ))
    (.of_forall fun ω ↦ ?_)
  · have hg := measurable_randomCodingMap_of_bdd (t := t) hr0 hr1 (abs_coeBoundedPerturb_le q.2)
    exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hg)).mul
        measurable_const)).aestronglyMeasurable
  · dsimp only [F]; rw [Complex.norm_exp_ofReal_mul_I]
  · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_fst.mul
      ((continuous_uncurry_randomCodingMap_bounded hr0 hr1).comp
        (continuous_const.prodMk continuous_snd)))).mul continuous_const)

/-- **Joint continuity of `Dynamics.truncatedProjFourierInv`** on
$\mathbb{R} \times \mathbb{R} \times \mathbb{T}$. -/
theorem continuous_truncatedProjFourierInv [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (t : ι → ℝ) (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Continuous (fun p : ℝ × ℝ × BoundedPerturbSpace ι B ↦
      truncatedProjFourierInv r t μ p.1 p.2.1 p.2.2) := by
  let H : ℝ × BoundedPerturbSpace ι B → ℂ := fun q ↦
    charFun (randomProjMeasure r t μ (coeBoundedPerturb q.2)) q.1
  have hH_cont : Continuous H := continuous_charFun_randomProjMeasure t μ hr0 hr1
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1)
  have hμ₁_fin : IsFiniteMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let K : (ℝ × ℝ × BoundedPerturbSpace ι B) → ℝ → ℂ := fun p u ↦
    Complex.exp (↑(-(p.2.1 * (p.1 * u))) * Complex.I) * H (p.1 * u, p.2.2)
  have heq : (fun p : ℝ × ℝ × BoundedPerturbSpace ι B ↦
      truncatedProjFourierInv r t μ p.1 p.2.1 p.2.2) =
      fun p ↦ ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((p.1 : ℂ) * ∫ u : ℝ, K p u ∂μ₁)).re := by
    ext p; rw [truncatedProjFourierInv_def, angularTruncatedFourierInv_def]; congr 2
    have hmul := intervalIntegral.smul_integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
      (f := fun ξ : ℝ ↦ Complex.exp (-(↑p.2.1 * ↑ξ * Complex.I)) * H (ξ, p.2.2)) p.1
    rw [mul_neg, mul_one, Complex.real_smul,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmul
    rw [← hmul]; congr 1
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [K]; congr 2; push_cast; ring)
  rw [heq]
  refine Complex.continuous_re.comp <| continuous_const.mul <|
    (Complex.continuous_ofReal.comp continuous_fst).mul <|
      MeasureTheory.continuous_of_dominated (bound := fun _ ↦ μ.real Set.univ)
        (fun p ↦ ?_) (fun p ↦ .of_forall fun u ↦ ?_) (integrable_const (μ.real Set.univ))
        (.of_forall fun u ↦ ?_)
  · exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
      (hH_cont.comp ((continuous_const.mul continuous_id).prodMk
        continuous_const))).aestronglyMeasurable
  · dsimp only [K, H]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (norm_charFun_le _).trans_eq ?_
    have hg := measurable_randomCodingMap_of_bdd (t := t) hr0 hr1 (abs_coeBoundedPerturb_le p.2.2)
    rw [Measure.real, Measure.real, randomProjMeasure_def,
      Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ]
  · have hp1 : Continuous (fun p : ℝ × ℝ × BoundedPerturbSpace ι B ↦ p.1) := continuous_fst
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_fst.comp continuous_snd).mul (hp1.mul continuous_const)).neg).mul
        continuous_const)).mul
      (hH_cont.comp ((hp1.mul continuous_const).prodMk (continuous_snd.comp continuous_snd)))

/-- Continuity of `R ↦ truncatedProjFourierInv r t μ R x Θ` on $\mathbb{R}$ for fixed $(x, \Theta)$.
-/
theorem continuous_truncatedProjFourierInv_left [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (t : ι → ℝ) (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (x : ℝ)
    (Θ : BoundedPerturbSpace ι B) :
    Continuous (fun R : ℝ ↦ truncatedProjFourierInv r t μ R x Θ) :=
  (continuous_truncatedProjFourierInv t μ hr0 hr1).comp
    (continuous_id.prodMk (continuous_const (y := (x, Θ))))

/-- Continuity of `(x, Θ) ↦ truncatedProjFourierInv r t μ R x Θ` for fixed `R : ℝ`. -/
theorem continuous_truncatedProjFourierInv_right [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (t : ι → ℝ) (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (R : ℝ) :
    Continuous (fun q : ℝ × BoundedPerturbSpace ι B ↦
      truncatedProjFourierInv r t μ R q.1 q.2) :=
  (continuous_truncatedProjFourierInv t μ hr0 hr1).comp (continuous_const.prodMk continuous_id)

/-- The Borel time-space Carleson convergence set $T \subseteq I \times \mathbb{T}$ consisting of
pairs $(x, \underline{\Theta})$ with $x \in I$ at which `Dynamics.smoothedBallDensity` (as
$\delta \to 0^+$) and `Dynamics.truncatedProjFourierInv` (as $R \to \infty$) share a common real
limit. -/
def carlesonDensitySet [Fintype ι] [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    (B : ℝ) : Set (ℝ × BoundedPerturbSpace ι B) :=
  {p | p.1 ∈ randomSupportInterval r t B ∧
    ∃ L : ℝ, Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ p.1 p.2) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun R : ℝ ↦ truncatedProjFourierInv r t μ R p.1 p.2) atTop (𝓝 L)}

lemma carlesonDensitySet_def [Fintype ι] [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) (B : ℝ) :
    carlesonDensitySet r t μ B =
      {p | p.1 ∈ randomSupportInterval r t B ∧
        ∃ L : ℝ, Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ p.1 p.2) (𝓝[>] 0) (𝓝 L) ∧
          Tendsto (fun R : ℝ ↦ truncatedProjFourierInv r t μ R p.1 p.2) atTop (𝓝 L)} := by rfl

@[grind =]
lemma mem_carlesonDensitySet_iff [Fintype ι] [MeasurableSpace ι] {r t : ι → ℝ}
    {μ : Measure (ℕ → ι)} {B : ℝ} {p : ℝ × BoundedPerturbSpace ι B} :
    p ∈ carlesonDensitySet r t μ B ↔
      p.1 ∈ randomSupportInterval r t B ∧
        ∃ L : ℝ, Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ p.1 p.2) (𝓝[>] 0) (𝓝 L) ∧
          Tendsto (fun R : ℝ ↦ truncatedProjFourierInv r t μ R p.1 p.2) atTop (𝓝 L) := by rfl

/-- At $(x, \underline{\Theta}) \in \mathrm{carlesonDensitySet}$,
$Z_\delta(x, \underline{\Theta}) \to \vartheta_{\underline{\Theta}}(x)$ as $\delta \to 0^+$. -/
theorem tendsto_smoothedBallDensity_of_mem_carlesonDensitySet [Fintype ι] [MeasurableSpace ι]
    {r t : ι → ℝ} {μ : Measure (ℕ → ι)} {B x : ℝ} {Θ : BoundedPerturbSpace ι B}
    (hp : (x, Θ) ∈ carlesonDensitySet r t μ B) :
    Tendsto (fun δ : ℝ ↦ smoothedBallDensity r t μ δ x Θ) (𝓝[>] 0)
      (𝓝 (randomDensity r t μ Θ x)) := by
  obtain ⟨_, L, hZ, _⟩ := hp; rwa [randomDensity_eq_of_tendsto hZ]

/-- At $(x, \underline{\Theta}) \in \mathrm{carlesonDensitySet}$,
$f(R, x, \underline{\Theta}) \to \vartheta_{\underline{\Theta}}(x)$ as $R \to \infty$. -/
theorem tendsto_truncatedProjFourierInv_of_mem_carlesonDensitySet [Fintype ι] [MeasurableSpace ι]
    {r t : ι → ℝ} {μ : Measure (ℕ → ι)} {B x : ℝ} {Θ : BoundedPerturbSpace ι B}
    (hp : (x, Θ) ∈ carlesonDensitySet r t μ B) :
    Tendsto (fun R : ℝ ↦ truncatedProjFourierInv r t μ R x Θ) atTop
      (𝓝 (randomDensity r t μ Θ x)) := by
  obtain ⟨_, L, hZ, hf⟩ := hp; rwa [randomDensity_eq_of_tendsto hZ]

/-- Sequential (`n : ℕ`) convergence $f(n, x, \underline{\Theta}) \to
\vartheta_{\underline{\Theta}}(x)$ on `Dynamics.carlesonDensitySet`. -/
theorem tendsto_truncatedProjFourierInv_nat_of_mem_carlesonDensitySet [Fintype ι]
    [MeasurableSpace ι] {r t : ι → ℝ} {μ : Measure (ℕ → ι)} {B x : ℝ}
    {Θ : BoundedPerturbSpace ι B} (hp : (x, Θ) ∈ carlesonDensitySet r t μ B) :
    Tendsto (fun n : ℕ ↦ truncatedProjFourierInv r t μ (n : ℝ) x Θ) atTop
      (𝓝 (randomDensity r t μ Θ x)) :=
  (tendsto_truncatedProjFourierInv_of_mem_carlesonDensitySet hp).comp tendsto_natCast_atTop_atTop

private lemma exists_tendsto_atTop_iff_rat_cauchy {f : ℝ → ℝ} (hf : Continuous f) :
    (∃ L : ℝ, Tendsto f atTop (𝓝 L)) ↔
      ∀ N : ℕ, ∃ m : ℕ, ∀ q₁ : ℚ, (m : ℝ) < (q₁ : ℝ) →
        ∀ q₂ : ℚ, (m : ℝ) < (q₂ : ℝ) → |f q₁ - f q₂| < ((N : ℝ) + 1)⁻¹ := by
  refine exists_tendsto_iff_rat_cauchy_on_open (s := fun m : ℕ ↦ Set.Ioi (m : ℝ))
    (fun _ ↦ isOpen_Ioi) (fun m ↦ Ioi_mem_atTop (m : ℝ)) (fun U hU ↦ ?_) hf.continuousOn
  obtain ⟨R₀, hR₀⟩ := mem_atTop_sets.mp hU
  obtain ⟨m, hm⟩ := exists_nat_ge R₀
  exact ⟨m, fun u hu ↦ hR₀ u (hm.trans (Set.mem_Ioi.mp hu).le)⟩

private lemma exists_common_limit_iff_rat_cauchy {Z f : ℝ → ℝ}
    (hZ : ContinuousOn Z (Set.Ioo 0 1)) (hf : Continuous f) :
    (∃ L : ℝ, Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 L) ∧ Tendsto f atTop (𝓝 L)) ↔
      (∀ N : ℕ, ∃ m : ℕ, ∀ q₁ : ℚ, (m : ℝ) < (q₁ : ℝ) →
        ∀ q₂ : ℚ, (m : ℝ) < (q₂ : ℝ) → |f q₁ - f q₂| < ((N : ℝ) + 1)⁻¹) ∧
      (∀ N : ℕ, ∃ m : ℕ, ∀ q₁ : ℚ, 0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < ((m : ℝ) + 2)⁻¹ →
        ∀ q₂ : ℚ, 0 < (q₂ : ℝ) ∧ (q₂ : ℝ) < ((m : ℝ) + 2)⁻¹ →
          |Z q₁ - Z q₂| < ((N : ℝ) + 1)⁻¹) ∧
      (∀ N : ℕ, ∃ m : ℕ, ∀ q₁ : ℚ, 0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < ((m : ℝ) + 2)⁻¹ →
        ∀ q₂ : ℚ, (m : ℝ) < (q₂ : ℝ) → |Z q₁ - f q₂| < ((N : ℝ) + 1)⁻¹) := by
  constructor
  · rintro ⟨L, hZL, hfL⟩
    refine ⟨(exists_tendsto_atTop_iff_rat_cauchy hf).mp ⟨L, hfL⟩,
      (exists_tendsto_nhdsGT_zero_iff_rat_cauchy hZ).mp ⟨L, hZL⟩, fun N ↦ ?_⟩
    set ε : ℝ := ((N : ℝ) + 1)⁻¹ / 2
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hZL ε (by positivity)
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hfL ε (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_ge (max δ₀⁻¹ R₀)
    have hrm_lt : ((m : ℝ) + 2)⁻¹ < δ₀ :=
      inv_lt_of_inv_lt₀ hδ₀_pos (((le_max_left δ₀⁻¹ R₀).trans hm).trans_lt (by linarith))
    refine ⟨m, fun q₁ hq₁ q₂ hq₂m ↦ ?_⟩
    have h1 : dist (Z q₁) L < ε := hδ₀ hq₁.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq₁.1]; exact hq₁.2.trans hrm_lt)
    have h2 : dist (f q₂) L < ε := hR₀ q₂ (((le_max_right δ₀⁻¹ R₀).trans hm).trans hq₂m.le)
    rw [← Real.dist_eq]
    exact (dist_triangle_right (Z q₁) (f q₂) L).trans_lt
      ((add_lt_add h1 h2).trans_eq (by dsimp [ε]; ring))
  · rintro ⟨hT₁, hT₂, hT₃⟩
    obtain ⟨Lf, hLf⟩ := (exists_tendsto_atTop_iff_rat_cauchy hf).mpr hT₁
    obtain ⟨LZ, hLZ⟩ := (exists_tendsto_nhdsGT_zero_iff_rat_cauchy hZ).mpr hT₂
    have heq : LZ = Lf := eq_of_forall_dist_le fun ε hε ↦ by
      obtain ⟨N, hN_lt⟩ := exists_nat_inv_succ_lt (by positivity : 0 < ε / 3)
      obtain ⟨m, hm⟩ := hT₃ N
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hLZ (ε / 3) (by positivity)
      obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hLf (ε / 3) (by positivity)
      obtain ⟨q₁, hq₁0, hq₁_hi⟩ :=
        exists_rat_btwn (lt_min (by positivity : (0 : ℝ) < ((m : ℝ) + 2)⁻¹) hδ₀_pos)
      obtain ⟨q₂, hq₂⟩ := exists_rat_gt (max (m : ℝ) R₀)
      have hq₁_pos : 0 < (q₁ : ℝ) := by simpa using hq₁0
      have hd1 : dist LZ (Z q₁) < ε / 3 := by
        rw [dist_comm]; exact hδ₀ hq₁_pos (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hq₁_pos]; exact hq₁_hi.trans_le (min_le_right _ _))
      have hd2 : dist (Z q₁) (f q₂) < ε / 3 := by
        rw [Real.dist_eq]
        exact (hm q₁ ⟨hq₁_pos, hq₁_hi.trans_le (min_le_left _ _)⟩
          q₂ ((le_max_left (m : ℝ) R₀).trans_lt hq₂)).trans hN_lt
      exact (dist_triangle4 LZ (Z q₁) (f q₂) Lf).trans
        ((add_lt_add (add_lt_add hd1 hd2)
          (hR₀ q₂ ((le_max_right (m : ℝ) R₀).trans hq₂.le))).trans_eq (by ring)).le
    exact ⟨LZ, hLZ, heq ▸ hLf⟩

/-- **Joint Borel measurability of `Dynamics.carlesonDensitySet`** (`T = (I × 𝕋) ∩ T₁ ∩ T₂ ∩ T₃`).
-/
theorem measurableSet_carlesonDensitySet [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    MeasurableSet (carlesonDensitySet r t μ B) := by
  let T₁ : Set (ℝ × BoundedPerturbSpace ι B) :=
    ⋂ N : ℕ, ⋃ m : ℕ, ⋂ (q₁ : ℚ) (_ : (m : ℝ) < (q₁ : ℝ)) (q₂ : ℚ) (_ : (m : ℝ) < (q₂ : ℝ)),
      {p | |truncatedProjFourierInv r t μ q₁ p.1 p.2 -
        truncatedProjFourierInv r t μ q₂ p.1 p.2| < ((N : ℝ) + 1)⁻¹}
  let T₂ : Set (ℝ × BoundedPerturbSpace ι B) :=
    ⋂ N : ℕ, ⋃ m : ℕ, ⋂ (q₁ : ℚ) (_ : 0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < ((m : ℝ) + 2)⁻¹)
      (q₂ : ℚ) (_ : 0 < (q₂ : ℝ) ∧ (q₂ : ℝ) < ((m : ℝ) + 2)⁻¹),
      {p | |smoothedBallDensity r t μ q₁ p.1 p.2 -
        smoothedBallDensity r t μ q₂ p.1 p.2| < ((N : ℝ) + 1)⁻¹}
  let T₃ : Set (ℝ × BoundedPerturbSpace ι B) :=
    ⋂ N : ℕ, ⋃ m : ℕ, ⋂ (q₁ : ℚ) (_ : 0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < ((m : ℝ) + 2)⁻¹)
      (q₂ : ℚ) (_ : (m : ℝ) < (q₂ : ℝ)),
      {p | |smoothedBallDensity r t μ q₁ p.1 p.2 -
        truncatedProjFourierInv r t μ q₂ p.1 p.2| < ((N : ℝ) + 1)⁻¹}
  have heq : carlesonDensitySet r t μ B =
      (Prod.fst ⁻¹' randomSupportInterval r t B) ∩ (T₁ ∩ (T₂ ∩ T₃)) := by
    ext p
    simp only [carlesonDensitySet_def, T₁, T₂, T₃, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ exists_common_limit_iff_rat_cauchy
      (continuousOn_smoothedBallDensity_left t μ hr0 hr1 p.1 p.2)
      (continuous_truncatedProjFourierInv_left t μ hr0 hr1 p.1 p.2)
  have hT₁ : MeasurableSet T₁ := MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun q₂ ↦ MeasurableSet.iInter fun _ ↦
        (isOpen_lt (((continuous_truncatedProjFourierInv_right t μ hr0 hr1 q₁).sub
          (continuous_truncatedProjFourierInv_right t μ hr0 hr1 q₂)).abs)
          continuous_const).measurableSet
  have hT₂ : MeasurableSet T₂ := MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun q₂ ↦ MeasurableSet.iInter fun _ ↦
        (isOpen_lt (((continuous_smoothedBallDensity t μ hr0 hr1 q₁).sub
          (continuous_smoothedBallDensity t μ hr0 hr1 q₂)).abs) continuous_const).measurableSet
  have hT₃ : MeasurableSet T₃ := MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun q₂ ↦ MeasurableSet.iInter fun _ ↦
        (isOpen_lt (((continuous_smoothedBallDensity t μ hr0 hr1 q₁).sub
          (continuous_truncatedProjFourierInv_right t μ hr0 hr1 q₂)).abs)
          continuous_const).measurableSet
  rw [heq]
  exact (measurable_fst (isCompact_randomSupportInterval r t B).isClosed.measurableSet).inter
    (hT₁.inter (hT₂.inter hT₃))

/-- Every spatial fiber $T_x = \{\underline{\Theta} \mid (x, \underline{\Theta}) \in T\}$ is Borel
measurable in $\mathbb{T}$. -/
theorem measurableSet_carlesonDensitySet_slice [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (x : ℝ) :
    MeasurableSet {Θ : BoundedPerturbSpace ι B | (x, Θ) ∈ carlesonDensitySet r t μ B} :=
  measurable_prodMk_left (measurableSet_carlesonDensitySet (t := t) μ hr0 hr1)

/-- `Dynamics.boundedTreeMeasure` is unconditionally a finite measure. -/
instance isFiniteMeasure_boundedTreeMeasure (ι : Type*) {B : ℝ} (θLaw : Measure ℝ) :
    IsFiniteMeasure (boundedTreeMeasure (B := B) ι θLaw) := by
  classical
  rw [boundedTreeMeasure_def, Measure.infinitePi]
  split_ifs with h
  · have hprob : IsProbabilityMeasure
        (Measure.infinitePi fun _ : Word ι ↦ θLaw.comap (Subtype.val : Set.Icc (-B) B → ℝ)) :=
      inferInstance
    rw [Measure.infinitePi, dite_eq_left h] at hprob; infer_instance
  · infer_instance

/-- The good spatial subset $\mathcal{T} \subseteq I$ of points $x \in I$ whose fiber $T_x$ has
full `Dynamics.boundedTreeMeasure` mass $1$. -/
noncomputable def carlesonGoodPoints [Fintype ι] [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) (B : ℝ) (θLaw : Measure ℝ) : Set ℝ :=
  {x ∈ randomSupportInterval r t B |
    boundedTreeMeasure (B := B) ι θLaw {Θ | (x, Θ) ∈ carlesonDensitySet r t μ B} = 1}

lemma carlesonGoodPoints_def [Fintype ι] [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) (B : ℝ) (θLaw : Measure ℝ) :
    carlesonGoodPoints r t μ B θLaw =
      {x ∈ randomSupportInterval r t B |
        boundedTreeMeasure (B := B) ι θLaw {Θ | (x, Θ) ∈ carlesonDensitySet r t μ B} = 1} := by rfl

@[grind =]
lemma mem_carlesonGoodPoints_iff [Fintype ι] [MeasurableSpace ι] {r t : ι → ℝ}
    {μ : Measure (ℕ → ι)} {B : ℝ} {θLaw : Measure ℝ} {x : ℝ} :
    x ∈ carlesonGoodPoints r t μ B θLaw ↔
      x ∈ randomSupportInterval r t B ∧
        boundedTreeMeasure (B := B) ι θLaw {Θ | (x, Θ) ∈ carlesonDensitySet r t μ B} = 1 := by rfl

/-- `Dynamics.carlesonGoodPoints` is contained in `Dynamics.randomSupportInterval`. -/
theorem carlesonGoodPoints_subset_randomSupportInterval [Fintype ι] [MeasurableSpace ι]
    (r t : ι → ℝ) (μ : Measure (ℕ → ι)) (B : ℝ) (θLaw : Measure ℝ) :
    carlesonGoodPoints r t μ B θLaw ⊆ randomSupportInterval r t B := fun _ hx ↦ hx.1

/-- `Dynamics.carlesonGoodPoints` is a bounded subset of $\mathbb{R}$. -/
theorem isBounded_carlesonGoodPoints [Fintype ι] [MeasurableSpace ι] (r t : ι → ℝ)
    (μ : Measure (ℕ → ι)) (B : ℝ) (θLaw : Measure ℝ) :
    Bornology.IsBounded (carlesonGoodPoints r t μ B θLaw) :=
  (isCompact_randomSupportInterval r t B).isBounded.subset
    (carlesonGoodPoints_subset_randomSupportInterval r t μ B θLaw)

/-- Borel measurability of `Dynamics.carlesonGoodPoints` in $\mathbb{R}$. -/
theorem measurableSet_carlesonGoodPoints [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    (B : ℝ) (θLaw : Measure ℝ) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    MeasurableSet (carlesonGoodPoints r t μ B θLaw) :=
  (isCompact_randomSupportInterval r t B).isClosed.measurableSet.inter
    (measurable_measure_prodMk_left (measurableSet_carlesonDensitySet (t := t) μ hr0 hr1)
      (measurableSet_singleton (1 : ℝ≥0∞)))

/-- At every `x ∈ carlesonGoodPoints r t μ B θLaw`, the fiber
`{Θ | (x, Θ) ∈ carlesonDensitySet r t μ B}` is Borel measurable and has full mass `1`. -/
theorem boundedTreeMeasure_slice_of_mem_carlesonGoodPoints [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} {μ : Measure (ℕ → ι)} [IsFiniteMeasure μ]
    {B x : ℝ} {θLaw : Measure ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hx : x ∈ carlesonGoodPoints r t μ B θLaw) :
    MeasurableSet {Θ : BoundedPerturbSpace ι B | (x, Θ) ∈ carlesonDensitySet r t μ B} ∧
      boundedTreeMeasure (B := B) ι θLaw {Θ | (x, Θ) ∈ carlesonDensitySet r t μ B} = 1 :=
  ⟨measurableSet_carlesonDensitySet_slice (t := t) μ hr0 hr1 x, hx.2⟩

/-- At every $x \in \mathcal{T}$, for `boundedTreeMeasure`-almost every $\underline{\Theta}$,
$f(n, x, \underline{\Theta}) \to \vartheta_{\underline{\Theta}}(x)$ as $n \to \infty$. -/
theorem ae_tendsto_truncatedProjFourierInv_nat_of_mem_carlesonGoodPoints [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r t : ι → ℝ} {μ : Measure (ℕ → ι)}
    [IsFiniteMeasure μ] {B x : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hx : x ∈ carlesonGoodPoints r t μ B θLaw) :
    ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      Tendsto (fun n : ℕ ↦ truncatedProjFourierInv r t μ (n : ℝ) x Θ) atTop
        (𝓝 (randomDensity r t μ Θ x)) := by
  have hP_prob : IsProbabilityMeasure (boundedTreeMeasure (B := B) ι θLaw) :=
    isProbabilityMeasure_boundedTreeMeasure ι hsupp
  filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff
    (measurableSet_carlesonDensitySet_slice (t := t) μ hr0 hr1 x)).mpr hx.2)] with Θ hΘ
  exact tendsto_truncatedProjFourierInv_nat_of_mem_carlesonDensitySet hΘ

/-- **Full product measure of `Dynamics.carlesonDensitySet`** under almost-sure $L^2(\mathbb{R})$
absolute continuity: $(\mathrm{Leb}|_I \otimes \mathbb{P})(T^{\mathrm{c}}) = 0$. -/
theorem measure_compl_carlesonDensitySet_eq_zero [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} {θLaw : Measure ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hL2 : ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      randomProjMeasure r t μ (coeBoundedPerturb Θ) ≪ volume ∧
        MemLp (fun x : ℝ ↦
          ((randomProjMeasure r t μ (coeBoundedPerturb Θ)).rnDeriv volume x).toReal) 2 volume) :
    ((volume.restrict (randomSupportInterval r t B)).prod
      (boundedTreeMeasure (B := B) ι θLaw)) (carlesonDensitySet r t μ B)ᶜ = 0 := by
  let μI : Measure ℝ := volume.restrict (randomSupportInterval r t B)
  rw [Measure.prod_apply_symm (measurableSet_carlesonDensitySet (t := t) μ hr0 hr1).compl]
  have hae_zero : ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      μI ((fun x : ℝ ↦ (x, Θ)) ⁻¹' (carlesonDensitySet r t μ B)ᶜ) = 0 := by
    filter_upwards [hL2] with Θ ⟨hac, hrn⟩
    have hae_mem : ∀ᵐ x : ℝ ∂μI, (x, Θ) ∈ carlesonDensitySet r t μ B := by
      filter_upwards [
        self_mem_ae_restrict (isCompact_randomSupportInterval r t B).isClosed.measurableSet,
        ae_restrict_of_ae (ae_tendsto_measure_ball_div_two_mul_rnDeriv
          (randomProjMeasure r t μ (coeBoundedPerturb Θ))),
        ae_restrict_of_ae (ae_tendsto_angularTruncatedFourierInv_re_charFun_rnDeriv hac hrn)]
        with x hxI hxb hxc
      exact ⟨hxI, _, tendsto_smoothedBallDensity_of_tendsto_ball_div r t μ hxb, hxc⟩
    exact ae_iff.mp hae_mem
  simpa using lintegral_congr_ae hae_zero

/-- **Full spatial Lebesgue measure of `Dynamics.carlesonGoodPoints` inside
`Dynamics.randomSupportInterval`**: `volume (I \ 𝒯) = 0`. -/
theorem volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι))
    [IsFiniteMeasure μ] {B : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hL2 : ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      randomProjMeasure r t μ (coeBoundedPerturb Θ) ≪ volume ∧
        MemLp (fun x : ℝ ↦
          ((randomProjMeasure r t μ (coeBoundedPerturb Θ)).rnDeriv volume x).toReal) 2 volume) :
    volume (randomSupportInterval r t B \ carlesonGoodPoints r t μ B θLaw) = 0 := by
  have hP_prob : IsProbabilityMeasure (boundedTreeMeasure (B := B) ι θLaw) :=
    isProbabilityMeasure_boundedTreeMeasure ι hsupp
  let μI : Measure ℝ := volume.restrict (randomSupportInterval r t B)
  have hprod0 := measure_compl_carlesonDensitySet_eq_zero (t := t) μ hr0 hr1 hL2
  rw [Measure.prod_apply (measurableSet_carlesonDensitySet (t := t) μ hr0 hr1).compl,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left
      (measurableSet_carlesonDensitySet (t := t) μ hr0 hr1).compl)] at hprod0
  have hae_good : ∀ᵐ x : ℝ ∂μI, x ∈ carlesonGoodPoints r t μ B θLaw := by
    filter_upwards [
      self_mem_ae_restrict (isCompact_randomSupportInterval r t B).isClosed.measurableSet,
      hprod0] with x hxI hx0
    exact ⟨hxI, (prob_compl_eq_zero_iff
      (measurableSet_carlesonDensitySet_slice (t := t) μ hr0 hr1 x)).mp hx0⟩
  have hzero : μI (carlesonGoodPoints r t μ B θLaw)ᶜ = 0 := ae_iff.mp hae_good
  rw [Measure.restrict_apply
    (measurableSet_carlesonGoodPoints (t := t) μ B θLaw hr0 hr1).compl] at hzero
  simpa only [Set.sdiff_eq, Set.inter_comm] using hzero

/-- Under almost-sure $L^2$ absolute continuity, $\overline{\mathcal{T}} = I$. -/
theorem closure_carlesonGoodPoints_eq_randomSupportInterval [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hL2 : ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      randomProjMeasure r t μ (coeBoundedPerturb Θ) ≪ volume ∧
        MemLp (fun x : ℝ ↦
          ((randomProjMeasure r t μ (coeBoundedPerturb Θ)).rnDeriv volume x).toReal) 2 volume) :
    closure (carlesonGoodPoints r t μ B θLaw) = randomSupportInterval r t B := by
  refine Subset.antisymm
    ((isCompact_randomSupportInterval r t B).isClosed.closure_subset_iff.mpr
      (carlesonGoodPoints_subset_randomSupportInterval r t μ B θLaw))
    fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hdiff0 := volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero μ hsupp hr0 hr1 hL2
  rw [randomSupportInterval_def] at hx hdiff0
  set a : ℝ := -(randomSupportRadius r t B + 1); set b : ℝ := randomSupportRadius r t B + 1
  have hab : a < b := by dsimp [a, b]; linarith [randomSupportRadius_nonneg t B hr1]
  set u : ℝ := max a (x - ε / 2); set v : ℝ := min b (x + ε / 2)
  have huv : u < v :=
    max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  have hpos : 0 < (volume : Measure ℝ) (Set.Ioo u v) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  have hne : (Set.Ioo u v ∩ carlesonGoodPoints r t μ B θLaw).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Ioo u v ⊆ Set.Icc a b \ carlesonGoodPoints r t μ B θLaw := fun y hy ↦
      ⟨⟨(le_max_left a _).trans hy.1.le, hy.2.le.trans (min_le_left b _)⟩,
        fun hyG ↦ Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hy, hyG⟩⟩
    exact hpos.ne' (measure_mono_null hsub hdiff0)
  obtain ⟨y, hy_uv, hy_G⟩ := hne
  refine ⟨y, hy_G, ?_⟩; rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [(le_max_right a (x - ε / 2)).trans_lt hy_uv.1],
    by linarith [hy_uv.2.trans_le (min_le_right b (x + ε / 2))]⟩

/-- Under almost-sure $L^2$ absolute continuity, `Dynamics.carlesonGoodPoints` is nonempty. -/
theorem nonempty_carlesonGoodPoints [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] {B : ℝ} {θLaw : Measure ℝ}
    [IsProbabilityMeasure θLaw] (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hL2 : ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      randomProjMeasure r t μ (coeBoundedPerturb Θ) ≪ volume ∧
        MemLp (fun x : ℝ ↦
          ((randomProjMeasure r t μ (coeBoundedPerturb Θ)).rnDeriv volume x).toReal) 2 volume) :
    (carlesonGoodPoints r t μ B θLaw).Nonempty := by
  rw [← closure_nonempty_iff,
    closure_carlesonGoodPoints_eq_randomSupportInterval μ hsupp hr0 hr1 hL2]
  exact nonempty_randomSupportInterval t B hr1

/-- **Kolmogorov Hölder modification of `Dynamics.randomDensity` on
`Dynamics.carlesonGoodPoints`** from an $L^p$ increment bound of exponent $\alpha > 1$. -/
theorem exists_holderModification_randomDensity [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {p C α : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hα : 1 < α)
    (hint : ∀ a b : carlesonGoodPoints r t μ B θLaw,
      Integrable (fun Θ ↦ |randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ p)
        (boundedTreeMeasure (B := B) ι θLaw))
    (hbound : ∀ a b : carlesonGoodPoints r t μ B θLaw,
      ∫ Θ, |randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ p
        ∂(boundedTreeMeasure (B := B) ι θLaw) ≤ C * |(a : ℝ) - (b : ℝ)| ^ α) :
    ∃ g : carlesonGoodPoints r t μ B θLaw → BoundedPerturbSpace ι B → ℝ,
      (∀ x : carlesonGoodPoints r t μ B θLaw, Measurable (g x)) ∧
      (∀ x : carlesonGoodPoints r t μ B θLaw,
        boundedTreeMeasure (B := B) ι θLaw {Θ | randomDensity r t μ Θ x = g x Θ} = 1) ∧
      MeasurableSet {Θ : BoundedPerturbSpace ι B |
        ∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < (α - 1) / p →
          ∃ K : ℝ≥0, HolderWith K γ (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ)} ∧
      boundedTreeMeasure (B := B) ι θLaw {Θ : BoundedPerturbSpace ι B |
        ∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < (α - 1) / p →
          ∃ K : ℝ≥0, HolderWith K γ (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ)} = 1 ∧
      ∀ (Θ : BoundedPerturbSpace ι B) (γ : ℝ≥0), (γ : ℝ) < (α - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun x : carlesonGoodPoints r t μ B θLaw ↦ g x Θ) := by
  have hP_prob : IsProbabilityMeasure (boundedTreeMeasure (B := B) ι θLaw) :=
    isProbabilityMeasure_boundedTreeMeasure ι hsupp
  exact ProbabilityTheory.exists_holderModification_of_isBounded_integral
    (isBounded_carlesonGoodPoints r t μ B θLaw)
    (fun x ↦ measurable_randomDensity_left (t := t) μ hr0 hr1 x.1) hp hC hα hint hbound

/-- **Kolmogorov Hölder modification of `Dynamics.randomDensity` extended across
`Dynamics.randomSupportInterval`** under almost-sure $L^2$ absolute continuity. -/
theorem exists_holderModification_randomDensity_closure [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hL2 : ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      randomProjMeasure r t μ (coeBoundedPerturb Θ) ≪ volume ∧
        MemLp (fun x : ℝ ↦
          ((randomProjMeasure r t μ (coeBoundedPerturb Θ)).rnDeriv volume x).toReal) 2 volume)
    {p C α : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hα : 1 < α)
    (hint : ∀ a b : carlesonGoodPoints r t μ B θLaw,
      Integrable (fun Θ ↦ |randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ p)
        (boundedTreeMeasure (B := B) ι θLaw))
    (hbound : ∀ a b : carlesonGoodPoints r t μ B θLaw,
      ∫ Θ, |randomDensity r t μ Θ a - randomDensity r t μ Θ b| ^ p
        ∂(boundedTreeMeasure (B := B) ι θLaw) ≤ C * |(a : ℝ) - (b : ℝ)| ^ α) :
    ∃ g : randomSupportInterval r t B → BoundedPerturbSpace ι B → ℝ,
      (∀ x : randomSupportInterval r t B, Measurable (g x)) ∧
      (∀ x : carlesonGoodPoints r t μ B θLaw,
        boundedTreeMeasure (B := B) ι θLaw
          {Θ | randomDensity r t μ Θ x =
            g ⟨x.1, carlesonGoodPoints_subset_randomSupportInterval r t μ B θLaw x.2⟩ Θ} = 1) ∧
      (∀ Θ : BoundedPerturbSpace ι B,
        Continuous (fun x : randomSupportInterval r t B ↦ g x Θ)) ∧
      ∀ (Θ : BoundedPerturbSpace ι B) (γ : ℝ≥0), (γ : ℝ) < (α - 1) / p →
        ∃ K : ℝ≥0, HolderWith K γ (fun x : randomSupportInterval r t B ↦ g x Θ) := by
  have hP_prob : IsProbabilityMeasure (boundedTreeMeasure (B := B) ι θLaw) :=
    isProbabilityMeasure_boundedTreeMeasure ι hsupp
  have hcl : randomSupportInterval r t B ⊆ closure (carlesonGoodPoints r t μ B θLaw) :=
    (closure_carlesonGoodPoints_eq_randomSupportInterval (t := t) μ hsupp hr0 hr1 hL2).symm.subset
  exact ProbabilityTheory.exists_holderModification_closure_of_isBounded_integral
    (isBounded_carlesonGoodPoints r t μ B θLaw)
    (carlesonGoodPoints_subset_randomSupportInterval r t μ B θLaw) hcl
    (fun x ↦ measurable_randomDensity_left (t := t) μ hr0 hr1 x.1) hp hC hα hint hbound

end CarlesonDensitySet

end Papers.arxiv_2412_06008
