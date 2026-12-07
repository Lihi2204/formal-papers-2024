module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Li Tuobang, "Robust estimations from distribution
structures: II. Central Moments", arXiv:2403.14570v4 (2024-09-11),
https://arxiv.org/abs/2403.14570. Original paper copyright (c) 2024 Li Tuobang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2403_14570.CentralMomentKernels
public import Papers.arxiv_2403_14570.CongruentDistributions
public import Papers.arxiv_2403_14570.SpreadAndSecondMoment

/-!
# Congruence of the Second Central Moment Kernel Distribution of Location-Scale Unimodal Laws

This module formalizes Theorem 0.6 of Li Tuobang, *Robust estimations from distribution
structures: II. Central Moments* (`arXiv:2403.14570v4`, Section "Congruent Distribution", line 251):

> The second central moment kernel distribution derived from a continuous location-scale unimodal
> distribution is always $\gamma$-congruent.

Combining the affine equivariance of the central moment kernel distribution (Theorem 0.3,
`centralMomentKernelLaw_map_affine`), the positive-definiteness of the second central moment
kernel law of any unimodal distribution (Theorem 0.1,
`secondCentralMomentKernelLaw_measure_Iio_zero_of_isUnimodalPDF`), and positive-definite
location-scale congruence, we prove both $\gamma$-congruence and
$\gamma$-$U$-congruence in location `m` and in positive scale `s > 0` for every `γ ≥ 0`, and
instantiate the theorem on the exponential and Gaussian location-scale families.

## Main declarations

- `secondCentralMomentKernelLaw_map_affine`:
  `secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m) =`
  `(secondCentralMomentKernelLaw ν).map (fun z ↦ s ^ 2 * z)`.
- `isGammaCongruentAt_secondCentralMomentKernelLaw_locationScale_loc`,
  `isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_loc`:
  location invariance and resulting $\gamma$-congruence and $\gamma$-$U$-congruence in `m` at
  every `m₀ : ℝ`.
- `isGammaCongruentAt_secondCentralMomentKernelLaw_locationScale_scale`,
  `isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_scale`:
  scale $\gamma$-congruence and $\gamma$-$U$-congruence in `s` at every `s₀ > 0` for any unimodal
  base distribution and `0 ≤ γ`.
- `secondCentralMomentKernelLaw_locationScale_gammaCongruent_of_isUnimodalPDF`:
  combined location and scale $\gamma$-congruence and $\gamma$-$U$-congruence theorem (`0 ≤ γ`).
- `secondCentralMomentKernelLaw_expMeasure_locationScale_gammaCongruent`,
  `secondCentralMomentKernelLaw_gaussianReal_locationScale_gammaCongruent`:
  concrete exponential and Gaussian location-scale instantiations.

## Source correspondence

- `arXiv:2403.14570v4` (`PNAS-template-main.tex`):
  - Theorem 0.6 (line 251):
    `secondCentralMomentKernelLaw_map_affine`,
    `isGammaCongruentAt_secondCentralMomentKernelLaw_locationScale_loc`,
    `isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_loc`,
    `isGammaCongruentAt_secondCentralMomentKernelLaw_locationScale_scale`,
    `isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_scale`,
    `secondCentralMomentKernelLaw_locationScale_gammaCongruent_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_expMeasure_locationScale_gammaCongruent`,
    `secondCentralMomentKernelLaw_gaussianReal_locationScale_gammaCongruent`.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ProbabilityTheory PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_14570

section KernelLocationScaleCongruence

private lemma isProbabilityMeasure_secondCentralMomentKernelLaw (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (secondCentralMomentKernelLaw μ) := by
  rw [secondCentralMomentKernelLaw_def, ← centralMomentKernelLaw_def]
  exact isProbabilityMeasure_centralMomentKernelLaw μ 2

/-- **Location-scale transformation of the second central moment kernel distribution.** For any
Borel probability measure `ν` on `ℝ` and any `s, m : ℝ`, pushing `ν` forward along
`x ↦ s * x + m` pushes `secondCentralMomentKernelLaw ν` forward along `z ↦ s ^ 2 * z`. -/
theorem secondCentralMomentKernelLaw_map_affine (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (s m : ℝ) :
    secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m) =
      (secondCentralMomentKernelLaw ν).map (fun z ↦ s ^ 2 * z) := by
  rw [secondCentralMomentKernelLaw_def, secondCentralMomentKernelLaw_def,
    ← centralMomentKernelLaw_def, ← centralMomentKernelLaw_def]
  exact centralMomentKernelLaw_map_affine ν (by decide : 1 ≤ 2) s m

/-- **Location $\gamma$-$U$-congruence of `secondCentralMomentKernelLaw` under location-scale
shifts.** Because `secondCentralMomentKernelLaw` is translation-invariant, the location family
`m ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s₀ * x + m)` is constant and therefore
$\gamma$-$U$-congruent at every `m₀ : ℝ` for all `γ : ℝ`. -/
theorem isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_loc (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (s₀ m₀ γ : ℝ) :
    IsGammaUCongruentAt (fun m ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s₀ * x + m))
      m₀ γ := by
  rw [isGammaUCongruentAt_iff]
  refine Or.inl fun k _ ε _ d hd ↦ ?_
  have hconst : (fun m : ℝ ↦
      quantileHLMean (secondCentralMomentKernelLaw (ν.map fun x ↦ s₀ * x + m)) k ε γ) =
      fun _ ↦
        quantileHLMean ((secondCentralMomentKernelLaw ν).map (fun z ↦ s₀ ^ 2 * z)) k ε γ := by
    ext m
    rw [secondCentralMomentKernelLaw_map_affine ν s₀ m]
  rw [hconst] at hd
  exact (hd.unique (hasDerivAt_const m₀ _)) ▸ le_rfl

/-- **Location $\gamma$-congruence of `secondCentralMomentKernelLaw` under location-scale shifts.**
For any Borel probability measure `ν` on `ℝ` and any `s₀, m₀, γ : ℝ`, the location family
`m ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s₀ * x + m)` is $\gamma$-congruent at `m₀`. -/
theorem isGammaCongruentAt_secondCentralMomentKernelLaw_locationScale_loc (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (s₀ m₀ γ : ℝ) :
    IsGammaCongruentAt (fun m ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s₀ * x + m))
      m₀ γ := by
  have _ : ∀ m : ℝ,
      IsProbabilityMeasure (secondCentralMomentKernelLaw (ν.map fun x ↦ s₀ * x + m)) :=
    fun m ↦ isProbabilityMeasure_secondCentralMomentKernelLaw (ν.map fun x ↦ s₀ * x + m)
  have hU := isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_loc ν s₀ m₀ γ
  exact hU.isGammaCongruentAt

private lemma quantile_one_scale_of_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ} (hb : 0 < b) (hne : {y : ℝ | 1 ≤ cdf μ y}.Nonempty) :
    (μ.map fun x ↦ 0 + b * x).quantile 1 = b * μ.quantile 1 := by
  rw [Measure.quantile_def, Measure.quantile_def]
  have hset : {x : ℝ | 1 ≤ cdf (μ.map fun y ↦ 0 + b * y) x} =
      (fun y ↦ b * y) '' {y : ℝ | 1 ≤ cdf μ y} := by
    ext x
    simp only [mem_ofPred_eq, TauCeti.Probability.cdf_map_affine_of_pos hb, sub_zero, mem_image]
    refine ⟨fun hx ↦ ⟨x / b, hx, mul_div_cancel₀ x hb.ne'⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa [hb.ne'] using hy
  rw [hset]
  obtain ⟨m₀, hm₀⟩ := Measure.bddBelow_setOf_le_cdf μ zero_lt_one
  have hbdd : BddBelow ((fun y ↦ b * y) '' {y : ℝ | 1 ≤ cdf μ y}) := by
    refine ⟨b * m₀, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (hm₀ hy) hb.le
  refine le_antisymm ?_ ?_
  · have hle : ∀ y ∈ {y : ℝ | 1 ≤ cdf μ y},
        sInf ((fun z ↦ b * z) '' {z : ℝ | 1 ≤ cdf μ z}) ≤ b * y :=
      fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩
    have hle' : sInf ((fun z ↦ b * z) '' {z : ℝ | 1 ≤ cdf μ z}) / b ≤
        sInf {y : ℝ | 1 ≤ cdf μ y} :=
      le_csInf hne fun y hy ↦ (div_le_iff₀ hb).mpr (by linarith [hle y hy])
    exact ((div_le_iff₀ hb).mp hle').trans_eq (mul_comm _ _)
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le ⟨m₀, hm₀⟩ hy) hb.le

private lemma quantile_one_scale_of_not_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ} (hb : 0 < b) (hne : ¬ {y : ℝ | 1 ≤ cdf μ y}.Nonempty) :
    (μ.map fun x ↦ 0 + b * x).quantile 1 = 0 := by
  apply quantile_one_of_cdf_lt_one
  intro x
  rw [TauCeti.Probability.cdf_map_affine_of_pos hb, sub_zero]
  by_contra! hge
  exact hne ⟨x / b, hge⟩

/-- **Scale $\gamma$-$U$-congruence of `secondCentralMomentKernelLaw` derived from a unimodal
distribution.** For any unimodal probability density `f` with induced law `ν`, fixed location
`m : ℝ`, positive scale `0 < s₀`, and asymmetry weight `0 ≤ γ`, the scale family
`s ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)` is $\gamma$-$U$-congruent at `s₀`. -/
theorem isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_scale {f : ℝ → ℝ}
    {m_mode : ℝ} (hf : IsUnimodalPDF f m_mode) {ν : Measure ℝ}
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (m : ℝ) {s₀ γ : ℝ} (hs₀ : 0 < s₀) (hγ : 0 ≤ γ) :
    IsGammaUCongruentAt (fun s ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m))
      s₀ γ := by
  have hprob_ν : IsProbabilityMeasure ν := hν ▸ hf.isProbabilityMeasure_withDensity
  let κ : Measure ℝ := secondCentralMomentKernelLaw ν
  have hprob_κ : IsProbabilityMeasure κ := isProbabilityMeasure_secondCentralMomentKernelLaw ν
  have hκ_nonneg : κ (Set.Iio 0) = 0 :=
    secondCentralMomentKernelLaw_measure_Iio_zero_of_isUnimodalPDF hf hν
  rw [isGammaUCongruentAt_iff]
  refine Or.inl fun k hk ε hε d hd ↦ ?_
  have hprob_bar : IsProbabilityMeasure (symmKTupleMeanLaw κ k) :=
    isProbabilityMeasure_symmKTupleMeanLaw κ k
  have hbar_nonneg : (symmKTupleMeanLaw κ k) (Set.Iio 0) = 0 :=
    symmKTupleMeanLaw_measure_Iio_zero hκ_nonneg k
  have hsq_deriv : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s₀) s₀ := by
    simpa using (hasDerivAt_pow 2 s₀)
  have hmap_zero_add : ∀ s : ℝ, κ.map (fun z ↦ s ^ 2 * z) = κ.map (fun z ↦ 0 + s ^ 2 * z) := by
    intro s; congr 1; ext z; ring
  rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
  · by_cases hne : {y : ℝ | 1 ≤ cdf (symmKTupleMeanLaw κ k) y}.Nonempty
    · have hq1_nonneg : 0 ≤ (symmKTupleMeanLaw κ k).quantile 1 :=
        quantile_nonneg_of_measure_Iio_zero hbar_nonneg 1
      let c₀ : ℝ := (symmKTupleMeanLaw κ k).quantile 1 / 2
      have hc₀_nonneg : 0 ≤ c₀ := by dsimp only [c₀]; linarith
      have hev : (fun s : ℝ ↦
          quantileHLMean (secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)) k 0 γ) =ᶠ[𝓝 s₀]
          fun s ↦ c₀ * s ^ 2 := by
        filter_upwards [Ioi_mem_nhds hs₀] with s hs
        rw [secondCentralMomentKernelLaw_map_affine ν s m, hmap_zero_add s, quantileHLMean_def,
          symmKTupleMeanLaw_map_affine hk 0 (s ^ 2), quantileAverage_zero_left,
          quantile_one_scale_of_nonempty (sq_pos_of_pos hs) hne]
        dsimp only [c₀]
        ring
      have hd_model : HasDerivAt (fun s : ℝ ↦ c₀ * s ^ 2) (c₀ * (2 * s₀)) s₀ :=
        hsq_deriv.const_mul c₀
      rw [(hd.congr_of_eventuallyEq hev.symm).unique hd_model]
      exact mul_nonneg hc₀_nonneg (by linarith)
    · have hev : (fun s : ℝ ↦
          quantileHLMean (secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)) k 0 γ) =ᶠ[𝓝 s₀]
          fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hs₀] with s hs
        rw [secondCentralMomentKernelLaw_map_affine ν s m, hmap_zero_add s, quantileHLMean_def,
          symmKTupleMeanLaw_map_affine hk 0 (s ^ 2), quantileAverage_zero_left,
          quantile_one_scale_of_not_nonempty (sq_pos_of_pos hs) hne, zero_div]
      exact (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s₀ 0) ▸ le_rfl
  · rcases eq_or_lt_of_le hγ with rfl | hγ0
    · have hε_le1 : ε ≤ 1 := by simpa using hε.2
      rcases eq_or_lt_of_le hε_le1 with rfl | hε1
      · have hfun : (fun s : ℝ ↦
            quantileHLMean (secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)) k 1 0) =
            fun _ ↦ 0 := by
          ext s
          simp [quantileHLMean_def, quantileAverage_def]
        rw [hfun] at hd
        exact hd.unique (hasDerivAt_const s₀ 0) ▸ le_rfl
      · let c₁ : ℝ := quantileHLMean κ k ε 0
        have hc₁_nonneg : 0 ≤ c₁ := by
          dsimp only [c₁]
          rw [quantileHLMean_def]
          exact quantileAverage_nonneg_of_measure_Iio_zero hbar_nonneg ε 0
        have h1ε : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hev : (fun s : ℝ ↦
            quantileHLMean (secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)) k ε 0) =ᶠ[𝓝 s₀]
            fun s ↦ c₁ * s ^ 2 := by
          filter_upwards [Ioi_mem_nhds hs₀] with s hs
          rw [secondCentralMomentKernelLaw_map_affine ν s m, hmap_zero_add s, quantileHLMean_def,
            symmKTupleMeanLaw_map_affine hk 0 (s ^ 2), quantileAverage_def, zero_mul,
            Measure.quantile_of_nonpos _ le_rfl, zero_add,
            TauCeti.Probability.quantile_map_affine_pos (sq_pos_of_pos hs) h1ε.1 h1ε.2, zero_add]
          dsimp only [c₁]
          rw [quantileHLMean_def, quantileAverage_def, zero_mul,
            Measure.quantile_of_nonpos _ le_rfl, zero_add]
          ring
        have hd_model : HasDerivAt (fun s : ℝ ↦ c₁ * s ^ 2) (c₁ * (2 * s₀)) s₀ :=
          hsq_deriv.const_mul c₁
        rw [(hd.congr_of_eventuallyEq hev.symm).unique hd_model]
        exact mul_nonneg hc₁_nonneg (by linarith)
    · let c₁ : ℝ := quantileHLMean κ k ε γ
      have hc₁_nonneg : 0 ≤ c₁ := by
        dsimp only [c₁]
        rw [quantileHLMean_def]
        exact quantileAverage_nonneg_of_measure_Iio_zero hbar_nonneg ε γ
      have hev : (fun s : ℝ ↦
          quantileHLMean (secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)) k ε γ) =ᶠ[𝓝 s₀]
          fun s ↦ c₁ * s ^ 2 := by
        filter_upwards [Ioi_mem_nhds hs₀] with s hs
        rw [secondCentralMomentKernelLaw_map_affine ν s m, hmap_zero_add s,
          quantileHLMean_map_affine_pos hk (sq_pos_of_pos hs) hγ0 ⟨hε_pos, hε.2⟩, zero_add]
        dsimp only [c₁]
        ring
      have hd_model : HasDerivAt (fun s : ℝ ↦ c₁ * s ^ 2) (c₁ * (2 * s₀)) s₀ :=
        hsq_deriv.const_mul c₁
      rw [(hd.congr_of_eventuallyEq hev.symm).unique hd_model]
      exact mul_nonneg hc₁_nonneg (by linarith)

/-- **Scale $\gamma$-congruence of `secondCentralMomentKernelLaw` derived from a unimodal
distribution.** For any unimodal probability density `f` with induced law `ν`, fixed location
`m : ℝ`, positive scale `0 < s₀`, and asymmetry weight `0 ≤ γ`, the scale family
`s ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)` is $\gamma$-congruent at `s₀`. -/
theorem isGammaCongruentAt_secondCentralMomentKernelLaw_locationScale_scale {f : ℝ → ℝ}
    {m_mode : ℝ} (hf : IsUnimodalPDF f m_mode) {ν : Measure ℝ}
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (m : ℝ) {s₀ γ : ℝ} (hs₀ : 0 < s₀) (hγ : 0 ≤ γ) :
    IsGammaCongruentAt (fun s ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m))
      s₀ γ := by
  have _ : IsProbabilityMeasure ν := hν ▸ hf.isProbabilityMeasure_withDensity
  have _ : ∀ s : ℝ,
      IsProbabilityMeasure (secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)) :=
    fun s ↦ isProbabilityMeasure_secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)
  exact (isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_scale
    hf hν m hs₀ hγ).isGammaCongruentAt

/-- **Theorem 0.6 (Congruence of the Second Central Moment Kernel Distribution of a
Location-Scale Unimodal Distribution):** for any unimodal probability density `f` with induced
probability measure `ν`, any asymmetry weight `0 ≤ γ`, any positive scale `0 < s₀`, and any
location `m₀ : ℝ`, the second central moment kernel distribution
`secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m)` is both $\gamma$-congruent and
$\gamma$-$U$-congruent in location `m` at `m₀` and in scale `s` at `s₀`. -/
theorem secondCentralMomentKernelLaw_locationScale_gammaCongruent_of_isUnimodalPDF
    {f : ℝ → ℝ} {m_mode : ℝ} (hf : IsUnimodalPDF f m_mode) {ν : Measure ℝ}
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {γ s₀ : ℝ} (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (m₀ : ℝ) :
    IsGammaCongruentAt (fun m ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s₀ * x + m))
        m₀ γ ∧
      IsGammaUCongruentAt (fun m ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s₀ * x + m))
        m₀ γ ∧
      IsGammaCongruentAt (fun s ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m₀))
        s₀ γ ∧
      IsGammaUCongruentAt (fun s ↦ secondCentralMomentKernelLaw (ν.map fun x ↦ s * x + m₀))
        s₀ γ := by
  have _ : IsProbabilityMeasure ν := hν ▸ hf.isProbabilityMeasure_withDensity
  exact ⟨isGammaCongruentAt_secondCentralMomentKernelLaw_locationScale_loc ν s₀ m₀ γ,
    isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_loc ν s₀ m₀ γ,
    isGammaCongruentAt_secondCentralMomentKernelLaw_locationScale_scale hf hν m₀ hs₀ hγ,
    isGammaUCongruentAt_secondCentralMomentKernelLaw_locationScale_scale hf hν m₀ hs₀ hγ⟩

/-- **Concrete instantiation of Theorem 0.6 on the exponential location-scale family:** for
`0 ≤ γ`, `0 < s₀`, and `m₀ : ℝ`,
`secondCentralMomentKernelLaw ((expMeasure 1).map (fun x ↦ s * x + m))` is both
$\gamma$-congruent and $\gamma$-$U$-congruent in `m` at `m₀` and in `s` at `s₀`. -/
theorem secondCentralMomentKernelLaw_expMeasure_locationScale_gammaCongruent
    {γ s₀ : ℝ} (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (m₀ : ℝ) :
    IsGammaCongruentAt
        (fun m ↦ secondCentralMomentKernelLaw ((expMeasure 1).map fun x ↦ s₀ * x + m)) m₀ γ ∧
      IsGammaUCongruentAt
        (fun m ↦ secondCentralMomentKernelLaw ((expMeasure 1).map fun x ↦ s₀ * x + m)) m₀ γ ∧
      IsGammaCongruentAt
        (fun s ↦ secondCentralMomentKernelLaw ((expMeasure 1).map fun x ↦ s * x + m₀)) s₀ γ ∧
      IsGammaUCongruentAt
        (fun s ↦ secondCentralMomentKernelLaw ((expMeasure 1).map fun x ↦ s * x + m₀)) s₀ γ :=
  secondCentralMomentKernelLaw_locationScale_gammaCongruent_of_isUnimodalPDF
    (isUnimodalPDF_exponentialPDFReal (r := 1) one_pos) rfl hγ hs₀ m₀

/-- **Concrete instantiation of Theorem 0.6 on the Gaussian location-scale family:** for
`0 ≤ γ`, `0 < s₀`, and `m₀ : ℝ`,
`secondCentralMomentKernelLaw ((gaussianReal 0 1).map (fun x ↦ s * x + m))` is both
$\gamma$-congruent and $\gamma$-$U$-congruent in `m` at `m₀` and in `s` at `s₀`. -/
theorem secondCentralMomentKernelLaw_gaussianReal_locationScale_gammaCongruent
    {γ s₀ : ℝ} (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (m₀ : ℝ) :
    IsGammaCongruentAt
        (fun m ↦ secondCentralMomentKernelLaw ((gaussianReal 0 1).map fun x ↦ s₀ * x + m))
        m₀ γ ∧
      IsGammaUCongruentAt
        (fun m ↦ secondCentralMomentKernelLaw ((gaussianReal 0 1).map fun x ↦ s₀ * x + m))
        m₀ γ ∧
      IsGammaCongruentAt
        (fun s ↦ secondCentralMomentKernelLaw ((gaussianReal 0 1).map fun x ↦ s * x + m₀))
        s₀ γ ∧
      IsGammaUCongruentAt
        (fun s ↦ secondCentralMomentKernelLaw ((gaussianReal 0 1).map fun x ↦ s * x + m₀))
        s₀ γ := by
  have hμ : gaussianReal 0 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  exact secondCentralMomentKernelLaw_locationScale_gammaCongruent_of_isUnimodalPDF
    (isUnimodalPDF_gaussianPDFReal 0 (v := 1) one_pos) hμ hγ hs₀ m₀

end KernelLocationScaleCongruence

end Papers.arxiv_2403_14570
