module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2403_16328.Basic
public import Papers.arxiv_2403_16328.GaussianSmoothing
public import Papers.arxiv_2403_16328.Portmanteau
public import Papers.arxiv_2403_16328.Tightness

import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Uniform-over-Dimension Lévy Continuity Theorem

This module establishes the uniform-over-dimension Lévy continuity theorem (`\label{levy}` from
`arXiv:2403.16328`), connecting uniform-over-`ι` convergence in distribution of indexed families of
probability measures to pointwise-in-`t`, uniform-over-`ι` convergence of their characteristic
functions under standard Lean axioms.

## Main declarations

* `tendsto_sup_norm_charFun_of_tendstoUniformlyInDistribution`: on any real inner product space
  with `OpensMeasurableSpace`, uniform-over-`ι` convergence in distribution of probability measures
  implies `⨆ p, ‖charFun (μ n p) t - charFun (ν p) t‖ → 0` for every `t`.
* `tendstoUniformlyInDistribution_iff_tendsto_sup_norm_charFun_of_isTight`: equivalence of
  uniform-over-`ι` convergence in distribution and uniform-over-`ι` convergence of characteristic
  functions on `EuclideanSpace ℝ (Fin d)` under `IsTightFamilyMeasures ν`.
* `tendstoUniformlyInDistribution_iff_tendsto_sup_norm_charFun`: specialization under total
  variation relative compactness (`IsTVRelativelyCompact ν`).
* `tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun_of_isTight` and
  `tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun`: univariate `ℝ`
  specializations under uniform tightness and total variation relative compactness.

## Source correspondence

Formalizes Theorem from `arXiv:2403.16328`.

## Formalization Notes

In `arXiv:2403.16328`, the theorem box of `\label{levy}` omits the standing compactness assumption
`(A1)` (or uniform tightness of `{ν_p}`) needed to pass from convergence on compactly supported
continuous functions to convergence on all bounded continuous functions via the uniform-over-`p`
Portmanteau theorem (witnessed by `exists_counterexample_levy_without_tightness`). The forward
direction and compactly-supported step hold unconditionally, and the full equivalence holds under
both `IsTightFamilyMeasures ν` and `IsTVRelativelyCompact ν`.
-/

public section

open MeasureTheory Filter Set BoundedContinuousFunction Metric ProbabilityTheory
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

/-! ### Helper lemmas for real suprema and bounded continuous functions -/

private lemma iSup_nonneg_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  by_cases hι : Nonempty ι
  · by_cases hb : BddAbove (range f)
    · exact (hf hι.some).trans (le_ciSup hb hι.some)
    · rw [Real.iSup_of_not_bddAbove hb]
  · rw [not_nonempty_iff] at hι; simp

private lemma tendsto_iSup_zero_of_bound {ι : Type*} {f : ℕ → ι → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n p, 0 ≤ f n p) (hle : ∀ n p, f n p ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ p, f n p) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact squeeze_zero (fun n ↦ iSup_nonneg_of_nonneg (hf n)) (fun n ↦ ciSup_le (hle n)) hg

private lemma bddAbove_abs_integral_sub {ι E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ ν : ι → Measure E) [∀ p, IsProbabilityMeasure (μ p)]
    [∀ p, IsProbabilityMeasure (ν p)] (f : E →ᵇ ℝ) :
    BddAbove (range fun p : ι ↦ |∫ x, f x ∂(μ p) - ∫ x, f x ∂(ν p)|) := by
  refine ⟨2 * ‖f‖, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hle : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ], |∫ x, f x ∂ρ| ≤ ‖f‖ := fun ρ _ ↦ by
    simpa [Real.norm_eq_abs] using f.norm_integral_le_norm ρ
  exact (abs_sub _ _).trans (by linarith [hle (μ p), hle (ν p)])

private lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖
    _ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp

/-! ### Forward direction: uniform weak convergence implies uniform characteristic convergence -/

section Forward

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

private noncomputable def innerCosBCF (t : E) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ Real.cos ⟪x, t⟫)
    (Real.continuous_cos.comp (continuous_id.inner continuous_const)) 1 fun x ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one ⟪x, t⟫

private noncomputable def innerSinBCF (t : E) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ Real.sin ⟪x, t⟫)
    (Real.continuous_sin.comp (continuous_id.inner continuous_const)) 1 fun x ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one ⟪x, t⟫

private lemma charFun_re_eq_integral_innerCosBCF (ρ : Measure E) [IsProbabilityMeasure ρ] (t : E) :
    (charFun ρ t).re = ∫ x, innerCosBCF t x ∂ρ := by
  rw [charFun_eq_integral_innerProbChar]
  refine ((Complex.reCLM.integral_comp_comm ((innerProbChar t).integrable ρ)).symm).trans
    (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  exact Complex.exp_ofReal_mul_I_re ⟪x, t⟫

private lemma charFun_im_eq_integral_innerSinBCF (ρ : Measure E) [IsProbabilityMeasure ρ] (t : E) :
    (charFun ρ t).im = ∫ x, innerSinBCF t x ∂ρ := by
  rw [charFun_eq_integral_innerProbChar]
  refine ((Complex.imCLM.integral_comp_comm ((innerProbChar t).integrable ρ)).symm).trans
    (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  exact Complex.exp_ofReal_mul_I_im ⟪x, t⟫

/-- If `μ n p` converges in distribution to `ν p` uniformly over `p : ι` on a real inner product
space `E`, then for every `t : E`, `⨆ p, ‖charFun (μ n p) t - charFun (ν p) t‖` tends to `0` as
`n → ∞`. -/
theorem tendsto_sup_norm_charFun_of_tendstoUniformlyInDistribution
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (h : TendstoUniformlyInDistribution μ ν) (t : E) :
    Tendsto (fun n ↦ ⨆ p : ι, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0) := by
  rw [tendstoUniformlyInDistribution_def] at h
  refine tendsto_iSup_zero_of_bound (fun _ _ ↦ norm_nonneg _) (fun n p ↦ ?_)
    (by simpa using (h (innerCosBCF t)).add (h (innerSinBCF t)))
  have hre : (charFun (μ n p) t - charFun (ν p) t).re =
      ∫ x, innerCosBCF t x ∂(μ n p) - ∫ x, innerCosBCF t x ∂(ν p) := by
    rw [Complex.sub_re, charFun_re_eq_integral_innerCosBCF, charFun_re_eq_integral_innerCosBCF]
  have him : (charFun (μ n p) t - charFun (ν p) t).im =
      ∫ x, innerSinBCF t x ∂(μ n p) - ∫ x, innerSinBCF t x ∂(ν p) := by
    rw [Complex.sub_im, charFun_im_eq_integral_innerSinBCF, charFun_im_eq_integral_innerSinBCF]
  calc ‖charFun (μ n p) t - charFun (ν p) t‖
    _ ≤ |(charFun (μ n p) t - charFun (ν p) t).re| +
          |(charFun (μ n p) t - charFun (ν p) t).im| := complex_norm_le_abs_re_add_abs_im _
    _ = |∫ x, innerCosBCF t x ∂(μ n p) - ∫ x, innerCosBCF t x ∂(ν p)| +
          |∫ x, innerSinBCF t x ∂(μ n p) - ∫ x, innerSinBCF t x ∂(ν p)| := by rw [hre, him]
    _ ≤ (⨆ q : ι, |∫ x, innerCosBCF t x ∂(μ n q) - ∫ x, innerCosBCF t x ∂(ν q)|) +
          (⨆ q : ι, |∫ x, innerSinBCF t x ∂(μ n q) - ∫ x, innerSinBCF t x ∂(ν q)|) :=
      add_le_add (le_ciSup (bddAbove_abs_integral_sub (μ n) ν (innerCosBCF t)) p)
        (le_ciSup (bddAbove_abs_integral_sub (μ n) ν (innerSinBCF t)) p)

end Forward

/-! ### Full uniform-over-dimension Lévy continuity theorem -/

section LevyContinuityTheorem

/-- **Uniform-over-dimension Lévy continuity theorem** (under uniform tightness): for probability
measures `μ n p` and `ν p` on `EuclideanSpace ℝ (Fin d)` with `IsTightFamilyMeasures ν`, uniform
convergence in distribution over `p : ι` is equivalent to pointwise-in-`t` uniform convergence over
`p : ι` of the characteristic functions. -/
theorem tendstoUniformlyInDistribution_iff_tendsto_sup_norm_charFun_of_isTight {ι : Type*} {d : ℕ}
    {μ : ℕ → ι → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : ι → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTightFamilyMeasures ν) :
    TendstoUniformlyInDistribution μ ν ↔
      ∀ t : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n ↦ ⨆ p : ι, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0) :=
  ⟨tendsto_sup_norm_charFun_of_tendstoUniformlyInDistribution, fun hchar ↦
    tendstoUniformlyInDistribution_of_compactSupport_of_isTight hν
      fun _ hg_cont hg_supp ↦
        tendsto_compactSupport_of_tendsto_sup_norm_charFun hchar hg_cont hg_supp⟩

/-- **Uniform-over-dimension Lévy continuity theorem** (under total variation relative compactness):
for probability measures `μ n p` and `ν p` on `EuclideanSpace ℝ (Fin d)` satisfying
`IsTVRelativelyCompact ν`, uniform convergence in distribution over `p : ι` is equivalent to
pointwise-in-`t` uniform convergence over `p : ι` of the characteristic functions. -/
theorem tendstoUniformlyInDistribution_iff_tendsto_sup_norm_charFun {ι : Type*} {d : ℕ}
    {μ : ℕ → ι → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : ι → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTVRelativelyCompact ν) :
    TendstoUniformlyInDistribution μ ν ↔
      ∀ t : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n ↦ ⨆ p : ι, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0) :=
  tendstoUniformlyInDistribution_iff_tendsto_sup_norm_charFun_of_isTight hν.isTightFamilyMeasures

private noncomputable def toEuclidOne (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

private noncomputable def fromEuclidOne (y : EuclideanSpace ℝ (Fin 1)) : ℝ := y 0

private lemma continuous_toEuclidOne : Continuous toEuclidOne :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private lemma continuous_fromEuclidOne : Continuous fromEuclidOne :=
  (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).continuous

private lemma charFun_map_toEuclidOne (ρ : Measure ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    charFun (ρ.map toEuclidOne) v = charFun ρ (v 0) := by
  rw [charFun_apply, charFun_apply_real,
    integral_map continuous_toEuclidOne.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hinner : (⟪toEuclidOne x, v⟫ : ℝ) = v 0 * x := by simp [toEuclidOne, PiLp.inner_apply]
  rw [hinner, Complex.ofReal_mul]

/-- Univariate `ℝ` specialization of the uniform-over-dimension Lévy continuity theorem under
uniform tightness (`IsTightFamilyMeasures ν`). -/
theorem tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun_of_isTight {ι : Type*}
    {μ : ℕ → ι → Measure ℝ} {ν : ι → Measure ℝ}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTightFamilyMeasures ν) :
    TendstoUniformlyInDistribution μ ν ↔
      ∀ t : ℝ, Tendsto (fun n ↦ ⨆ p : ι, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0) := by
  refine ⟨tendsto_sup_norm_charFun_of_tendstoUniformlyInDistribution, fun hchar ↦ ?_⟩
  let μ' : ℕ → ι → Measure (EuclideanSpace ℝ (Fin 1)) := fun n p ↦ (μ n p).map toEuclidOne
  let ν' : ι → Measure (EuclideanSpace ℝ (Fin 1)) := fun p ↦ (ν p).map toEuclidOne
  have hν'_tight : IsTightFamilyMeasures ν' := by
    rw [isTightFamilyMeasures_def] at hν ⊢
    intro ε hε
    obtain ⟨K, hK, hKν⟩ := hν ε hε
    refine ⟨toEuclidOne '' K, hK.image continuous_toEuclidOne, fun p ↦ ?_⟩
    have hpre : toEuclidOne ⁻¹' (toEuclidOne '' K) = K :=
      Set.preimage_image_eq K fun _ _ h12 ↦ congrArg fromEuclidOne h12
    rw [map_measureReal_apply continuous_toEuclidOne.measurable
      (hK.image continuous_toEuclidOne).isClosed.measurableSet, hpre]
    exact hKν p
  have hμ'ν' : TendstoUniformlyInDistribution μ' ν' :=
    (tendstoUniformlyInDistribution_iff_tendsto_sup_norm_charFun_of_isTight hν'_tight).mpr
      fun v ↦ by simp_rw [μ', ν', charFun_map_toEuclidOne]; exact hchar (v 0)
  have hback := hμ'ν'.continuous_comp continuous_fromEuclidOne
  have hmap_μ : ∀ n p, (μ' n p).map fromEuclidOne = μ n p := fun n p ↦ by
    rw [Measure.map_map continuous_fromEuclidOne.measurable continuous_toEuclidOne.measurable]
    exact Measure.map_id
  have hmap_ν : ∀ p, (ν' p).map fromEuclidOne = ν p := fun p ↦ by
    rw [Measure.map_map continuous_fromEuclidOne.measurable continuous_toEuclidOne.measurable]
    exact Measure.map_id
  simpa only [hmap_μ, hmap_ν] using hback

/-- Univariate `ℝ` specialization of the uniform-over-dimension Lévy continuity theorem under total
variation relative compactness (`IsTVRelativelyCompact ν`). -/
theorem tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun {ι : Type*}
    {μ : ℕ → ι → Measure ℝ} {ν : ι → Measure ℝ}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTVRelativelyCompact ν) :
    TendstoUniformlyInDistribution μ ν ↔
      ∀ t : ℝ, Tendsto (fun n ↦ ⨆ p : ι, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0) :=
  tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun_of_isTight
    hν.isTightFamilyMeasures

end LevyContinuityTheorem

/-! ### Non-vacuity witnesses -/

section NonVacuity

private lemma tendsto_norm_cexp_mul_I_sub_one {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖Complex.exp (((u n : ℝ) : ℂ) * Complex.I) - 1‖) atTop (𝓝 0) := by
  have harg : Tendsto (fun n ↦ ((u n : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp hu).mul_const Complex.I
  have hsub :=
    ((Complex.continuous_exp.tendsto 0).comp harg).sub (tendsto_const_nhds (x := (1 : ℂ)))
  rw [Complex.exp_zero, sub_self] at hsub
  simpa using hsub.norm

private example :
    ∃ (μ : ℕ → ℕ → Measure ℝ) (ν : ℕ → Measure ℝ),
      (∀ n p, IsProbabilityMeasure (μ n p)) ∧ (∀ p, IsProbabilityMeasure (ν p)) ∧
      (∀ p q, p ≠ q → ν p ≠ ν q) ∧ IsTightFamilyMeasures ν ∧
      TendstoUniformlyInDistribution μ ν := by
  let a : ℕ → ℝ := fun p ↦ (1 : ℝ) / ((p : ℝ) + 1)
  let ν : ℕ → Measure ℝ := fun p ↦ Measure.dirac (a p)
  let μ : ℕ → ℕ → Measure ℝ := fun n p ↦ Measure.dirac (a p + a n)
  have hν_tight : IsTightFamilyMeasures ν := by
    rw [isTightFamilyMeasures_def]; intro ε hε
    refine ⟨Icc 0 1, isCompact_Icc, fun p ↦ ?_⟩
    have hap : a p ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p]) (by positivity)⟩
    have h1 : (ν p).real (Icc 0 1) = 1 := by
      simp [ν, Measure.real, Measure.dirac_apply' _ measurableSet_Icc, hap]
    linarith
  have hdistinct : ∀ p q, p ≠ q → ν p ≠ ν q := by
    intro p q hpq hEq
    have hval : (ν p) {a p} = (ν q) {a p} := congrArg (fun m ↦ m {a p}) hEq
    have hne : a p ≠ a q := by
      dsimp [a]; intro ha_eq
      have hp0 : (p : ℝ) + 1 ≠ 0 := by positivity
      have hq0 : (q : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp0, hq0] at ha_eq
      exact hpq (Nat.cast_injective (by linarith : (p : ℝ) = (q : ℝ)))
    simp [ν, Measure.dirac_apply' _ (measurableSet_singleton _), hne.symm] at hval
  have hchar : ∀ t : ℝ,
      Tendsto (fun n ↦ ⨆ p : ℕ, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0) := fun t ↦ by
    have hnorm_eq : ∀ n p, ‖charFun (μ n p) t - charFun (ν p) t‖ =
        ‖Complex.exp (((a n * t : ℝ) : ℂ) * Complex.I) - 1‖ := fun n p ↦ by
      simp only [μ, ν, charFun_dirac]
      have hexp : ∀ r : ℝ, (⟪r, t⟫ : ℝ) = r * t := fun r ↦ by simp [mul_comm]
      rw [hexp, hexp, show (((a p + a n) * t : ℝ) : ℂ) * Complex.I =
          ((a p * t : ℝ) : ℂ) * Complex.I + ((a n * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, show Complex.exp (((a p * t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((a n * t : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((a p * t : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((a p * t : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((a n * t : ℝ) : ℂ) * Complex.I) - 1) by ring,
        norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 : Tendsto (fun n ↦ a n * t) atTop (𝓝 0) := by
      simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const t
    exact tendsto_iSup_zero_of_bound (fun _ _ ↦ norm_nonneg _)
      (fun n p ↦ (hnorm_eq n p).le) (tendsto_norm_cexp_mul_I_sub_one h1)
  exact ⟨μ, ν, fun _ _ ↦ inferInstance, fun _ ↦ inferInstance, hdistinct, hν_tight,
    (tendstoUniformlyInDistribution_real_iff_tendsto_sup_norm_charFun_of_isTight hν_tight).mpr
      hchar⟩

private example :
    ∃ (μ : ℕ → ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
      (ν : ℕ → Measure (EuclideanSpace ℝ (Fin 2))),
      (∀ n p, IsProbabilityMeasure (μ n p)) ∧ (∀ p, IsProbabilityMeasure (ν p)) ∧
      IsTVRelativelyCompact ν ∧ TendstoUniformlyInDistribution μ ν := by
  let γ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ) / ((n : ℝ) + 1))
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ γ
  let μ : ℕ → ℕ → Measure (EuclideanSpace ℝ (Fin 2)) := fun n _ ↦ γ.map (· + v n)
  have htv : IsTVRelativelyCompact ν := isTVRelativelyCompact_const γ
  have hchar : ∀ t : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun n ↦ ⨆ p : ℕ, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0) := fun t ↦ by
    have hle : ∀ n p, ‖charFun (μ n p) t - charFun (ν p) t‖ ≤
        ‖Complex.exp ((⟪v n, t⟫ : ℂ) * Complex.I) - 1‖ := fun n p ↦ by
      dsimp [μ, ν]
      rw [charFun_map_add_const,
        show charFun γ t * Complex.exp ((⟪v n, t⟫ : ℂ) * Complex.I) - charFun γ t =
          charFun γ t * (Complex.exp ((⟪v n, t⟫ : ℂ) * Complex.I) - 1) by ring, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one t)
    have hv_tend : Tendsto (fun n ↦ ⟪v n, t⟫) atTop (𝓝 0) := by
      have heq : ∀ n, ⟪v n, t⟫ = ((1 : ℝ) / ((n : ℝ) + 1)) * (t 0 + t 1) := fun n ↦ by
        simp [v, PiLp.inner_apply, Fin.sum_univ_two]; ring
      simp_rw [heq]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (t 0 + t 1)
    exact tendsto_iSup_zero_of_bound (fun _ _ ↦ norm_nonneg _) hle
      (tendsto_norm_cexp_mul_I_sub_one hv_tend)
  exact ⟨μ, ν, fun _ _ ↦ inferInstance, fun _ ↦ inferInstance, htv,
    (tendstoUniformlyInDistribution_iff_tendsto_sup_norm_charFun htv).mpr hchar⟩

end NonVacuity

end Papers.arxiv_2403_16328
