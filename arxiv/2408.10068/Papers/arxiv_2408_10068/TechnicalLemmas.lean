module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Li, "Analysis of The Limiting
   Spectral Distribution of Large Random Matrices of The Marčenko-Pastur Type",
   arXiv:2408.10068, https://arxiv.org/abs/2408.10068, DOI:
   https://doi.org/10.1142/S2010326325500078. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.Probability.CDF
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Technical Lemmas on Stieltjes Transforms, Boundary Continuity, and Weyl Perturbations

This module formalizes the analytical and matrix-theoretic technical lemmas used in the study of
limiting spectral distributions of deformed Marčenko–Pastur random matrices (`arXiv:2408.10068`),
all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_10068.hasDerivAt_cdf_of_tendsto_im_stieltjes`: existence of the limit of
  `Im m_μ(z)` as `z ∈ ℂ⁺ → x` implies differentiability of `cdf μ` at `x` with derivative
  `π⁻¹ * ℓ`, together with `measureReal_singleton_eq_zero_of_tendsto_im_stieltjes`,
  `differentiableAt_cdf_of_tendsto_im_stieltjes`, and `deriv_cdf_of_tendsto_im_stieltjes`.
* `Papers.arxiv_2408_10068.continuousOn_closure_of_tendsto_frontier` and
  `Papers.arxiv_2408_10068.continuousOn_closure_euclidean_of_tendsto_frontier`: a function
  continuous on an open domain `Ω` whose limit along `Ω` at every frontier point `x₀ ∈ ∂Ω`
  equals `f x₀` is continuous on all of `closure Ω`.
* `Papers.arxiv_2408_10068.norm_stieltjes_le_inv_im`: upper-half-plane bound
  `‖resolventTransform μ z‖ ≤ (z.im)⁻¹` for a probability measure `μ` and `0 < z.im`.
* `Papers.arxiv_2408_10068.tendsto_neg_I_mul_stieltjes_singleton_mass` and
  `Papers.arxiv_2408_10068.tendsto_I_mul_stieltjes_neg_singleton_mass`: recovery of singleton
  point masses `μ.real {x}` from vertical limits `lim_{y ↓ 0} (-i y m_μ(x + i y))`.
* `Papers.arxiv_2408_10068.tauEigenvalue`, `weyl_eigenvalues_add_le`,
  `weyl_le_eigenvalues_add`, `weyl_tauEigenvalue_add_le`, `weyl_le_tauEigenvalue_add`, and
  `weyl_tauEigenvalue_bounds`: zero-based and one-based Weyl additive eigenvalue inequalities
  for Hermitian matrices over `ℂ`.
* `Papers.arxiv_2408_10068.card_eigenvalues_mem_Ioc_add_posSemidef_ge` and
  `Papers.arxiv_2408_10068.spectralMeasure_real_Ioc_add_posSemidef_ge`: Weyl eigenvalue-window
  count and empirical spectral measure lower bounds under positive-semidefinite perturbations.

## Source correspondence

* `\label{thm:Silverstein1995_1}` (`draft.tex:897-899`):
  `hasDerivAt_cdf_of_tendsto_im_stieltjes`, `differentiableAt_cdf_of_tendsto_im_stieltjes`,
  `deriv_cdf_of_tendsto_im_stieltjes`, `measureReal_singleton_eq_zero_of_tendsto_im_stieltjes`.
* `\label{thm:Silverstein1995_2}` (`draft.tex:901-903`):
  `continuousOn_closure_of_tendsto_frontier`,
  `continuousOn_closure_euclidean_of_tendsto_frontier`.
* `\label{lemma:bound_m_by_Imz}` (`draft.tex:908-911`): `norm_stieltjes_le_inv_im`.
* `\label{lemma:point_mass_formula}` (`draft.tex:912-915`, used at `draft.tex:497,511`):
  `tendsto_neg_I_mul_stieltjes_singleton_mass`, `tendsto_I_mul_stieltjes_neg_singleton_mass`.
* `\label{lemma:weyl}` (`draft.tex:917-920`): `tauEigenvalue`, `weyl_eigenvalues_add_le`,
  `weyl_le_eigenvalues_add`, `weyl_tauEigenvalue_add_le`, `weyl_le_tauEigenvalue_add`,
  `weyl_tauEigenvalue_bounds`.
* `\label{appendix:proof_theorem_existence_masses}` (`draft.tex:967-979`):
  `card_eigenvalues_mem_Icc_eq_card_le_of_posSemidef`,
  `card_eigenvalues_mem_Ioc_add_posSemidef_ge`,
  `int_card_eigenvalues_mem_Ioc_add_posSemidef_ge`,
  `spectralMeasure_real_Ioc_add_posSemidef_ge`,
  `spectralMeasure_real_Ioc_of_eq_add_posSemidef_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_10068

open Filter MeasureTheory ProbabilityTheory Complex Matrix
open scoped Topology Finset ComplexOrder

/-! ### Differentiability of the cumulative distribution function from Stieltjes boundary limits -/

private theorem norm_add_mul_I_sub_ofReal_le (t η x : ℝ) :
    ‖((t : ℂ) + (η : ℂ) * I) - (x : ℂ)‖ ≤ |t - x| + |η| := by
  have hrew : ((t : ℂ) + (η : ℂ) * I) - (x : ℂ) = ((t - x : ℝ) : ℂ) + (η : ℂ) * I := by
    rw [Complex.ofReal_sub]
    ring
  rw [hrew]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_I, mul_one]

private theorem measureReal_singleton_eq_zero_of_im_stieltjes_bdd {μ : Measure ℝ}
    [IsFiniteMeasure μ] {t B δ : ℝ} (hδ : 0 < δ)
    (hbdd : ∀ η, 0 < η → η < δ →
      |(resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im| ≤ B) :
    μ.real {t} = 0 := by
  have hzero :
      Tendsto (fun η : ℝ ↦ η * (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im)
        (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hupper : Tendsto (fun η : ℝ ↦ η * B) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht.mul_const B
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη.1]
    exact mul_le_mul_of_nonneg_left (hbdd η hη.1 hη.2) hη.1.le
  exact tendsto_nhds_unique (MeasureTheory.tendsto_mul_im_resolventTransform t) hzero

private theorem continuous_im_resolventTransform_horizontal {μ : Measure ℝ} [IsFiniteMeasure μ]
    {η : ℝ} (hη : 0 < η) :
    Continuous (fun t : ℝ ↦ (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im) := by
  refine Complex.continuous_im.comp (continuous_iff_continuousAt.mpr fun t ↦ ?_)
  have hmem : ((t : ℂ) + (η : ℂ) * I) ∉ algebraMap ℝ ℂ '' μ.support := by
    rintro ⟨r, _, hr⟩
    have him := congrArg Complex.im hr
    simp only [Algebra.algebraMap_eq_smul_one, real_smul, mul_one, ofReal_im, add_im, mul_im,
      I_re, mul_zero, ofReal_re, I_im, add_zero, zero_add] at him
    linarith
  have hderiv := MeasureTheory.hasDerivAt_resolventTransform ((t : ℂ) + (η : ℂ) * I) hmem (μ := μ)
  have hline : ContinuousAt (fun s : ℝ ↦ (s : ℂ) + (η : ℂ) * I) t :=
    (by fun_prop : Continuous (fun s : ℝ ↦ (s : ℂ) + (η : ℂ) * I)).continuousAt
  exact ContinuousAt.comp (g := resolventTransform μ) hderiv.continuousAt hline

private theorem cdf_sub_cdf_eq_measureReal_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (hb : μ.real {b} = 0) :
    cdf μ b - cdf μ a = μ.real (Set.Ioo a b) := by
  rw [cdf_eq_real, cdf_eq_real]
  have hunion₁ : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab.le).symm
  have hdisj₁ : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.Iic_disjoint_Ioc (le_refl a)
  have h₁ : μ.real (Set.Iic b) = μ.real (Set.Iic a) + μ.real (Set.Ioc a b) := by
    rw [hunion₁, measureReal_union hdisj₁ measurableSet_Ioc]
  have hunion₂ : Set.Ioc a b = Set.Ioo a b ∪ {b} := (Set.Ioo_union_right hab).symm
  have hdisj₂ : Disjoint (Set.Ioo a b) ({b} : Set ℝ) :=
    Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl b h.2
  have h₂ : μ.real (Set.Ioc a b) = μ.real (Set.Ioo a b) + μ.real {b} := by
    rw [hunion₂, measureReal_union hdisj₂ (measurableSet_singleton b)]
  linarith

/-- If the imaginary part of the Stieltjes transform of a probability measure `μ` converges to a
finite limit as `z` approaches `x` from the open upper half-plane, then `μ` has zero point mass
at `x`. -/
theorem measureReal_singleton_eq_zero_of_tendsto_im_stieltjes {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {x ℓ : ℝ}
    (h : Tendsto (fun z : ℂ ↦ (resolventTransform μ z).im)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 ℓ)) :
    μ.real {x} = 0 := by
  rw [Metric.tendsto_nhdsWithin_nhds] at h
  obtain ⟨δ, hδ, hball⟩ := h 1 zero_lt_one
  refine measureReal_singleton_eq_zero_of_im_stieltjes_bdd (t := x) (B := |ℓ| + 1) hδ
    fun η hη₀ hηδ ↦ ?_
  have hz_im : ((x : ℂ) + (η : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by simp [hη₀]
  have hz_dist : dist ((x : ℂ) + (η : ℂ) * I) (x : ℂ) < δ := by
    rw [dist_eq_norm]
    refine (norm_add_mul_I_sub_ofReal_le x η x).trans_lt ?_
    simpa [abs_of_pos hη₀] using hηδ
  have hlt := hball hz_im hz_dist
  rw [Real.dist_eq] at hlt
  linarith [abs_sub_abs_le_abs_sub (resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im ℓ]

private theorem cdf_sub_bounds_of_tendsto_im_stieltjes {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x ℓ : ℝ}
    (h : Tendsto (fun z : ℂ ↦ (resolventTransform μ z).im)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 ℓ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ, a < b → |a - x| < δ → |b - x| < δ →
      Real.pi⁻¹ * (ℓ - ε) * (b - a) ≤ cdf μ b - cdf μ a ∧
        cdf μ b - cdf μ a ≤ Real.pi⁻¹ * (ℓ + ε) * (b - a) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at h
  obtain ⟨δ₀, hδ₀, hball⟩ := h ε hε
  have hball_line : ∀ t η : ℝ, |t - x| < δ₀ / 2 → 0 < η → η < δ₀ / 2 →
      |(resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im - ℓ| < ε := by
    intro t η ht hη₀ hηδ
    have hz_im : ((t : ℂ) + (η : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by simp [hη₀]
    have hz_dist : dist ((t : ℂ) + (η : ℂ) * I) (x : ℂ) < δ₀ := by
      rw [dist_eq_norm]
      refine (norm_add_mul_I_sub_ofReal_le t η x).trans_lt ?_
      rw [abs_of_pos hη₀]
      linarith
    simpa [Real.dist_eq] using hball hz_im hz_dist
  refine ⟨δ₀ / 2, half_pos hδ₀, fun a b hab ha hb ↦ ?_⟩
  have hatom : ∀ t : ℝ, |t - x| < δ₀ / 2 → μ.real {t} = 0 := fun t ht ↦
    measureReal_singleton_eq_zero_of_im_stieltjes_bdd (B := |ℓ| + ε) (half_pos hδ₀)
      fun η hη₀ hηδ ↦ by
        have hlt := hball_line t η ht hη₀ hηδ
        linarith [abs_sub_abs_le_abs_sub (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im ℓ]
  have hcdf_eq : cdf μ b - cdf μ a = μ.real (Set.Ioo a b) :=
    cdf_sub_cdf_eq_measureReal_Ioo hab (hatom b hb)
  have hinv :
      Tendsto (fun η : ℝ ↦ Real.pi⁻¹ * ∫ t in a..b,
        (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im)
        (𝓝[>] 0) (𝓝 (cdf μ b - cdf μ a)) := by
    simpa [hatom a ha, hatom b hb, hcdf_eq] using
      MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab
  have hptwise : ∀ η, 0 < η → η < δ₀ / 2 → ∀ t ∈ Set.Icc a b,
      ℓ - ε ≤ (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im ∧
        (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im ≤ ℓ + ε := by
    intro η hη₀ hηδ t ht
    have htx : |t - x| < δ₀ / 2 := by
      rw [abs_lt] at ha hb ⊢
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlt := abs_lt.mp (hball_line t η htx hη₀ hηδ)
    exact ⟨by linarith, by linarith⟩
  have hpi_nonneg : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hlow : ∀ᶠ (η : ℝ) in 𝓝[>] 0,
      Real.pi⁻¹ * (ℓ - ε) * (b - a) ≤
        Real.pi⁻¹ * ∫ t in a..b, (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with η hη
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im) volume a b :=
      (continuous_im_resolventTransform_horizontal hη.1).intervalIntegrable a b
    have hmono := intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const (c := ℓ - ε)) hint fun t ht ↦ (hptwise η hη.1 hη.2 t ht).1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [mul_le_mul_of_nonneg_left hmono hpi_nonneg]
  have hhigh : ∀ᶠ (η : ℝ) in 𝓝[>] 0,
      Real.pi⁻¹ * ∫ t in a..b, (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im ≤
        Real.pi⁻¹ * (ℓ + ε) * (b - a) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with η hη
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ (resolventTransform μ ((t : ℂ) + (η : ℂ) * I)).im) volume a b :=
      (continuous_im_resolventTransform_horizontal hη.1).intervalIntegrable a b
    have hmono := intervalIntegral.integral_mono_on hab.le hint
      (intervalIntegrable_const (c := ℓ + ε)) fun t ht ↦ (hptwise η hη.1 hη.2 t ht).2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [mul_le_mul_of_nonneg_left hmono hpi_nonneg]
  exact ⟨ge_of_tendsto hinv hlow, le_of_tendsto hinv hhigh⟩

/-- If the imaginary part of the Stieltjes transform of a probability measure `μ` approaches `ℓ`
as `z` tends to `x` within the open upper half-plane, then the cumulative distribution function
`cdf μ` has derivative `π⁻¹ * ℓ` at `x`. -/
theorem hasDerivAt_cdf_of_tendsto_im_stieltjes {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x ℓ : ℝ}
    (h : Tendsto (fun z : ℂ ↦ (resolventTransform μ z).im)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 ℓ)) :
    HasDerivAt (cdf μ) (Real.pi⁻¹ * ℓ) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hbounds⟩ :=
    cdf_sub_bounds_of_tendsto_im_stieltjes h (mul_pos Real.pi_pos hc)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have hpi_cancel : Real.pi⁻¹ * (Real.pi * c) = c := by
    rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · obtain ⟨h₁, h₂⟩ := hbounds y x hyx hy (by simpa using hδ)
    rw [abs_of_neg (sub_neg.mpr hyx), abs_le]
    constructor <;> nlinarith [hpi_cancel]
  · simp
  · obtain ⟨h₁, h₂⟩ := hbounds x y hxy (by simpa using hδ) hy
    rw [abs_of_pos (sub_pos.mpr hxy), abs_le]
    constructor <;> nlinarith [hpi_cancel]

/-- If the imaginary part of the Stieltjes transform of a probability measure `μ` converges as `z`
approaches `x` from the open upper half-plane, then `cdf μ` is differentiable at `x`. -/
theorem differentiableAt_cdf_of_tendsto_im_stieltjes {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x ℓ : ℝ}
    (h : Tendsto (fun z : ℂ ↦ (resolventTransform μ z).im)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 ℓ)) :
    DifferentiableAt ℝ (cdf μ) x :=
  (hasDerivAt_cdf_of_tendsto_im_stieltjes h).differentiableAt

/-- If the imaginary part of the Stieltjes transform of a probability measure `μ` converges to `ℓ`
as `z` approaches `x` from the open upper half-plane, then `deriv (cdf μ) x = π⁻¹ * ℓ`. -/
theorem deriv_cdf_of_tendsto_im_stieltjes {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x ℓ : ℝ}
    (h : Tendsto (fun z : ℂ ↦ (resolventTransform μ z).im)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 ℓ)) :
    deriv (cdf μ) x = Real.pi⁻¹ * ℓ :=
  (hasDerivAt_cdf_of_tendsto_im_stieltjes h).deriv

/-! ### Continuity on the closure from interior continuity and frontier limits -/

/-- A map between metric spaces that is continuous on an open set `Ω` and converges along `Ω` to
`f x₀` at every frontier point `x₀ ∈ frontier Ω` is continuous on `closure Ω`. -/
theorem continuousOn_closure_of_tendsto_frontier {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {Ω : Set X} (hΩ : IsOpen Ω) {f : X → Y} (hf : ContinuousOn f Ω)
    (hbdry : ∀ x₀ ∈ frontier Ω, Tendsto f (𝓝[Ω] x₀) (𝓝 (f x₀))) :
    ContinuousOn f (closure Ω) := by
  intro x hx
  have hdecomp : closure Ω = Ω ∪ frontier Ω := by
    rw [frontier, hΩ.interior_eq, Set.union_sdiff_cancel subset_closure]
  have hx' : x ∈ Ω ∪ frontier Ω := hdecomp ▸ hx
  rcases hx' with hxΩ | hxfr
  · exact (hf.continuousAt (hΩ.mem_nhds hxΩ)).continuousWithinAt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hlimx := Metric.tendsto_nhdsWithin_nhds.mp (hbdry x hxfr) (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hballx⟩ := hlimx
    refine ⟨δ, hδ, fun y hycl hyx ↦ ?_⟩
    have hy' : y ∈ Ω ∪ frontier Ω := hdecomp ▸ hycl
    rcases hy' with hyΩ | hyfr
    · exact (hballx hyΩ hyx).trans (half_lt_self hε)
    · obtain ⟨η, hη, hbally⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp (hbdry y hyfr) (ε / 2) (half_pos hε)
      have hrad : 0 < min η (δ - dist y x) := lt_min hη (sub_pos.mpr hyx)
      obtain ⟨z, hzΩ, hyz⟩ := Metric.mem_closure_iff.mp hycl (min η (δ - dist y x)) hrad
      have hzy : dist z y < η := by
        rw [dist_comm]
        exact hyz.trans_le (min_le_left _ _)
      have hzx : dist z x < δ := by
        have hlt : dist z y < δ - dist y x := by
          rw [dist_comm]
          exact hyz.trans_le (min_le_right _ _)
        linarith [dist_triangle z y x]
      have hfy : dist (f y) (f z) < ε / 2 := by
        rw [dist_comm]
        exact hbally hzΩ hzy
      have hfx : dist (f z) (f x) < ε / 2 := hballx hzΩ hzx
      linarith [dist_triangle (f y) (f z) (f x)]

/-- Euclidean specialization of boundary continuity: if `Ω ⊆ ℝⁿ` is open and `f : closure Ω → Θ`
(for any target subset `Θ ⊆ ℝᵐ`, without requiring boundedness of `Ω` or openness/boundedness of
`Θ`) is continuous on `Ω` and has limit `f x₀` along `Ω` at every frontier point `x₀` of `Ω`,
then `f` is continuous on all of `closure Ω`. -/
theorem continuousOn_closure_euclidean_of_tendsto_frontier {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {Θ : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsOpen Ω) {f : closure Ω → Θ}
    (hf : ContinuousOn f ((↑) ⁻¹' Ω))
    (hbdry : ∀ x₀ : closure Ω, (x₀ : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω →
      Tendsto f (𝓝[(↑) ⁻¹' Ω] x₀) (𝓝 (f x₀))) :
    Continuous f := by
  let Ω' : Set (closure Ω) := (↑) ⁻¹' Ω
  have hΩ'_open : IsOpen Ω' := hΩ.preimage continuous_subtype_val
  have hΩ'_dense : closure Ω' = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hzΩ, hxz⟩ := Metric.mem_closure_iff.mp x.2 ε hε
    exact ⟨⟨z, subset_closure hzΩ⟩, hzΩ, hxz⟩
  have hfr_sub : ∀ x₀ ∈ frontier Ω', (x₀ : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω := by
    intro x₀ hx₀
    have hx₀_not : (x₀ : EuclideanSpace ℝ (Fin n)) ∉ Ω := by
      rw [frontier, hΩ'_open.interior_eq] at hx₀
      exact hx₀.2
    rw [frontier, hΩ.interior_eq]
    exact ⟨x₀.2, hx₀_not⟩
  have hcont : ContinuousOn f (closure Ω') :=
    continuousOn_closure_of_tendsto_frontier hΩ'_open hf fun x₀ hx₀ ↦ hbdry x₀ (hfr_sub x₀ hx₀)
  rwa [hΩ'_dense, continuousOn_univ] at hcont

/-! ### Upper-half-plane Stieltjes norm bound and singleton mass recovery -/

/-- For a probability measure `μ` on `ℝ` and any `z` in the open upper half-plane, the Stieltjes
transform satisfies `‖resolventTransform μ z‖ ≤ (z.im)⁻¹`. -/
theorem norm_stieltjes_le_inv_im {μ : Measure ℝ} [IsProbabilityMeasure μ] {z : ℂ}
    (hz : 0 < z.im) :
    ‖resolventTransform μ z‖ ≤ (z.im)⁻¹ := by
  have h := MeasureTheory.norm_resolventTransform_le (μ := μ) hz.ne'
  simpa [abs_of_pos hz] using h

private theorem tendsto_neg_I_mul_resolvent_indicator (x t : ℝ) :
    Tendsto (fun y : ℝ ↦ -I * (y : ℂ) * resolvent (R := ℝ) ((x : ℂ) + (y : ℂ) * I) t)
      (𝓝[>] 0) (𝓝 (Set.indicator ({x} : Set ℝ) (fun _ : ℝ ↦ (1 : ℂ)) t)) := by
  by_cases htx : t = x
  · subst htx
    rw [Set.indicator_of_mem (Set.mem_singleton t)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    have hsub : (t : ℂ) - ((t : ℂ) + (y : ℂ) * I) = -((y : ℂ) * I) := by ring
    rw [resolvent, Ring.inverse_eq_inv', Algebra.algebraMap_eq_smul_one, real_smul, mul_one, hsub]
    have hne : -((y : ℂ) * I) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hy0 I_ne_zero)
    have heq : -I * (y : ℂ) = -((y : ℂ) * I) := by ring
    rw [heq, mul_inv_cancel₀ hne]
  · have hnot : t ∉ ({x} : Set ℝ) := by simpa using htx
    rw [Set.indicator_of_notMem hnot]
    have hy_to : Tendsto (fun y : ℝ ↦ (y : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun y : ℝ ↦ -I * (y : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hy_to.const_mul (-I)
    have hden_ne : (t : ℂ) - (x : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (mt Complex.ofReal_inj.mp htx)
    have hden : Tendsto (fun y : ℝ ↦ (t : ℂ) - ((x : ℂ) + (y : ℂ) * I))
        (𝓝[>] 0) (𝓝 ((t : ℂ) - (x : ℂ))) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.add (hy_to.mul_const I))
    have hres : Tendsto (fun y : ℝ ↦ resolvent (R := ℝ) ((x : ℂ) + (y : ℂ) * I) t)
        (𝓝[>] 0) (𝓝 (((t : ℂ) - (x : ℂ))⁻¹)) := by
      simpa [resolvent, Ring.inverse_eq_inv', Algebra.algebraMap_eq_smul_one, real_smul] using
        hden.inv₀ hden_ne
    simpa using hnum.mul hres

/-- Vertical point-mass recovery formula for the Stieltjes transform: for any probability measure
`μ` on `ℝ` and `x ∈ ℝ`, `-i y m_μ(x + i y)` converges to `μ.real {x}` as `y ↓ 0`. -/
theorem tendsto_neg_I_mul_stieltjes_singleton_mass {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (x : ℝ) :
    Tendsto (fun y : ℝ ↦ -I * (y : ℂ) * resolventTransform μ ((x : ℂ) + (y : ℂ) * I))
      (𝓝[>] 0) (𝓝 ((μ.real {x} : ℝ) : ℂ)) := by
  have hint_eq : ∀ y : ℝ,
      -I * (y : ℂ) * resolventTransform μ ((x : ℂ) + (y : ℂ) * I) =
        ∫ t, (-I * (y : ℂ) * resolvent (R := ℝ) ((x : ℂ) + (y : ℂ) * I) t) ∂μ := fun y ↦ by
    rw [resolventTransform_apply, ← integral_const_mul]
  simp_rw [hint_eq]
  have hlim :
      Tendsto (fun y : ℝ ↦ ∫ t, (-I * (y : ℂ) * resolvent (R := ℝ) ((x : ℂ) + (y : ℂ) * I) t) ∂μ)
        (𝓝[>] 0) (𝓝 (∫ t, Set.indicator ({x} : Set ℝ) (fun _ : ℝ ↦ (1 : ℂ)) t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun y ↦
        ((MeasureTheory.measurable_resolvent (𝕜 := ℝ)
          (a := (x : ℂ) + (y : ℂ) * I)).const_mul (-I * (y : ℂ))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_pos : 0 < y := hy
      have hz_im : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
      refine ae_of_all _ fun t ↦ ?_
      rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy_pos]
      have hres := Complex.norm_resolvent_real_le ((x : ℂ) + (y : ℂ) * I) t (by simp [hy_pos.ne'])
      rw [hz_im, abs_of_pos hy_pos] at hres
      exact (mul_le_mul_of_nonneg_left hres hy_pos.le).trans_eq (mul_inv_cancel₀ hy_pos.ne')
    · exact integrable_const (1 : ℝ)
    · exact ae_of_all _ (tendsto_neg_I_mul_resolvent_indicator x)
  have heval :
      (∫ t, Set.indicator ({x} : Set ℝ) (fun _ : ℝ ↦ (1 : ℂ)) t ∂μ) = ((μ.real {x} : ℝ) : ℂ) := by
    rw [integral_indicator_const _ (measurableSet_singleton x), real_smul, mul_one]
  rwa [heval] at hlim

/-- Negated vertical point-mass recovery formula: for any probability measure `μ` on `ℝ` and
`x ∈ ℝ`, `i y m_μ(x + i y)` converges to `-μ.real {x}` as `y ↓ 0`. -/
theorem tendsto_I_mul_stieltjes_neg_singleton_mass {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (x : ℝ) :
    Tendsto (fun y : ℝ ↦ I * (y : ℂ) * resolventTransform μ ((x : ℂ) + (y : ℂ) * I))
      (𝓝[>] 0) (𝓝 (-((μ.real {x} : ℝ) : ℂ))) := by
  simpa [neg_mul] using (tendsto_neg_I_mul_stieltjes_singleton_mass (μ := μ) x).neg

/-! ### Weyl's additive eigenvalue inequalities in zero-based and one-based indexing -/

/-- Zero-based upper Weyl additive inequality for Hermitian complex matrices: if `i + j ≤ k`,
then `(hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j`. -/
theorem weyl_eigenvalues_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (i : ℕ) + j ≤ k) :
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j :=
  hA.eigenvalues₀_add_le hB hk

/-- Zero-based lower Weyl additive inequality for Hermitian complex matrices: if
`k + Fintype.card ι ≤ i + j + 1`, then
`hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ (hA.add hB).eigenvalues₀ k`. -/
theorem weyl_le_eigenvalues_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card ι)} (hk : (k : ℕ) + Fintype.card ι ≤ i + j + 1) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ (hA.add hB).eigenvalues₀ k :=
  hA.le_eigenvalues₀_add hB hk

/-- The `j`-th largest eigenvalue `τ_j(C)` of a Hermitian matrix `C` in one-based indexing
(`1 ≤ j ≤ Fintype.card ι`), taking value `0` outside `{1, …, Fintype.card ι}`. -/
noncomputable def tauEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (hC : C.IsHermitian) (j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ Fintype.card ι then
    hC.eigenvalues₀ ⟨j - 1, by omega⟩
  else
    0

theorem tauEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (hC : C.IsHermitian) :
    tauEigenvalue C hC = fun j ↦
      if hj : 1 ≤ j ∧ j ≤ Fintype.card ι then hC.eigenvalues₀ ⟨j - 1, by omega⟩ else 0 := by
  rfl

theorem tauEigenvalue_eq_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (hC : C.IsHermitian) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ Fintype.card ι) :
    tauEigenvalue C hC j = hC.eigenvalues₀ ⟨j - 1, by omega⟩ := by
  rw [tauEigenvalue_def]
  simp [hj₁, hj₂]

@[simp, grind =]
theorem tauEigenvalue_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (hC : C.IsHermitian) (k : Fin (Fintype.card ι)) :
    tauEigenvalue C hC ((k : ℕ) + 1) = hC.eigenvalues₀ k := by
  rw [tauEigenvalue_eq_eigenvalues₀ C hC (by omega) (by omega)]
  congr 1

/-- The one-based eigenvalue sequence `j ↦ τ_j(C)` is antitone on `{1, …, Fintype.card ι}`. -/
theorem tauEigenvalue_antitoneOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (hC : C.IsHermitian) :
    AntitoneOn (tauEigenvalue C hC) (Set.Icc 1 (Fintype.card ι)) := by
  intro i hi j hj hij
  rw [tauEigenvalue_eq_eigenvalues₀ C hC hi.1 hi.2,
    tauEigenvalue_eq_eigenvalues₀ C hC hj.1 hj.2]
  exact hC.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))

/-- One-based upper Weyl additive inequality: for Hermitian `A, B : Matrix ι ι ℂ` and indices
`1 ≤ i`, `1 ≤ j` with `i + j - 1 ≤ Fintype.card ι`,
`τ_{i + j - 1}(A + B) ≤ τ_i(A) + τ_j(B)`. -/
theorem weyl_tauEigenvalue_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j - 1 ≤ Fintype.card ι) :
    tauEigenvalue (A + B) (hA.add hB) (i + j - 1) ≤
      tauEigenvalue A hA i + tauEigenvalue B hB j := by
  rw [tauEigenvalue_eq_eigenvalues₀ (A + B) (hA.add hB) (by omega) hij,
    tauEigenvalue_eq_eigenvalues₀ A hA hi (by omega),
    tauEigenvalue_eq_eigenvalues₀ B hB hj (by omega)]
  exact hA.eigenvalues₀_add_le hB (by simp; omega)

/-- One-based lower Weyl additive inequality: for Hermitian `A, B : Matrix ι ι ℂ` and indices
`1 ≤ i ≤ Fintype.card ι`, `1 ≤ j ≤ Fintype.card ι` with `Fintype.card ι < i + j`,
`τ_i(A) + τ_j(B) ≤ τ_{i + j - Fintype.card ι}(A + B)`. -/
theorem weyl_le_tauEigenvalue_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {i j : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ Fintype.card ι)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ Fintype.card ι)
    (hij : Fintype.card ι < i + j) :
    tauEigenvalue A hA i + tauEigenvalue B hB j ≤
      tauEigenvalue (A + B) (hA.add hB) (i + j - Fintype.card ι) := by
  rw [tauEigenvalue_eq_eigenvalues₀ A hA hi₁ hi₂,
    tauEigenvalue_eq_eigenvalues₀ B hB hj₁ hj₂,
    tauEigenvalue_eq_eigenvalues₀ (A + B) (hA.add hB) (by omega) (by omega)]
  exact hA.le_eigenvalues₀_add hB (by simp; omega)

/-- Combined two-sided one-based Weyl inequality when `i + j = Fintype.card ι + 1`:
`τ_{i + j - 1}(A + B) ≤ τ_i(A) + τ_j(B) ≤ τ_{i + j - Fintype.card ι}(A + B)`. -/
theorem weyl_tauEigenvalue_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = Fintype.card ι + 1) :
    tauEigenvalue (A + B) (hA.add hB) (i + j - 1) ≤
        tauEigenvalue A hA i + tauEigenvalue B hB j ∧
      tauEigenvalue A hA i + tauEigenvalue B hB j ≤
        tauEigenvalue (A + B) (hA.add hB) (i + j - Fintype.card ι) :=
  ⟨weyl_tauEigenvalue_add_le hA hB hi hj (by omega),
    weyl_le_tauEigenvalue_add hA hB hi (by omega) hj (by omega) (by omega)⟩

/-! ### Weyl eigenvalue-window perturbation bounds under positive-semidefinite addition -/

/-- Because every eigenvalue of a positive-semidefinite matrix is nonnegative, counting its
eigenvalues in `[0, t]` coincides with counting its eigenvalues `≤ t`. -/
theorem card_eigenvalues_mem_Icc_eq_card_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hE : E.PosSemidef) (t : ℝ) :
    #{i : Fin (Fintype.card ι) | hE.isHermitian.eigenvalues₀ i ∈ Set.Icc 0 t} =
      #{i : Fin (Fintype.card ι) | hE.isHermitian.eigenvalues₀ i ≤ t} := by
  congr 1
  ext i
  simp [hE.eigenvalues₀_nonneg i]

/-- Weyl eigenvalue-window lower bound: if `B` is Hermitian with `M` eigenvalues in
`(b - ε, b + ε / 2]` and `E` is positive semidefinite with `K` eigenvalues `≤ ε / 2`, then
`B + E` has at least `M + K - n` eigenvalues in `(b - ε, b + ε]`, stated without truncated
subtraction as `M + K ≤ n + #{i | λ_i(B + E) ∈ (b - ε, b + ε]}`. -/
theorem card_eigenvalues_mem_Ioc_add_posSemidef_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B E : Matrix ι ι ℂ} (hB : B.IsHermitian) (hE : E.PosSemidef) (b ε : ℝ) :
    #{i : Fin (Fintype.card ι) | hB.eigenvalues₀ i ∈ Set.Ioc (b - ε) (b + ε / 2)} +
        #{i : Fin (Fintype.card ι) | hE.isHermitian.eigenvalues₀ i ≤ ε / 2} ≤
      Fintype.card ι +
        #{i : Fin (Fintype.card ι) |
          (hB.add hE.isHermitian).eigenvalues₀ i ∈ Set.Ioc (b - ε) (b + ε)} := by
  set n := Fintype.card ι
  set SB : Finset (Fin n) :=
    {i : Fin n | hB.eigenvalues₀ i ∈ Set.Ioc (b - ε) (b + ε / 2)}
  set SE : Finset (Fin n) := {i : Fin n | hE.isHermitian.eigenvalues₀ i ≤ ε / 2}
  set SW : Finset (Fin n) :=
    {i : Fin n | (hB.add hE.isHermitian).eigenvalues₀ i ∈ Set.Ioc (b - ε) (b + ε)}
  by_cases hMK : #SB + #SE ≤ n
  · exact hMK.trans (Nat.le_add_right _ _)
  push Not at hMK
  have hSB_le : #SB ≤ n := (Finset.card_le_univ SB).trans_eq (Fintype.card_fin n)
  have hSE_le : #SE ≤ n := (Finset.card_le_univ SE).trans_eq (Fintype.card_fin n)
  have hn_pos : 0 < n := by omega
  have hSB_pos : 0 < #SB := by omega
  have hSE_pos : 0 < #SE := by omega
  -- Step 1: The `(n - K)`-th eigenvalue of `E` (0-based) is at most `ε / 2`.
  let j₀ : Fin n := ⟨n - #SE, by omega⟩
  have hj₀_le : hE.isHermitian.eigenvalues₀ j₀ ≤ ε / 2 := by
    by_contra hgt
    push Not at hgt
    let embE : Fin (n - #SE + 1) → {i : Fin n // i ∈ SEᶜ} := fun t ↦
      ⟨⟨t.1, by omega⟩, by
        have ht_le : (⟨t.1, by omega⟩ : Fin n) ≤ j₀ :=
          Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp t.2)
        simp only [Finset.mem_compl, SE, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact hgt.trans_le (hE.isHermitian.eigenvalues₀_antitone ht_le)⟩
    have hembE_inj : Function.Injective embE := fun t₁ t₂ h ↦
      Fin.ext (congrArg (fun u : {i : Fin n // i ∈ SEᶜ} ↦ (u.1 : ℕ)) h)
    have hle := Fintype.card_le_of_injective embE hembE_inj
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at hle
    omega
  -- Step 2: Bound `#SB ≤ i_max - i_min + 1` via minimum and maximum indices of `SB`.
  have hSB_ne : SB.Nonempty := Finset.card_pos.mp hSB_pos
  let i_min : Fin n := SB.min' hSB_ne
  let i_max : Fin n := SB.max' hSB_ne
  have hi_min_mem : i_min ∈ SB := Finset.min'_mem SB hSB_ne
  have hi_max_mem : i_max ∈ SB := Finset.max'_mem SB hSB_ne
  have hi_minmax : (i_min : ℕ) ≤ (i_max : ℕ) := Fin.le_iff_val_le_val.mp
    (Finset.min'_le SB i_max hi_max_mem)
  have hSB_span : #SB ≤ (i_max : ℕ) - (i_min : ℕ) + 1 := by
    let spanMap : {i : Fin n // i ∈ SB} → Fin ((i_max : ℕ) - (i_min : ℕ) + 1) := fun x ↦
      ⟨(x.1 : ℕ) - (i_min : ℕ), by
        have h₁ : (i_min : ℕ) ≤ (x.1 : ℕ) :=
          Fin.le_iff_val_le_val.mp (Finset.min'_le SB x.1 x.2)
        have h₂ : (x.1 : ℕ) ≤ (i_max : ℕ) :=
          Fin.le_iff_val_le_val.mp (Finset.le_max' SB x.1 x.2)
        omega⟩
    have hspan_inj : Function.Injective spanMap := by
      intro x₁ x₂ h
      have hval := congrArg Fin.val h
      simp only [spanMap] at hval
      have h₁ : (i_min : ℕ) ≤ (x₁.1 : ℕ) :=
        Fin.le_iff_val_le_val.mp (Finset.min'_le SB x₁.1 x₁.2)
      have h₂ : (i_min : ℕ) ≤ (x₂.1 : ℕ) :=
        Fin.le_iff_val_le_val.mp (Finset.min'_le SB x₂.1 x₂.2)
      exact Subtype.ext (Fin.ext (by omega))
    have hle := Fintype.card_le_of_injective spanMap hspan_inj
    simpa [Fintype.card_coe] using hle
  -- Step 3: Inject `Fin (#SB + #SE - n)` into `SW` via `t ↦ i_min + (n - #SE) + t`.
  let embW : Fin (#SB + #SE - n) → {k : Fin n // k ∈ SW} := fun t ↦
    ⟨⟨(i_min : ℕ) + (n - #SE) + t.1, by
        have ht := t.2
        have himax_lt := i_max.2
        omega⟩, by
      let k : Fin n := ⟨(i_min : ℕ) + (n - #SE) + t.1, by
        have ht := t.2
        have himax_lt := i_max.2
        omega⟩
      change k ∈ SW
      simp only [SW, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioc]
      have hi_min_Ioc : hB.eigenvalues₀ i_min ∈ Set.Ioc (b - ε) (b + ε / 2) := by
        simpa [SB] using hi_min_mem
      have hi_max_Ioc : hB.eigenvalues₀ i_max ∈ Set.Ioc (b - ε) (b + ε / 2) := by
        simpa [SB] using hi_max_mem
      -- Upper bound: `λ_k(B + E) ≤ λ_{i_min}(B) + λ_{j₀}(E) ≤ (b + ε/2) + ε/2 = b + ε`.
      have hup : (hB.add hE.isHermitian).eigenvalues₀ k ≤ b + ε := by
        have hw := hB.eigenvalues₀_add_le hE.isHermitian (i := i_min) (j := j₀) (k := k)
          (by simp [k, j₀])
        linarith [hi_min_Ioc.2, hj₀_le]
      -- Lower bound: `b - ε < λ_{i_max}(B) ≤ λ_k(B) ≤ λ_k(B) + λ_{n-1}(E) ≤ λ_k(B + E)`.
      have hlow : b - ε < (hB.add hE.isHermitian).eigenvalues₀ k := by
        let j_last : Fin n := ⟨n - 1, by omega⟩
        have hw := hB.le_eigenvalues₀_add hE.isHermitian (i := k) (j := j_last) (k := k)
          (by simp [j_last]; omega)
        have hkl : k ≤ i_max := Fin.le_iff_val_le_val.mpr (by
          change (i_min : ℕ) + (n - #SE) + t.1 ≤ (i_max : ℕ)
          have ht := t.2
          omega)
        have hanti := hB.eigenvalues₀_antitone hkl
        have hnonneg := hE.eigenvalues₀_nonneg j_last
        linarith [hi_max_Ioc.1]
      exact ⟨hlow, hup⟩⟩
  have hembW_inj : Function.Injective embW := fun t₁ t₂ h ↦ by
    have hval := congrArg (fun u : {k : Fin n // k ∈ SW} ↦ (u.1 : ℕ)) h
    simp only [embW] at hval
    exact Fin.ext (by omega)
  have hcardW : #SB + #SE - n ≤ #SW := by
    have hle := Fintype.card_le_of_injective embW hembW_inj
    simpa [Fintype.card_coe] using hle
  omega

/-- Integer-arithmetic formulation of `card_eigenvalues_mem_Ioc_add_posSemidef_ge`:
`M - (n - K) ≤ #{i | λ_i(B + E) ∈ (b - ε, b + ε]}`. -/
theorem int_card_eigenvalues_mem_Ioc_add_posSemidef_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B E : Matrix ι ι ℂ} (hB : B.IsHermitian) (hE : E.PosSemidef) (b ε : ℝ) :
    ((#{i : Fin (Fintype.card ι) |
        hB.eigenvalues₀ i ∈ Set.Ioc (b - ε) (b + ε / 2)} : ℕ) : ℤ) -
      ((Fintype.card ι : ℤ) -
        (#{i : Fin (Fintype.card ι) | hE.isHermitian.eigenvalues₀ i ≤ ε / 2} : ℕ)) ≤
      (#{i : Fin (Fintype.card ι) |
        (hB.add hE.isHermitian).eigenvalues₀ i ∈ Set.Ioc (b - ε) (b + ε)} : ℕ) := by
  have h := card_eigenvalues_mem_Ioc_add_posSemidef_ge hB hE b ε
  omega

private theorem spectralMeasure_real_eq_card_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    (A.spectralMeasure hA : Measure ℝ).real s =
      (#{i : Fin (Fintype.card ι) | hA.eigenvalues₀ i ∈ s} : ℝ) / Fintype.card ι := by
  have hsum :
      ∑ i : Fin (Fintype.card ι), s.indicator (1 : ℝ → ENNReal) (hA.eigenvalues₀ i) =
        (#{i : Fin (Fintype.card ι) | hA.eigenvalues₀ i ∈ s} : ENNReal) := by
    simp [Set.indicator_apply]
  rw [Measure.real, Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hs, Fintype.card_fin, hsum]
  simp [div_eq_inv_mul]

/-- Empirical spectral measure lower bound on `(b - ε, b + ε]` for `B + E` with `B` Hermitian and
`E` positive semidefinite:
`μ_{B+E}(b - ε, b + ε] ≥ μ_B(b - ε, b + ε / 2] - 1 + μ_E[0, ε / 2]`. -/
theorem spectralMeasure_real_Ioc_add_posSemidef_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {B E : Matrix ι ι ℂ} (hB : B.IsHermitian) (hE : E.PosSemidef) (b ε : ℝ) :
    (B.spectralMeasure hB : Measure ℝ).real (Set.Ioc (b - ε) (b + ε / 2)) - 1 +
        (E.spectralMeasure hE.isHermitian : Measure ℝ).real (Set.Icc 0 (ε / 2)) ≤
      ((B + E).spectralMeasure (hB.add hE.isHermitian) : Measure ℝ).real
        (Set.Ioc (b - ε) (b + ε)) := by
  classical
  rw [spectralMeasure_real_eq_card_div hB measurableSet_Ioc,
    spectralMeasure_real_eq_card_div hE.isHermitian measurableSet_Icc,
    spectralMeasure_real_eq_card_div (hB.add hE.isHermitian) measurableSet_Ioc,
    card_eigenvalues_mem_Icc_eq_card_le_of_posSemidef hE (ε / 2)]
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard :
      ((#{i : Fin (Fintype.card ι) |
          hB.eigenvalues₀ i ∈ Set.Ioc (b - ε) (b + ε / 2)} : ℕ) : ℝ) +
        (#{i : Fin (Fintype.card ι) | hE.isHermitian.eigenvalues₀ i ≤ ε / 2} : ℕ) ≤
      (Fintype.card ι : ℝ) +
        (#{i : Fin (Fintype.card ι) |
          (hB.add hE.isHermitian).eigenvalues₀ i ∈ Set.Ioc (b - ε) (b + ε)} : ℕ) := by
    exact_mod_cast card_eigenvalues_mem_Ioc_add_posSemidef_ge hB hE b ε
  rw [div_sub_one hn_pos.ne', ← add_div, div_le_div_iff_of_pos_right hn_pos]
  linarith

/-- Convenience wrapper for `spectralMeasure_real_Ioc_add_posSemidef_ge` when `W = B + E` carries
its own `IsHermitian` proof. -/
theorem spectralMeasure_real_Ioc_of_eq_add_posSemidef_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {W B E : Matrix ι ι ℂ} (hW : W.IsHermitian) (hB : B.IsHermitian)
    (hE : E.PosSemidef) (hWBE : W = B + E) (b ε : ℝ) :
    (B.spectralMeasure hB : Measure ℝ).real (Set.Ioc (b - ε) (b + ε / 2)) - 1 +
        (E.spectralMeasure hE.isHermitian : Measure ℝ).real (Set.Icc 0 (ε / 2)) ≤
      (W.spectralMeasure hW : Measure ℝ).real (Set.Ioc (b - ε) (b + ε)) := by
  subst hWBE
  exact spectralMeasure_real_Ioc_add_posSemidef_ge hB hE b ε

end Papers.arxiv_2408_10068
