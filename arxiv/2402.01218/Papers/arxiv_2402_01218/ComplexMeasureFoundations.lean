module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Lonigro, Fattah Sakuldee, Łukasz
   Cywiński, Dariusz Chruściński, Piotr Szańkowski, "Double or nothing: a Kolmogorov extension
   theorem for multitime (bi)probabilities in quantum mechanics", arXiv:2402.01218 (v1),
   https://arxiv.org/abs/2402.01218, DOI: https://doi.org/10.22331/q-2024-08-27-1447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.Variation.Regular
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Complex Measure Foundations for Multitime (Bi)Probabilities

This module formalizes the complex-measure prerequisites from Appendices A.1 and A.3 of
Lonigro, Sakuldee, Cywiński, Chruściński, and Szańkowski, *Double or nothing: a Kolmogorov
extension theorem for multitime (bi)probabilities in quantum mechanics* (`arXiv:2402.01218v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_01218.norm_complexMeasure_apply_le_variation`,
  `Papers.arxiv_2402_01218.complexMeasure_integral_indicator_one`: basic variation bound and
  unit-indicator evaluation for complex measures.
* `Papers.arxiv_2402_01218.complexMeasure_polar_decomposition`: polar decomposition of a complex
  measure relative to its variation measure, with everywhere-bounded measurable phase `‖h x‖ ≤ 1`.
* `Papers.arxiv_2402_01218.norm_complexMeasure_integral_le`: triangle inequality bounding the
  norm of a complex-measure integral by the Bochner integral of the norm against the variation.
* `Papers.arxiv_2402_01218.complexMeasure_dominated_convergence`: dominated convergence theorem
  for complex measures proved via polar decomposition and Bochner dominated convergence.
* `Papers.arxiv_2402_01218.IsPositiveComplexMeasure`,
  `Papers.arxiv_2402_01218.IsPositiveFunctional`,
  `Papers.arxiv_2402_01218.riesz_markov_exists_unique`,
  `Papers.arxiv_2402_01218.riesz_markov_norm_eq`,
  `Papers.arxiv_2402_01218.riesz_markov_positive_iff`,
  `Papers.arxiv_2402_01218.riesz_markov_complex`,
  `Papers.arxiv_2402_01218.continuous_integral_of_regular_complexMeasure`:
  complex Riesz–Markov representation theorem on compact Hausdorff spaces, including positivity
  equivalence, operator norm equality with total variation, and the converse correspondence.
* `Papers.arxiv_2402_01218.eq_of_integral_boundedContinuous_eq`,
  `Papers.arxiv_2402_01218.eq_of_integral_continuous_real_eq`:
  measure-determining lemma for regular complex Borel measures on metric spaces.
* `Papers.arxiv_2402_01218.trimComplexMeasure`: restriction of a complex measure to a coarser
  `σ`-algebra, with application, pushforward, variation, and positivity lemmas.

## Source correspondence

* Source paper: `arXiv:2402.01218v1` (`manuscript.tex`).
* Appendix A.1 (`\label{def:sigma_algebra}`, and Dominated Convergence Theorem at
  `manuscript.tex:933-945`) ↔
  Mathlib `MeasurableSpace`, `MeasurableSpace.pi`, `MeasureTheory.ComplexMeasure`,
  `VectorMeasure.variation`, `norm_complexMeasure_apply_le_variation`,
  `complexMeasure_integral_indicator_one`, `complexMeasure_polar_decomposition`,
  `norm_complexMeasure_integral_le`, and `complexMeasure_dominated_convergence`.
* Appendix A.3 ↔ `IsPositiveComplexMeasure`, `IsPositiveFunctional`,
  `riesz_markov_exists_unique`, `riesz_markov_norm_eq`, `riesz_markov_positive_iff`,
  `riesz_markov_complex`, `continuous_integral_of_regular_complexMeasure`,
  `eq_of_integral_boundedContinuous_eq`, `eq_of_integral_continuous_real_eq`, and
  `trimComplexMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01218

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

section BasicIntegralAPI

variable {M : Type*} [MeasurableSpace M]

/-- The norm of a complex measure evaluated on any set is bounded by its variation measure. -/
theorem norm_complexMeasure_apply_le_variation (ν : ComplexMeasure M) (s : Set M) :
    ‖ν s‖ ≤ ν.variation.real s := by
  have : IsFiniteMeasure ν.variation := VectorMeasure.isFiniteMeasure_variation ν
  simpa [measureReal_def] using VectorMeasure.norm_measure_le_variation (μ := ν) (E := s)

/-- Integrating the unit indicator of a measurable set recovers the complex measure of that
set. -/
theorem complexMeasure_integral_indicator_one (ν : ComplexMeasure M)
    {s : Set M} (hs : MeasurableSet s) :
    ∫ᵛ x, s.indicator (fun _ : M ↦ (1 : ℂ)) x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] = ν s := by
  have : IsFiniteMeasure ν.variation := VectorMeasure.isFiniteMeasure_variation ν
  simpa using VectorMeasure.integral_indicator_const (μ := ν) (B := ContinuousLinearMap.mul ℝ ℂ)
    (1 : ℂ) hs

end BasicIntegralAPI

section PolarDecompositionAndDCT

variable {M : Type*} [MeasurableSpace M]

/-- Polar decomposition of a complex measure: there exists a measurable phase function
`h : M → ℂ` with `‖h x‖ ≤ 1` everywhere and `‖h x‖ = 1` almost everywhere with respect to
`ν.variation`, such that every complex-measure integral reduces to a Bochner integral against
`ν.variation` weighted by `h`. -/
theorem complexMeasure_polar_decomposition (ν : ComplexMeasure M) :
    ∃ h : M → ℂ, Measurable h ∧ (∀ x, ‖h x‖ ≤ 1) ∧ (∀ᵐ x ∂ν.variation, ‖h x‖ = 1) ∧
      (∀ f : M → ℂ,
        ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] = ∫ x, f x * h x ∂ν.variation) := by
  have : IsFiniteMeasure ν.variation := VectorMeasure.isFiniteMeasure_variation ν
  let h₀ : M → ℂ := VectorMeasure.scalarRNDeriv ν ν.variation
  have hh₀_meas : Measurable h₀ := VectorMeasure.measurable_scalarRNDeriv ν ν.variation
  have hh₀_int : Integrable h₀ ν.variation := VectorMeasure.integrable_scalarRNDeriv ν ν.variation
  have hh₀_ae : ∀ᵐ x ∂ν.variation, ‖h₀ x‖ = 1 :=
    VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν
  have hh₀_dens : ν.variation.withDensityᵥ h₀ = ν :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv ν ν.variation Measure.AbsolutelyContinuous.rfl
  let h : M → ℂ := fun x ↦ if ‖h₀ x‖ ≤ 1 then h₀ x else 0
  have hh_meas : Measurable h :=
    Measurable.ite (measurableSet_le hh₀_meas.norm measurable_const) hh₀_meas measurable_const
  have hh_le : ∀ x, ‖h x‖ ≤ 1 := by
    intro x
    change ‖if ‖h₀ x‖ ≤ 1 then h₀ x else 0‖ ≤ 1
    split_ifs with hx
    · exact hx
    · simp
  have hh_ae_eq : h₀ =ᵐ[ν.variation] h := by
    filter_upwards [hh₀_ae] with x hx
    change h₀ x = if ‖h₀ x‖ ≤ 1 then h₀ x else 0
    have hle : ‖h₀ x‖ ≤ 1 := hx.le
    simp only [hle, ↓reduceIte]
  have hh_ae_one : ∀ᵐ x ∂ν.variation, ‖h x‖ = 1 := by
    filter_upwards [hh₀_ae, hh_ae_eq] with x hx hEq
    rw [← hEq, hx]
  refine ⟨h, hh_meas, hh_le, hh_ae_one, fun f ↦ ?_⟩
  conv_lhs => rw [← hh₀_dens]
  rw [VectorMeasure.integral_mul_withDensityᵥ hh₀_int]
  refine integral_congr_ae ?_
  filter_upwards [hh_ae_eq] with x hEq
  rw [hEq]

/-- Triangle inequality for complex-measure integrals: the norm of the integral of `f` against
`ν` is bounded above by the Bochner integral of `‖f‖` against `ν.variation`. -/
theorem norm_complexMeasure_integral_le (ν : ComplexMeasure M) (f : M → ℂ) :
    ‖∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]‖ ≤ ∫ x, ‖f x‖ ∂ν.variation := by
  obtain ⟨h, _, _, hh_ae, hh_int⟩ := complexMeasure_polar_decomposition ν
  rw [hh_int f]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards [hh_ae] with x hx
  rw [norm_mul, hx, mul_one]

/-- Dominated convergence theorem for complex measures: a pointwise convergent sequence of
measurable complex-valued functions dominated by a `ν.variation`-integrable real function has
convergent complex-measure integrals. -/
theorem complexMeasure_dominated_convergence (ν : ComplexMeasure M)
    {f_seq : ℕ → M → ℂ} {f : M → ℂ} {g : M → ℝ}
    (hf_meas : ∀ n, Measurable (f_seq n))
    (hg_int : Integrable g ν.variation)
    (hbound : ∀ n x, ‖f_seq n x‖ ≤ g x)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ f_seq n x) Filter.atTop (nhds (f x))) :
    Filter.Tendsto (fun n ↦ ∫ᵛ x, f_seq n x ∂[ContinuousLinearMap.mul ℝ ℂ; ν])
      Filter.atTop (nhds (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν])) := by
  obtain ⟨h, hh_meas, hh_le, _, hh_int⟩ := complexMeasure_polar_decomposition ν
  simp_rw [hh_int]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence g
    (fun n ↦ ((hf_meas n).mul hh_meas).aestronglyMeasurable) hg_int ?_ ?_
  · intro n
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hh_le x)).trans (hbound n x)
  · exact Filter.Eventually.of_forall fun x ↦ (htend x).mul tendsto_const_nhds

end PolarDecompositionAndDCT

section PositiveComplexMeasures

variable {M : Type*} [MeasurableSpace M]

/-- A complex measure is positive if it takes nonnegative real values (with zero imaginary part)
on every measurable set. -/
def IsPositiveComplexMeasure (ν : ComplexMeasure M) : Prop :=
  ∀ s : Set M, MeasurableSet s → 0 ≤ ν s

/-- Unfolding characterization of `IsPositiveComplexMeasure` in terms of the partial order on
`ℂ`. -/
@[simp, grind =]
theorem isPositiveComplexMeasure_iff {ν : ComplexMeasure M} :
    IsPositiveComplexMeasure ν ↔ ∀ s : Set M, MeasurableSet s → 0 ≤ ν s :=
  Iff.rfl

/-- Componentwise characterization of `IsPositiveComplexMeasure` via real and imaginary parts. -/
theorem isPositiveComplexMeasure_iff_re_im {ν : ComplexMeasure M} :
    IsPositiveComplexMeasure ν ↔
      ∀ s : Set M, MeasurableSet s → 0 ≤ (ν s).re ∧ (ν s).im = 0 := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [Complex.nonneg_iff, eq_comm]

/-- A positive complex measure agrees with its variation measure on every measurable set. -/
theorem complexMeasure_apply_eq_variation_of_isPositive {ν : ComplexMeasure M}
    (hpos : IsPositiveComplexMeasure ν) {s : Set M} (hs : MeasurableSet s) :
    ν s = (ν.variation.real s : ℂ) := by
  have him : ComplexMeasure.im ν = 0 := by
    ext t ht
    exact (isPositiveComplexMeasure_iff_re_im.mp hpos t ht).2
  have hre_nonneg : 0 ≤[Set.univ] ComplexMeasure.re ν := by
    intro t ht
    rw [VectorMeasure.restrict_zero, VectorMeasure.restrict_apply _ MeasurableSet.univ ht,
      Set.inter_univ]
    exact (isPositiveComplexMeasure_iff_re_im.mp hpos t ht).1
  let μ : Measure M :=
    (ComplexMeasure.re ν).toMeasureOfZeroLE Set.univ MeasurableSet.univ hre_nonneg
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hre_eq : ComplexMeasure.re ν = μ.toSignedMeasure := by
    ext t ht
    rw [Measure.toSignedMeasure_apply_measurable ht, measureReal_def]
    simp [μ, SignedMeasure.toMeasureOfZeroLE_apply _ _ _ ht]
  have hν_eq : ν = VectorMeasure.scalarMeasureOfReal (ComplexMeasure.re ν) := by
    have hdecomp := VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart (𝕜 := ℂ) ν
    rw [VectorMeasure.scalarMeasureRealPart_eq_re, VectorMeasure.scalarMeasureImagPart_eq_im,
      him, map_zero, smul_zero, add_zero] at hdecomp
    exact hdecomp.symm
  have hvar : ν.variation = μ := by
    rw [hν_eq, VectorMeasure.variation_scalarMeasureOfReal, hre_eq,
      Measure.variation_toSignedMeasure]
  rw [hvar]
  have hre_s : (ν s).re = μ.real s := by
    change (ComplexMeasure.re ν) s = μ.real s
    rw [hre_eq, Measure.toSignedMeasure_apply_measurable hs]
  have him_s : (ν s).im = 0 := (isPositiveComplexMeasure_iff_re_im.mp hpos s hs).2
  exact Complex.ext (by simp [hre_s]) (by simp [him_s])

/-- A complex measure is positive if and only if it is induced by a finite positive measure. -/
theorem isPositiveComplexMeasure_iff_exists_measure (ν : ComplexMeasure M) :
    IsPositiveComplexMeasure ν ↔
      ∃ μ : Measure M, IsFiniteMeasure μ ∧
        ∀ s : Set M, MeasurableSet s → ν s = (μ.real s : ℂ) := by
  constructor
  · intro hpos
    exact ⟨ν.variation, VectorMeasure.isFiniteMeasure_variation ν,
      fun s hs ↦ complexMeasure_apply_eq_variation_of_isPositive hpos hs⟩
  · rintro ⟨μ, _, hμ⟩ s hs
    rw [hμ s hs]
    exact Complex.zero_le_real.mpr measureReal_nonneg

/-- Integration against a positive complex measure coincides with Bochner integration against its
variation measure. -/
theorem complexMeasure_integral_eq_variation_of_isPositive {ν : ComplexMeasure M}
    (hpos : IsPositiveComplexMeasure ν) (f : M → ℂ) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] = ∫ x, f x ∂ν.variation := by
  have : IsFiniteMeasure ν.variation := VectorMeasure.isFiniteMeasure_variation ν
  have hdens : ν.variation.withDensityᵥ (fun _ : M ↦ (1 : ℂ)) = ν := by
    ext s hs
    rw [MeasureTheory.withDensityᵥ_one_apply hs,
      complexMeasure_apply_eq_variation_of_isPositive hpos hs]
    simp
  conv_lhs => rw [← hdens]
  exact VectorMeasure.integral_mul_withDensityᵥ_one f

end PositiveComplexMeasures

section RieszMarkov

/-- A bounded complex-linear functional on `C(X, ℂ)` is positive if it maps pointwise nonnegative
continuous functions to nonnegative real numbers (viewed in `ℂ`). -/
def IsPositiveFunctional {X : Type*} [TopologicalSpace X]
    (ℰ : StrongDual ℂ C(X, ℂ)) : Prop :=
  ∀ f : C(X, ℂ), (∀ x, 0 ≤ f x) → 0 ≤ ℰ f

/-- Unfolding characterization of `IsPositiveFunctional`. -/
@[simp, grind =]
theorem isPositiveFunctional_iff {X : Type*} [TopologicalSpace X]
    {ℰ : StrongDual ℂ C(X, ℂ)} :
    IsPositiveFunctional ℰ ↔ ∀ f : C(X, ℂ), (∀ x, 0 ≤ f x) → 0 ≤ ℰ f :=
  Iff.rfl

private def ofRealContinuousMap {X : Type*} [TopologicalSpace X] (g : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩

private lemma ofRealContinuousMap_add {X : Type*} [TopologicalSpace X] (g₁ g₂ : C(X, ℝ)) :
    ofRealContinuousMap (g₁ + g₂) = ofRealContinuousMap g₁ + ofRealContinuousMap g₂ := by
  ext x
  simp [ofRealContinuousMap]

private lemma ofRealContinuousMap_sub {X : Type*} [TopologicalSpace X] (g₁ g₂ : C(X, ℝ)) :
    ofRealContinuousMap (g₁ - g₂) = ofRealContinuousMap g₁ - ofRealContinuousMap g₂ := by
  ext x
  simp [ofRealContinuousMap]

private lemma ofRealContinuousMap_smul {X : Type*} [TopologicalSpace X] (c : ℝ) (g : C(X, ℝ)) :
    ofRealContinuousMap (c • g) = (c : ℂ) • ofRealContinuousMap g := by
  ext x
  simp [ofRealContinuousMap]

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Existence and uniqueness of the regular complex Borel measure representing a bounded linear
functional on `C(M, ℂ)` for a compact Hausdorff space `M`. -/
theorem riesz_markov_exists_unique (ℰ : StrongDual ℂ C(M, ℂ)) :
    ∃! ν : ComplexMeasure M, ν.variation.Regular ∧
      (∀ f : C(M, ℂ), ℰ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) := by
  let μ_reg : VectorMeasure.regularSubmodule M ℂ :=
    ComplexRadon.toDualLinearIsometryEquiv.symm ℰ
  refine ⟨(μ_reg : ComplexMeasure M),
    ⟨VectorMeasure.mem_regularSubmodule.mp μ_reg.2, fun f ↦ ?_⟩, ?_⟩
  · have hsymm := ComplexRadon.toDualLinearIsometryEquiv.apply_symm_apply ℰ
    calc
      ℰ f = ComplexRadon.toDualLinearIsometryEquiv μ_reg f := by rw [hsymm]
      _ = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; (μ_reg : ComplexMeasure M)] :=
        ComplexRadon.toDualLinearIsometryEquiv_apply μ_reg f
  · rintro ν' ⟨hreg', hrepr'⟩
    have : ν'.variation.Regular := hreg'
    have : (μ_reg : ComplexMeasure M).variation.Regular :=
      VectorMeasure.mem_regularSubmodule.mp μ_reg.2
    refine VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ ?_
    rw [← hrepr' f]
    have hsymm := ComplexRadon.toDualLinearIsometryEquiv.apply_symm_apply ℰ
    calc
      ℰ f = ComplexRadon.toDualLinearIsometryEquiv μ_reg f := by rw [hsymm]
      _ = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; (μ_reg : ComplexMeasure M)] :=
        ComplexRadon.toDualLinearIsometryEquiv_apply μ_reg f

/-- Operator norm equality in the complex Riesz–Markov theorem: the norm of a bounded linear
functional on `C(M, ℂ)` equals the total variation of its representing regular complex measure. -/
theorem riesz_markov_norm_eq (ℰ : StrongDual ℂ C(M, ℂ))
    (ν : ComplexMeasure M) [ν.variation.Regular]
    (hrepr : ∀ f : C(M, ℂ), ℰ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) :
    ‖ℰ‖ = ν.variation.real Set.univ := by
  let μ_reg : VectorMeasure.regularSubmodule M ℂ :=
    ⟨ν, VectorMeasure.mem_regularSubmodule.mpr inferInstance⟩
  have hEq : ComplexRadon.toDualLinearIsometryEquiv μ_reg = ℰ := by
    ext f
    rw [ComplexRadon.toDualLinearIsometryEquiv_apply, hrepr f]
  calc
    ‖ℰ‖ = ‖ComplexRadon.toDualLinearIsometryEquiv μ_reg‖ := by rw [hEq]
    _ = ‖μ_reg‖ := ComplexRadon.toDualLinearIsometryEquiv.norm_map μ_reg
    _ = ν.variation.real Set.univ := VectorMeasure.regularSubmodule.norm_def μ_reg

/-- Positivity correspondence in the complex Riesz–Markov theorem: a bounded linear functional on
`C(M, ℂ)` is positive if and only if its representing regular complex Borel measure is
positive. -/
theorem riesz_markov_positive_iff (ℰ : StrongDual ℂ C(M, ℂ))
    (ν : ComplexMeasure M) [ν.variation.Regular]
    (hrepr : ∀ f : C(M, ℂ), ℰ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) :
    IsPositiveFunctional ℰ ↔ IsPositiveComplexMeasure ν := by
  constructor
  · intro hpos
    have hreal_nonneg : ∀ g : C(M, ℝ), 0 ≤ g → 0 ≤ ℰ (ofRealContinuousMap g) := by
      intro g hg
      exact hpos (ofRealContinuousMap g) fun x ↦ Complex.zero_le_real.mpr (hg x)
    have hreal_im_zero : ∀ g : C(M, ℝ), (ℰ (ofRealContinuousMap g)).im = 0 := by
      intro g
      let gp : C(M, ℝ) := g ⊔ 0
      let gn : C(M, ℝ) := (-g) ⊔ 0
      have hdecomp : g = gp - gn := by
        ext x
        change g x = max (g x) 0 - max (-g x) 0
        rcases le_total 0 (g x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
      have hgp : (ℰ (ofRealContinuousMap gp)).im = 0 :=
        (Complex.nonneg_iff.mp (hreal_nonneg gp le_sup_right)).2.symm
      have hgn : (ℰ (ofRealContinuousMap gn)).im = 0 :=
        (Complex.nonneg_iff.mp (hreal_nonneg gn le_sup_right)).2.symm
      rw [hdecomp, ofRealContinuousMap_sub, map_sub, Complex.sub_im, hgp, hgn, sub_zero]
    let L : C(M, ℝ) →ₗ[ℝ] ℝ :=
      { toFun g := (ℰ (ofRealContinuousMap g)).re
        map_add' g₁ g₂ := by rw [ofRealContinuousMap_add, map_add, Complex.add_re]
        map_smul' c g := by
          rw [ofRealContinuousMap_smul, map_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply,
            smul_eq_mul] }
    have hL_pos : ∀ g : C(M, ℝ), 0 ≤ g → 0 ≤ L g := fun g hg ↦
      (Complex.nonneg_iff.mp (hreal_nonneg g hg)).1
    obtain ⟨μ, hμ_reg, hμ_int⟩ := LinearMap.exists_regular_integral_eq L hL_pos
    have : μ.Regular := hμ_reg
    have : IsFiniteMeasure μ := inferInstance
    let ν' : ComplexMeasure M := μ.withDensityᵥ (fun _ : M ↦ (1 : ℂ))
    have hν'_var : ν'.variation = μ := Measure.variation_withDensityᵥ_one
    have : ν'.variation.Regular := by rwa [hν'_var]
    have hν'_eq : ν = ν' := by
      refine VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ ?_
      rw [← hrepr f]
      let u : C(M, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
      let v : C(M, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
      have hf_eq : f = ofRealContinuousMap u + Complex.I • ofRealContinuousMap v := by
        ext x
        change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
        rw [mul_comm Complex.I]
        exact (Complex.re_add_im (f x)).symm
      have heval : ∀ g : C(M, ℝ),
          ℰ (ofRealContinuousMap g) =
            ∫ᵛ x, ofRealContinuousMap g x ∂[ContinuousLinearMap.mul ℝ ℂ; ν'] := by
        intro g
        rw [VectorMeasure.integral_mul_withDensityᵥ_one]
        have hint_re : ∫ x, ofRealContinuousMap g x ∂μ = ((∫ x, g x ∂μ : ℝ) : ℂ) :=
          integral_complex_ofReal (μ := μ) (f := fun x ↦ g x)
        rw [hint_re, hμ_int g]
        exact Complex.ext (by simp [L]) (by simp [hreal_im_zero g])
      have hu_int : ν'.Integrable (fun x ↦ ofRealContinuousMap u x) := by
        have : IsFiniteMeasure ν'.variation := VectorMeasure.isFiniteMeasure_variation ν'
        exact (ofRealContinuousMap u).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hv_int : ν'.Integrable (fun x ↦ (Complex.I • ofRealContinuousMap v) x) := by
        have : IsFiniteMeasure ν'.variation := VectorMeasure.isFiniteMeasure_variation ν'
        exact (Complex.I • ofRealContinuousMap v).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hf_eq, map_add, map_smul, heval u, heval v]
      have hadd := VectorMeasure.integral_fun_add (B := ContinuousLinearMap.mul ℝ ℂ) hu_int hv_int
      have hsmul :
          ∫ᵛ x, (Complex.I • ofRealContinuousMap v) x ∂[ContinuousLinearMap.mul ℝ ℂ; ν'] =
            Complex.I * ∫ᵛ x, ofRealContinuousMap v x ∂[ContinuousLinearMap.mul ℝ ℂ; ν'] := by
        simpa [ContinuousMap.smul_apply, smul_eq_mul] using
          VectorMeasure.integral_const_mul ν' Complex.I (fun x ↦ ofRealContinuousMap v x)
      have hrhs :
          ∫ᵛ x, (ofRealContinuousMap u + Complex.I • ofRealContinuousMap v) x
            ∂[ContinuousLinearMap.mul ℝ ℂ; ν'] =
          ∫ᵛ x, ofRealContinuousMap u x + (Complex.I • ofRealContinuousMap v) x
            ∂[ContinuousLinearMap.mul ℝ ℂ; ν'] := rfl
      rw [hrhs, hadd, hsmul, smul_eq_mul]
    rw [hν'_eq]
    intro s hs
    rw [MeasureTheory.withDensityᵥ_one_apply hs]
    exact Complex.zero_le_real.mpr measureReal_nonneg
  · intro hpos f hf
    rw [hrepr f, complexMeasure_integral_eq_variation_of_isPositive hpos]
    have hf_re : (fun x ↦ f x) = fun x ↦ ((f x).re : ℂ) := by
      funext x
      have hx := Complex.nonneg_iff.mp (hf x)
      exact Complex.ext rfl (by simp [hx.2.symm])
    rw [hf_re, integral_complex_ofReal]
    exact Complex.zero_le_real.mpr <| integral_nonneg fun x ↦ (Complex.nonneg_iff.mp (hf x)).1

/-- Complex Riesz–Markov representation theorem on a compact Hausdorff space: every bounded
complex-linear functional on `C(M, ℂ)` is represented by a unique regular complex Borel measure,
positivity of the functional is equivalent to positivity of the measure, and the operator norm
equals the total variation. -/
theorem riesz_markov_complex (ℰ : StrongDual ℂ C(M, ℂ)) :
    ∃! ν : ComplexMeasure M, ν.variation.Regular ∧
      (∀ f : C(M, ℂ), ℰ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) ∧
      (IsPositiveFunctional ℰ ↔ IsPositiveComplexMeasure ν) ∧
      ‖ℰ‖ = ν.variation.real Set.univ := by
  obtain ⟨ν, ⟨hreg, hrepr⟩, huniq⟩ := riesz_markov_exists_unique ℰ
  have : ν.variation.Regular := hreg
  refine ⟨ν, ⟨hreg, hrepr, riesz_markov_positive_iff ℰ ν hrepr,
    riesz_markov_norm_eq ℰ ν hrepr⟩, ?_⟩
  rintro ν' ⟨hreg', hrepr', _, _⟩
  exact huniq ν' ⟨hreg', hrepr'⟩

/-- Converse of the complex Riesz–Markov theorem: every regular complex Borel measure on a compact
Hausdorff space defines a unique bounded complex-linear functional on `C(M, ℂ)` via integration,
preserving positivity and equating operator norm with total variation. -/
theorem continuous_integral_of_regular_complexMeasure (ν : ComplexMeasure M)
    [ν.variation.Regular] :
    ∃! ℰ : StrongDual ℂ C(M, ℂ),
      (∀ f : C(M, ℂ), ℰ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) ∧
      (IsPositiveFunctional ℰ ↔ IsPositiveComplexMeasure ν) ∧
      ‖ℰ‖ = ν.variation.real Set.univ := by
  let ℰ : StrongDual ℂ C(M, ℂ) := ν.integralContinuousMap
  have hrepr : ∀ f : C(M, ℂ), ℰ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] :=
    fun f ↦ VectorMeasure.integralContinuousMap_apply ν f
  refine ⟨ℰ, ⟨hrepr, riesz_markov_positive_iff ℰ ν hrepr,
    riesz_markov_norm_eq ℰ ν hrepr⟩, ?_⟩
  rintro ℰ' ⟨hrepr', _, _⟩
  ext f
  rw [hrepr' f, hrepr f]

end RieszMarkov

section MeasureDetermining

private def closedApproxFun {M : Type*} [MetricSpace M] (A : Set M) (n : ℕ) :
    BoundedContinuousFunction M ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x A),
      continuous_const.max
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt A)))⟩
    1
    (fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]
      have hx0 : 0 ≤ max (0 : ℝ) (1 - ((n : ℝ) + 1) * Metric.infDist x A) := le_max_left _ _
      have hx1 : max (0 : ℝ) (1 - ((n : ℝ) + 1) * Metric.infDist x A) ≤ 1 :=
        max_le zero_le_one (sub_le_self 1 (mul_nonneg (by positivity) Metric.infDist_nonneg))
      have hy0 : 0 ≤ max (0 : ℝ) (1 - ((n : ℝ) + 1) * Metric.infDist y A) := le_max_left _ _
      have hy1 : max (0 : ℝ) (1 - ((n : ℝ) + 1) * Metric.infDist y A) ≤ 1 :=
        max_le zero_le_one (sub_le_self 1 (mul_nonneg (by positivity) Metric.infDist_nonneg))
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith)

private lemma closedApproxFun_nonneg {M : Type*} [MetricSpace M] (A : Set M) (n : ℕ) (x : M) :
    0 ≤ closedApproxFun A n x :=
  le_max_left _ _

private lemma closedApproxFun_le_one {M : Type*} [MetricSpace M] (A : Set M) (n : ℕ) (x : M) :
    closedApproxFun A n x ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (mul_nonneg (by positivity) Metric.infDist_nonneg))

private lemma tendsto_closedApproxFun_indicator {M : Type*} [MetricSpace M]
    {A : Set M} (hA : IsClosed A) (hAne : A.Nonempty) (x : M) :
    Filter.Tendsto (fun n ↦ ((closedApproxFun A n x : ℝ) : ℂ)) Filter.atTop
      (nhds (A.indicator (fun _ : M ↦ (1 : ℂ)) x)) := by
  by_cases hx : x ∈ A
  · have hconst : (fun n ↦ ((closedApproxFun A n x : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
      funext n
      change ((max (0 : ℝ) (1 - ((n : ℝ) + 1) * Metric.infDist x A) : ℝ) : ℂ) = 1
      rw [Metric.infDist_zero_of_mem hx, mul_zero, sub_zero, max_eq_right zero_le_one,
        Complex.ofReal_one]
    rw [hconst, Set.indicator_of_mem hx]
    exact tendsto_const_nhds
  · have hd_pos : 0 < Metric.infDist x A := by
      refine lt_of_le_of_ne Metric.infDist_nonneg ?_
      intro h0
      exact hx ((hA.mem_iff_infDist_zero hAne).mpr h0.symm)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x A)
    have hev : (fun n ↦ ((closedApproxFun A n x : ℝ) : ℂ)) =ᶠ[Filter.atTop] fun _ ↦ (0 : ℂ) := by
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      change ((max (0 : ℝ) (1 - ((n : ℝ) + 1) * Metric.infDist x A) : ℝ) : ℂ) = 0
      have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hmul : 1 < ((n : ℝ) + 1) * Metric.infDist x A := by
        have hlt : 1 / Metric.infDist x A < (n : ℝ) + 1 := by linarith
        exact (div_lt_iff₀ hd_pos).mp hlt
      rw [max_eq_left (by linarith), Complex.ofReal_zero]
    rw [Set.indicator_of_notMem hx]
    exact tendsto_const_nhds.congr' hev.symm

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Measure-determining lemma on metric spaces: two regular complex Borel measures whose integrals
coincide on all bounded real-valued continuous functions are equal. -/
theorem eq_of_integral_boundedContinuous_eq {ν₁ ν₂ : ComplexMeasure M}
    [ν₁.variation.Regular] [ν₂.variation.Regular]
    (h : ∀ f : BoundedContinuousFunction M ℝ,
      ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν₁] =
        ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν₂]) :
    ν₁ = ν₂ := by
  have : IsFiniteMeasure ν₁.variation := VectorMeasure.isFiniteMeasure_variation ν₁
  have : IsFiniteMeasure ν₂.variation := VectorMeasure.isFiniteMeasure_variation ν₂
  have hclosed : ∀ A : Set M, IsClosed A → ν₁ A = ν₂ A := by
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    · have hf_meas : ∀ n : ℕ, Measurable (fun x : M ↦ ((closedApproxFun A n x : ℝ) : ℂ)) :=
        fun n ↦ (Complex.continuous_ofReal.comp (closedApproxFun A n).continuous).measurable
      have hbound : ∀ n x, ‖((closedApproxFun A n x : ℝ) : ℂ)‖ ≤ (1 : ℝ) := by
        intro n x
        rw [Complex.norm_real, Real.norm_of_nonneg (closedApproxFun_nonneg A n x)]
        exact closedApproxFun_le_one A n x
      have ht₁ := complexMeasure_dominated_convergence ν₁ hf_meas (integrable_const (1 : ℝ))
        hbound (tendsto_closedApproxFun_indicator hA hAne)
      have ht₂ := complexMeasure_dominated_convergence ν₂ hf_meas (integrable_const (1 : ℝ))
        hbound (tendsto_closedApproxFun_indicator hA hAne)
      have hseq :
          (fun n ↦ ∫ᵛ x, ((closedApproxFun A n x : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν₁]) =
          fun n ↦ ∫ᵛ x, ((closedApproxFun A n x : ℝ) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν₂] :=
        funext fun n ↦ h (closedApproxFun A n)
      rw [hseq] at ht₁
      have heq_int := tendsto_nhds_unique ht₁ ht₂
      rwa [complexMeasure_integral_indicator_one ν₁ hA.measurableSet,
        complexMeasure_integral_indicator_one ν₂ hA.measurableSet] at heq_int
  ext A hA
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hδ : ENNReal.ofReal (ε / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨K₁, hK₁A, _, hK₁cl, hK₁lt⟩ :=
    hA.exists_isCompact_isClosed_sdiff_lt (measure_ne_top ν₁.variation A) hδ
  obtain ⟨K₂, hK₂A, _, hK₂cl, hK₂lt⟩ :=
    hA.exists_isCompact_isClosed_sdiff_lt (measure_ne_top ν₂.variation A) hδ
  let A' : Set M := K₁ ∪ K₂
  have hA'sub : A' ⊆ A := Set.union_subset hK₁A hK₂A
  have hA'cl : IsClosed A' := hK₁cl.union hK₂cl
  have hdiff₁ : ν₁.variation (A \ A') < ENNReal.ofReal (ε / 2) :=
    lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_right Set.subset_union_left)) hK₁lt
  have hdiff₂ : ν₂.variation (A \ A') < ENNReal.ofReal (ε / 2) :=
    lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_right Set.subset_union_right)) hK₂lt
  have hsplit₁ : ν₁ A = ν₁ A' + ν₁ (A \ A') := by
    have hunion : A' ∪ (A \ A') = A := Set.union_sdiff_cancel hA'sub
    conv_lhs => rw [← hunion]
    exact VectorMeasure.of_union disjoint_sdiff_self_right hA'cl.measurableSet
      (hA.diff hA'cl.measurableSet)
  have hsplit₂ : ν₂ A = ν₂ A' + ν₂ (A \ A') := by
    have hunion : A' ∪ (A \ A') = A := Set.union_sdiff_cancel hA'sub
    conv_lhs => rw [← hunion]
    exact VectorMeasure.of_union disjoint_sdiff_self_right hA'cl.measurableSet
      (hA.diff hA'cl.measurableSet)
  have hsub : ν₁ A - ν₂ A = ν₁ (A \ A') - ν₂ (A \ A') := by
    rw [hsplit₁, hsplit₂, hclosed A' hA'cl]
    ring
  have hreal₁ : ν₁.variation.real (A \ A') < ε / 2 := calc
    ν₁.variation.real (A \ A') = (ν₁.variation (A \ A')).toReal := rfl
    _ < (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hdiff₁
    _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
  have hreal₂ : ν₂.variation.real (A \ A') < ε / 2 := calc
    ν₂.variation.real (A \ A') = (ν₂.variation (A \ A')).toReal := rfl
    _ < (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hdiff₂
    _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
  calc
    ‖ν₁ A - ν₂ A‖ = ‖ν₁ (A \ A') - ν₂ (A \ A')‖ := by rw [hsub]
    _ ≤ ‖ν₁ (A \ A')‖ + ‖ν₂ (A \ A')‖ := norm_sub_le _ _
    _ ≤ ν₁.variation.real (A \ A') + ν₂.variation.real (A \ A') :=
      add_le_add (norm_complexMeasure_apply_le_variation ν₁ _)
        (norm_complexMeasure_apply_le_variation ν₂ _)
    _ ≤ ε := by linarith

/-- Measure-determining lemma on metric spaces for all real-valued continuous functions: two
regular complex Borel measures whose integrals coincide on all real-valued continuous functions
are equal. -/
theorem eq_of_integral_continuous_real_eq {ν₁ ν₂ : ComplexMeasure M}
    [ν₁.variation.Regular] [ν₂.variation.Regular]
    (h : ∀ f : C(M, ℝ),
      ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν₁] =
        ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν₂]) :
    ν₁ = ν₂ :=
  eq_of_integral_boundedContinuous_eq fun f ↦ h f.toContinuousMap

end MeasureDetermining

section TrimComplexMeasure

/-- Restriction of a complex measure from a finer `σ`-algebra `m₂` to a coarser `σ`-algebra
`m₁ ≤ m₂`. -/
def trimComplexMeasure {α : Type*} {m₁ m₂ : MeasurableSpace α} (hm : m₁ ≤ m₂)
    (ν : @ComplexMeasure α m₂) : @ComplexMeasure α m₁ :=
  @VectorMeasure.mk α m₁ ℂ _ _
    (fun s ↦ @ite ℂ (MeasurableSet[m₁] s) (Classical.propDecidable _) (ν s) 0)
    (by
      have hempty : MeasurableSet[m₁] (∅ : Set α) := @MeasurableSet.empty α m₁
      simp only [hempty, ↓reduceIte]
      exact ν.empty')
    (fun s hs ↦ by simp only [hs, ↓reduceIte])
    (fun f hf hdisj ↦ by
      have hunion : MeasurableSet[m₁] (⋃ i, f i) := @MeasurableSet.iUnion α ℕ m₁ _ f hf
      simp only [hunion, ↓reduceIte]
      have hfun :
          (fun i ↦ @ite ℂ (MeasurableSet[m₁] (f i)) (Classical.propDecidable _) (ν (f i)) 0) =
            fun i ↦ ν (f i) := by
        funext i
        simp only [hf i, ↓reduceIte]
      rw [hfun]
      exact ν.m_iUnion' (f := f) (fun i ↦ hm (f i) (hf i)) hdisj)

/-- On sets measurable in the coarser `σ`-algebra, `trimComplexMeasure` agrees with the original
complex measure. -/
@[simp]
theorem trimComplexMeasure_apply {α : Type*} {m₁ m₂ : MeasurableSpace α} (hm : m₁ ≤ m₂)
    (ν : @ComplexMeasure α m₂) {s : Set α} (hs : MeasurableSet[m₁] s) :
    trimComplexMeasure hm ν s = ν s := by
  change (@ite ℂ (MeasurableSet[m₁] s) (Classical.propDecidable _) (ν s) 0) = ν s
  simp only [hs, ↓reduceIte]

/-- Pushing forward a trimmed complex measure along a map measurable with respect to the coarser
`σ`-algebra agrees with pushing forward the original complex measure. -/
theorem trimComplexMeasure_map {α β : Type*} {m₁ m₂ : MeasurableSpace α} [mβ : MeasurableSpace β]
    (hm : m₁ ≤ m₂) (ν : @ComplexMeasure α m₂) {f : α → β} (hf : @Measurable α β m₁ mβ f) :
    (trimComplexMeasure hm ν).map f = ν.map f := by
  have hf₂ : @Measurable α β m₂ mβ f := hf.mono hm le_rfl
  ext s hs
  rw [VectorMeasure.map_apply (v := trimComplexMeasure hm ν) hf hs,
    VectorMeasure.map_apply (v := ν) hf₂ hs,
    trimComplexMeasure_apply hm ν (hf hs)]

/-- The variation of a trimmed complex measure is bounded by the trimmed variation of the
original complex measure. -/
theorem trimComplexMeasure_variation_le {α : Type*} {m₁ m₂ : MeasurableSpace α} (hm : m₁ ≤ m₂)
    (ν : @ComplexMeasure α m₂) :
    (trimComplexMeasure hm ν).variation ≤ ν.variation.trim hm := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le (μ := trimComplexMeasure hm ν)
    (m := ν.variation.trim hm) fun E hE ↦ ?_
  rw [trimComplexMeasure_apply hm ν hE, MeasureTheory.trim_measurableSet_eq hm hE]
  exact VectorMeasure.eNorm_measure_le_variation ν E

/-- On any set measurable in the coarser `σ`-algebra, the variation of the trimmed complex measure
is at most the variation of the original complex measure. -/
theorem trimComplexMeasure_variation_apply_le {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (hm : m₁ ≤ m₂) (ν : @ComplexMeasure α m₂) {s : Set α} (hs : MeasurableSet[m₁] s) :
    (trimComplexMeasure hm ν).variation s ≤ ν.variation s := by
  calc
    (trimComplexMeasure hm ν).variation s ≤ (ν.variation.trim hm) s :=
      trimComplexMeasure_variation_le hm ν s
    _ = ν.variation s := MeasureTheory.trim_measurableSet_eq hm hs

/-- The total variation of a trimmed complex measure is at most the total variation of the
original complex measure. -/
theorem trimComplexMeasure_variation_real_univ_le {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (hm : m₁ ≤ m₂) (ν : @ComplexMeasure α m₂) :
    (trimComplexMeasure hm ν).variation.real Set.univ ≤ ν.variation.real Set.univ := by
  have : @IsFiniteMeasure α m₂ ν.variation := VectorMeasure.isFiniteMeasure_variation ν
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top ν.variation Set.univ)
    (trimComplexMeasure_variation_apply_le hm ν (@MeasurableSet.univ α m₁))

/-- Trimming a positive complex measure to a coarser `σ`-algebra preserves positivity. -/
theorem isPositiveComplexMeasure_trimComplexMeasure {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (hm : m₁ ≤ m₂) {ν : @ComplexMeasure α m₂}
    (hpos : @IsPositiveComplexMeasure α m₂ ν) :
    @IsPositiveComplexMeasure α m₁ (trimComplexMeasure hm ν) := by
  intro s hs
  rw [trimComplexMeasure_apply hm ν hs]
  exact hpos s (hm s hs)

end TrimComplexMeasure

end Papers.arxiv_2402_01218
