module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Elhoucien Elqorachi,
   "Kannappan-Wilson and Van Vleck-Wilson functional equations on semigroups",
   arXiv:2405.03835 (v1), https://arxiv.org/abs/2405.03835,
   DOI: https://doi.org/10.1007/s10474-024-01433-y. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.SemigroupWilson
public import Mathlib.Algebra.Group.Center
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Setup, Central Dirac Complex Measures, and Functional Equation Predicates

Formalizes Section 1 (*Set up, Notation and terminology*) and Section 2 (*Introduction*, equations
`(2.3)`–`(2.9)` and Remark 2.2) of Youssef Aserrar and Elhoucien Elqorachi, *Kannappan-Wilson and
Van Vleck-Wilson functional equations on semigroups* (`arXiv:2405.03835v1`, `revised1.tex`,
DOI `10.1007/s10474-024-01433-y`).

## Mathematical overview

Throughout the paper:
- `S` is a semigroup (`[Semigroup S]`), with center `Set.center S`;
- `σ : S →ₙ* S` is an involutive automorphism (`Function.Involutive σ`);
- `μ : MeasureTheory.ComplexMeasure S` is a complex linear combination of Dirac point masses
  supported in `Set.center S`, modeled on Mathlib's `ComplexMeasure S` (`VectorMeasure S ℂ`) via
  `MeasureTheory.ComplexMeasure.IsCentralDiracSpan`:
  `μ ∈ Submodule.span ℂ ((fun z : S ↦ VectorMeasure.dirac z (1 : ℂ)) '' Set.center S)`.

Because every `μ` satisfying `IsCentralDiracSpan μ` is a finite `ℂ`-linear combination of central
Dirac measures, every function `f : S → ℂ` is unconditionally integrable with respect to `μ` when
singletons are measurable (`[MeasurableSingletonClass S]`), Fubini interchange holds without extra
hypotheses, and integrands agreeing on `Set.center S` have equal integrals.

## Main declarations

- `MulHom.involutive_map_one`: an involutive multiplicative endomorphism of a monoid fixes `1`
  (while Mathlib's `IsMulCentral.map` already gives `σ z ∈ Set.center S` for `z ∈ Set.center S`).
- `MeasureTheory.ComplexMeasure.IsCentralDiracSpan` and its calculus API (`exists_finset`,
  `integrable`, `integral_dirac_one`, `integral_finset_dirac`, `integral_add`, `integral_sub`,
  `integral_comm`, `integral_congr_center`, `integral_mulHom_mul_right`,
  `integral_specialSineAddition_mul_right`).
- Functional equation predicates in `KannappanVanVleck`:
  `IsKannappanWilsonEq` (`\eqref{kw}`), `IsKannappanWilsonPointEq` (`\eqref{k}`),
  `IsJensenEq` (`\eqref{jen}`), `IsSymmetrizedEq` (`\eqref{id}`),
  `IsVanVleckBasicEq` (`\eqref{Van1}`), `IsVanVleckWilsonEq` (`\eqref{Van2}`),
  `IsVanVleckPointEq` (`\eqref{Van3}`).
- `KannappanVanVleck.remark1_monoid_zero` and `KannappanVanVleck.remark1_monoid_wilson`:
  reducing `\eqref{kw}` on a monoid `S` to `FunctionalEquation.IsSemigroupWilson`.
- Reusable non-abelian, non-monoidal witness semigroup `KannappanVanVleck.TestSemigroup`
  (`Equiv.Perm (Fin 3) × Multiplicative (ℕ+ × ℕ+)`) with involutive automorphism, central elements,
  and characters.

## Source correspondence

- Section 1 (`revised1.tex`, lines 91–106): `FunctionalEquation.IsMultiplicative`,
  `FunctionalEquation.IsAdditive`, `FunctionalEquation.IsCentral`, `FunctionalEquation.IsAbelian`,
  `FunctionalEquation.evenPart`, `FunctionalEquation.oddPart`,
  `FunctionalEquation.IsSpecialSineAddition` (from
  `PaperLib.Analysis.FunctionalEquation.SemigroupSine`), and
  `MeasureTheory.ComplexMeasure.IsCentralDiracSpan`.
- Section 2 (`revised1.tex`, lines 128–201): `FunctionalEquation.wilsonVariant_classification`
  (`\label{thm1}`, from `PaperLib.Analysis.FunctionalEquation.SemigroupWilson`),
  `IsKannappanWilsonEq` (`\eqref{kw}`), `IsKannappanWilsonPointEq` (`\eqref{k}`),
  `IsJensenEq` (`\eqref{jen}`), `IsSymmetrizedEq` (`\eqref{id}`),
  `IsVanVleckWilsonEq` (`\eqref{Van2}`), `IsVanVleckPointEq` (`\eqref{Van3}`),
  `IsVanVleckBasicEq` (`\eqref{Van1}`), `remark1_monoid_zero`, `remark1_monoid_wilson`.
-/

@[expose] public section

namespace Papers.arxiv_2405_03835

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

section CenterInvolution

/-- An involutive multiplicative endomorphism of a monoid fixes `1`. -/
theorem MulHom.involutive_map_one {M : Type*} [Monoid M] {σ : M →ₙ* M}
    (hσ : Function.Involutive σ) : σ 1 = 1 := by
  calc
    σ 1 = σ 1 * 1 := (mul_one _).symm
    _ = σ 1 * σ (σ 1) := by rw [hσ 1]
    _ = σ (1 * σ 1) := (map_mul σ 1 (σ 1)).symm
    _ = σ (σ 1) := by rw [one_mul]
    _ = 1 := hσ 1

end CenterInvolution

namespace MeasureTheory.ComplexMeasure

section CentralDiracSpan

variable {S : Type*} [Mul S] [MeasurableSpace S]

/-- A complex measure `μ : ComplexMeasure S` lies in `IsCentralDiracSpan` if it is a `ℂ`-linear
combination of Dirac measures `δ_z` supported on points `z ∈ Set.center S`. -/
def IsCentralDiracSpan (μ : ComplexMeasure S) : Prop :=
  μ ∈ Submodule.span ℂ ((fun z : S ↦ VectorMeasure.dirac z (1 : ℂ)) '' Set.center S)

/-- Definitional unfolding of `ComplexMeasure.IsCentralDiracSpan`. -/
theorem isCentralDiracSpan_def (μ : ComplexMeasure S) :
    IsCentralDiracSpan μ =
      (μ ∈ Submodule.span ℂ ((fun z : S ↦ VectorMeasure.dirac z (1 : ℂ)) '' Set.center S)) :=
  rfl

/-- Simp characterization of `ComplexMeasure.IsCentralDiracSpan`. -/
@[simp, grind =]
theorem isCentralDiracSpan_iff (μ : ComplexMeasure S) :
    IsCentralDiracSpan μ ↔
      μ ∈ Submodule.span ℂ ((fun z : S ↦ VectorMeasure.dirac z (1 : ℂ)) '' Set.center S) :=
  Iff.rfl

/-- The zero complex measure belongs to `IsCentralDiracSpan`. -/
theorem isCentralDiracSpan_zero : IsCentralDiracSpan (0 : ComplexMeasure S) :=
  Submodule.zero_mem _

/-- Every unit Dirac measure supported at `z ∈ Set.center S` belongs to `IsCentralDiracSpan`. -/
theorem isCentralDiracSpan_dirac {z : S} (hz : z ∈ Set.center S) :
    IsCentralDiracSpan (VectorMeasure.dirac z (1 : ℂ)) :=
  Submodule.subset_span ⟨z, hz, rfl⟩

/-- `IsCentralDiracSpan` is closed under addition. -/
theorem IsCentralDiracSpan.add {μ₁ μ₂ : ComplexMeasure S} (h₁ : IsCentralDiracSpan μ₁)
    (h₂ : IsCentralDiracSpan μ₂) : IsCentralDiracSpan (μ₁ + μ₂) :=
  Submodule.add_mem _ h₁ h₂

/-- `IsCentralDiracSpan` is closed under subtraction. -/
theorem IsCentralDiracSpan.sub {μ₁ μ₂ : ComplexMeasure S} (h₁ : IsCentralDiracSpan μ₁)
    (h₂ : IsCentralDiracSpan μ₂) : IsCentralDiracSpan (μ₁ - μ₂) :=
  Submodule.sub_mem _ h₁ h₂

/-- `IsCentralDiracSpan` is closed under `ℂ`-scalar multiplication. -/
theorem IsCentralDiracSpan.smul {μ : ComplexMeasure S} (c : ℂ) (hμ : IsCentralDiracSpan μ) :
    IsCentralDiracSpan (c • μ) :=
  Submodule.smul_mem _ c hμ

/-- Every `μ` satisfying `IsCentralDiracSpan μ` can be written explicitly as a finite sum
`∑ z ∈ I, c z • VectorMeasure.dirac z 1` over a finite subset `I` of `Set.center S`. -/
theorem IsCentralDiracSpan.exists_finset {μ : ComplexMeasure S} (hμ : IsCentralDiracSpan μ) :
    ∃ (I : Finset S) (c : S → ℂ), (↑I ⊆ Set.center S) ∧
      μ = ∑ z ∈ I, c z • VectorMeasure.dirac z (1 : ℂ) := by
  classical
  induction hμ using Submodule.span_induction with
  | mem ν hν =>
    rcases hν with ⟨z, hz, rfl⟩
    refine ⟨{z}, fun w ↦ if w = z then 1 else 0, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_singleton] at hw
      exact hw ▸ hz
    · simp
  | zero =>
    exact ⟨∅, fun _ ↦ 0, by simp, by simp⟩
  | add μ₁ μ₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨I₁, c₁, hI₁, rfl⟩
    rcases ih₂ with ⟨I₂, c₂, hI₂, rfl⟩
    refine ⟨I₁ ∪ I₂, fun z ↦ (if z ∈ I₁ then c₁ z else 0) + (if z ∈ I₂ then c₂ z else 0), ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hI₁ hI₂
    · symm
      trans ∑ z ∈ I₁ ∪ I₂,
        ((if z ∈ I₁ then c₁ z else 0) • (VectorMeasure.dirac z (1 : ℂ) : ComplexMeasure S) +
          (if z ∈ I₂ then c₂ z else 0) • (VectorMeasure.dirac z (1 : ℂ) : ComplexMeasure S))
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp only
        exact add_smul _ _ (VectorMeasure.dirac z (1 : ℂ) : ComplexMeasure S)
      · rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · exact Finset.sum_congr rfl fun z hz ↦ by simp [hz]
          · intro z _ hz
            simp only [hz, ↓reduceIte]
            exact zero_smul ℂ (VectorMeasure.dirac z (1 : ℂ) : ComplexMeasure S)
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · exact Finset.sum_congr rfl fun z hz ↦ by simp [hz]
          · intro z _ hz
            simp only [hz, ↓reduceIte]
            exact zero_smul ℂ (VectorMeasure.dirac z (1 : ℂ) : ComplexMeasure S)
  | smul a ν _ ih =>
    rcases ih with ⟨I, c, hI, rfl⟩
    refine ⟨I, fun z ↦ a * c z, hI, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [mul_smul]

end CentralDiracSpan

section Integration

/-- Every function `f : S → V` into a normed group is integrable against a Dirac complex measure. -/
theorem integrable_dirac_complex {S V : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [NormedAddCommGroup V] (z : S) (v : ℂ) (f : S → V) :
    (VectorMeasure.dirac z v).Integrable f := by
  change MeasureTheory.Integrable f (VectorMeasure.dirac z v).variation
  rw [VectorMeasure.variation_dirac, eNorm_eq_nnNorm]
  exact (integrable_dirac (by simp)).smul_measure_nnreal

/-- Integrability against a complex measure is preserved under `ℂ`-scalar multiplication. -/
theorem integrable_smul_complex {S V : Type*} [MeasurableSpace S] [NormedAddCommGroup V]
    {μ : ComplexMeasure S} {f : S → V} (hμ : μ.Integrable f) (c : ℂ) : (c • μ).Integrable f := by
  apply MeasureTheory.Integrable.mono_measure
    (MeasureTheory.Integrable.smul_measure_nnreal hμ (c := ‖c‖₊))
  simp [VectorMeasure.variation_smul]

/-- Every function `f : S → V` (with no measurability requirement on `f`) is integrable against
any `μ` in `IsCentralDiracSpan`. -/
theorem IsCentralDiracSpan.integrable {S V : Type*} [Mul S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [NormedAddCommGroup V] {μ : ComplexMeasure S}
    (hμ : IsCentralDiracSpan μ) (f : S → V) : μ.Integrable f := by
  induction hμ using Submodule.span_induction with
  | mem _ hν =>
    rcases hν with ⟨z, _, rfl⟩
    exact integrable_dirac_complex z 1 f
  | zero => exact VectorMeasure.Integrable.zero_vectorMeasure
  | add _ _ _ _ ih₁ ih₂ => exact ih₁.add_vectorMeasure ih₂
  | smul c _ _ ih => exact integrable_smul_complex ih c

/-- Evaluating `∫ᵛ t, f t ∂[mul ℝ ℂ; VectorMeasure.dirac z 1]` returns `f z`. -/
theorem integral_dirac_one {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (z : S) (f : S → ℂ) :
    ∫ᵛ t, f t ∂[mul ℝ ℂ; VectorMeasure.dirac z (1 : ℂ)] = f z := by
  simp [VectorMeasure.integral_dirac]

/-- Explicit finite-sum evaluation of the integral against a finite `ℂ`-linear combination of
unit Dirac complex measures. -/
theorem integral_finset_dirac {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (I : Finset S) (c : S → ℂ) (f : S → ℂ) :
    ∫ᵛ t, f t ∂[mul ℝ ℂ; ∑ z ∈ I, c z • VectorMeasure.dirac z (1 : ℂ)] =
      ∑ z ∈ I, c z * f z := by
  rw [VectorMeasure.integral_finsetSum_vectorMeasure
    (fun z _ ↦ integrable_smul_complex (integrable_dirac_complex z 1 f) (c z))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← smul_eq_mul]
  simp [VectorMeasure.integral_smul_vectorMeasure_mul]

/-- Pointwise addition under the `IsCentralDiracSpan` integral. -/
theorem IsCentralDiracSpan.integral_add {S : Type*} [Mul S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : ComplexMeasure S} (hμ : IsCentralDiracSpan μ)
    (f₁ f₂ : S → ℂ) :
    ∫ᵛ t, f₁ t + f₂ t ∂[mul ℝ ℂ; μ] =
      (∫ᵛ t, f₁ t ∂[mul ℝ ℂ; μ]) + ∫ᵛ t, f₂ t ∂[mul ℝ ℂ; μ] :=
  VectorMeasure.integral_fun_add (hμ.integrable f₁) (hμ.integrable f₂)

/-- Pointwise subtraction under the `IsCentralDiracSpan` integral. -/
theorem IsCentralDiracSpan.integral_sub {S : Type*} [Mul S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : ComplexMeasure S} (hμ : IsCentralDiracSpan μ)
    (f₁ f₂ : S → ℂ) :
    ∫ᵛ t, f₁ t - f₂ t ∂[mul ℝ ℂ; μ] =
      (∫ᵛ t, f₁ t ∂[mul ℝ ℂ; μ]) - ∫ᵛ t, f₂ t ∂[mul ℝ ℂ; μ] :=
  VectorMeasure.integral_fun_sub (hμ.integrable f₁) (hμ.integrable f₂)

/-- Right constant multiplication under the complex-measure integral. -/
theorem integral_mul_const {S : Type*} [MeasurableSpace S] (μ : ComplexMeasure S) (f : S → ℂ)
    (c : ℂ) :
    ∫ᵛ t, f t * c ∂[mul ℝ ℂ; μ] = (∫ᵛ t, f t ∂[mul ℝ ℂ; μ]) * c := by
  simp_rw [mul_comm (f _) c, VectorMeasure.integral_const_mul, mul_comm c]

/-- Congruence on `Set.center S`: if `f₁` and `f₂` agree on `Set.center S`, then their integrals
against any `μ` satisfying `IsCentralDiracSpan μ` are equal. -/
theorem IsCentralDiracSpan.integral_congr_center {S : Type*} [Mul S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : ComplexMeasure S} (hμ : IsCentralDiracSpan μ)
    {f₁ f₂ : S → ℂ} (h : ∀ z ∈ Set.center S, f₁ z = f₂ z) :
    ∫ᵛ t, f₁ t ∂[mul ℝ ℂ; μ] = ∫ᵛ t, f₂ t ∂[mul ℝ ℂ; μ] := by
  obtain ⟨I, c, hI, rfl⟩ := hμ.exists_finset
  rw [integral_finset_dirac, integral_finset_dirac]
  exact Finset.sum_congr rfl fun z hz ↦ by rw [h z (hI hz)]

/-- Fubini interchange for two central-Dirac-span complex measures `μ₁` and `μ₂`. -/
theorem IsCentralDiracSpan.integral_comm {S : Type*} [Mul S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ₁ μ₂ : ComplexMeasure S}
    (hμ₁ : IsCentralDiracSpan μ₁) (hμ₂ : IsCentralDiracSpan μ₂) (F : S → S → ℂ) :
    ∫ᵛ s, (∫ᵛ t, F s t ∂[mul ℝ ℂ; μ₂]) ∂[mul ℝ ℂ; μ₁] =
      ∫ᵛ t, (∫ᵛ s, F s t ∂[mul ℝ ℂ; μ₁]) ∂[mul ℝ ℂ; μ₂] := by
  obtain ⟨I₁, c₁, _, rfl⟩ := hμ₁.exists_finset
  obtain ⟨I₂, c₂, _, rfl⟩ := hμ₂.exists_finset
  simp_rw [integral_finset_dirac, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Integrating a multiplicative homomorphism `χ : S →ₙ* ℂ` translated on the left by `x` factors
as `χ x * ∫ᵛ t, χ t ∂[mul ℝ ℂ; μ]`. -/
theorem integral_mulHom_mul_right {S : Type*} [Mul S] [MeasurableSpace S] (μ : ComplexMeasure S)
    (χ : S →ₙ* ℂ) (x : S) :
    ∫ᵛ t, χ (x * t) ∂[mul ℝ ℂ; μ] = χ x * ∫ᵛ t, χ t ∂[mul ℝ ℂ; μ] := by
  simp_rw [map_mul χ, VectorMeasure.integral_const_mul]

/-- Integrating `x ↦ φ (x * t)` for a solution `(φ, χ)` of
`FunctionalEquation.IsSpecialSineAddition` against `μ` in `IsCentralDiracSpan`. -/
theorem IsCentralDiracSpan.integral_specialSineAddition_mul_right {S : Type*} [Mul S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {μ : ComplexMeasure S}
    (hμ : IsCentralDiracSpan μ) {φ χ : S → ℂ} (hsp : FunctionalEquation.IsSpecialSineAddition φ χ)
    (x : S) :
    ∫ᵛ t, φ (x * t) ∂[mul ℝ ℂ; μ] =
      φ x * (∫ᵛ t, χ t ∂[mul ℝ ℂ; μ]) + χ x * (∫ᵛ t, φ t ∂[mul ℝ ℂ; μ]) := by
  simp_rw [hsp x]
  rw [hμ.integral_add, VectorMeasure.integral_const_mul]
  congr 1
  simp_rw [mul_comm (φ _) (χ x), VectorMeasure.integral_const_mul]

end Integration

end MeasureTheory.ComplexMeasure

namespace KannappanVanVleck

section Equations

/-- **Kannappan–Wilson integral functional equation**:
`∫ f(xyt) dμ(t) + ∫ f(σ(y)xt) dμ(t) = 2 f(x) g(y)` for all `x, y : S`. -/
def IsKannappanWilsonEq {S : Type*} [Mul S] [MeasurableSpace S] (σ : S → S)
    (μ : ComplexMeasure S) (f g : S → ℂ) : Prop :=
  ∀ x y : S,
    (∫ᵛ t, f (x * y * t) ∂[mul ℝ ℂ; μ]) + (∫ᵛ t, f (σ y * x * t) ∂[mul ℝ ℂ; μ]) =
      2 * f x * g y

/-- Definitional unfolding of `IsKannappanWilsonEq`. -/
theorem isKannappanWilsonEq_def {S : Type*} [Mul S] [MeasurableSpace S] (σ : S → S)
    (μ : ComplexMeasure S) (f g : S → ℂ) :
    IsKannappanWilsonEq σ μ f g = ∀ x y : S,
      (∫ᵛ t, f (x * y * t) ∂[mul ℝ ℂ; μ]) + (∫ᵛ t, f (σ y * x * t) ∂[mul ℝ ℂ; μ]) =
        2 * f x * g y :=
  rfl

/-- Simp characterization of `IsKannappanWilsonEq`. -/
@[simp, grind =]
theorem isKannappanWilsonEq_iff {S : Type*} [Mul S] [MeasurableSpace S] (σ : S → S)
    (μ : ComplexMeasure S) (f g : S → ℂ) :
    IsKannappanWilsonEq σ μ f g ↔ ∀ x y : S,
      (∫ᵛ t, f (x * y * t) ∂[mul ℝ ℂ; μ]) + (∫ᵛ t, f (σ y * x * t) ∂[mul ℝ ℂ; μ]) =
        2 * f x * g y :=
  Iff.rfl

/-- **Pointwise Kannappan–Wilson functional equation**:
`f(xyz₀) + f(σ(y)xz₀) = 2 f(x) g(y)` for all `x, y : S`. -/
def IsKannappanWilsonPointEq {S : Type*} [Mul S] (σ : S → S) (z₀ : S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y * z₀) + f (σ y * x * z₀) = 2 * f x * g y

/-- Definitional unfolding of `IsKannappanWilsonPointEq`. -/
theorem isKannappanWilsonPointEq_def {S : Type*} [Mul S] (σ : S → S) (z₀ : S) (f g : S → ℂ) :
    IsKannappanWilsonPointEq σ z₀ f g =
      ∀ x y : S, f (x * y * z₀) + f (σ y * x * z₀) = 2 * f x * g y :=
  rfl

/-- Simp characterization of `IsKannappanWilsonPointEq`. -/
@[simp, grind =]
theorem isKannappanWilsonPointEq_iff {S : Type*} [Mul S] (σ : S → S) (z₀ : S) (f g : S → ℂ) :
    IsKannappanWilsonPointEq σ z₀ f g ↔
      ∀ x y : S, f (x * y * z₀) + f (σ y * x * z₀) = 2 * f x * g y :=
  Iff.rfl

/-- **Semigroup Jensen variant**:
`f(xyz₀) + f(σ(y)xz₀) = 2 f(x)` for all `x, y : S`. -/
def IsJensenEq {S : Type*} [Mul S] (σ : S → S) (z₀ : S) (f : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y * z₀) + f (σ y * x * z₀) = 2 * f x

/-- Definitional unfolding of `IsJensenEq`. -/
theorem isJensenEq_def {S : Type*} [Mul S] (σ : S → S) (z₀ : S) (f : S → ℂ) :
    IsJensenEq σ z₀ f = ∀ x y : S, f (x * y * z₀) + f (σ y * x * z₀) = 2 * f x :=
  rfl

/-- Simp characterization of `IsJensenEq`. -/
@[simp, grind =]
theorem isJensenEq_iff {S : Type*} [Mul S] (σ : S → S) (z₀ : S) (f : S → ℂ) :
    IsJensenEq σ z₀ f ↔ ∀ x y : S, f (x * y * z₀) + f (σ y * x * z₀) = 2 * f x :=
  Iff.rfl

/-- **Symmetrized Kannappan–Cauchy–Wilson equation**:
`f(xyz₀) + f(yxz₀) = 2 f(x) g(y)` for all `x, y : S`. -/
def IsSymmetrizedEq {S : Type*} [Mul S] (z₀ : S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y * z₀) + f (y * x * z₀) = 2 * f x * g y

/-- Definitional unfolding of `IsSymmetrizedEq`. -/
theorem isSymmetrizedEq_def {S : Type*} [Mul S] (z₀ : S) (f g : S → ℂ) :
    IsSymmetrizedEq z₀ f g = ∀ x y : S, f (x * y * z₀) + f (y * x * z₀) = 2 * f x * g y :=
  rfl

/-- Simp characterization of `IsSymmetrizedEq`. -/
@[simp, grind =]
theorem isSymmetrizedEq_iff {S : Type*} [Mul S] (z₀ : S) (f g : S → ℂ) :
    IsSymmetrizedEq z₀ f g ↔ ∀ x y : S, f (x * y * z₀) + f (y * x * z₀) = 2 * f x * g y :=
  Iff.rfl

/-- **Basic semigroup Van Vleck–Wilson functional equation**:
`f(xy) - f(σ(y)x) = 2 f(x) g(y)` for all `x, y : S`. -/
def IsVanVleckBasicEq {S : Type*} [Mul S] (σ : S → S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y) - f (σ y * x) = 2 * f x * g y

/-- Definitional unfolding of `IsVanVleckBasicEq`. -/
theorem isVanVleckBasicEq_def {S : Type*} [Mul S] (σ : S → S) (f g : S → ℂ) :
    IsVanVleckBasicEq σ f g = ∀ x y : S, f (x * y) - f (σ y * x) = 2 * f x * g y :=
  rfl

/-- Simp characterization of `IsVanVleckBasicEq`. -/
@[simp, grind =]
theorem isVanVleckBasicEq_iff {S : Type*} [Mul S] (σ : S → S) (f g : S → ℂ) :
    IsVanVleckBasicEq σ f g ↔ ∀ x y : S, f (x * y) - f (σ y * x) = 2 * f x * g y :=
  Iff.rfl

/-- **Van Vleck–Wilson integral functional equation**:
`∫ f(xyt) dμ(t) - ∫ f(σ(y)xt) dμ(t) = 2 f(x) g(y)` for all `x, y : S`. -/
def IsVanVleckWilsonEq {S : Type*} [Mul S] [MeasurableSpace S] (σ : S → S)
    (μ : ComplexMeasure S) (f g : S → ℂ) : Prop :=
  ∀ x y : S,
    (∫ᵛ t, f (x * y * t) ∂[mul ℝ ℂ; μ]) - (∫ᵛ t, f (σ y * x * t) ∂[mul ℝ ℂ; μ]) =
      2 * f x * g y

/-- Definitional unfolding of `IsVanVleckWilsonEq`. -/
theorem isVanVleckWilsonEq_def {S : Type*} [Mul S] [MeasurableSpace S] (σ : S → S)
    (μ : ComplexMeasure S) (f g : S → ℂ) :
    IsVanVleckWilsonEq σ μ f g = ∀ x y : S,
      (∫ᵛ t, f (x * y * t) ∂[mul ℝ ℂ; μ]) - (∫ᵛ t, f (σ y * x * t) ∂[mul ℝ ℂ; μ]) =
        2 * f x * g y :=
  rfl

/-- Simp characterization of `IsVanVleckWilsonEq`. -/
@[simp, grind =]
theorem isVanVleckWilsonEq_iff {S : Type*} [Mul S] [MeasurableSpace S] (σ : S → S)
    (μ : ComplexMeasure S) (f g : S → ℂ) :
    IsVanVleckWilsonEq σ μ f g ↔ ∀ x y : S,
      (∫ᵛ t, f (x * y * t) ∂[mul ℝ ℂ; μ]) - (∫ᵛ t, f (σ y * x * t) ∂[mul ℝ ℂ; μ]) =
        2 * f x * g y :=
  Iff.rfl

/-- **Pointwise Van Vleck–Wilson functional equation**:
`f(xyz₀) - f(σ(y)xz₀) = 2 f(x) g(y)` for all `x, y : S`. -/
def IsVanVleckPointEq {S : Type*} [Mul S] (σ : S → S) (z₀ : S) (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y * z₀) - f (σ y * x * z₀) = 2 * f x * g y

/-- Definitional unfolding of `IsVanVleckPointEq`. -/
theorem isVanVleckPointEq_def {S : Type*} [Mul S] (σ : S → S) (z₀ : S) (f g : S → ℂ) :
    IsVanVleckPointEq σ z₀ f g = ∀ x y : S, f (x * y * z₀) - f (σ y * x * z₀) = 2 * f x * g y :=
  rfl

/-- Simp characterization of `IsVanVleckPointEq`. -/
@[simp, grind =]
theorem isVanVleckPointEq_iff {S : Type*} [Mul S] (σ : S → S) (z₀ : S) (f g : S → ℂ) :
    IsVanVleckPointEq σ z₀ f g ↔ ∀ x y : S, f (x * y * z₀) - f (σ y * x * z₀) = 2 * f x * g y :=
  Iff.rfl

end Equations

section Remark1Monoid

/-- On a monoid `M`, if `(f, g)` solves `IsKannappanWilsonEq σ μ f g` for an involutive
automorphism `σ` and `g 1 = 0`, then `f = 0 ∨ g = 0`. -/
theorem remark1_monoid_zero {M : Type*} [Monoid M] [MeasurableSpace M]
    {σ : M →ₙ* M} (hσ : Function.Involutive σ) {μ : ComplexMeasure M} {f g : M → ℂ}
    (hkw : IsKannappanWilsonEq σ μ f g) (hg1 : g 1 = 0) : f = 0 ∨ g = 0 := by
  have h1 : σ 1 = 1 := MulHom.involutive_map_one hσ
  have hint : ∀ x : M, ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ] = 0 := fun x ↦ by
    have hx := hkw x 1
    simp only [mul_one, h1, one_mul, hg1, mul_zero] at hx
    have h2eq : (2 : ℂ) * ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ] = 0 := by linear_combination hx
    exact (mul_eq_zero.mp h2eq).resolve_left two_ne_zero
  by_cases hf : f = 0
  · exact Or.inl hf
  · refine Or.inr (funext fun y ↦ ?_)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, f x₀ ≠ 0 := Function.ne_iff.mp hf
    have hxy := hkw x₀ y
    rw [hint (x₀ * y), hint (σ y * x₀), add_zero] at hxy
    have hfg : f x₀ * g y = 0 := by
      have h2fg : (2 : ℂ) * (f x₀ * g y) = 0 := by linear_combination -hxy
      exact (mul_eq_zero.mp h2fg).resolve_left two_ne_zero
    exact (mul_eq_zero.mp hfg).resolve_left hx₀

/-- On a monoid `M`, if `(f, g)` solves `IsKannappanWilsonEq σ μ f g` for an involutive
automorphism `σ` and `g 1 ≠ 0`, then `(f, fun y ↦ g y / g 1)` solves Wilson's semigroup equation
`FunctionalEquation.IsSemigroupWilson σ` and `∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ] = f x * g 1` for all
`x : M`. -/
theorem remark1_monoid_wilson {M : Type*} [Monoid M] [MeasurableSpace M]
    {σ : M →ₙ* M} (hσ : Function.Involutive σ) {μ : ComplexMeasure M} {f g : M → ℂ}
    (hkw : IsKannappanWilsonEq σ μ f g) (hg1 : g 1 ≠ 0) :
    (∀ x : M, ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ] = f x * g 1) ∧
      FunctionalEquation.IsSemigroupWilson σ f (fun y ↦ g y / g 1) := by
  have h1 : σ 1 = 1 := MulHom.involutive_map_one hσ
  have hint : ∀ x : M, ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ] = f x * g 1 := fun x ↦ by
    have hx := hkw x 1
    simp only [mul_one, h1, one_mul] at hx
    have h2eq : (2 : ℂ) * ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ] = (2 : ℂ) * (f x * g 1) := by
      linear_combination hx
    exact mul_left_cancel₀ two_ne_zero h2eq
  refine ⟨hint, fun x y ↦ ?_⟩
  have hxy := hkw x y
  rw [hint (x * y), hint (σ y * x)] at hxy
  field_simp [hg1]
  linear_combination hxy

end Remark1Monoid

section TestSemigroup

/-- Canonical non-abelian, non-monoidal semigroup `Equiv.Perm (Fin 3) × Multiplicative (ℕ+ × ℕ+)`
with infinite center, used to instantiate all main theorem hypotheses and boundary-case
counterexamples on a genuine non-commutative semigroup without identity. -/
abbrev TestSemigroup : Type := Equiv.Perm (Fin 3) × Multiplicative (ℕ+ × ℕ+)

/-- Involutive automorphism on `TestSemigroup` acting by conjugation by `Equiv.swap 0 1` on
`Equiv.Perm (Fin 3)` and coordinate swap on `Multiplicative (ℕ+ × ℕ+)`. -/
def testInvolution : TestSemigroup →ₙ* TestSemigroup where
  toFun x := (Equiv.swap 0 1 * x.1 * Equiv.swap 0 1, Multiplicative.ofAdd x.2.toAdd.swap)
  map_mul' x y := by
    have hsq : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
    refine Prod.ext ?_ rfl
    dsimp only [Prod.fst_mul]
    calc
      Equiv.swap 0 1 * (x.1 * y.1) * Equiv.swap 0 1
          = (Equiv.swap 0 1 * x.1) * (Equiv.swap 0 1 * Equiv.swap 0 1) *
              (y.1 * Equiv.swap 0 1) := by rw [hsq, mul_one]; group
      _ = (Equiv.swap 0 1 * x.1 * Equiv.swap 0 1) *
            (Equiv.swap 0 1 * y.1 * Equiv.swap 0 1) := by group

/-- `testInvolution` is an involution (`σ (σ x) = x`). -/
theorem testInvolution_involutive : Function.Involutive testInvolution := fun x ↦ by
  have hsq : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
  refine Prod.ext ?_ (Multiplicative.toAdd.injective (Prod.swap_swap _))
  dsimp only [testInvolution, MulHom.coe_mk]
  calc
    Equiv.swap 0 1 * (Equiv.swap 0 1 * x.1 * Equiv.swap 0 1) * Equiv.swap 0 1
        = (Equiv.swap 0 1 * Equiv.swap 0 1) * x.1 *
            (Equiv.swap 0 1 * Equiv.swap 0 1) := by group
    _ = x.1 := by rw [hsq, one_mul, mul_one]

/-- `TestSemigroup` is non-commutative. -/
theorem testSemigroup_noncomm : ∃ x y : TestSemigroup, x * y ≠ y * x := by
  refine ⟨(Equiv.swap 0 1, Multiplicative.ofAdd (1, 1)),
    (Equiv.swap 1 2, Multiplicative.ofAdd (1, 1)), fun heq ↦ ?_⟩
  have hperm : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 0 =
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0 :=
    Equiv.Perm.ext_iff.mp (congrArg Prod.fst heq) 0
  have h1 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 0 = 1 := by decide
  have h2 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0 = 2 := by decide
  rw [h1, h2] at hperm
  exact absurd hperm (by decide)

/-- `TestSemigroup` has no left identity element (hence is not a monoid). -/
theorem testSemigroup_no_left_id : ¬ ∃ e : TestSemigroup, ∀ x : TestSemigroup, e * x = x := by
  rintro ⟨e, he⟩
  let p11 : TestSemigroup := (1, Multiplicative.ofAdd (1, 1))
  have h1 : (e * p11).2.toAdd.1 = p11.2.toAdd.1 := by rw [he p11]
  change (e.2.toAdd.1 + 1 : ℕ+) = 1 at h1
  have hnat : (e.2.toAdd.1 : ℕ) + 1 = 1 := by
    simpa [PNat.add_coe] using congrArg PNat.val h1
  exact e.2.toAdd.1.ne_zero (by omega)

/-- Every element of the form `(1, Multiplicative.ofAdd (a, b))` lies in `Set.center TestSemigroup`.
-/
theorem mem_center_testSemigroup (a b : ℕ+) :
    ((1 : Equiv.Perm (Fin 3)), Multiplicative.ofAdd (a, b)) ∈ Set.center TestSemigroup := by
  rw [Semigroup.mem_center_iff]
  intro x
  exact Prod.ext (by simp) (mul_comm _ _)

/-- Non-`σ`-invariant nonzero multiplicative character `(π, (a, b)) ↦ 2 ^ a` on `TestSemigroup`. -/
def testChar : TestSemigroup →ₙ* ℂ where
  toFun x := (2 : ℂ) ^ (x.2.toAdd.1 : ℕ)
  map_mul' x y := by
    change (2 : ℂ) ^ ((x.2.toAdd.1 + y.2.toAdd.1 : ℕ+) : ℕ) = _
    rw [PNat.add_coe, pow_add]

/-- `testChar` is not `testInvolution`-invariant (`testChar ≠ testChar.comp testInvolution`). -/
theorem testChar_ne_comp_testInvolution : testChar ≠ testChar.comp testInvolution := by
  intro heq
  have hval := DFunLike.congr_fun heq (1, Multiplicative.ofAdd (2, 1))
  norm_num [testChar, testInvolution] at hval

/-- `σ`-invariant nonzero multiplicative character `(π, (a, b)) ↦ 2 ^ (a + b)` on `TestSemigroup`.
-/
def testCharSymm : TestSemigroup →ₙ* ℂ where
  toFun x := (2 : ℂ) ^ ((x.2.toAdd.1 : ℕ) + (x.2.toAdd.2 : ℕ))
  map_mul' x y := by
    change (2 : ℂ) ^ (((x.2.toAdd.1 + y.2.toAdd.1 : ℕ+) : ℕ) +
      ((x.2.toAdd.2 + y.2.toAdd.2 : ℕ+) : ℕ)) = _
    rw [PNat.add_coe, PNat.add_coe]
    have hadd : (x.2.toAdd.1 : ℕ) + (y.2.toAdd.1 : ℕ) +
        ((x.2.toAdd.2 : ℕ) + (y.2.toAdd.2 : ℕ)) =
        ((x.2.toAdd.1 : ℕ) + (x.2.toAdd.2 : ℕ)) +
        ((y.2.toAdd.1 : ℕ) + (y.2.toAdd.2 : ℕ)) := by omega
    rw [hadd, pow_add]

/-- `testCharSymm` is `testInvolution`-invariant. -/
theorem testCharSymm_comp_testInvolution :
    testCharSymm.comp testInvolution = testCharSymm := by
  ext x
  simp only [MulHom.coe_comp, Function.comp_def, testCharSymm, testInvolution, MulHom.coe_mk,
    toAdd_ofAdd, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm]

/-- Nonzero odd solution `(π, (a, b)) ↦ (a - b) * 2 ^ (a + b)` of the special sine addition law
relative to `testCharSymm`. -/
def testSine (x : TestSemigroup) : ℂ :=
  (((x.2.toAdd.1 : ℕ) : ℂ) - ((x.2.toAdd.2 : ℕ) : ℂ)) * testCharSymm x

/-- `testSine` satisfies `FunctionalEquation.IsSpecialSineAddition testSine testCharSymm`. -/
theorem testSine_isSpecialSineAddition :
    FunctionalEquation.IsSpecialSineAddition testSine testCharSymm := fun x y ↦ by
  dsimp only [testSine]
  rw [map_mul testCharSymm]
  change ((((x.2.toAdd.1 + y.2.toAdd.1 : ℕ+) : ℕ) : ℂ) -
      (((x.2.toAdd.2 + y.2.toAdd.2 : ℕ+) : ℕ) : ℂ)) *
      (testCharSymm x * testCharSymm y) = _
  rw [PNat.add_coe, PNat.add_coe]
  push_cast
  ring

/-- `testSine` is odd under `testInvolution`. -/
theorem testSine_odd (x : TestSemigroup) : testSine (testInvolution x) = -testSine x := by
  have hχx : testCharSymm (testInvolution x) = testCharSymm x :=
    DFunLike.congr_fun testCharSymm_comp_testInvolution x
  dsimp only [testSine]
  rw [hχx]
  simp only [testInvolution, MulHom.coe_mk, toAdd_ofAdd, Prod.fst_swap, Prod.snd_swap]
  ring

/-- `testSine` is nonzero (`testSine (1, (2, 1)) = 8 ≠ 0`). -/
theorem testSine_ne_zero : testSine ≠ 0 := by
  intro hz
  have hp : testSine (1, Multiplicative.ofAdd (2, 1)) = 0 := congrFun hz _
  norm_num [testSine, testCharSymm] at hp

end TestSemigroup

end KannappanVanVleck

end Papers.arxiv_2405_03835
