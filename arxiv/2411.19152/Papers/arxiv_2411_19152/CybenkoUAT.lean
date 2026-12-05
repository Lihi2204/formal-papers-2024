module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Complex
public import Papers.arxiv_2411_19152.Defs
public import Papers.arxiv_2411_19152.FejerFourier

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

/-!
# Cybenko's Universal Approximation Theorem and Corollary 1

This module formalizes:

- **Complex Borel measure integration** (`complexMeasureIntegral`) via Jordan decomposition of
  `MeasureTheory.ComplexMeasure`, together with complex Riesz–Markov–Kakutani representation on
  `C(Cube m, ℂ)` built directly on `TauCeti.RealRMK.forall_bddAbove_image_Icc_iff_exists_regular`.
- **Theorem A2 (`th.uat`, `main.tex:515-525`)**:
  - Public counterexamples `not_universal_uat_pos_measures` (positive-only measures are
    insufficient for discriminatory activations) and
    `not_universal_uat_real_weights_real_activation` (real-valued discriminatory activations such as
    `cos` require complex outer weights `α_n ∈ ℂ` to approximate complex continuous functions).
  - `exp_I_discriminatory`: `σ(t) = e^{i t}` is discriminatory for all complex Borel measures on
    `[0, 1]^m` via complex Stone–Weierstrass.
  - `uat_universal_complex`: Cybenko's theorem for continuous discriminatory activations with
    complex weights (`α_n ∈ ℂ`, `w_n ∈ ℝ^m`, `φ_n ∈ ℝ`).
  - `uat_exp_universal_real_weights`: specialization to `σ(t) = e^{i t}` where real weights
    `α_n, φ_n ∈ ℝ` suffice (`main.tex:167, 524`).
- **Corollary 1 (`cor.analysis`, `main.tex:331-338`)**: universality of finite sums of coordinate
  products of period-2 trigonometric polynomials `∑_{j} γ_j ∏_{k} ∑_{n=-N}^{N} c_{j,k,n} e^{iπnx_k}`
  in `C([0, 1]^m, ℂ)` under the uniform norm (`cor_analysis_universal`).
-/

public section

open scoped BigOperators ComplexConjugate Topology CompactlySupported
open Complex MeasureTheory

namespace Papers.arxiv_2411_19152

/-! ### Integration against Complex Borel Measures -/

/-- Integral of a complex-valued function `f` against a finite complex measure `μ`, defined via
the Jordan decompositions of the real and imaginary signed-measure parts of `μ`. -/
noncomputable def complexMeasureIntegral {α : Type*} [MeasurableSpace α]
    (μ : ComplexMeasure α) (f : α → ℂ) : ℂ :=
  let jr := SignedMeasure.toJordanDecomposition (ComplexMeasure.re μ)
  let ji := SignedMeasure.toJordanDecomposition (ComplexMeasure.im μ)
  ((∫ x, f x ∂jr.posPart) - (∫ x, f x ∂jr.negPart)) +
    I * ((∫ x, f x ∂ji.posPart) - (∫ x, f x ∂ji.negPart))

/-- Integrating against the zero complex measure gives zero. -/
@[simp]
theorem complexMeasureIntegral_zero {α : Type*} [MeasurableSpace α] (f : α → ℂ) :
    complexMeasureIntegral (0 : ComplexMeasure α) f = 0 := by
  unfold complexMeasureIntegral
  have hre : ComplexMeasure.re (0 : ComplexMeasure α) = 0 := map_zero _
  have him : ComplexMeasure.im (0 : ComplexMeasure α) = 0 := map_zero _
  simp [hre, him, SignedMeasure.toJordanDecomposition_zero]

private lemma signedMeasure_jordan_add_eq {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    let j := (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition
    j.posPart + μ₂ = μ₁ + j.negPart := by
  intro j
  have h1 : j.toSignedMeasure = μ₁.toSignedMeasure - μ₂.toSignedMeasure :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition _
  have h2 : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
      μ₁.toSignedMeasure - μ₂.toSignedMeasure := by
    simpa [JordanDecomposition.toSignedMeasure] using h1
  have h3 : j.posPart.toSignedMeasure + μ₂.toSignedMeasure =
      μ₁.toSignedMeasure + j.negPart.toSignedMeasure :=
    sub_eq_sub_iff_add_eq_add.mp h2
  rw [← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add] at h3
  exact (Measure.toSignedMeasure_eq_toSignedMeasure_iff).mp h3

private lemma integral_sub_of_signedMeasure_eq {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : α → ℂ} (h1 : Integrable f μ₁) (h2 : Integrable f μ₂)
    (hp : Integrable f (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart)
    (hn : Integrable f (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.negPart) :
    (∫ x, f x ∂(μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart) -
      (∫ x, f x ∂(μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.negPart) =
      (∫ x, f x ∂μ₁) - (∫ x, f x ∂μ₂) := by
  have hmeas := signedMeasure_jordan_add_eq μ₁ μ₂
  have hint :
      ∫ x, f x ∂((μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart + μ₂) =
      ∫ x, f x ∂(μ₁ + (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.negPart) := by
    rw [hmeas]
  rw [MeasureTheory.integral_add_measure hp h2, MeasureTheory.integral_add_measure h1 hn] at hint
  exact sub_eq_sub_iff_add_eq_add.mpr hint

/-- Evaluating `complexMeasureIntegral` on a complex measure built from four finite positive
measures `(μ₁ - μ₂) + i (ν₁ - ν₂)` for a continuous function on a compact space. -/
theorem complexMeasureIntegral_of_four_measures {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ₁ μ₂ ν₁ ν₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (f : C(X, ℂ)) :
    complexMeasureIntegral
      ((μ₁.toSignedMeasure - μ₂.toSignedMeasure).toComplexMeasure
        (ν₁.toSignedMeasure - ν₂.toSignedMeasure)) f =
      ((∫ x, f x ∂μ₁) - (∫ x, f x ∂μ₂)) + I * ((∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂)) := by
  unfold complexMeasureIntegral
  simp only [SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure]
  have hint : ∀ (ρ : Measure X) [IsFiniteMeasure ρ], Integrable f ρ := fun ρ _ ↦
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub_of_signedMeasure_eq (hint μ₁) (hint μ₂) (hint _) (hint _),
    integral_sub_of_signedMeasure_eq (hint ν₁) (hint ν₂) (hint _) (hint _)]

/-- Additivity of `complexMeasureIntegral` on continuous functions over a compact space. -/
theorem complexMeasureIntegral_add {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ComplexMeasure X) (f g : C(X, ℂ)) :
    complexMeasureIntegral μ (fun x ↦ f x + g x) =
      complexMeasureIntegral μ f + complexMeasureIntegral μ g := by
  unfold complexMeasureIntegral
  dsimp only
  have hf : ∀ (ρ : Measure X) [IsFiniteMeasure ρ], Integrable f ρ := fun ρ _ ↦
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : ∀ (ρ : Measure X) [IsFiniteMeasure ρ], Integrable g ρ := fun ρ _ ↦
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_add (hf _) (hg _), MeasureTheory.integral_add (hf _) (hg _),
    MeasureTheory.integral_add (hf _) (hg _), MeasureTheory.integral_add (hf _) (hg _)]
  ring

/-- Complex scalar homogeneity of `complexMeasureIntegral`. -/
theorem complexMeasureIntegral_const_mul {α : Type*} [MeasurableSpace α]
    (μ : ComplexMeasure α) (c : ℂ) (f : α → ℂ) :
    complexMeasureIntegral μ (fun x ↦ c * f x) = c * complexMeasureIntegral μ f := by
  unfold complexMeasureIntegral
  dsimp only
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  ring

/-- Boundedness of `f ↦ complexMeasureIntegral μ f` in the uniform norm on `C(X, ℂ)` for
compact `X`. -/
theorem exists_norm_complexMeasureIntegral_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : ComplexMeasure X) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C(X, ℂ), ‖complexMeasureIntegral μ f‖ ≤ C * ‖f‖ := by
  let jr := SignedMeasure.toJordanDecomposition (ComplexMeasure.re μ)
  let ji := SignedMeasure.toJordanDecomposition (ComplexMeasure.im μ)
  let C : ℝ := jr.posPart.real Set.univ + jr.negPart.real Set.univ +
    ji.posPart.real Set.univ + ji.negPart.real Set.univ + 1
  refine ⟨C, by positivity, fun f ↦ ?_⟩
  have hterm : ∀ (ρ : Measure X) [IsFiniteMeasure ρ],
      ‖∫ x, f x ∂ρ‖ ≤ ρ.real Set.univ * ‖f‖ := by
    intro ρ _
    calc ‖∫ x, f x ∂ρ‖
        ≤ ∫ x, ‖f x‖ ∂ρ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _x : X, ‖f‖ ∂ρ := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
            norm_nonneg _) (integrable_const _) (Filter.Eventually.of_forall fun x ↦ ?_)
          exact ContinuousMap.norm_coe_le_norm f x
      _ = ρ.real Set.univ * ‖f‖ := by simp [MeasureTheory.integral_const, smul_eq_mul]
  unfold complexMeasureIntegral
  dsimp only
  have h1 : ‖(∫ x, f x ∂jr.posPart) - (∫ x, f x ∂jr.negPart)‖ ≤
      (jr.posPart.real Set.univ + jr.negPart.real Set.univ) * ‖f‖ := by
    calc ‖(∫ x, f x ∂jr.posPart) - (∫ x, f x ∂jr.negPart)‖
        ≤ ‖∫ x, f x ∂jr.posPart‖ + ‖∫ x, f x ∂jr.negPart‖ := norm_sub_le _ _
      _ ≤ jr.posPart.real Set.univ * ‖f‖ + jr.negPart.real Set.univ * ‖f‖ :=
          add_le_add (hterm _) (hterm _)
      _ = (jr.posPart.real Set.univ + jr.negPart.real Set.univ) * ‖f‖ := by ring
  have h2 : ‖I * ((∫ x, f x ∂ji.posPart) - (∫ x, f x ∂ji.negPart))‖ ≤
      (ji.posPart.real Set.univ + ji.negPart.real Set.univ) * ‖f‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖(∫ x, f x ∂ji.posPart) - (∫ x, f x ∂ji.negPart)‖
        ≤ ‖∫ x, f x ∂ji.posPart‖ + ‖∫ x, f x ∂ji.negPart‖ := norm_sub_le _ _
      _ ≤ ji.posPart.real Set.univ * ‖f‖ + ji.negPart.real Set.univ * ‖f‖ :=
          add_le_add (hterm _) (hterm _)
      _ = (ji.posPart.real Set.univ + ji.negPart.real Set.univ) * ‖f‖ := by ring
  calc ‖((∫ x, f x ∂jr.posPart) - (∫ x, f x ∂jr.negPart)) +
          I * ((∫ x, f x ∂ji.posPart) - (∫ x, f x ∂ji.negPart))‖
      ≤ ‖(∫ x, f x ∂jr.posPart) - (∫ x, f x ∂jr.negPart)‖ +
          ‖I * ((∫ x, f x ∂ji.posPart) - (∫ x, f x ∂ji.negPart))‖ := norm_add_le _ _
    _ ≤ (jr.posPart.real Set.univ + jr.negPart.real Set.univ) * ‖f‖ +
          (ji.posPart.real Set.univ + ji.negPart.real Set.univ) * ‖f‖ := add_le_add h1 h2
    _ ≤ C * ‖f‖ := by
        dsimp only [C]
        nlinarith [norm_nonneg f]

/-- A complex Borel measure on a compact metrizable space whose integral vanishes on all continuous
complex-valued functions is the zero measure. -/
theorem eq_zero_of_forall_complexMeasureIntegral_eq_zero
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ComplexMeasure X} (h : ∀ f : C(X, ℂ), complexMeasureIntegral μ f = 0) :
    μ = 0 := by
  let jr := SignedMeasure.toJordanDecomposition (ComplexMeasure.re μ)
  let ji := SignedMeasure.toJordanDecomposition (ComplexMeasure.im μ)
  have hreal : ∀ g : BoundedContinuousFunction X ℝ,
      ∫ x, g x ∂jr.posPart = ∫ x, g x ∂jr.negPart ∧
      ∫ x, g x ∂ji.posPart = ∫ x, g x ∂ji.negPart := by
    intro g
    let fc : C(X, ℂ) := ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have h0 := h fc
    unfold complexMeasureIntegral at h0
    dsimp only at h0
    have hcoe : ∀ (ρ : Measure X), ∫ x, fc x ∂ρ = ((∫ x, g x ∂ρ : ℝ) : ℂ) := fun ρ ↦ by
      simpa [fc] using (integral_ofReal (𝕜 := ℂ) (μ := ρ) (f := fun x ↦ g x))
    rw [hcoe jr.posPart, hcoe jr.negPart, hcoe ji.posPart, hcoe ji.negPart] at h0
    have hre := congr_arg Complex.re h0
    have him := congr_arg Complex.im h0
    simp only [add_re, sub_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im,
      add_im, sub_im, mul_im, sub_self, zero_add, add_zero, zero_re, zero_im] at hre him
    exact ⟨sub_eq_zero.mp hre, sub_eq_zero.mp him⟩
  have hr_eq : jr.posPart = jr.negPart :=
    MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ (hreal g).1
  have hi_eq : ji.posPart = ji.negPart :=
    MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ (hreal g).2
  have hre_zero : ComplexMeasure.re μ = 0 := by
    rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition (ComplexMeasure.re μ)]
    change jr.posPart.toSignedMeasure - jr.negPart.toSignedMeasure = 0
    rw [Measure.toSignedMeasure_congr hr_eq, sub_self]
  have him_zero : ComplexMeasure.im μ = 0 := by
    rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition (ComplexMeasure.im μ)]
    change ji.posPart.toSignedMeasure - ji.negPart.toSignedMeasure = 0
    rw [Measure.toSignedMeasure_congr hi_eq, sub_self]
  rw [← ComplexMeasure.toComplexMeasure_to_signedMeasure μ, hre_zero, him_zero]
  ext s hs
  simp only [SignedMeasure.toComplexMeasure_apply, FunLike.coe_zero, Pi.zero_apply]
  rfl

/-- Complex Riesz–Markov–Kakutani representation on `C(Cube m, ℂ)`: every continuous `ℂ`-linear
functional `Λ : StrongDual ℂ C(Cube m, ℂ)` is represented by a `ComplexMeasure (Cube m)`. -/
private theorem exists_complexMeasure_of_strongDual (m : ℕ)
    (Λ : StrongDual ℂ C(Cube m, ℂ)) :
    ∃ μ : ComplexMeasure (Cube m), ∀ f : C(Cube m, ℂ), Λ f = complexMeasureIntegral μ f := by
  let toComplex : C_c(Cube m, ℝ) →ₗ[ℝ] C(Cube m, ℂ) :=
    { toFun := fun g ↦ ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
      map_add' := fun g₁ g₂ ↦ by ext x; simp
      map_smul' := fun r g ↦ by ext x; simp }
  let Λre : C_c(Cube m, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ (Λ (toComplex g)).re
      map_add' := fun g₁ g₂ ↦ by simp [map_add]
      map_smul' := fun r g ↦ by
        simp only [map_smul, RingHom.id_apply]
        have : (Λ (r • toComplex g)).re = ((r : ℂ) * Λ (toComplex g)).re := by
          have hsm : r • toComplex g = (r : ℂ) • toComplex g := by ext x; simp
          rw [hsm, map_smul, smul_eq_mul]
        rw [this]
        simp }
  let Λim : C_c(Cube m, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ (Λ (toComplex g)).im
      map_add' := fun g₁ g₂ ↦ by simp [map_add]
      map_smul' := fun r g ↦ by
        simp only [map_smul, RingHom.id_apply]
        have : (Λ (r • toComplex g)).im = ((r : ℂ) * Λ (toComplex g)).im := by
          have hsm : r • toComplex g = (r : ℂ) • toComplex g := by ext x; simp
          rw [hsm, map_smul, smul_eq_mul]
        rw [this]
        simp }
  have hnorm_le : ∀ (f g : C_c(Cube m, ℝ)), 0 ≤ g → g ≤ f →
      ‖toComplex g‖ ≤ ‖(f : C(Cube m, ℝ))‖ := by
    intro f g hg hgf
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    change ‖(g x : ℂ)‖ ≤ ‖(f : C(Cube m, ℝ))‖
    rw [Complex.norm_real, Real.norm_of_nonneg (hg x)]
    exact (hgf x).trans ((le_abs_self (f x)).trans (ContinuousMap.norm_coe_le_norm
      (f : C(Cube m, ℝ)) x))
  have hbdd_re : ∀ f : C_c(Cube m, ℝ), BddAbove (Λre '' Set.Icc 0 f) := by
    intro f
    refine ⟨‖Λ‖ * ‖(f : C(Cube m, ℝ))‖, ?_⟩
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    calc Λre g ≤ ‖Λ (toComplex g)‖ := Complex.re_le_norm _
      _ ≤ ‖Λ‖ * ‖toComplex g‖ := Λ.le_opNorm _
      _ ≤ ‖Λ‖ * ‖(f : C(Cube m, ℝ))‖ :=
          mul_le_mul_of_nonneg_left (hnorm_le f g hg0 hgf) (norm_nonneg _)
  have hbdd_im : ∀ f : C_c(Cube m, ℝ), BddAbove (Λim '' Set.Icc 0 f) := by
    intro f
    refine ⟨‖Λ‖ * ‖(f : C(Cube m, ℝ))‖, ?_⟩
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    calc Λim g ≤ ‖Λ (toComplex g)‖ := Complex.im_le_norm _
      _ ≤ ‖Λ‖ * ‖toComplex g‖ := Λ.le_opNorm _
      _ ≤ ‖Λ‖ * ‖(f : C(Cube m, ℝ))‖ :=
          mul_le_mul_of_nonneg_left (hnorm_le f g hg0 hgf) (norm_nonneg _)
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hre_rep⟩ :=
    (TauCeti.RealRMK.forall_bddAbove_image_Icc_iff_exists_regular Λre).mp hbdd_re
  obtain ⟨ν₁, ν₂, hν₁, hν₂, him_rep⟩ :=
    (TauCeti.RealRMK.forall_bddAbove_image_Icc_iff_exists_regular Λim).mp hbdd_im
  have : IsFiniteMeasure μ₁ := ⟨isCompact_univ.measure_lt_top⟩
  have : IsFiniteMeasure μ₂ := ⟨isCompact_univ.measure_lt_top⟩
  have : IsFiniteMeasure ν₁ := ⟨isCompact_univ.measure_lt_top⟩
  have : IsFiniteMeasure ν₂ := ⟨isCompact_univ.measure_lt_top⟩
  let μ : ComplexMeasure (Cube m) :=
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toComplexMeasure
      (ν₁.toSignedMeasure - ν₂.toSignedMeasure)
  refine ⟨μ, fun f ↦ ?_⟩
  let fre : C_c(Cube m, ℝ) :=
    ⟨⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩,
      HasCompactSupport.of_compactSpace _⟩
  let fim : C_c(Cube m, ℝ) :=
    ⟨⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩,
      HasCompactSupport.of_compactSpace _⟩
  have hf_eq : f = toComplex fre + I • toComplex fim := by
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, toComplex, fre, fim,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk]
    rw [mul_comm I, Complex.re_add_im]
  have hreal_rep : ∀ g : C_c(Cube m, ℝ),
      Λ (toComplex g) = complexMeasureIntegral μ (toComplex g) := by
    intro g
    rw [complexMeasureIntegral_of_four_measures]
    have hcoe : ∀ (ρ : Measure (Cube m)),
        ∫ x, toComplex g x ∂ρ = ((∫ x, g x ∂ρ : ℝ) : ℂ) := fun ρ ↦ by
      simpa [toComplex] using (integral_ofReal (𝕜 := ℂ) (μ := ρ) (f := fun x ↦ g x))
    rw [hcoe μ₁, hcoe μ₂, hcoe ν₁, hcoe ν₂]
    apply Complex.ext
    · have h := hre_rep g
      simpa [Λre] using h
    · have h := him_rep g
      simpa [Λim] using h
  conv_lhs => rw [hf_eq]
  rw [map_add, map_smul, hreal_rep fre, hreal_rep fim]
  have hadd := complexMeasureIntegral_add μ (toComplex fre) (I • toComplex fim)
  have hsmul := complexMeasureIntegral_const_mul μ I (toComplex fim)
  have hfun : (f : Cube m → ℂ) = fun x ↦ (toComplex fre) x + (I • toComplex fim) x := by
    funext x
    exact congr_arg (fun h : C(Cube m, ℂ) ↦ h x) hf_eq
  rw [hfun, hadd]
  congr 1
  have hI : ((I • toComplex fim : C(Cube m, ℂ)) : Cube m → ℂ) = fun x ↦ I * (toComplex fim) x := by
    funext x; rfl
  rw [hI, hsmul]
  rfl

/-! ### Theorem A2: Cybenko's Universal Approximation Theorem (`th.uat`, `main.tex:515-525`) -/

/-- Discriminatory condition for an activation function `σ : ℝ → ℂ` on `[0, 1]^m` with respect to
all finite complex Borel measures (`th.uat`, `main.tex:516-519`). -/
def IsDiscriminatory (m : ℕ) (σ : ℝ → ℂ) : Prop :=
  ∀ μ : ComplexMeasure (Cube m),
    (∀ (w : Fin m → ℝ) (φ : ℝ),
      complexMeasureIntegral μ (fun x ↦ σ ((∑ k : Fin m, w k * x.1 k) + φ)) = 0) →
    μ = 0

/-- Positive-measure-only discriminatory condition, used to exhibit the counterexample showing that
signed/complex measures are necessary in Theorem A2 (`main.tex:516`). -/
def IsPosDiscriminatory (m : ℕ) (σ : ℝ → ℂ) : Prop :=
  ∀ μ : Measure (Cube m), [IsFiniteMeasure μ] →
    (∀ (w : Fin m → ℝ) (φ : ℝ),
      ∫ x, σ ((∑ k : Fin m, w k * x.1 k) + φ) ∂μ = 0) →
    μ = 0

/-- Single-hidden-layer UAT sum with complex outer weights (`α : Fin L → ℂ`). -/
noncomputable def uatSumComplex {m : ℕ} (σ : ℝ → ℂ) (L : ℕ)
    (α : Fin L → ℂ) (w : Fin L → Fin m → ℝ) (φ : Fin L → ℝ) (x : Cube m) : ℂ :=
  ∑ j : Fin L, α j * σ ((∑ k : Fin m, w j k * x.1 k) + φ j)

/-- Family of length-`L` UAT sums with complex outer weights (`Cube m → ℂ`). -/
def uatFamilyComplex (m : ℕ) (σ : ℝ → ℂ) (L : ℕ) : Set (Cube m → ℂ) :=
  {g | ∃ (α : Fin L → ℂ) (w : Fin L → Fin m → ℝ) (φ : Fin L → ℝ),
    g = uatSumComplex σ L α w φ}

/-- Single-hidden-layer UAT sum with real outer weights (`α : Fin L → ℝ`), matching the literal
phrasing `α_n ∈ ℝ` in `main.tex:523`. -/
noncomputable def uatSumReal {m : ℕ} (σ : ℝ → ℂ) (L : ℕ)
    (α : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (φ : Fin L → ℝ) (x : Cube m) : ℂ :=
  ∑ j : Fin L, (α j : ℂ) * σ ((∑ k : Fin m, w j k * x.1 k) + φ j)

/-- Family of length-`L` UAT sums with real outer weights (`Cube m → ℂ`). -/
def uatFamilyReal (m : ℕ) (σ : ℝ → ℂ) (L : ℕ) : Set (Cube m → ℂ) :=
  {g | ∃ (α : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (φ : Fin L → ℝ),
    g = uatSumReal σ L α w φ}

/-- Explicit sum formula for `uatSumReal`. -/
theorem uatSumReal_eq {m : ℕ} (σ : ℝ → ℂ) (L : ℕ)
    (α : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (φ : Fin L → ℝ) (x : Cube m) :
    uatSumReal σ L α w φ x =
      ∑ j : Fin L, (α j : ℂ) * σ ((∑ k : Fin m, w j k * x.1 k) + φ j) := by rfl

/-- Membership characterization for `uatFamilyReal`. -/
theorem mem_uatFamilyReal_iff {m : ℕ} {σ : ℝ → ℂ} {L : ℕ} {g : Cube m → ℂ} :
    g ∈ uatFamilyReal m σ L ↔
      ∃ (α : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (φ : Fin L → ℝ),
        g = uatSumReal σ L α w φ := by rfl

/-- Public counterexample showing positive-only Borel measures are insufficient in Theorem A2
(`th.uat`, `main.tex:515-525`): the constant function `σ(t) = 1` is continuous and discriminatory
for all finite positive Borel measures, yet for every `m ≥ 1` the continuous function `f(x) = x_0`
cannot be uniformly approximated within `< 1/2` by any UAT sum with activation `σ = 1`. -/
theorem not_universal_uat_pos_measures {m : ℕ} (hm : 0 < m) :
    let σ : ℝ → ℂ := fun _ ↦ 1
    Continuous σ ∧ IsPosDiscriminatory m σ ∧
      ∃ f : Cube m → ℂ, Continuous f ∧
        ∀ (L : ℕ) (g : Cube m → ℂ), g ∈ uatFamilyComplex m σ L →
          ∃ x : Cube m, (1 / 2 : ℝ) ≤ ‖f x - g x‖ := by
  intro σ
  refine ⟨continuous_const, ?_, ?_⟩
  · intro μ _ h0
    have h1 := h0 0 0
    simp only [σ, MeasureTheory.integral_const] at h1
    have huniv : μ Set.univ = 0 := by
      have hreal : (μ Set.univ).toReal = 0 := by
        simpa [Measure.real, smul_eq_mul] using congr_arg Complex.re h1
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top μ Set.univ)
    exact Measure.measure_univ_eq_zero.mp huniv
  · let i0 : Fin m := ⟨0, hm⟩
    let f : Cube m → ℂ := fun x ↦ (x.1 i0 : ℂ)
    refine ⟨f, Complex.continuous_ofReal.comp ((continuous_apply i0).comp continuous_subtype_val),
      fun L g hg ↦ ?_⟩
    obtain ⟨α, w, φ, rfl⟩ := hg
    let x0 : Cube m := cubeZero m
    let x1 : Cube m := cubeBasis i0
    have hgx : uatSumComplex σ L α w φ x0 = uatSumComplex σ L α w φ x1 := by
      simp [uatSumComplex, σ]
    have hdiff : (f x1 - uatSumComplex σ L α w φ x1) - (f x0 - uatSumComplex σ L α w φ x0) = 1 := by
      rw [hgx]
      simp [f, x0, x1, cubeZero_val, cubeBasis_val]
    have htri : (1 : ℝ) ≤ ‖f x1 - uatSumComplex σ L α w φ x1‖ +
        ‖f x0 - uatSumComplex σ L α w φ x0‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖(f x1 - uatSumComplex σ L α w φ x1) - (f x0 - uatSumComplex σ L α w φ x0)‖ := by
            rw [hdiff]
        _ ≤ ‖f x1 - uatSumComplex σ L α w φ x1‖ + ‖f x0 - uatSumComplex σ L α w φ x0‖ :=
            norm_sub_le _ _
    by_cases hle : (1 / 2 : ℝ) ≤ ‖f x1 - uatSumComplex σ L α w φ x1‖
    · exact ⟨x1, hle⟩
    · exact ⟨x0, by linarith⟩

private lemma continuous_linear_cube {m : ℕ} (w : Fin m → ℝ) :
    Continuous (fun x : Cube m ↦ ∑ k : Fin m, w k * x.1 k) := by
  have hgen : ∀ s : Finset (Fin m), Continuous (fun x : Cube m ↦ ∑ k ∈ s, w k * x.1 k) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul ((continuous_apply a).comp continuous_subtype_val)).add ih
  exact hgen Finset.univ

/-- The complex exponential activation `σ(t) = e^{i t}` is discriminatory for all finite complex
Borel measures on `[0, 1]^m` (`main.tex:167, 524`). -/
theorem exp_I_discriminatory (m : ℕ) :
    IsDiscriminatory m (fun t ↦ Complex.exp (I * t)) := by
  intro μ hμ
  let expC : (Fin m → ℝ) × ℝ → C(Cube m, ℂ) := fun p ↦
    ⟨fun x ↦ Complex.exp (I * (((∑ k : Fin m, p.1 k * x.1 k) + p.2 : ℝ) : ℂ)),
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_linear_cube p.1).add continuous_const)))⟩
  let S : Submodule ℂ C(Cube m, ℂ) := Submodule.span ℂ (Set.range expC)
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ ↦ ∀ b ∈ S, a * b ∈ S) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨⟨w₁, φ₁⟩, rfl⟩ b hb
      refine Submodule.span_induction (p := fun b _ ↦ expC (w₁, φ₁) * b ∈ S) ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨⟨w₂, φ₂⟩, rfl⟩
        have heq : expC (w₁, φ₁) * expC (w₂, φ₂) = expC (w₁ + w₂, φ₁ + φ₂) := by
          ext x
          simp only [ContinuousMap.mul_apply, expC, ContinuousMap.coe_mk, ← Complex.exp_add,
            Pi.add_apply]
          congr 1
          push_cast
          rw [← mul_add]
          congr 1
          have hsum : ∑ k : Fin m, ((w₁ k : ℂ) + (w₂ k : ℂ)) * (x.1 k : ℂ) =
              (∑ k : Fin m, (w₁ k : ℂ) * (x.1 k : ℂ)) +
                ∑ k : Fin m, (w₂ k : ℂ) * (x.1 k : ℂ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hsum]
          ring
        rw [heq]
        exact Submodule.subset_span ⟨(w₁ + w₂, φ₁ + φ₂), rfl⟩
      · simp [S.zero_mem]
      · intro x y _ _ hx hy; rw [mul_add]; exact S.add_mem hx hy
      · intro c x _ hx; rw [mul_smul_comm]; exact S.smul_mem c hx
    · intro b _; simp [S.zero_mem]
    · intro x y _ _ hx hy b hb; rw [add_mul]; exact S.add_mem (hx b hb) (hy b hb)
    · intro c x _ hx b hb; rw [smul_mul_assoc]; exact S.smul_mem c (hx b hb)
  have hstar : ∀ a ∈ S, star a ∈ S := by
    intro a ha
    refine Submodule.span_induction (p := fun a _ ↦ star a ∈ S) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨⟨w, φ⟩, rfl⟩
      have heq : star (expC (w, φ)) = expC (-w, -φ) := by
        ext x
        simp only [ContinuousMap.star_apply, expC, ContinuousMap.coe_mk, Complex.star_def,
          ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          Pi.neg_apply, neg_mul]
        congr 1
        push_cast
        rw [Finset.sum_neg_distrib]
        ring
      rw [heq]
      exact Submodule.subset_span ⟨(-w, -φ), rfl⟩
    · simp [S.zero_mem]
    · intro x y _ _ hx hy; rw [star_add]; exact S.add_mem hx hy
    · intro c x _ hx; rw [star_smul]; exact S.smul_mem (star c) hx
  have hone : (1 : C(Cube m, ℂ)) ∈ S := by
    have heq : (1 : C(Cube m, ℂ)) = expC (0, 0) := by
      ext x
      simp [expC]
    rw [heq]
    exact Submodule.subset_span ⟨(0, 0), rfl⟩
  let A : StarSubalgebra ℂ C(Cube m, ℂ) :=
    { toSubalgebra :=
        { carrier := S
          mul_mem' := fun ha hb ↦ hmul _ ha _ hb
          one_mem' := hone
          add_mem' := fun ha hb ↦ S.add_mem ha hb
          zero_mem' := S.zero_mem
          algebraMap_mem' := fun c ↦ by
            have : algebraMap ℂ C(Cube m, ℂ) c = c • (1 : C(Cube m, ℂ)) := by
              ext x; simp
            rw [this]
            exact S.smul_mem c hone }
      star_mem' := fun ha ↦ hstar _ ha }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hval : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    obtain ⟨k, hk⟩ : ∃ k : Fin m, x.1 k ≠ y.1 k := by
      by_contra h
      push Not at h
      exact hval (funext h)
    let ek : Fin m → ℝ := Pi.single (M := fun _ : Fin m ↦ ℝ) k (1 : ℝ)
    refine ⟨expC (ek, 0), ⟨expC (ek, 0),
      Submodule.subset_span ⟨(ek, 0), rfl⟩, rfl⟩, ?_⟩
    simp only [expC, ContinuousMap.coe_mk]
    have hsum : ∀ z : Cube m, ∑ j : Fin m, ek j * z.1 j = z.1 k := by
      intro z
      rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro j _ hjk; simp [ek, Pi.single_eq_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum x, hsum y]
    intro heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨n, hn⟩ := heq
    have hdiff : x.1 k - y.1 k = n * (2 * Real.pi) := by
      have him := congr_arg Complex.im hn
      simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, add_zero, add_im,
        mul_re, intCast_re, intCast_im, zero_add, re_ofNat, im_ofNat,
        mul_zero, sub_zero] at him
      linarith
    have hbd : |x.1 k - y.1 k| ≤ 1 := by
      have hx := x.2 k
      have hy := y.2 k
      rw [abs_le]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hn0 : n = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        exact_mod_cast this
      have h2pi : (2 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hge : 2 * Real.pi ≤ |x.1 k - y.1 k| := by
        rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith
      linarith
    rw [hn0, Int.cast_zero, zero_mul] at hdiff
    exact hk (sub_eq_zero.mp hdiff)
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hvanish_A : ∀ g ∈ A, complexMeasureIntegral μ g = 0 := by
    intro g hg
    have hgS : g ∈ S := hg
    refine Submodule.span_induction
      (p := fun (g : C(Cube m, ℂ)) _ ↦ complexMeasureIntegral μ g = 0) ?_ ?_ ?_ ?_ hgS
    · rintro _ ⟨⟨w, φ⟩, rfl⟩
      exact hμ w φ
    · unfold complexMeasureIntegral
      simp
    · intro x y _ _ hx hy
      have hxy : ((x + y : C(Cube m, ℂ)) : Cube m → ℂ) = fun t ↦ x t + y t := rfl
      rw [hxy, complexMeasureIntegral_add μ x y, hx, hy, add_zero]
    · intro c x _ hx
      have hcx : ((c • x : C(Cube m, ℂ)) : Cube m → ℂ) = fun t ↦ c * x t := rfl
      rw [hcx, complexMeasureIntegral_const_mul μ c x, hx, mul_zero]
  apply eq_zero_of_forall_complexMeasureIntegral_eq_zero
  intro f
  have hf_mem : f ∈ A.topologicalClosure := by rw [hdense]; trivial
  have hmem_cl : f ∈ closure (A : Set C(Cube m, ℂ)) := hf_mem
  rw [Metric.mem_closure_iff] at hmem_cl
  obtain ⟨C, hCpos, hCbd⟩ := exists_norm_complexMeasureIntegral_le μ
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hgA, hfg⟩ := hmem_cl (ε / C) (div_pos hε hCpos)
  have hsub_eq : complexMeasureIntegral μ f = complexMeasureIntegral μ (f - g : C(Cube m, ℂ)) := by
    have hfun : (f : Cube m → ℂ) = fun x ↦ (f - g) x + g x := by
      funext x; simp
    conv_lhs => rw [hfun]
    rw [complexMeasureIntegral_add μ (f - g) g, hvanish_A g hgA, add_zero]
  rw [hsub_eq, zero_add]
  calc ‖complexMeasureIntegral μ (f - g : C(Cube m, ℂ))‖
      ≤ C * ‖f - g‖ := hCbd (f - g)
    _ ≤ C * (ε / C) := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left hfg.le hCpos.le
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-- Public counterexample showing that for a general real-valued discriminatory activation
(here `σ(t) = cos t`), real outer weights `α_n ∈ ℝ` in `th.uat` (`main.tex:523`) cannot uniformly
approximate complex-valued continuous functions such as `f ≡ i`. -/
theorem not_universal_uat_real_weights_real_activation (m : ℕ) :
    let σ : ℝ → ℂ := fun t ↦ (Real.cos t : ℂ)
    Continuous σ ∧ IsDiscriminatory m σ ∧
      ∃ f : Cube m → ℂ, Continuous f ∧
        ∀ (L : ℕ) (g : Cube m → ℂ), g ∈ uatFamilyReal m σ L →
          ∃ x : Cube m, (1 : ℝ) ≤ ‖f x - g x‖ := by
  intro σ
  refine ⟨Complex.continuous_ofReal.comp Real.continuous_cos, ?_, ?_⟩
  · intro μ hμ
    apply exp_I_discriminatory m μ
    intro w φ
    have hlin : Continuous (fun x : Cube m ↦ ∑ k : Fin m, w k * x.1 k) :=
      continuous_linear_cube w
    let fc : C(Cube m, ℂ) :=
      ⟨fun x ↦ (Real.cos ((∑ k : Fin m, w k * x.1 k) + φ) : ℂ),
        Complex.continuous_ofReal.comp (Real.continuous_cos.comp (hlin.add continuous_const))⟩
    let fs : C(Cube m, ℂ) :=
      ⟨fun x ↦ (Real.cos ((∑ k : Fin m, w k * x.1 k) + (φ - Real.pi / 2)) : ℂ),
        Complex.continuous_ofReal.comp (Real.continuous_cos.comp (hlin.add continuous_const))⟩
    have hexp : (fun x : Cube m ↦ Complex.exp (I * (((∑ k : Fin m, w k * x.1 k) + φ : ℝ) : ℂ))) =
        fun x ↦ fc x + (I • fs) x := by
      ext x
      have harg : I * (((∑ k : Fin m, w k * x.1 k) + φ : ℝ) : ℂ) =
          (((∑ k : Fin m, w k * x.1 k) + φ : ℝ) : ℂ) * I := mul_comm _ _
      have hcos : Real.cos ((∑ k : Fin m, w k * x.1 k) + (φ - Real.pi / 2)) =
          Real.sin ((∑ k : Fin m, w k * x.1 k) + φ) := by
        have : (∑ k : Fin m, w k * x.1 k) + (φ - Real.pi / 2) =
            ((∑ k : Fin m, w k * x.1 k) + φ) - Real.pi / 2 := by ring
        rw [this, Real.cos_sub_pi_div_two]
      simp only [fc, fs, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, hcos]
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    dsimp only
    rw [hexp, complexMeasureIntegral_add μ fc (I • fs)]
    have h1 : complexMeasureIntegral μ fc = 0 := hμ w φ
    have h2 : complexMeasureIntegral μ (I • fs : C(Cube m, ℂ)) = 0 := by
      change complexMeasureIntegral μ (fun x ↦ I * fs x) = 0
      have hfs : complexMeasureIntegral μ fs = 0 := hμ w (φ - Real.pi / 2)
      rw [complexMeasureIntegral_const_mul μ I fs, hfs, mul_zero]
    rw [h1, h2, add_zero]
  · let f : Cube m → ℂ := fun _ ↦ I
    refine ⟨f, continuous_const, fun L g hg ↦ ?_⟩
    obtain ⟨α, w, φ, rfl⟩ := hg
    let x0 : Cube m := cubeZero m
    have him : (uatSumReal σ L α w φ x0).im = 0 := by
      simp only [uatSumReal, σ, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    refine ⟨x0, ?_⟩
    calc (1 : ℝ) = |(f x0 - uatSumReal σ L α w φ x0).im| := by simp [f, him]
      _ ≤ ‖f x0 - uatSumReal σ L α w φ x0‖ := Complex.abs_im_le_norm _

/-- Repaired **Theorem A2** (Cybenko's Universal Approximation Theorem, `th.uat`,
`main.tex:515-525`): for every continuous activation `σ : ℝ → ℂ` that is discriminatory with
respect to all finite complex Borel measures on `[0, 1]^m`, finite sums
`∑_{j=1}^L α_j σ(w_j · x + φ_j)` with `α_j ∈ ℂ`, `w_j ∈ ℝ^m`, `φ_j ∈ ℝ` are uniformly universal
for continuous functions `f : [0, 1]^m → ℂ`. -/
theorem uat_universal_complex (m : ℕ) {σ : ℝ → ℂ} (hσ : Continuous σ)
    (hdisc : IsDiscriminatory m σ) :
    IsUniversalUniform (uatFamilyComplex m σ) {f : Cube m → ℂ | Continuous f} := by
  rw [isUniversalUniform_iff]
  constructor
  · rintro L g ⟨α, w, φ, rfl⟩
    refine ⟨Fin.snoc α 0, Fin.snoc w 0, Fin.snoc φ 0, ?_⟩
    ext x
    simp [uatSumComplex, Fin.sum_univ_castSucc]
  · intro f hf ε hε
    let fC : C(Cube m, ℂ) := ⟨f, hf⟩
    let atom : (Fin m → ℝ) × ℝ → C(Cube m, ℂ) := fun p ↦
      ⟨fun x ↦ σ ((∑ k : Fin m, p.1 k * x.1 k) + p.2),
        hσ.comp ((continuous_linear_cube p.1).add continuous_const)⟩
    let S : Submodule ℂ C(Cube m, ℂ) := Submodule.span ℂ (Set.range atom)
    have hdense : closure (S : Set C(Cube m, ℂ)) = Set.univ := by
      by_contra hne
      obtain ⟨h0, hh0⟩ : ∃ h0 : C(Cube m, ℂ), h0 ∉ closure (S : Set C(Cube m, ℂ)) := by
        by_contra hall
        push Not at hall
        exact hne (Set.eq_univ_iff_forall.mpr hall)
      have hconvS : Convex ℝ (S : Set C(Cube m, ℂ)) := by
        intro x hx y hy a b _ _ _
        have hsm : ∀ (r : ℝ) (z : C(Cube m, ℂ)), r • z = (r : ℂ) • z := fun r z ↦ by
          ext t; simp
        rw [hsm a x, hsm b y]
        exact S.add_mem (S.smul_mem (a : ℂ) hx) (S.smul_mem (b : ℂ) hy)
      have hconv : Convex ℝ (closure (S : Set C(Cube m, ℂ))) := hconvS.closure
      obtain ⟨Λ, u, hΛ_lt, hu_lt⟩ :=
        RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv isClosed_closure hh0
      have hΛ_zero_S : ∀ g ∈ S, Λ g = 0 := by
        intro g hg
        by_contra hgne
        let c : ℂ := (((|u| + 1) / ‖Λ g‖ ^ 2 : ℝ) : ℂ) * conj (Λ g)
        have hmem : c • g ∈ closure (S : Set C(Cube m, ℂ)) :=
          subset_closure (S.smul_mem c hg)
        have hlt := hΛ_lt (c • g) hmem
        have hval : Λ (c • g) = ((|u| + 1 : ℝ) : ℂ) := by
          rw [map_smul, smul_eq_mul]
          dsimp only [c]
          rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
          have hnorm_pos : (0 : ℝ) < ‖Λ g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgne)
          rw [div_mul_cancel₀ _ hnorm_pos.ne']
        rw [hval, RCLike.re_to_complex, Complex.ofReal_re] at hlt
        have : u ≤ |u| := le_abs_self u
        linarith
      obtain ⟨μ, hμ_rep⟩ := exists_complexMeasure_of_strongDual m Λ
      have hμ_zero : μ = 0 := hdisc μ fun w φ ↦ by
        have hmem : atom (w, φ) ∈ S := Submodule.subset_span ⟨(w, φ), rfl⟩
        change complexMeasureIntegral μ (atom (w, φ)) = 0
        rw [← hμ_rep (atom (w, φ)), hΛ_zero_S _ hmem]
      have hΛ_zero : ∀ g : C(Cube m, ℂ), Λ g = 0 := fun g ↦ by
        rw [hμ_rep g, hμ_zero, complexMeasureIntegral_zero]
      have h0_lt : (0 : ℝ) < u := by
        have := hΛ_lt 0 (subset_closure S.zero_mem)
        simpa using this
      have := hΛ_zero h0
      rw [this, map_zero] at hu_lt
      linarith
    have hf_cl : fC ∈ closure (S : Set C(Cube m, ℂ)) := by rw [hdense]; trivial
    rw [Metric.mem_closure_iff] at hf_cl
    obtain ⟨gC, hgS, hfg⟩ := hf_cl ε hε
    have hg_mem : ∃ L : ℕ, (gC : Cube m → ℂ) ∈ uatFamilyComplex m σ L := by
      refine Submodule.span_induction
        (p := fun (g : C(Cube m, ℂ)) _ ↦ ∃ L : ℕ, (g : Cube m → ℂ) ∈ uatFamilyComplex m σ L)
        ?_ ?_ ?_ ?_ hgS
      · rintro _ ⟨⟨w, φ⟩, rfl⟩
        exact ⟨1, fun _ ↦ 1, fun _ ↦ w, fun _ ↦ φ, funext fun x ↦ by simp [uatSumComplex, atom]⟩
      · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, funext fun x ↦ by simp [uatSumComplex]⟩
      · rintro g₁ g₂ _ _ ⟨L₁, α₁, w₁, φ₁, h₁⟩ ⟨L₂, α₂, w₂, φ₂, h₂⟩
        refine ⟨L₁ + L₂, Fin.append α₁ α₂, Fin.append w₁ w₂, Fin.append φ₁ φ₂, funext fun x ↦ ?_⟩
        have h1x := congr_fun h₁ x
        have h2x := congr_fun h₂ x
        simp only [ContinuousMap.add_apply, h1x, h2x, uatSumComplex, Fin.sum_univ_add,
          Fin.append_left, Fin.append_right]
      · rintro c g₁ _ ⟨L₁, α₁, w₁, φ₁, h₁⟩
        refine ⟨L₁, fun j ↦ c * α₁ j, w₁, φ₁, funext fun x ↦ ?_⟩
        have h1x := congr_fun h₁ x
        simp only [ContinuousMap.smul_apply, smul_eq_mul, h1x, uatSumComplex, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    obtain ⟨L, hgL⟩ := hg_mem
    refine ⟨L, gC, hgL, fun x ↦ ?_⟩
    calc ‖f x - gC x‖ = ‖(fC - gC) x‖ := rfl
      _ ≤ ‖fC - gC‖ := ContinuousMap.norm_coe_le_norm (fC - gC) x
      _ = dist fC gC := (dist_eq_norm fC gC).symm
      _ ≤ ε := hfg.le

/-- Specialization of Theorem A2 to `σ(t) = e^{i t}` (`main.tex:167, 524`): real outer weights
`α_n ∈ ℝ` and real phases `φ_n ∈ ℝ` suffice for uniform universality on continuous functions
`f : [0, 1]^m → ℂ`. -/
theorem uat_exp_universal_real_weights (m : ℕ) :
    IsUniversalUniform (uatFamilyReal m (fun t ↦ Complex.exp (I * t)))
      {f : Cube m → ℂ | Continuous f} := by
  have hσ : Continuous (fun t : ℝ ↦ Complex.exp (I * t)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hu := uat_universal_complex m hσ (exp_I_discriminatory m)
  rw [isUniversalUniform_iff] at hu ⊢
  constructor
  · rintro L g ⟨α, w, φ, rfl⟩
    refine ⟨Fin.snoc α 0, Fin.snoc w 0, Fin.snoc φ 0, ?_⟩
    ext x
    simp [uatSumReal, Fin.sum_univ_castSucc]
  · intro f hf ε hε
    obtain ⟨L, g, ⟨α, w, φ, rfl⟩, hfg⟩ := hu.2 f hf ε hε
    refine ⟨L, uatSumComplex (fun t ↦ Complex.exp (I * t)) L α w φ,
      ⟨fun j ↦ ‖α j‖, w, fun j ↦ φ j + (α j).arg, ?_⟩, hfg⟩
    ext x
    simp only [uatSumComplex, uatSumReal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpolar : α j = (‖α j‖ : ℂ) * Complex.exp ((α j).arg * I) :=
      (Complex.norm_mul_exp_arg_mul_I (α j)).symm
    conv_lhs => rw [hpolar]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-! ### Corollary 1: Functional-Analysis Universality (`cor.analysis`, `main.tex:331-338`) -/

/-- Product-of-trigonometric-polynomials function
`g_{L, N}(x) = ∑_{j=1}^L γ_j ∏_{k=1}^m ∑_{n=-N}^N c_{j,k,n} e^{i π n x_k}` (`main.tex:334`). -/
noncomputable def corAnalysisFn {m : ℕ} (L N : ℕ) (γ : Fin L → ℂ)
    (c : Fin L → Fin m → ℤ → ℂ) (x : Cube m) : ℂ :=
  ∑ j : Fin L, γ j * ∏ k : Fin m, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
    c j k n * Complex.exp (I * Real.pi * n * x.1 k)

/-- Family `𝒢_{L, N}` of functions `Cube m → ℂ` of the form `corAnalysisFn L N γ c`. -/
def corAnalysisSet (m L N : ℕ) : Set (Cube m → ℂ) :=
  {g | ∃ (γ : Fin L → ℂ) (c : Fin L → Fin m → ℤ → ℂ), g = corAnalysisFn L N γ c}

/-- Telescoping bound on a difference of finite products in `ℂ`:
if `‖a k‖ ≤ 1`, `‖b k‖ ≤ 1`, and `‖a k - b k‖ ≤ δ`, then `‖∏ a k - ∏ b k‖ ≤ card s * δ`. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) {δ : ℝ}
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) (hb : ∀ k ∈ s, ‖b k‖ ≤ 1)
    (hab : ∀ k ∈ s, ‖a k - b k‖ ≤ δ) :
    ‖(∏ k ∈ s, a k) - (∏ k ∈ s, b k)‖ ≤ (s.card : ℝ) * δ := by
  classical
  have hnorm_prod_le : ∀ (t : Finset ι), (∀ k ∈ t, ‖a k‖ ≤ 1) → ‖∏ k ∈ t, a k‖ ≤ 1 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert x u hx ih =>
      rw [Finset.prod_insert hx, norm_mul]
      calc ‖a x‖ * ‖∏ k ∈ u, a k‖
          ≤ 1 * 1 := mul_le_mul (ht x (Finset.mem_insert_self x u))
            (ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hsplit : a i * ∏ k ∈ t, a k - b i * ∏ k ∈ t, b k =
        (a i - b i) * ∏ k ∈ t, a k + b i * ((∏ k ∈ t, a k) - (∏ k ∈ t, b k)) := by ring
    rw [hsplit]
    have hprod_a : ‖∏ k ∈ t, a k‖ ≤ 1 :=
      hnorm_prod_le t fun k hk ↦ ha k (Finset.mem_insert_of_mem hk)
    have h1 : ‖(a i - b i) * ∏ k ∈ t, a k‖ ≤ δ := by
      rw [norm_mul]
      calc ‖a i - b i‖ * ‖∏ k ∈ t, a k‖
          ≤ ‖a i - b i‖ * 1 := mul_le_mul_of_nonneg_left hprod_a (norm_nonneg _)
        _ = ‖a i - b i‖ := mul_one _
        _ ≤ δ := hab i (Finset.mem_insert_self i t)
    have h2 : ‖b i * ((∏ k ∈ t, a k) - (∏ k ∈ t, b k))‖ ≤ (t.card : ℝ) * δ := by
      rw [norm_mul]
      calc ‖b i‖ * ‖(∏ k ∈ t, a k) - (∏ k ∈ t, b k)‖
          ≤ 1 * ‖(∏ k ∈ t, a k) - (∏ k ∈ t, b k)‖ :=
            mul_le_mul_of_nonneg_right (hb i (Finset.mem_insert_self i t)) (norm_nonneg _)
        _ = ‖(∏ k ∈ t, a k) - (∏ k ∈ t, b k)‖ := one_mul _
        _ ≤ (t.card : ℝ) * δ :=
            ih (fun k hk ↦ ha k (Finset.mem_insert_of_mem hk))
               (fun k hk ↦ hb k (Finset.mem_insert_of_mem hk))
               (fun k hk ↦ hab k (Finset.mem_insert_of_mem hk))
    calc ‖(a i - b i) * ∏ k ∈ t, a k + b i * ((∏ k ∈ t, a k) - (∏ k ∈ t, b k))‖
        ≤ ‖(a i - b i) * ∏ k ∈ t, a k‖ + ‖b i * ((∏ k ∈ t, a k) - (∏ k ∈ t, b k))‖ :=
          norm_add_le _ _
      _ ≤ δ + (t.card : ℝ) * δ := add_le_add h1 h2
      _ = ((t.card + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- **Corollary 1** (`cor.analysis`, `main.tex:331-338`, explicit `(L, N)` form): every continuous
function `f : [0, 1]^m → ℂ` can be uniformly approximated to arbitrary precision `ε > 0` by a
function `g_{L, N} ∈ 𝒢_{L, N}`. -/
theorem cor_analysis_exists (m : ℕ) {f : Cube m → ℂ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ L N : ℕ, ∃ g ∈ corAnalysisSet m L N, ∀ x : Cube m, ‖f x - g x‖ ≤ ε := by
  have hu := isUniversalUniform_iff.mp (uat_exp_universal_real_weights m)
  obtain ⟨L, u, ⟨α, w, φ, rfl⟩, hfu⟩ := hu.2 f hf (ε / 2) (half_pos hε)
  have hT2 : (1 : ℝ) < 2 := by norm_num
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let A : ℝ := (∑ j : Fin L, |α j|) + 1
  have hApos : 0 < A := by
    have : 0 ≤ ∑ j : Fin L, |α j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith
  let δ : ℝ := ε / (2 * A * ((m : ℝ) + 1))
  have hδpos : 0 < δ := by positivity
  have hex : ∀ p : Fin L × Fin m, ∃ Np : ℕ, ∀ N ≥ Np, ∀ t : AddCircle (2 : ℝ),
      ‖cesaroMean N (reflectPeriodic hT2 (fun s ↦ Complex.exp (I * (w p.1 p.2 * s)))) t -
        reflectPeriodic hT2 (fun s ↦ Complex.exp (I * (w p.1 p.2 * s))) t‖ ≤ δ := by
    intro ⟨j, k⟩
    have hcont : Continuous (reflectPeriodic hT2 (fun s : ℝ ↦ Complex.exp (I * (w j k * s)))) :=
      continuous_reflectPeriodic hT2 (by fun_prop)
    exact fejer_tendstoUniformly hcont δ hδpos
  choose Np hNp using hex
  let N : ℕ := Finset.univ.sup Np
  let γ : Fin L → ℂ := fun j ↦ (α j : ℂ) * Complex.exp (I * φ j)
  let c : Fin L → Fin m → ℤ → ℂ := fun j k n ↦
    (((N + 1 - n.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
      fourierCoeff (reflectPeriodic hT2 (fun s ↦ Complex.exp (I * (w j k * s)))) n
  refine ⟨L, N, corAnalysisFn L N γ c, ⟨γ, c, rfl⟩, fun x ↦ ?_⟩
  have hg_cesaro : ∀ (j : Fin L) (k : Fin m),
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c j k n * Complex.exp (I * Real.pi * n * x.1 k) =
      cesaroMean N (reflectPeriodic hT2 (fun s ↦ Complex.exp (I * (w j k * s))))
        (x.1 k : AddCircle (2 : ℝ)) := by
    intro j k
    rw [cesaroMean_eq_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [c, fourier_coe_apply]
    congr 1
    congr 1
    push_cast
    ring
  have hnorm_ces : ∀ (j : Fin L) (k : Fin m),
      ‖cesaroMean N (reflectPeriodic hT2 (fun s ↦ Complex.exp (I * (w j k * s))))
        (x.1 k : AddCircle (2 : ℝ))‖ ≤ 1 := by
    intro j k
    refine norm_cesaroMean_le N (continuous_reflectPeriodic hT2 (by fun_prop)) (fun y ↦ ?_) _
    refine norm_reflectPeriodic_le hT2 (fun s _ ↦ ?_) y
    have harg : I * ((w j k : ℂ) * (s : ℂ)) = ((w j k * s : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hclose_k : ∀ (j : Fin L) (k : Fin m),
      ‖Complex.exp (I * (w j k * x.1 k)) -
        cesaroMean N (reflectPeriodic hT2 (fun s ↦ Complex.exp (I * (w j k * s))))
          (x.1 k : AddCircle (2 : ℝ))‖ ≤ δ := by
    intro j k
    have hge : Np (j, k) ≤ N := Finset.le_sup (f := Np) (Finset.mem_univ (j, k))
    have h1 := hNp (j, k) N hge (x.1 k : AddCircle (2 : ℝ))
    have hx := x.2 k
    rw [reflectPeriodic_coe_eq hT2 _ hx.1 hx.2, norm_sub_rev] at h1
    exact h1
  have hu_g : ‖uatSumReal (fun t ↦ Complex.exp (I * t)) L α w φ x -
      corAnalysisFn L N γ c x‖ ≤ ε / 2 := by
    simp only [uatSumReal, corAnalysisFn]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin L,
            ((α j : ℂ) * Complex.exp (I * (((∑ k : Fin m, w j k * x.1 k) + φ j : ℝ) : ℂ)) -
              γ j * ∏ k : Fin m, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
                c j k n * Complex.exp (I * Real.pi * n * x.1 k))‖
        ≤ ∑ j : Fin L,
            ‖(α j : ℂ) * Complex.exp (I * (((∑ k : Fin m, w j k * x.1 k) + φ j : ℝ) : ℂ)) -
              γ j * ∏ k : Fin m, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
                c j k n * Complex.exp (I * Real.pi * n * x.1 k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin L, |α j| * ((m : ℝ) * δ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hexp_prod :
              (α j : ℂ) * Complex.exp (I * (((∑ k : Fin m, w j k * x.1 k) + φ j : ℝ) : ℂ)) =
              γ j * ∏ k : Fin m, Complex.exp (I * (w j k * x.1 k)) := by
            simp only [γ, mul_assoc, ← Complex.exp_sum, ← Complex.exp_add]
            congr 2
            push_cast
            rw [mul_add, Finset.mul_sum, add_comm]
          rw [hexp_prod, ← mul_sub, norm_mul]
          have hγ : ‖γ j‖ = |α j| := by
            simp only [γ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have : I * (φ j : ℂ) = (φ j : ℂ) * I := mul_comm _ _
            rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [hγ]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hprod_eq :
              ∏ k : Fin m, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
                c j k n * Complex.exp (I * Real.pi * n * x.1 k) =
              ∏ k : Fin m, cesaroMean N
                (reflectPeriodic hT2 (fun s ↦ Complex.exp (I * (w j k * s))))
                (x.1 k : AddCircle (2 : ℝ)) :=
            Finset.prod_congr rfl fun k _ ↦ hg_cesaro j k
          rw [hprod_eq]
          have hbd := norm_prod_sub_prod_le Finset.univ
            (fun k : Fin m ↦ Complex.exp (I * (w j k * x.1 k)))
            (fun k : Fin m ↦ cesaroMean N
              (reflectPeriodic hT2 (fun s ↦ Complex.exp (I * (w j k * s))))
              (x.1 k : AddCircle (2 : ℝ)))
            (fun k _ ↦ by
              have : I * ((w j k : ℂ) * (x.1 k : ℂ)) = ((w j k * x.1 k : ℝ) : ℂ) * I := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I])
            (fun k _ ↦ hnorm_ces j k)
            (fun k _ ↦ hclose_k j k)
          simpa using hbd
      _ = (∑ j : Fin L, |α j|) * ((m : ℝ) * δ) := by rw [Finset.sum_mul]
      _ ≤ A * (((m : ℝ) + 1) * δ) := by
          have hmle : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ :=
            mul_le_mul_of_nonneg_right (by linarith) hδpos.le
          have hsum_nn : 0 ≤ ∑ j : Fin L, |α j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
          exact mul_le_mul (by linarith) hmle (by positivity) hApos.le
      _ = ε / 2 := by
          dsimp only [δ]
          have hden : (2 * A * ((m : ℝ) + 1)) ≠ 0 := by positivity
          field_simp [hden]
  calc ‖f x - corAnalysisFn L N γ c x‖
      = ‖(f x - uatSumReal (fun t ↦ Complex.exp (I * t)) L α w φ x) +
          (uatSumReal (fun t ↦ Complex.exp (I * t)) L α w φ x -
            corAnalysisFn L N γ c x)‖ := by ring_nf
    _ ≤ ‖f x - uatSumReal (fun t ↦ Complex.exp (I * t)) L α w φ x‖ +
          ‖uatSumReal (fun t ↦ Complex.exp (I * t)) L α w φ x -
            corAnalysisFn L N γ c x‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hfu x) hu_g
    _ = ε := add_halves ε

/-- **Corollary 1** (`cor.analysis`, `main.tex:331-338`, `IsUniversalUniform` form): the diagonal
sequence `K ↦ corAnalysisSet m K K` is uniformly universal for all continuous functions
`f : [0, 1]^m → ℂ`. -/
theorem cor_analysis_universal (m : ℕ) :
    IsUniversalUniform (fun K ↦ corAnalysisSet m K K) {f : Cube m → ℂ | Continuous f} := by
  rw [isUniversalUniform_iff]
  have hmono : ∀ {L₁ L₂ N₁ N₂ : ℕ}, L₁ ≤ L₂ → N₁ ≤ N₂ →
      corAnalysisSet m L₁ N₁ ⊆ corAnalysisSet m L₂ N₂ := by
    rintro L₁ L₂ N₁ N₂ hL hN g ⟨γ, c, rfl⟩
    let γ' : Fin L₂ → ℂ := fun j ↦ if hj : j.1 < L₁ then γ ⟨j.1, hj⟩ else 0
    let c' : Fin L₂ → Fin m → ℤ → ℂ := fun j k n ↦
      if hj : j.1 < L₁ then
        if n ∈ Finset.Icc (-(N₁ : ℤ)) N₁ then c ⟨j.1, hj⟩ k n else 0
      else 0
    refine ⟨γ', c', funext fun x ↦ ?_⟩
    simp only [corAnalysisFn]
    symm
    have hsum_L : ∑ j : Fin L₂, γ' j * ∏ k : Fin m, ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) N₂,
          c' j k n * Complex.exp (I * Real.pi * n * x.1 k) =
        ∑ j : Fin L₁, γ j * ∏ k : Fin m, ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) N₂,
          (if n ∈ Finset.Icc (-(N₁ : ℤ)) N₁ then c j k n else 0) *
            Complex.exp (I * Real.pi * n * x.1 k) := by
      let emb : Fin L₁ ↪ Fin L₂ := ⟨Fin.castLE hL, Fin.castLE_injective hL⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [emb, Function.Embedding.coeFn_mk, Fin.val_castLE, γ', c', j.isLt, ↓reduceDIte]
      · intro j _ hj
        have hge : ¬ j.1 < L₁ := fun hlt ↦ hj (Finset.mem_map.mpr
          ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [γ', hge]
    rw [hsum_L]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hsub : Finset.Icc (-(N₁ : ℤ)) N₁ ⊆ Finset.Icc (-(N₂ : ℤ)) N₂ := by
      intro n hn
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    · intro n _ hn; simp [hn]
  constructor
  · intro K
    exact hmono (Nat.le_succ K) (Nat.le_succ K)
  · intro f hf ε hε
    obtain ⟨L, N, g, hg, hfg⟩ := cor_analysis_exists m hf hε
    exact ⟨max L N, g, hmono (le_max_left L N) (le_max_right L N) hg, hfg⟩

end Papers.arxiv_2411_19152
