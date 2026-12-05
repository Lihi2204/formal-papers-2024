module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Stefan Kindermann, Elena
   Resmerita, Luminita Vese, "Applications of multiscale hierarchical decomposition to blind
   deconvolution", arXiv:2409.08734, https://arxiv.org/abs/2409.08734. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.Star
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Euclidean Fourier Realness and Positive Semi-Definite Functions

This module formalizes under standard Lean axioms the harmonic-analysis foundations for the
Sobolev-regularized multiscale hierarchical blind deconvolution method of Wolf, Kindermann,
Resmerita, and Vese (`arXiv:2409.08734`, Section 3, lines 229–263).

On general finite-dimensional real inner product spaces `E` and `EuclideanSpace ℝ (Fin d)`
(`d : ℕ`), we develop: (1) the antiunitary $L^2$ conjugation `conjL2`, unitary reflection
`reflectL2`, and Hermitian reflection `hermitianReflectL2` with their Plancherel intertwining
laws; (2) $L^2$ and pointwise characterizations of Fourier realness, Hermitian symmetry, and
real-evenness; and
(3) the positive semi-definite predicate `IsPosSemidefFun` on `EuclideanSpace ℝ (Fin d) → ℂ`, its
equivalence with `TauCeti.IsPositiveDefiniteSub` and `Matrix.PosSemidef`, its structural properties,
Bochner-type sufficiency of almost-everywhere Fourier non-negativity in inverse-Fourier, continuous
$L^1$, and continuous $L^2$ forms, and Gaussian, band-limited, and sharpness witnesses.

## Main declarations

* `conjL2`, `reflectL2`, `hermitianReflectL2` (`conjL2_def`, `conjL2_eq_star`, `coeFn_conjL2`,
  `conjL2_conjL2`, `conjL2_symm`, `inner_conjL2_eq`, `reflectL2_def`, `coeFn_reflectL2`,
  `reflectL2_reflectL2`, `reflectL2_symm`, `conjL2_reflectL2`, `hermitianReflectL2_def`,
  `hermitianReflectL2_eq_conjL2_reflectL2`, `hermitianReflectL2_eq_reflectL2_conjL2`,
  `coeFn_hermitianReflectL2`, `hermitianReflectL2_hermitianReflectL2`, `hermitianReflectL2_symm`).
* `fourier_conjL2`, `coeFn_fourier_conjL2`, `fourier_reflectL2`, `coeFn_fourier_reflectL2`,
  `fourier_hermitianReflectL2`, `fourier_conjL2_eq_hermitianReflectL2`,
  `fourierInv_eq_reflectL2_fourier`, `fourierInv_hermitianReflectL2`,
  `fourierInv_conjL2_eq_hermitianReflectL2`.
* `conjL2_eq_self_iff_ae_im_eq_zero`, `reflectL2_eq_self_iff_ae_even`,
  `hermitianReflectL2_eq_self_iff_ae`, `conjL2_fourier_eq_self_iff`,
  `conjL2_eq_self_iff_hermitianReflectL2_fourier`, `conjL2_fourierInv_eq_self_iff`,
  `fourier_ae_im_eq_zero_iff`, `fourier_ae_im_eq_zero_iff_euclidean`,
  `ae_im_eq_zero_iff_fourier_hermitianSymm`, `ae_im_eq_zero_iff_fourier_hermitianSymm_euclidean`,
  `fourierInv_ae_im_eq_zero_iff`, `ae_im_eq_zero_and_even_iff_fourier`,
  `ae_im_eq_zero_and_even_iff_fourier_euclidean`.
* `fourier_conj_apply`, `fourier_reflect_apply`, `fourier_hermitianReflect_apply`,
  `fourierInv_conj_apply`, `fourierInv_reflect_apply`, `fourierInv_hermitianReflect_apply`,
  `fourier_im_eq_zero_of_ae_hermitianSymm`, `fourier_im_eq_zero_of_hermitianSymm`,
  `fourierInv_im_eq_zero_of_ae_hermitianSymm`, `fourierInv_im_eq_zero_of_hermitianSymm`,
  `continuous_and_fourierInv_im_eq_zero_of_ae_hermitianSymm`,
  `fourier_hermitianSymm_of_ae_im_eq_zero`, `fourier_hermitianSymm_of_im_eq_zero`,
  `forall_fourier_im_eq_zero_iff`, `forall_im_eq_zero_iff_fourier_hermitianSymm`,
  `forall_im_eq_zero_and_even_iff_fourier`.
* `IsPosSemidefFun`, `isPosSemidefFun_def`, `isPosSemidefFun_iff_isPositiveDefiniteSub`,
  `isPosSemidefFun_iff_posSemidef_kernel`, `IsPosSemidefFun.add`, `IsPosSemidefFun.real_smul`,
  `IsPosSemidefFun.of_tendsto`, `IsPosSemidefFun.zero_im`, `IsPosSemidefFun.zero_re_nonneg`,
  `IsPosSemidefFun.im_zero_and_re_nonneg_zero`, `IsPosSemidefFun.nonneg_zero`,
  `IsPosSemidefFun.zero_eq_ofReal_re`, `IsPosSemidefFun.norm_zero_eq_re`,
  `IsPosSemidefFun.norm_le_zero_re`, `IsPosSemidefFun.norm_le_norm_zero`,
  `IsPosSemidefFun.ofReal_norm_le_zero`, `IsPosSemidefFun.map_neg`, `IsPosSemidefFun.properties`,
  `IsPosSemidefFun.even_of_im_eq_zero`, `IsPosSemidefFun.abs_re_le_zero_re_of_im_eq_zero`,
  `IsPosSemidefFun.re_le_zero_re_of_im_eq_zero`, `IsPosSemidefFun.isMaxOn_re_zero_of_im_eq_zero`.
* `continuous_and_isPositiveDefiniteSub_fourier_of_ae_nonneg`,
  `continuous_and_isPositiveDefiniteSub_fourierInv_of_ae_nonneg`,
  `isPositiveDefiniteSub_of_continuous_integrable_fourier_ae_nonneg`,
  `isPositiveDefiniteSub_of_continuous_memLp_two_fourier_ae_nonneg`,
  `continuous_and_isPosSemidefFun_fourierInv_of_ae_nonneg`,
  `isPosSemidefFun_fourierInv_of_ae_nonneg`,
  `fourierInv_real_even_and_isPosSemidefFun_of_ae_nonneg_even`,
  `isPosSemidefFun_of_continuous_integrable_fourier_ae_nonneg`,
  `isPosSemidefFun_of_continuous_integrable_fourier_ae_nonneg_order`,
  `isPosSemidefFun_of_continuous_memLp_two_fourier_ae_nonneg`,
  `isPosSemidefFun_of_continuous_memLp_two_fourier_ae_nonneg_order`.
* `centeredGaussian` (`centeredGaussian_def`, `centeredGaussian_apply`,
  `isPosSemidefFun_centeredGaussian`, `isPosSemidefFun_sum_centeredGaussian`),
  `bandLimitedBallKernel` (`bandLimitedBallKernel_def`, `isPosSemidefFun_bandLimitedBallKernel`),
  `shiftedGaussian` (`shiftedGaussian_def`, `shiftedGaussian_apply`,
  `not_isPosSemidefFun_shiftedGaussian`), `originSpikeNeg` (`originSpikeNeg_def`,
  `not_isPosSemidefFun_originSpikeNeg`).

## Source correspondence

* `ex_article.tex`, Section 3:
  * Proposition 3.1 (`prop:characterization_realness`, lines 229–236) and line 262 real-even
    remark: `conjL2`, `reflectL2`, `hermitianReflectL2`, `fourier_conjL2`, `fourier_reflectL2`,
    `fourier_hermitianReflectL2`, `fourier_ae_im_eq_zero_iff`,
    `ae_im_eq_zero_iff_fourier_hermitianSymm`, `ae_im_eq_zero_and_even_iff_fourier`,
    `forall_fourier_im_eq_zero_iff`, `forall_im_eq_zero_iff_fourier_hermitianSymm`,
    `forall_im_eq_zero_and_even_iff_fourier`, `fourierInv_im_eq_zero_of_ae_hermitianSymm`.
  * Definition 3.2 (`eq:psd`, lines 239–244): `IsPosSemidefFun`, `isPosSemidefFun_def`,
    `isPosSemidefFun_iff_isPositiveDefiniteSub`, `isPosSemidefFun_iff_posSemidef_kernel`.
  * Lemma 3.3 (`lem:psd_and_fourier`, lines 246–252):
    `continuous_and_isPosSemidefFun_fourierInv_of_ae_nonneg`,
    `isPosSemidefFun_fourierInv_of_ae_nonneg`,
    `fourierInv_real_even_and_isPosSemidefFun_of_ae_nonneg_even`,
    `isPosSemidefFun_of_continuous_integrable_fourier_ae_nonneg`,
    `isPosSemidefFun_of_continuous_memLp_two_fourier_ae_nonneg`, and general-`E` counterparts.
  * Corollary 3.4 (`cor:properties_psd`, lines 253–262):
    `IsPosSemidefFun.im_zero_and_re_nonneg_zero`, `IsPosSemidefFun.norm_le_zero_re`,
    `IsPosSemidefFun.ofReal_norm_le_zero`, `IsPosSemidefFun.map_neg`,
    `IsPosSemidefFun.properties`, `IsPosSemidefFun.even_of_im_eq_zero`,
    `IsPosSemidefFun.isMaxOn_re_zero_of_im_eq_zero`, and Gaussian/ball/spike witnesses.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex ComplexConjugate ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ComplexOrder ContDiff Convolution ENNReal FourierTransform InnerProductSpace
  SchwartzMap Topology

namespace Papers.arxiv_2409_08734

/-! ### Pointwise Fourier Conjugation and Reflection Identities -/

section PointwiseFourierSymmetries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise conjugation intertwines `𝓕` with reflection and conjugation:
`𝓕 (fun y ↦ star (u y)) x = star (𝓕 u (-x))`. -/
theorem fourier_conj_apply (u : E → ℂ) (x : E) :
    𝓕 (fun y ↦ star (u y)) x = star (𝓕 u (-x)) := by
  rw [Real.fourier_eq, Real.fourier_eq, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, inner_neg_right, neg_neg]

/-- Coordinate reflection commutes with `𝓕`: `𝓕 (fun y ↦ u (-y)) x = 𝓕 u (-x)`. -/
theorem fourier_reflect_apply (u : E → ℂ) (x : E) :
    𝓕 (fun y ↦ u (-y)) x = 𝓕 u (-x) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_neg_eq_self]
  exact integral_congr_ae
    (.of_forall fun _ ↦ by simp only [inner_neg_left, inner_neg_right, neg_neg])

/-- Hermitian reflection intertwines `𝓕` with conjugation:
`𝓕 (fun y ↦ star (u (-y))) x = star (𝓕 u x)`. -/
theorem fourier_hermitianReflect_apply (u : E → ℂ) (x : E) :
    𝓕 (fun y ↦ star (u (-y))) x = star (𝓕 u x) := by
  rw [fourier_conj_apply, fourier_reflect_apply, neg_neg]

/-- Pointwise conjugation intertwines `𝓕⁻` with reflection and conjugation. -/
theorem fourierInv_conj_apply (u : E → ℂ) (x : E) :
    𝓕⁻ (fun y ↦ star (u y)) x = star (𝓕⁻ u (-x)) := by
  simp only [Real.fourierInv_eq_fourier_neg, fourier_conj_apply]

/-- Coordinate reflection commutes with `𝓕⁻`. -/
theorem fourierInv_reflect_apply (u : E → ℂ) (x : E) :
    𝓕⁻ (fun y ↦ u (-y)) x = 𝓕⁻ u (-x) := by
  simp only [Real.fourierInv_eq_fourier_neg, fourier_reflect_apply]

/-- Hermitian reflection intertwines `𝓕⁻` with pointwise conjugation. -/
theorem fourierInv_hermitianReflect_apply (u : E → ℂ) (x : E) :
    𝓕⁻ (fun y ↦ star (u (-y))) x = star (𝓕⁻ u x) := by
  simp only [Real.fourierInv_eq_fourier_neg, fourier_hermitianReflect_apply]

/-- Almost-everywhere Hermitian symmetry `u y = star (u (-y))` implies `(𝓕 u x).im = 0`. -/
theorem fourier_im_eq_zero_of_ae_hermitianSymm {u : E → ℂ}
    (hu : ∀ᵐ y ∂volume, u y = star (u (-y))) (x : E) : (𝓕 u x).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← RCLike.star_def, ← fourier_hermitianReflect_apply, Real.fourier_eq, Real.fourier_eq]
  exact integral_congr_ae (hu.mono fun y hy ↦ by dsimp only; rw [← hy])

/-- Pointwise Hermitian symmetry `u x = star (u (-x))` implies `(𝓕 u x).im = 0`. -/
theorem fourier_im_eq_zero_of_hermitianSymm {u : E → ℂ}
    (hu : ∀ x, u x = star (u (-x))) (x : E) : (𝓕 u x).im = 0 :=
  fourier_im_eq_zero_of_ae_hermitianSymm (.of_forall hu) x

/-- Almost-everywhere Hermitian symmetry `g y = star (g (-y))` implies `(𝓕⁻ g x).im = 0`. -/
theorem fourierInv_im_eq_zero_of_ae_hermitianSymm {g : E → ℂ}
    (hg : ∀ᵐ y ∂volume, g y = star (g (-y))) (x : E) : (𝓕⁻ g x).im = 0 := by
  rw [Real.fourierInv_eq_fourier_neg]
  exact fourier_im_eq_zero_of_ae_hermitianSymm hg (-x)

/-- Pointwise Hermitian symmetry `g x = star (g (-x))` implies `(𝓕⁻ g x).im = 0`. -/
theorem fourierInv_im_eq_zero_of_hermitianSymm {g : E → ℂ}
    (hg : ∀ x, g x = star (g (-x))) (x : E) : (𝓕⁻ g x).im = 0 :=
  fourierInv_im_eq_zero_of_ae_hermitianSymm (.of_forall hg) x

/-- For an integrable Hermitian-symmetric spectrum `g`, `𝓕⁻ g` is continuous and real-valued. -/
theorem continuous_and_fourierInv_im_eq_zero_of_ae_hermitianSymm {g : E → ℂ}
    (hg_int : Integrable g volume) (hg : ∀ᵐ y ∂volume, g y = star (g (-y))) :
    Continuous (𝓕⁻ g) ∧ ∀ x, (𝓕⁻ g x).im = 0 :=
  ⟨hg_int.continuous_fourierInv, fourierInv_im_eq_zero_of_ae_hermitianSymm hg⟩

/-- Almost-everywhere spatial realness implies Hermitian symmetry of `𝓕 u` everywhere. -/
theorem fourier_hermitianSymm_of_ae_im_eq_zero {u : E → ℂ}
    (hu : ∀ᵐ y ∂volume, (u y).im = 0) (x : E) : 𝓕 u x = star (𝓕 u (-x)) := by
  rw [← fourier_conj_apply, Real.fourier_eq, Real.fourier_eq]
  exact integral_congr_ae (hu.mono fun y hy ↦ by
    dsimp only; rw [RCLike.star_def, Complex.conj_eq_iff_im.mpr hy])

/-- Pointwise spatial realness implies Hermitian symmetry `𝓕 u x = star (𝓕 u (-x))` everywhere. -/
theorem fourier_hermitianSymm_of_im_eq_zero {u : E → ℂ}
    (hu : ∀ x, (u x).im = 0) (x : E) : 𝓕 u x = star (𝓕 u (-x)) :=
  fourier_hermitianSymm_of_ae_im_eq_zero (.of_forall hu) x

/-- Pointwise characterization of Fourier realness under continuous Fourier inversion. -/
theorem forall_fourier_im_eq_zero_iff {u : E → ℂ}
    (hu_cont : Continuous u) (hu_int : Integrable u volume) (hFu_int : Integrable (𝓕 u) volume) :
    (∀ x, (𝓕 u x).im = 0) ↔ ∀ x, u x = star (u (-x)) := by
  refine ⟨fun hre x ↦ ?_, fun hsymm ↦ fourier_im_eq_zero_of_hermitianSymm hsymm⟩
  have hinv := hu_cont.fourierInv_fourier_eq hu_int hFu_int
  have hfun : (fun y ↦ star (𝓕 u y)) = 𝓕 u := funext fun y ↦ Complex.conj_eq_iff_im.mpr (hre y)
  calc u x = 𝓕⁻ (𝓕 u) x := (congrFun hinv x).symm
    _ = 𝓕⁻ (fun y ↦ star (𝓕 u y)) x := by rw [hfun]
    _ = star (𝓕⁻ (𝓕 u) (-x)) := fourierInv_conj_apply (𝓕 u) x
    _ = star (u (-x)) := by rw [hinv]

/-- Pointwise characterization of spatial realness under continuous Fourier inversion. -/
theorem forall_im_eq_zero_iff_fourier_hermitianSymm {u : E → ℂ}
    (hu_cont : Continuous u) (hu_int : Integrable u volume) (hFu_int : Integrable (𝓕 u) volume) :
    (∀ x, (u x).im = 0) ↔ ∀ x, 𝓕 u x = star (𝓕 u (-x)) := by
  refine ⟨fun hre ↦ fourier_hermitianSymm_of_im_eq_zero hre, fun hsymm x ↦ ?_⟩
  rw [← hu_cont.fourierInv_fourier_eq hu_int hFu_int]
  exact fourierInv_im_eq_zero_of_hermitianSymm hsymm x

/-- Pointwise real-even duality under continuous Fourier inversion. -/
theorem forall_im_eq_zero_and_even_iff_fourier {u : E → ℂ}
    (hu_cont : Continuous u) (hu_int : Integrable u volume) (hFu_int : Integrable (𝓕 u) volume) :
    ((∀ x, (u x).im = 0) ∧ Function.Even u) ↔
      ((∀ x, (𝓕 u x).im = 0) ∧ Function.Even (𝓕 u)) := by
  refine ⟨fun ⟨hu_im, hueven⟩ ↦ ?_, fun ⟨hF_im, hFeven⟩ ↦ ?_⟩
  · refine ⟨(forall_fourier_im_eq_zero_iff hu_cont hu_int hFu_int).mpr fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [← hueven x, RCLike.star_def, Complex.conj_eq_iff_im.mpr (hu_im (-x))]
    · rw [← fourier_reflect_apply]
      exact congrFun (congrArg 𝓕 (funext hueven)) x
  · have hu_im : ∀ y, (u y).im = 0 :=
      (forall_im_eq_zero_iff_fourier_hermitianSymm hu_cont hu_int hFu_int).mpr fun y ↦ by
        rw [hFeven y, RCLike.star_def, Complex.conj_eq_iff_im.mpr (hF_im y)]
    refine ⟨hu_im, fun x ↦ ?_⟩
    have husymm := (forall_fourier_im_eq_zero_iff hu_cont hu_int hFu_int).mp hF_im (-x)
    rwa [neg_neg, RCLike.star_def, Complex.conj_eq_iff_im.mpr (hu_im x)] at husymm

end PointwiseFourierSymmetries

/-! ### Unitary and Antiunitary $L^2$ Symmetries and Intertwining Laws -/

section L2Symmetries

/-- The antiunitary pointwise conjugation equivalence `u ↦ star u` on `Lp ℂ 2 μ`. -/
def conjL2 {α : Type*} [MeasurableSpace α] {μ : Measure α} : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ :=
  starₗᵢ ℂ

/-- Definitional unfolding of `conjL2`. -/
theorem conjL2_def {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    conjL2 (μ := μ) = starₗᵢ ℂ := by rfl

/-- `conjL2` acts as `star` on `Lp ℂ 2 μ`. -/
theorem conjL2_eq_star {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℂ 2 μ) :
    conjL2 u = star u := by rfl

/-- Almost-everywhere evaluation formula for `conjL2`. -/
theorem coeFn_conjL2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℂ 2 μ) :
    ⇑(conjL2 u) =ᵐ[μ] fun x ↦ star (u x) := Lp.coeFn_star u

/-- `conjL2` is an involution on `Lp ℂ 2 μ`. -/
@[simp, grind =]
theorem conjL2_conjL2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℂ 2 μ) :
    conjL2 (conjL2 u) = u := star_star u

/-- `conjL2` is self-inverse as a conjugate-linear isometric equivalence. -/
@[simp, grind =]
theorem conjL2_symm {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    (conjL2 (μ := μ)).symm = conjL2 := by ext1 _; rfl

/-- Antiunitarity of `conjL2`: `⟪conjL2 u, conjL2 v⟫_ℂ = ⟪v, u⟫_ℂ`. -/
theorem inner_conjL2_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u v : Lp ℂ 2 μ) :
    ⟪conjL2 u, conjL2 v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjL2 u, coeFn_conjL2 v] with x hu hv
  simp only [hu, hv, RCLike.inner_apply, RCLike.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The unitary coordinate-reflection equivalence `u ↦ (x ↦ u (-x))` on `Lp ℂ 2 volume`. -/
def reflectL2 : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure E))
    (Measure.measurePreserving_neg (volume : Measure E)) (.of_forall neg_neg)

/-- Definitional unfolding of `reflectL2`. -/
theorem reflectL2_def :
    reflectL2 (E := E) =
      Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure E))
        (Measure.measurePreserving_neg (volume : Measure E)) (.of_forall neg_neg) := by rfl

/-- Almost-everywhere evaluation formula for `reflectL2`. -/
theorem coeFn_reflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    ⇑(reflectL2 u) =ᵐ[volume] fun x ↦ u (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure E))
    (Measure.measurePreserving_neg (volume : Measure E)) (.of_forall neg_neg) u

/-- `reflectL2` is an involution on `Lp ℂ 2 volume`. -/
@[simp, grind =]
theorem reflectL2_reflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    reflectL2 (reflectL2 u) = u := by
  apply Lp.ext
  have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  filter_upwards [coeFn_reflectL2 (reflectL2 u), hneg.ae_eq_comp (coeFn_reflectL2 u)] with x h₁ h₂
  simpa only [Function.comp_apply, neg_neg] using h₁.trans h₂

/-- `reflectL2` is self-inverse as a linear isometric equivalence. -/
@[simp, grind =]
theorem reflectL2_symm : (reflectL2 (E := E)).symm = reflectL2 := by
  ext1 u; apply (reflectL2 (E := E)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, reflectL2_reflectL2]

/-- Pointwise conjugation and coordinate reflection commute on `Lp ℂ 2 volume`. -/
theorem conjL2_reflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    conjL2 (reflectL2 u) = reflectL2 (conjL2 u) := by
  apply Lp.ext
  have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  filter_upwards [coeFn_conjL2 (reflectL2 u), coeFn_reflectL2 u, coeFn_reflectL2 (conjL2 u),
    hneg.ae_eq_comp (coeFn_conjL2 u)] with x h₁ h₂ h₃ h₄
  exact (h₁.trans (congrArg star h₂)).trans (h₃.trans h₄).symm

/-- Antiunitary Hermitian-reflection equivalence `u ↦ (x ↦ star (u (-x)))` on `Lp ℂ 2 volume`. -/
def hermitianReflectL2 : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (volume : Measure E) :=
  reflectL2.trans conjL2

/-- Definitional unfolding of `hermitianReflectL2`. -/
theorem hermitianReflectL2_def : hermitianReflectL2 (E := E) = reflectL2.trans conjL2 := by rfl

/-- `hermitianReflectL2` factors as `conjL2 ∘ reflectL2`. -/
theorem hermitianReflectL2_eq_conjL2_reflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    hermitianReflectL2 u = conjL2 (reflectL2 u) := by rfl

/-- `hermitianReflectL2` also factors as `reflectL2 ∘ conjL2`. -/
theorem hermitianReflectL2_eq_reflectL2_conjL2 (u : Lp ℂ 2 (volume : Measure E)) :
    hermitianReflectL2 u = reflectL2 (conjL2 u) := conjL2_reflectL2 u

/-- Almost-everywhere evaluation formula `(hermitianReflectL2 u) x =ᵐ star (u (-x))`. -/
theorem coeFn_hermitianReflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    ⇑(hermitianReflectL2 u) =ᵐ[volume] fun x ↦ star (u (-x)) := by
  filter_upwards [coeFn_conjL2 (reflectL2 u), coeFn_reflectL2 u] with x h₁ h₂
  exact h₁.trans (congrArg star h₂)

/-- `hermitianReflectL2` is an involution on `Lp ℂ 2 volume`. -/
@[simp, grind =]
theorem hermitianReflectL2_hermitianReflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    hermitianReflectL2 (hermitianReflectL2 u) = u := by
  calc hermitianReflectL2 (hermitianReflectL2 u)
      = conjL2 (reflectL2 (reflectL2 (conjL2 u))) := by
        rw [hermitianReflectL2_eq_conjL2_reflectL2, hermitianReflectL2_eq_reflectL2_conjL2]
    _ = u := by rw [reflectL2_reflectL2, conjL2_conjL2]

/-- `hermitianReflectL2` is self-inverse as a conjugate-linear isometric equivalence. -/
@[simp, grind =]
theorem hermitianReflectL2_symm : (hermitianReflectL2 (E := E)).symm = hermitianReflectL2 := by
  ext1 u; apply (hermitianReflectL2 (E := E)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hermitianReflectL2_hermitianReflectL2]

private theorem fourier_lp_eq_iff {u v : Lp ℂ 2 (volume : Measure E)} :
    (𝓕 u : Lp ℂ 2 (volume : Measure E)) = 𝓕 v ↔ u = v :=
  ⟨fun h ↦ by
    simpa using congrArg (𝓕⁻ · : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) h,
    fun h ↦ h ▸ rfl⟩

private theorem fourierInv_lp_eq_iff {u v : Lp ℂ 2 (volume : Measure E)} :
    (𝓕⁻ u : Lp ℂ 2 (volume : Measure E)) = 𝓕⁻ v ↔ u = v :=
  ⟨fun h ↦ by
    simpa using congrArg (𝓕 · : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) h,
    fun h ↦ h ▸ rfl⟩

/-- **Fundamental $L^2$ conjugation–Fourier intertwining law**:
`𝓕 (conjL2 u) = conjL2 (reflectL2 (𝓕 u))`. -/
theorem fourier_conjL2 (u : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (conjL2 u) = conjL2 (reflectL2 (𝓕 u)) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) u ?_ fun f ↦ ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp conjL2.continuous)
      (conjL2.continuous.comp (reflectL2.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous))
  · change 𝓕 (conjL2 (f.toLp 2 volume)) = conjL2 (reflectL2 (𝓕 (f.toLp 2 volume)))
    have hg₁ : Integrable (star ⇑f) (volume : Measure E) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (f.integrable (μ := volume))
    have hg₂ : MemLp (star ⇑f) 2 (volume : Measure E) := (f.memLp 2 volume).star
    have htoLp : conjL2 (f.toLp 2 volume) = hg₂.toLp (star ⇑f) := by
      apply Lp.ext
      filter_upwards [coeFn_conjL2 (f.toLp 2 volume), f.coeFn_toLp 2 volume, hg₂.coeFn_toLp]
        with x h₁ h₂ h₃
      exact (h₁.trans (congrArg star h₂)).trans h₃.symm
    rw [htoLp, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
    filter_upwards [hg₁.coeFn_fourier_toLp hg₂, coeFn_conjL2 (reflectL2 ((𝓕 f).toLp 2 volume)),
      coeFn_reflectL2 ((𝓕 f).toLp 2 volume), hneg.ae_eq_comp ((𝓕 f).coeFn_toLp 2 volume)]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃]
    exact (fourier_conj_apply (f : E → ℂ) x).trans (congrArg star h₄.symm)

/-- Almost-everywhere form of `fourier_conjL2`: `(𝓕 (conjL2 u)) x =ᵐ star ((𝓕 u) (-x))`. -/
theorem coeFn_fourier_conjL2 (u : Lp ℂ 2 (volume : Measure E)) :
    ⇑(𝓕 (conjL2 u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun x ↦ star ((𝓕 u : Lp ℂ 2 (volume : Measure E)) (-x)) := by
  rw [fourier_conjL2]; exact coeFn_hermitianReflectL2 (𝓕 u)

/-- **Fundamental $L^2$ reflection–Fourier intertwining**: `𝓕 (reflectL2 u) = reflectL2 (𝓕 u)`. -/
theorem fourier_reflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (reflectL2 u) = reflectL2 (𝓕 u) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) u ?_ fun f ↦ ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp reflectL2.continuous)
      (reflectL2.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
  · change 𝓕 (reflectL2 (f.toLp 2 volume)) = reflectL2 (𝓕 (f.toLp 2 volume))
    have hmp := Measure.measurePreserving_neg (volume : Measure E)
    set g : E → ℂ := fun x ↦ f (-x)
    have hg₁ : Integrable g (volume : Measure E) :=
      memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr (f.integrable (μ := volume))).comp_measurePreserving hmp)
    have hg₂ : MemLp g 2 (volume : Measure E) := (f.memLp 2 volume).comp_measurePreserving hmp
    have htoLp : reflectL2 (f.toLp 2 volume) = hg₂.toLp g := by
      apply Lp.ext
      filter_upwards [coeFn_reflectL2 (f.toLp 2 volume), hmp.quasiMeasurePreserving.ae_eq_comp
        (f.coeFn_toLp 2 volume), hg₂.coeFn_toLp] with x h₁ h₂ h₃
      exact (h₁.trans h₂).trans h₃.symm
    rw [htoLp, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [hg₁.coeFn_fourier_toLp hg₂, coeFn_reflectL2 ((𝓕 f).toLp 2 volume),
      hmp.quasiMeasurePreserving.ae_eq_comp ((𝓕 f).coeFn_toLp 2 volume)] with x h₁ h₂ h₃
    exact (h₁.trans (fourier_reflect_apply (f : E → ℂ) x)).trans (h₂.trans h₃).symm

/-- Almost-everywhere form of `fourier_reflectL2`: `(𝓕 (reflectL2 u)) x =ᵐ (𝓕 u) (-x)`. -/
theorem coeFn_fourier_reflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    ⇑(𝓕 (reflectL2 u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun x ↦ (𝓕 u : Lp ℂ 2 (volume : Measure E)) (-x) := by
  rw [fourier_reflectL2]; exact coeFn_reflectL2 (𝓕 u)

/-- **Hermitian reflection–Fourier intertwining law**: `𝓕 (hermitianReflectL2 u) = conjL2 (𝓕 u)`. -/
theorem fourier_hermitianReflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (hermitianReflectL2 u) = conjL2 (𝓕 u) := by
  rw [hermitianReflectL2_eq_conjL2_reflectL2, fourier_conjL2, fourier_reflectL2,
    reflectL2_reflectL2]

/-- **Conjugation–Hermitian reflection intertwining law**:
`𝓕 (conjL2 u) = hermitianReflectL2 (𝓕 u)`. -/
theorem fourier_conjL2_eq_hermitianReflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (conjL2 u) = hermitianReflectL2 (𝓕 u) := fourier_conjL2 u

/-- On `Lp ℂ 2 volume`, the inverse Fourier transform `𝓕⁻` equals `reflectL2 ∘ 𝓕`. -/
theorem fourierInv_eq_reflectL2_fourier (u : Lp ℂ 2 (volume : Measure E)) :
    𝓕⁻ u = reflectL2 (𝓕 u) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) u ?_ fun f ↦ ?_
  · exact isClosed_eq
      (Lp.fourierTransformₗᵢ E ℂ).symm.continuous
      (reflectL2.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
  · change 𝓕⁻ (f.toLp 2 volume) = reflectL2 (𝓕 (f.toLp 2 volume))
    rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
    filter_upwards [(𝓕⁻ f).coeFn_toLp 2 volume, coeFn_reflectL2 ((𝓕 f).toLp 2 volume),
      hneg.ae_eq_comp ((𝓕 f).coeFn_toLp 2 volume)] with x h₁ h₂ h₃
    rw [h₁, h₂]
    exact ((congrFun (SchwartzMap.fourierInv_coe f) x).trans
      ((Real.fourierInv_eq_fourier_neg (f : E → ℂ) x).trans
        (congrFun (SchwartzMap.fourier_coe f) (-x)).symm)).trans h₃.symm

/-- Inverse-Fourier intertwining: `𝓕⁻ (hermitianReflectL2 u) = conjL2 (𝓕⁻ u)`. -/
theorem fourierInv_hermitianReflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    𝓕⁻ (hermitianReflectL2 u) = conjL2 (𝓕⁻ u) := by
  rw [fourierInv_eq_reflectL2_fourier, fourier_hermitianReflectL2, ← conjL2_reflectL2,
    ← fourierInv_eq_reflectL2_fourier]

/-- Inverse-Fourier intertwining: `𝓕⁻ (conjL2 u) = hermitianReflectL2 (𝓕⁻ u)`. -/
theorem fourierInv_conjL2_eq_hermitianReflectL2 (u : Lp ℂ 2 (volume : Measure E)) :
    𝓕⁻ (conjL2 u) = hermitianReflectL2 (𝓕⁻ u) := by
  calc 𝓕⁻ (conjL2 u) = reflectL2 (𝓕 (conjL2 u)) := fourierInv_eq_reflectL2_fourier _
    _ = reflectL2 (conjL2 (reflectL2 (𝓕 u))) := by rw [fourier_conjL2]
    _ = hermitianReflectL2 (𝓕⁻ u) := by
        rw [← hermitianReflectL2_eq_reflectL2_conjL2, ← fourierInv_eq_reflectL2_fourier]

/-! ### $L^2$ Characterizations of Fourier Realness -/

/-- An $L^2$ class `u` is fixed by `conjL2` iff `(u x).im = 0` almost everywhere. -/
theorem conjL2_eq_self_iff_ae_im_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : Lp ℂ 2 μ} : conjL2 u = u ↔ ∀ᵐ x ∂μ, (u x).im = 0 := by
  rw [Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [coeFn_conjL2 u, h] with x h₁ h₂
    exact Complex.conj_eq_iff_im.mp (h₁.symm.trans h₂)
  · filter_upwards [coeFn_conjL2 u, h] with x h₁ h₂
    exact h₁.trans (Complex.conj_eq_iff_im.mpr h₂)

/-- An $L^2$ class `u` is fixed by `reflectL2` iff `u (-x) = u x` almost everywhere. -/
theorem reflectL2_eq_self_iff_ae_even {u : Lp ℂ 2 (volume : Measure E)} :
    reflectL2 u = u ↔ ∀ᵐ x ∂volume, u (-x) = u x := by
  rw [Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [coeFn_reflectL2 u, h] with x h₁ h₂; exact h₁.symm.trans h₂
  · filter_upwards [coeFn_reflectL2 u, h] with x h₁ h₂; exact h₁.trans h₂

/-- An $L^2$ class `u` is fixed by `hermitianReflectL2` iff `u x = star (u (-x))` a.e. -/
theorem hermitianReflectL2_eq_self_iff_ae {u : Lp ℂ 2 (volume : Measure E)} :
    hermitianReflectL2 u = u ↔ ∀ᵐ x ∂volume, u x = star (u (-x)) := by
  rw [Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [coeFn_hermitianReflectL2 u, h] with x h₁ h₂; exact (h₁.symm.trans h₂).symm
  · filter_upwards [coeFn_hermitianReflectL2 u, h] with x h₁ h₂; exact h₁.trans h₂.symm

/-- Operator-equality characterization of Fourier realness on $L^2$. -/
theorem conjL2_fourier_eq_self_iff (u : Lp ℂ 2 (volume : Measure E)) :
    conjL2 (𝓕 u) = 𝓕 u ↔ hermitianReflectL2 u = u := by
  rw [← fourier_hermitianReflectL2, fourier_lp_eq_iff]

/-- Operator-equality characterization of spatial realness on $L^2$. -/
theorem conjL2_eq_self_iff_hermitianReflectL2_fourier (u : Lp ℂ 2 (volume : Measure E)) :
    conjL2 u = u ↔ hermitianReflectL2 (𝓕 u) = 𝓕 u := by
  rw [← fourier_lp_eq_iff, fourier_conjL2_eq_hermitianReflectL2]

/-- Operator-equality characterization of inverse-Fourier realness on $L^2$. -/
theorem conjL2_fourierInv_eq_self_iff (u : Lp ℂ 2 (volume : Measure E)) :
    conjL2 (𝓕⁻ u) = 𝓕⁻ u ↔ hermitianReflectL2 u = u := by
  rw [← fourierInv_hermitianReflectL2, fourierInv_lp_eq_iff]

/-- **$L^2$ characterization of Fourier realness**:
`𝓕 u` is real-valued almost everywhere iff `u x = star (u (-x))` almost everywhere. -/
theorem fourier_ae_im_eq_zero_iff (u : Lp ℂ 2 (volume : Measure E)) :
    (∀ᵐ x ∂volume, ((𝓕 u : Lp ℂ 2 (volume : Measure E)) x).im = 0) ↔
      ∀ᵐ x ∂volume, u x = star (u (-x)) := by
  rw [← conjL2_eq_self_iff_ae_im_eq_zero, conjL2_fourier_eq_self_iff,
    hermitianReflectL2_eq_self_iff_ae]

/-- **$L^2$ characterization of Fourier realness on $\mathbb{R}^d$**. -/
theorem fourier_ae_im_eq_zero_iff_euclidean {d : ℕ}
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ᵐ x ∂volume, ((𝓕 u : Lp ℂ 2 volume) x).im = 0) ↔ ∀ᵐ x ∂volume, u x = star (u (-x)) :=
  fourier_ae_im_eq_zero_iff u

/-- **$L^2$ characterization of spatial realness**:
`u` is real-valued almost everywhere iff `(𝓕 u) x = star ((𝓕 u) (-x))` almost everywhere. -/
theorem ae_im_eq_zero_iff_fourier_hermitianSymm (u : Lp ℂ 2 (volume : Measure E)) :
    (∀ᵐ x ∂volume, (u x).im = 0) ↔
      ∀ᵐ x ∂volume, (𝓕 u : Lp ℂ 2 (volume : Measure E)) x =
        star ((𝓕 u : Lp ℂ 2 (volume : Measure E)) (-x)) := by
  rw [← conjL2_eq_self_iff_ae_im_eq_zero, conjL2_eq_self_iff_hermitianReflectL2_fourier,
    hermitianReflectL2_eq_self_iff_ae]

/-- **$L^2$ characterization of spatial realness on $\mathbb{R}^d$**. -/
theorem ae_im_eq_zero_iff_fourier_hermitianSymm_euclidean {d : ℕ}
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ᵐ x ∂volume, (u x).im = 0) ↔
      ∀ᵐ x ∂volume, (𝓕 u : Lp ℂ 2 volume) x = star ((𝓕 u : Lp ℂ 2 volume) (-x)) :=
  ae_im_eq_zero_iff_fourier_hermitianSymm u

/-- **$L^2$ characterization of inverse-Fourier realness**. -/
theorem fourierInv_ae_im_eq_zero_iff (u : Lp ℂ 2 (volume : Measure E)) :
    (∀ᵐ x ∂volume, ((𝓕⁻ u : Lp ℂ 2 (volume : Measure E)) x).im = 0) ↔
      ∀ᵐ x ∂volume, u x = star (u (-x)) := by
  rw [← conjL2_eq_self_iff_ae_im_eq_zero, conjL2_fourierInv_eq_self_iff,
    hermitianReflectL2_eq_self_iff_ae]

/-- **$L^2$ real-even duality**: `u` is a.e. real and even iff `𝓕 u` is a.e. real and even. -/
theorem ae_im_eq_zero_and_even_iff_fourier (u : Lp ℂ 2 (volume : Measure E)) :
    (∀ᵐ x ∂volume, (u x).im = 0 ∧ u (-x) = u x) ↔
      (∀ᵐ x ∂volume, ((𝓕 u : Lp ℂ 2 (volume : Measure E)) x).im = 0 ∧
        (𝓕 u : Lp ℂ 2 (volume : Measure E)) (-x) = (𝓕 u : Lp ℂ 2 (volume : Measure E)) x) := by
  rw [eventually_and, eventually_and, ← conjL2_eq_self_iff_ae_im_eq_zero,
    ← reflectL2_eq_self_iff_ae_even, ← conjL2_eq_self_iff_ae_im_eq_zero,
    ← reflectL2_eq_self_iff_ae_even]
  refine ⟨fun ⟨hconj, hrefl⟩ ↦ ⟨?_, ?_⟩, fun ⟨hFconj, hFrefl⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [conjL2_fourier_eq_self_iff, hermitianReflectL2_eq_conjL2_reflectL2, hrefl, hconj]
  · rw [← fourier_reflectL2, hrefl]
  · rw [conjL2_eq_self_iff_hermitianReflectL2_fourier,
      hermitianReflectL2_eq_conjL2_reflectL2, hFrefl, hFconj]
  · rw [← fourier_lp_eq_iff, fourier_reflectL2, hFrefl]

/-- **$L^2$ real-even duality on $\mathbb{R}^d$**. -/
theorem ae_im_eq_zero_and_even_iff_fourier_euclidean {d : ℕ}
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ᵐ x ∂volume, (u x).im = 0 ∧ u (-x) = u x) ↔
      (∀ᵐ x ∂volume, ((𝓕 u : Lp ℂ 2 volume) x).im = 0 ∧
        (𝓕 u : Lp ℂ 2 volume) (-x) = (𝓕 u : Lp ℂ 2 volume) x) :=
  ae_im_eq_zero_and_even_iff_fourier u

end L2Symmetries

/-! ### Positive Semi-Definite Functions on $\mathbb{R}^d$ and Their Properties -/

section PositiveSemidefinite

/-- A function `φ : EuclideanSpace ℝ (Fin d) → ℂ` is **positive semi-definite** if for all `N`,
points `x : Fin N → EuclideanSpace ℝ (Fin d)`, and scalars `ξ : Fin N → ℂ`, the quadratic form
`∑ l, ∑ m, φ (x l - x m) * ξ l * star (ξ m)` has zero imaginary part and non-negative real part. -/
def IsPosSemidefFun {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℂ),
    (∑ l : Fin N, ∑ m : Fin N, φ (x l - x m) * ξ l * star (ξ m)).im = 0 ∧
      0 ≤ (∑ l : Fin N, ∑ m : Fin N, φ (x l - x m) * ξ l * star (ξ m)).re

/-- Definitional unfolding of `IsPosSemidefFun`. -/
theorem isPosSemidefFun_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsPosSemidefFun φ =
      ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (ξ : Fin N → ℂ),
        (∑ l : Fin N, ∑ m : Fin N, φ (x l - x m) * ξ l * star (ξ m)).im = 0 ∧
          0 ≤ (∑ l : Fin N, ∑ m : Fin N, φ (x l - x m) * ξ l * star (ξ m)).re := by rfl

/-- Exact equivalence between `IsPosSemidefFun` and `TauCeti.IsPositiveDefiniteSub`. -/
@[simp, grind =]
theorem isPosSemidefFun_iff_isPositiveDefiniteSub {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsPosSemidefFun φ ↔ TauCeti.IsPositiveDefiniteSub φ := by
  rw [IsPosSemidefFun, TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  refine ⟨fun h N ξ x ↦ ?_, fun h N x ξ ↦ ?_⟩
  · have hsum : (∑ i : Fin N, ∑ j : Fin N, ξ i * conj (ξ j) * φ (x i - x j)) =
        ∑ l : Fin N, ∑ m : Fin N, φ (x l - x m) * ξ l * star (ξ m) :=
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [RCLike.star_def]; ring
    rw [hsum, Complex.nonneg_iff]
    exact ⟨(h N x ξ).2, (h N x ξ).1.symm⟩
  · have hsum : (∑ l : Fin N, ∑ m : Fin N, φ (x l - x m) * ξ l * star (ξ m)) =
        ∑ i : Fin N, ∑ j : Fin N, ξ i * conj (ξ j) * φ (x i - x j) :=
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [RCLike.star_def]; ring
    have h' := Complex.nonneg_iff.mp (h N ξ x)
    rw [hsum]; exact ⟨h'.2.symm, h'.1⟩

/-- Equivalence between `IsPosSemidefFun` and `Matrix.PosSemidef` of `(a, b) ↦ φ (a - b)`. -/
theorem isPosSemidefFun_iff_posSemidef_kernel {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsPosSemidefFun φ ↔ Matrix.PosSemidef fun a b : EuclideanSpace ℝ (Fin d) ↦ φ (a - b) :=
  isPosSemidefFun_iff_isPositiveDefiniteSub.trans TauCeti.isPositiveDefiniteSub_iff_posSemidef

namespace IsPosSemidefFun

variable {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}

/-- Closure of `IsPosSemidefFun` under pointwise addition. -/
theorem add (hφ : IsPosSemidefFun φ) (hψ : IsPosSemidefFun ψ) :
    IsPosSemidefFun (fun x ↦ φ x + ψ x) :=
  isPosSemidefFun_iff_isPositiveDefiniteSub.mpr <|
    (isPosSemidefFun_iff_isPositiveDefiniteSub.mp hφ).add
      (isPosSemidefFun_iff_isPositiveDefiniteSub.mp hψ)

/-- Closure of `IsPosSemidefFun` under non-negative real scalar multiplication. -/
theorem real_smul {r : ℝ} (hr : 0 ≤ r) (hφ : IsPosSemidefFun φ) :
    IsPosSemidefFun (fun x ↦ r • φ x) :=
  isPosSemidefFun_iff_isPositiveDefiniteSub.mpr <|
    (isPosSemidefFun_iff_isPositiveDefiniteSub.mp hφ).real_smul hr

/-- Closure of `IsPosSemidefFun` under pointwise limits along a nontrivial filter. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → EuclideanSpace ℝ (Fin d) → ℂ} (hF : ∀ᶠ i in l, IsPosSemidefFun (F i))
    (hlim : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (φ x))) : IsPosSemidefFun φ :=
  isPosSemidefFun_iff_isPositiveDefiniteSub.mpr <|
    TauCeti.IsPositiveDefiniteSub.of_tendsto
      (hF.mono fun _ hi ↦ isPosSemidefFun_iff_isPositiveDefiniteSub.mp hi) hlim

/-- A positive semi-definite function has zero imaginary part at the origin. -/
theorem zero_im (hφ : IsPosSemidefFun φ) : (φ 0).im = 0 :=
  (isPosSemidefFun_iff_isPositiveDefiniteSub.mp hφ).map_zero_im

/-- A positive semi-definite function has non-negative real part at the origin. -/
theorem zero_re_nonneg (hφ : IsPosSemidefFun φ) : 0 ≤ (φ 0).re :=
  (isPosSemidefFun_iff_isPositiveDefiniteSub.mp hφ).map_zero_re_nonneg

/-- A positive semi-definite function is real-valued and non-negative at `0`. -/
theorem im_zero_and_re_nonneg_zero (hφ : IsPosSemidefFun φ) : (φ 0).im = 0 ∧ 0 ≤ (φ 0).re :=
  ⟨hφ.zero_im, hφ.zero_re_nonneg⟩

/-- In `ComplexOrder`, a positive semi-definite function satisfies `0 ≤ φ 0`. -/
theorem nonneg_zero (hφ : IsPosSemidefFun φ) : 0 ≤ φ 0 :=
  (isPosSemidefFun_iff_isPositiveDefiniteSub.mp hφ).map_zero_nonneg

/-- At the origin, `φ 0 = ((φ 0).re : ℂ)`. -/
theorem zero_eq_ofReal_re (hφ : IsPosSemidefFun φ) : φ 0 = ((φ 0).re : ℂ) :=
  (isPosSemidefFun_iff_isPositiveDefiniteSub.mp hφ).map_zero_eq_ofReal_re

/-- At the origin, `‖φ 0‖ = (φ 0).re`. -/
theorem norm_zero_eq_re (hφ : IsPosSemidefFun φ) : ‖φ 0‖ = (φ 0).re := by
  conv_lhs => rw [hφ.zero_eq_ofReal_re]
  rw [Complex.norm_real, Real.norm_of_nonneg hφ.zero_re_nonneg]

/-- Global modulus bound `‖φ x‖ ≤ (φ 0).re`. -/
theorem norm_le_zero_re (hφ : IsPosSemidefFun φ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖φ x‖ ≤ (φ 0).re :=
  (isPosSemidefFun_iff_isPositiveDefiniteSub.mp hφ).norm_apply_le_map_zero_re x

/-- Global modulus bound `‖φ x‖ ≤ ‖φ 0‖`. -/
theorem norm_le_norm_zero (hφ : IsPosSemidefFun φ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖φ x‖ ≤ ‖φ 0‖ := hφ.norm_zero_eq_re.symm ▸ hφ.norm_le_zero_re x

/-- In `ComplexOrder`, `(‖φ x‖ : ℂ) ≤ φ 0` for every `x`. -/
theorem ofReal_norm_le_zero (hφ : IsPosSemidefFun φ) (x : EuclideanSpace ℝ (Fin d)) :
    (‖φ x‖ : ℂ) ≤ φ 0 := by
  rw [hφ.zero_eq_ofReal_re, Complex.real_le_real]; exact hφ.norm_le_zero_re x

/-- Hermitian symmetry `φ (-x) = star (φ x)`. -/
theorem map_neg (hφ : IsPosSemidefFun φ) (x : EuclideanSpace ℝ (Fin d)) :
    φ (-x) = star (φ x) :=
  (isPosSemidefFun_iff_isPositiveDefiniteSub.mp hφ).map_neg x

/-- Combined origin-positivity, global modulus-bound, and Hermitian-symmetry properties. -/
theorem properties (hφ : IsPosSemidefFun φ) :
    ((φ 0).im = 0 ∧ 0 ≤ (φ 0).re) ∧ (∀ x, ‖φ x‖ ≤ (φ 0).re) ∧ (∀ x, φ (-x) = star (φ x)) :=
  ⟨hφ.im_zero_and_re_nonneg_zero, hφ.norm_le_zero_re, hφ.map_neg⟩

/-- A real-valued positive semi-definite function is even. -/
theorem even_of_im_eq_zero (hφ : IsPosSemidefFun φ) (him : ∀ x, (φ x).im = 0) :
    Function.Even φ := fun x ↦ by
  rw [hφ.map_neg x, RCLike.star_def, Complex.conj_eq_iff_im.mpr (him x)]

/-- For a real-valued positive semi-definite function, `|(φ x).re| ≤ (φ 0).re`. -/
theorem abs_re_le_zero_re_of_im_eq_zero (hφ : IsPosSemidefFun φ) (him : ∀ x, (φ x).im = 0)
    (x : EuclideanSpace ℝ (Fin d)) : |(φ x).re| ≤ (φ 0).re := by
  have hnorm : ‖φ x‖ = |(φ x).re| := by
    conv_lhs => rw [show φ x = ((φ x).re : ℂ) from Complex.ext rfl (him x)]
    rw [Complex.norm_real, Real.norm_eq_abs]
  exact hnorm ▸ hφ.norm_le_zero_re x

/-- For a real-valued positive semi-definite function, `(φ x).re ≤ (φ 0).re`. -/
theorem re_le_zero_re_of_im_eq_zero (hφ : IsPosSemidefFun φ) (him : ∀ x, (φ x).im = 0)
    (x : EuclideanSpace ℝ (Fin d)) : (φ x).re ≤ (φ 0).re :=
  (le_abs_self _).trans (hφ.abs_re_le_zero_re_of_im_eq_zero him x)

/-- A real-valued positive semi-definite function attains its global maximum at `0`. -/
theorem isMaxOn_re_zero_of_im_eq_zero (hφ : IsPosSemidefFun φ) (him : ∀ x, (φ x).im = 0) :
    IsMaxOn (fun x ↦ (φ x).re) Set.univ 0 :=
  fun x _ ↦ hφ.re_le_zero_re_of_im_eq_zero him x

end IsPosSemidefFun

end PositiveSemidefinite

/-! ### Sufficiency of Fourier Non-Negativity for Positive Semi-Definiteness -/

section FourierNonnegSufficiency

private def unitBumpSeq (E : Type*) [NormedAddCommGroup E] (n : ℕ) :
    ContDiffBump (0 : E) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left one_pos (by positivity) (by linarith)

private theorem tendsto_rOut_unitBumpSeq (E : Type*) [NormedAddCommGroup E] :
    Tendsto (fun n : ℕ ↦ (unitBumpSeq E n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `kHat : E → ℂ` is integrable and a.e. real and non-negative, `𝓕 kHat` is continuous and
positive semi-definite (`TauCeti.IsPositiveDefiniteSub`). -/
theorem continuous_and_isPositiveDefiniteSub_fourier_of_ae_nonneg {kHat : E → ℂ}
    (hkHat : Integrable kHat volume)
    (hnonneg : ∀ᵐ ξ ∂volume, (kHat ξ).im = 0 ∧ 0 ≤ (kHat ξ).re) :
    Continuous (𝓕 kHat) ∧ TauCeti.IsPositiveDefiniteSub (𝓕 kHat) := by
  set μ : Measure E := volume.withDensity fun ξ ↦ ENNReal.ofReal (kHat ξ).re
  have hre_int : Integrable (fun ξ ↦ (kHat ξ).re) volume := hkHat.re
  have _ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hre_int.2
  have hmeas : AEMeasurable (fun ξ ↦ ENNReal.ofReal (kHat ξ).re) volume :=
    hre_int.1.aemeasurable.ennreal_ofReal
  refine TauCeti.continuous_and_isPositiveDefiniteSub_of_integral_fourierAtom_eq μ fun v ↦ ?_
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    TauCeti.fourier_eq_integral_fourierAtom_mul]
  refine integral_congr_ae (hnonneg.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hξ.2, Complex.real_smul,
    show ((kHat ξ).re : ℂ) = kHat ξ from Complex.ext rfl hξ.1.symm, mul_comm]

/-- If `kHat : E → ℂ` is integrable and a.e. real and non-negative, `𝓕⁻ kHat` is continuous and
positive semi-definite (`TauCeti.IsPositiveDefiniteSub`). -/
theorem continuous_and_isPositiveDefiniteSub_fourierInv_of_ae_nonneg {kHat : E → ℂ}
    (hkHat : Integrable kHat volume)
    (hnonneg : ∀ᵐ ξ ∂volume, (kHat ξ).im = 0 ∧ 0 ≤ (kHat ξ).re) :
    Continuous (𝓕⁻ kHat) ∧ TauCeti.IsPositiveDefiniteSub (𝓕⁻ kHat) := by
  obtain ⟨hcont, hpd⟩ := continuous_and_isPositiveDefiniteSub_fourier_of_ae_nonneg hkHat hnonneg
  rw [funext (Real.fourierInv_eq_fourier_neg kHat)]
  exact ⟨hcont.comp continuous_neg, hpd.comp_neg⟩

private theorem continuous_iterated_normed_convolution {k : E → ℂ} (hk : Continuous k) (n : ℕ) :
    Continuous ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume]
      ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] k)) :=
  (unitBumpSeq E n).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
    (unitBumpSeq E n).continuous_normed
    ((unitBumpSeq E n).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      (unitBumpSeq E n).continuous_normed hk.locallyIntegrable).locallyIntegrable

private theorem tendsto_iterated_normed_convolution_of_continuous {k : E → ℂ} (hk : Continuous k)
    (x₀ : E) :
    Tendsto (fun n : ℕ ↦
      ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume]
        ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] k)) x₀)
      atTop (𝓝 (k x₀)) := by
  have hinner : Tendsto (Function.uncurry fun (n : ℕ) (x : E) ↦
      ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] k) x)
      (atTop ×ˢ 𝓝 x₀) (𝓝 (k x₀)) :=
    ContDiffBump.convolution_tendsto_right (φ := fun p : ℕ × E ↦ unitBumpSeq E p.1)
      (g := fun _ ↦ k) (k := Prod.snd)
      ((tendsto_rOut_unitBumpSeq E).comp tendsto_fst) (.of_forall fun _ ↦ hk.aestronglyMeasurable)
      ((hk.tendsto x₀).comp tendsto_snd) tendsto_snd
  exact ContDiffBump.convolution_tendsto_right (φ := unitBumpSeq E)
    (g := fun n ↦ (unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] k)
    (k := fun _ ↦ x₀) (tendsto_rOut_unitBumpSeq E)
    (.of_forall fun n ↦ ((unitBumpSeq E n).hasCompactSupport_normed.continuous_convolution_left
      (lsmul ℝ ℝ) (unitBumpSeq E n).continuous_normed hk.locallyIntegrable).aestronglyMeasurable)
    hinner tendsto_const_nhds

private def unitBumpSchwartz (n : ℕ) : 𝓢(E, ℂ) :=
  (((unitBumpSeq E n).hasCompactSupport_normed (μ := (volume : Measure E))).comp_left
    Complex.ofReal_zero).toSchwartzMap <| by
    have hfn : ((unitBumpSeq E n).normed (volume : Measure E)) =
        fun x ↦ (unitBumpSeq E n) x / ∫ y, (unitBumpSeq E n) y ∂(volume : Measure E) :=
      funext (unitBumpSeq E n).normed_def
    rw [hfn]; exact Complex.ofRealCLM.contDiff.comp ((unitBumpSeq E n).contDiff.div_const _)

private def autoBumpSchwartz (n : ℕ) : 𝓢(E, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
    (unitBumpSchwartz (E := E) n) (unitBumpSchwartz (E := E) n)

private theorem autoBumpSchwartz_apply (n : ℕ) (x : E) :
    autoBumpSchwartz (E := E) n x =
      (((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume]
        (unitBumpSeq E n).normed (volume : Measure E)) x : ℂ) := by
  rw [autoBumpSchwartz, SchwartzMap.convolution_apply, MeasureTheory.convolution_def,
    MeasureTheory.convolution_def]
  refine Eq.trans (integral_congr_ae (.of_forall fun t ↦ ?_)) integral_ofReal
  simp only [mul_apply', lsmul_apply, smul_eq_mul]
  exact (Complex.ofReal_mul _ _).symm

private theorem fourier_autoBumpSchwartz_im_and_re (n : ℕ) (ξ : E) :
    (𝓕 (autoBumpSchwartz (E := E) n : E → ℂ) ξ).im = 0 ∧
      0 ≤ (𝓕 (autoBumpSchwartz (E := E) n : E → ℂ) ξ).re := by
  let ψ := unitBumpSchwartz (E := E) n
  have hψ_symm : ∀ x : E, (ψ : E → ℂ) x = star ((ψ : E → ℂ) (-x)) := fun x ↦ by
    have hval (z : E) :
        (ψ : E → ℂ) z = ((unitBumpSeq E n).normed (volume : Measure E) z : ℂ) := rfl
    rw [hval x, hval (-x), ContDiffBump.normed_neg, RCLike.star_def, Complex.conj_ofReal]
  have hψ_im : (𝓕 (ψ : E → ℂ) ξ).im = 0 := fourier_im_eq_zero_of_hermitianSymm hψ_symm ξ
  have hψ_eq : 𝓕 (ψ : E → ℂ) ξ = ((𝓕 (ψ : E → ℂ) ξ).re : ℂ) :=
    Complex.ext rfl (by simpa using hψ_im)
  have hconv : 𝓕 (autoBumpSchwartz (E := E) n : E → ℂ) ξ = 𝓕 (ψ : E → ℂ) ξ * 𝓕 (ψ : E → ℂ) ξ := by
    rw [← SchwartzMap.fourier_coe, autoBumpSchwartz, SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply, mul_apply', SchwartzMap.fourier_coe]
  rw [hconv, hψ_eq, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_self_nonneg _⟩

private theorem autoBump_conv_eq_iterated_conv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {k : E → ℂ} (hk_cont : Continuous k) (hk_lp : MemLp k p volume) (n : ℕ) :
    ((autoBumpSchwartz (E := E) n : E → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] k) =
      (unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume]
        ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] k) := by
  set b := unitBumpSeq E n
  set ρ := b.normed (volume : Measure E)
  have hρ_int : Integrable ρ volume := b.integrable_normed
  have hρ_cs : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρ_cont : Continuous ρ := b.continuous_normed
  have h_eq_left :
      ((autoBumpSchwartz (E := E) n : E → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] k) =
        ((ρ ⋆[lsmul ℝ ℝ, volume] ρ) ⋆[lsmul ℝ ℝ, volume] k) := by
    ext x; rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    exact integral_congr_ae (.of_forall fun t ↦ by simp [autoBumpSchwartz_apply, ρ, b,
      Complex.real_smul])
  rw [h_eq_left]
  have hcont₁ : Continuous ((ρ ⋆[lsmul ℝ ℝ, volume] ρ) ⋆[lsmul ℝ ℝ, volume] k) :=
    (hρ_cs.convolution (lsmul ℝ ℝ) hρ_cs).continuous_convolution_left (lsmul ℝ ℝ)
      (hρ_cs.continuous_convolution_left (lsmul ℝ ℝ) hρ_cont hρ_cont.locallyIntegrable)
      hk_cont.locallyIntegrable
  have hcont₂ := continuous_iterated_normed_convolution hk_cont n
  have hae₁ := TauCeti.convolutionLp_ae_eq_convolution hp
    (hρ_int.integrable_convolution (lsmul ℝ ℝ) hρ_int) hk_lp
  rw [TauCeti.convolutionLp_convolution hp hρ_int hρ_int] at hae₁
  have hmem_inner : MemLp (ρ ⋆[lsmul ℝ ℝ, volume] k) p volume :=
    (Lp.memLp (TauCeti.convolutionLp hp ρ volume (hk_lp.toLp k))).ae_eq
      (TauCeti.convolutionLp_ae_eq_convolution hp hρ_int hk_lp)
  have hae₂ : TauCeti.convolutionLp hp ρ volume
      (TauCeti.convolutionLp hp ρ volume (hk_lp.toLp k)) =ᵐ[volume]
      ρ ⋆[lsmul ℝ ℝ, volume] (ρ ⋆[lsmul ℝ ℝ, volume] k) := by
    rw [Lp.ext ((TauCeti.convolutionLp_ae_eq_convolution hp hρ_int hk_lp).trans
      hmem_inner.coeFn_toLp.symm)]
    exact TauCeti.convolutionLp_ae_eq_convolution hp hρ_int hmem_inner
  exact (hcont₁.ae_eq_iff_eq volume hcont₂).mp (hae₁.symm.trans hae₂)

/-- **Continuous $L^1$ sufficiency of Fourier non-negativity**: if `k : E → ℂ` is continuous and
integrable and `𝓕 k` is a.e. real and non-negative, then `TauCeti.IsPositiveDefiniteSub k`. -/
theorem isPositiveDefiniteSub_of_continuous_integrable_fourier_ae_nonneg {k : E → ℂ}
    (hk_cont : Continuous k) (hk_int : Integrable k volume)
    (hnonneg : ∀ᵐ ξ ∂volume, (𝓕 k ξ).im = 0 ∧ 0 ≤ (𝓕 k ξ).re) :
    TauCeti.IsPositiveDefiniteSub k := by
  refine TauCeti.IsPositiveDefiniteSub.of_tendsto (l := atTop)
    (F := fun n : ℕ ↦ (unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume]
      ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] k))
    (.of_forall fun n ↦ ?_) (tendsto_iterated_normed_convolution_of_continuous hk_cont)
  have hconv_eq := autoBump_conv_eq_iterated_conv ENNReal.one_ne_top hk_cont
    (memLp_one_iff_integrable.mpr hk_int) n
  rw [← hconv_eq]
  set Φ := autoBumpSchwartz (E := E) n
  set kn := (Φ : E → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] k
  have hkn_cont : Continuous kn :=
    hconv_eq.symm ▸ continuous_iterated_normed_convolution hk_cont n
  have hkn_int : Integrable kn volume :=
    (Φ.integrable (μ := volume)).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hk_int
  have hFkn_eq : 𝓕 kn = fun ξ ↦ 𝓕 (Φ : E → ℂ) ξ * 𝓕 k ξ :=
    funext (Real.fourier_mul_convolution_eq (Φ.integrable (μ := volume)) hk_int)
  have hFkn_int : Integrable (𝓕 kn) volume := by
    rw [hFkn_eq]
    refine (((𝓕 Φ).integrable (μ := volume)).norm.mul_const (∫ x, ‖k x‖ ∂volume)).mono'
      ((𝓕 Φ).continuous.aestronglyMeasurable.mul hk_int.continuous_fourier.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm k ξ) (norm_nonneg _)
  have hFkn_nonneg : ∀ᵐ ξ ∂volume, (𝓕 kn ξ).im = 0 ∧ 0 ≤ (𝓕 kn ξ).re := by
    filter_upwards [hnonneg] with ξ hξ
    rw [congrFun hFkn_eq ξ]
    obtain ⟨hΦ_im, hΦ_re⟩ := fourier_autoBumpSchwartz_im_and_re (E := E) n ξ
    rw [show 𝓕 (Φ : E → ℂ) ξ = ((𝓕 (Φ : E → ℂ) ξ).re : ℂ) from
          Complex.ext rfl (by simpa using hΦ_im),
        show 𝓕 k ξ = ((𝓕 k ξ).re : ℂ) from Complex.ext rfl (by simpa using hξ.1),
        ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_nonneg hΦ_re hξ.2⟩
  rw [← hkn_cont.fourierInv_fourier_eq hkn_int hFkn_int]
  exact (continuous_and_isPositiveDefiniteSub_fourierInv_of_ae_nonneg hFkn_int hFkn_nonneg).2

/-- **Continuous $L^2$ sufficiency of Fourier non-negativity**: if `k : E → ℂ` is continuous and
square-integrable and `𝓕 (hk.toLp k)` is a.e. real and non-negative, then
`TauCeti.IsPositiveDefiniteSub k`. -/
theorem isPositiveDefiniteSub_of_continuous_memLp_two_fourier_ae_nonneg {k : E → ℂ}
    (hk_cont : Continuous k) (hk : MemLp k 2 volume)
    (hnonneg : ∀ᵐ ξ ∂volume,
      ((𝓕 (hk.toLp k) : Lp ℂ 2 (volume : Measure E)) ξ).im = 0 ∧
        0 ≤ ((𝓕 (hk.toLp k) : Lp ℂ 2 (volume : Measure E)) ξ).re) :
    TauCeti.IsPositiveDefiniteSub k := by
  refine TauCeti.IsPositiveDefiniteSub.of_tendsto (l := atTop)
    (F := fun n : ℕ ↦ (unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume]
      ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] k))
    (.of_forall fun n ↦ ?_) (tendsto_iterated_normed_convolution_of_continuous hk_cont)
  set Φ := autoBumpSchwartz (E := E) n
  set σ : 𝓢(E, ℂ) := 𝓕 Φ
  set u : Lp ℂ 2 (volume : Measure E) := hk.toLp k
  set Fu : Lp ℂ 2 (volume : Measure E) := 𝓕 u
  set G : E → ℂ := fun ξ ↦ σ ξ * Fu ξ
  have hG_int : Integrable G volume :=
    (((σ.memLp 2 volume).star).integrable_inner (𝕜 := ℂ) (Lp.memLp Fu)).congr
      (.of_forall fun ξ ↦ by simp [G, RCLike.inner_apply, mul_comm])
  set σTop : Lp ℂ ⊤ (volume : Measure E) := σ.toLp ⊤ volume
  have hG_ae_lp : ⇑(σTop • Fu : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] G := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) σTop Fu, σ.coeFn_toLp ⊤ volume] with ξ h₁ h₂
    simp [G, σTop, h₁, h₂]
  have hG_memLp : MemLp G 2 volume := (Lp.memLp (σTop • Fu)).ae_eq hG_ae_lp
  have hG_toLp : hG_memLp.toLp G = (σTop • Fu : Lp ℂ 2 (volume : Measure E)) :=
    Lp.ext (hG_memLp.coeFn_toLp.trans hG_ae_lp.symm)
  have hmult_ae_fourierInv :
      ⇑(Lp.fourierMultiplierCLM ℂ σTop u) =ᵐ[volume] 𝓕⁻ G := by
    rw [Lp.fourierMultiplierCLM_apply, show (𝓕 u : Lp ℂ 2 (volume : Measure E)) = Fu from rfl,
      ← hG_toLp, fourierInv_eq_reflectL2_fourier]
    have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
    filter_upwards [coeFn_reflectL2 (𝓕 (hG_memLp.toLp G)),
      hneg.ae_eq_comp (hG_int.coeFn_fourier_toLp hG_memLp)] with x h₁ h₂
    exact (h₁.trans h₂).trans (Real.fourierInv_eq_fourier_neg G x).symm
  have hmult_ae_conv :
      ⇑(Lp.fourierMultiplierCLM ℂ σTop u) =ᵐ[volume]
        ((Φ : E → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] k) := by
    filter_upwards [SchwartzMap.coeFn_fourierMultiplierCLM_toLp σ u] with x hx
    rw [show σ.toLp ⊤ volume = σTop from rfl] at hx
    rw [hx, MeasureTheory.convolution_eq_swap]
    refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_toLp] with y hy
    have hinv : 𝓕⁻ σ (x - y) = Φ (x - y) := by
      rw [show σ = 𝓕 Φ from rfl, FourierPair.fourierInv_fourier_eq]
    simp [u, hy, hinv]
  have hG_nonneg : ∀ᵐ ξ ∂volume, (G ξ).im = 0 ∧ 0 ≤ (G ξ).re := by
    filter_upwards [hnonneg] with ξ hξ
    obtain ⟨hσ_im, hσ_re⟩ := fourier_autoBumpSchwartz_im_and_re (E := E) n ξ
    have hσ_coe : σ ξ = 𝓕 (Φ : E → ℂ) ξ := congrFun (SchwartzMap.fourier_coe Φ) ξ
    change (σ ξ * Fu ξ).im = 0 ∧ 0 ≤ (σ ξ * Fu ξ).re
    rw [show σ ξ = ((σ ξ).re : ℂ) from Complex.ext rfl (by simpa [hσ_coe] using hσ_im),
        show Fu ξ = ((Fu ξ).re : ℂ) from Complex.ext rfl (by simpa using hξ.1),
        ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_nonneg (by simpa [hσ_coe] using hσ_re) hξ.2⟩
  obtain ⟨hFG_cont, hFG_pd⟩ :=
    continuous_and_isPositiveDefiniteSub_fourierInv_of_ae_nonneg hG_int hG_nonneg
  have hae_eq :
      ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume]
        ((unitBumpSeq E n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] k)) =ᵐ[volume]
        𝓕⁻ G := by
    rw [← autoBump_conv_eq_iterated_conv ENNReal.ofNat_ne_top hk_cont hk n]
    exact hmult_ae_conv.symm.trans hmult_ae_fourierInv
  rw [((continuous_iterated_normed_convolution hk_cont n).ae_eq_iff_eq volume hFG_cont).mp hae_eq]
  exact hFG_pd

/-! ### Euclidean $\mathbb{R}^d$ Specializations of Fourier Non-Negativity Sufficiency -/

/-- **Inverse-Fourier sufficiency on $\mathbb{R}^d$**. -/
theorem continuous_and_isPosSemidefFun_fourierInv_of_ae_nonneg {d : ℕ}
    {kHat : EuclideanSpace ℝ (Fin d) → ℂ} (hkHat : Integrable kHat volume)
    (hnonneg : ∀ᵐ ξ ∂volume, (kHat ξ).im = 0 ∧ 0 ≤ (kHat ξ).re) :
    Continuous (𝓕⁻ kHat) ∧ IsPosSemidefFun (𝓕⁻ kHat) := by
  obtain ⟨hcont, hpd⟩ := continuous_and_isPositiveDefiniteSub_fourierInv_of_ae_nonneg hkHat hnonneg
  exact ⟨hcont, isPosSemidefFun_iff_isPositiveDefiniteSub.mpr hpd⟩

/-- Sufficiency of integrable a.e. non-negative spectrum `kHat` for `IsPosSemidefFun (𝓕⁻ kHat)`. -/
theorem isPosSemidefFun_fourierInv_of_ae_nonneg {d : ℕ}
    {kHat : EuclideanSpace ℝ (Fin d) → ℂ} (hkHat : Integrable kHat volume)
    (hnonneg : ∀ᵐ ξ ∂volume, (kHat ξ).im = 0 ∧ 0 ≤ (kHat ξ).re) : IsPosSemidefFun (𝓕⁻ kHat) :=
  (continuous_and_isPosSemidefFun_fourierInv_of_ae_nonneg hkHat hnonneg).2

/-- For an integrable a.e. real, non-negative, and even spectrum `kHat`, `𝓕⁻ kHat` is continuous,
positive semi-definite, real-valued, even, and bounded in absolute value by `(𝓕⁻ kHat 0).re`. -/
theorem fourierInv_real_even_and_isPosSemidefFun_of_ae_nonneg_even {d : ℕ}
    {kHat : EuclideanSpace ℝ (Fin d) → ℂ} (hkHat : Integrable kHat volume)
    (hnonneg : ∀ᵐ ξ ∂volume, (kHat ξ).im = 0 ∧ 0 ≤ (kHat ξ).re)
    (heven : ∀ᵐ ξ ∂volume, kHat (-ξ) = kHat ξ) :
    Continuous (𝓕⁻ kHat) ∧ IsPosSemidefFun (𝓕⁻ kHat) ∧
      (∀ x, (𝓕⁻ kHat x).im = 0) ∧ Function.Even (𝓕⁻ kHat) ∧
      (∀ x, |(𝓕⁻ kHat x).re| ≤ (𝓕⁻ kHat 0).re) := by
  obtain ⟨hcont, hpsd⟩ := continuous_and_isPosSemidefFun_fourierInv_of_ae_nonneg hkHat hnonneg
  have hsymm : ∀ᵐ ξ ∂volume, kHat ξ = star (kHat (-ξ)) := by
    filter_upwards [hnonneg, heven] with ξ hξ hξe
    rw [hξe, RCLike.star_def, Complex.conj_eq_iff_im.mpr hξ.1]
  have him : ∀ x, (𝓕⁻ kHat x).im = 0 := fourierInv_im_eq_zero_of_ae_hermitianSymm hsymm
  exact ⟨hcont, hpsd, him, hpsd.even_of_im_eq_zero him, hpsd.abs_re_le_zero_re_of_im_eq_zero him⟩

/-- **Continuous $L^1$ sufficiency on $\mathbb{R}^d$**. -/
theorem isPosSemidefFun_of_continuous_integrable_fourier_ae_nonneg {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → ℂ} (hk_cont : Continuous k) (hk_int : Integrable k volume)
    (hnonneg : ∀ᵐ ξ ∂volume, (𝓕 k ξ).im = 0 ∧ 0 ≤ (𝓕 k ξ).re) : IsPosSemidefFun k :=
  isPosSemidefFun_iff_isPositiveDefiniteSub.mpr
    (isPositiveDefiniteSub_of_continuous_integrable_fourier_ae_nonneg hk_cont hk_int hnonneg)

/-- `ComplexOrder` variant of `isPosSemidefFun_of_continuous_integrable_fourier_ae_nonneg`. -/
theorem isPosSemidefFun_of_continuous_integrable_fourier_ae_nonneg_order {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → ℂ} (hk_cont : Continuous k) (hk_int : Integrable k volume)
    (hnonneg : ∀ᵐ ξ ∂volume, 0 ≤ 𝓕 k ξ) : IsPosSemidefFun k :=
  isPosSemidefFun_of_continuous_integrable_fourier_ae_nonneg hk_cont hk_int
    (hnonneg.mono fun _ hξ ↦ ⟨(Complex.nonneg_iff.mp hξ).2.symm, (Complex.nonneg_iff.mp hξ).1⟩)

/-- **Continuous $L^2$ sufficiency on $\mathbb{R}^d$**. -/
theorem isPosSemidefFun_of_continuous_memLp_two_fourier_ae_nonneg {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → ℂ} (hk_cont : Continuous k) (hk : MemLp k 2 volume)
    (hnonneg : ∀ᵐ ξ ∂volume,
      ((𝓕 (hk.toLp k) : Lp ℂ 2 volume) ξ).im = 0 ∧
        0 ≤ ((𝓕 (hk.toLp k) : Lp ℂ 2 volume) ξ).re) : IsPosSemidefFun k :=
  isPosSemidefFun_iff_isPositiveDefiniteSub.mpr
    (isPositiveDefiniteSub_of_continuous_memLp_two_fourier_ae_nonneg hk_cont hk hnonneg)

/-- `ComplexOrder` variant of `isPosSemidefFun_of_continuous_memLp_two_fourier_ae_nonneg`. -/
theorem isPosSemidefFun_of_continuous_memLp_two_fourier_ae_nonneg_order {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → ℂ} (hk_cont : Continuous k) (hk : MemLp k 2 volume)
    (hnonneg : ∀ᵐ ξ ∂volume, 0 ≤ (𝓕 (hk.toLp k) : Lp ℂ 2 volume) ξ) : IsPosSemidefFun k :=
  isPosSemidefFun_of_continuous_memLp_two_fourier_ae_nonneg hk_cont hk
    (hnonneg.mono fun _ hξ ↦ ⟨(Complex.nonneg_iff.mp hξ).2.symm, (Complex.nonneg_iff.mp hξ).1⟩)

end FourierNonnegSufficiency

/-! ### Canonical Positive and Negative Benchmark Witnesses on $\mathbb{R}^d$ -/

section BenchmarkWitnesses

/-- The centered Gaussian kernel `x ↦ exp (-a ‖x‖²)` on `EuclideanSpace ℝ (Fin d)`. -/
def centeredGaussian {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-(a * ‖x‖ ^ 2 : ℝ))

/-- Definitional unfolding of `centeredGaussian`. -/
theorem centeredGaussian_def {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centeredGaussian a x = Complex.exp (-(a * ‖x‖ ^ 2 : ℝ)) := by rfl

/-- Pointwise evaluation formula for `centeredGaussian`. -/
@[simp, grind =]
theorem centeredGaussian_apply {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centeredGaussian a x = Complex.exp (-(a * ‖x‖ ^ 2 : ℝ)) := by rfl

/-- Every centered Gaussian `x ↦ exp (-a ‖x‖²)` with `0 < a` is positive semi-definite. -/
theorem isPosSemidefFun_centeredGaussian {d : ℕ} {a : ℝ} (ha : 0 < a) :
    IsPosSemidefFun (centeredGaussian (d := d) a) := by
  have hb : 0 < ((a : ℂ)).re := by simpa using ha
  let gS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.gaussian hb
  have hg_eq : centeredGaussian (d := d) a = (gS : EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext x; simp [gS, centeredGaussian, Complex.ofReal_mul, Complex.ofReal_pow, neg_mul]
  rw [hg_eq]
  refine isPosSemidefFun_of_continuous_integrable_fourier_ae_nonneg gS.continuous
    (gS.integrable (μ := volume)) (.of_forall fun ξ ↦ ?_)
  rw [SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb]
  have hpi_div : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have hexp_eq :
      (Real.pi / (a : ℂ)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) / 2 : ℂ) *
        cexp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / (a : ℂ)) =
      (((Real.pi / a) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    · rw [← Complex.ofReal_div, Complex.ofReal_cpow hpi_div.le]
      congr 1; push_cast; rfl
    · congr 1; push_cast; ring
  rw [hexp_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

/-- Every conical combination of centered Gaussians (`0 ≤ w i`, `0 < a i`) is positive
semi-definite. -/
theorem isPosSemidefFun_sum_centeredGaussian {d : ℕ} {ι : Type*} (s : Finset ι)
    (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 < a i) :
    IsPosSemidefFun (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i ∈ s, w i • centeredGaussian (a i) x) := by
  rw [isPosSemidefFun_iff_isPositiveDefiniteSub]
  refine TauCeti.IsPositiveDefiniteSub.sum fun i hi ↦ ?_
  rw [← isPosSemidefFun_iff_isPositiveDefiniteSub]
  exact (isPosSemidefFun_centeredGaussian (ha i hi)).real_smul (hw i hi)

/-- Band-limited kernel given by `𝓕⁻` of the indicator of `closedBall 0 R`. -/
def bandLimitedBallKernel {d : ℕ} (R : ℝ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  𝓕⁻ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator fun _ ↦ (1 : ℂ))

/-- Definitional unfolding of `bandLimitedBallKernel`. -/
theorem bandLimitedBallKernel_def {d : ℕ} (R : ℝ) :
    bandLimitedBallKernel (d := d) R =
      𝓕⁻ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator fun _ ↦ (1 : ℂ)) := by rfl

/-- For `0 < R`, `bandLimitedBallKernel R` is continuous, positive semi-definite, real-valued,
even, and strictly positive at `0`. -/
theorem isPosSemidefFun_bandLimitedBallKernel {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Continuous (bandLimitedBallKernel (d := d) R) ∧
      IsPosSemidefFun (bandLimitedBallKernel (d := d) R) ∧
      (∀ x, (bandLimitedBallKernel (d := d) R x).im = 0) ∧
      Function.Even (bandLimitedBallKernel (d := d) R) ∧
      0 < (bandLimitedBallKernel (d := d) R 0).re := by
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  set kHat : EuclideanSpace ℝ (Fin d) → ℂ := B.indicator fun _ ↦ (1 : ℂ)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    R).measure_lt_top
  have hkHat_int : Integrable kHat volume :=
    (integrableOn_const (hs := hB_fin.ne)).integrable_indicator hB_meas
  have hkHat_nonneg : ∀ᵐ ξ ∂volume, (kHat ξ).im = 0 ∧ 0 ≤ (kHat ξ).re :=
    .of_forall fun ξ ↦ by by_cases hξ : ξ ∈ B <;> simp [kHat, hξ]
  have hkHat_even : ∀ᵐ ξ ∂volume, kHat (-ξ) = kHat ξ := .of_forall fun ξ ↦ by
    have hmem : -ξ ∈ B ↔ ξ ∈ B := by simp [B]
    by_cases hξ : ξ ∈ B <;> simp [kHat, hξ, hmem.mpr, mt hmem.mp]
  obtain ⟨hcont, hpsd, him, heven, -⟩ :=
    fourierInv_real_even_and_isPosSemidefFun_of_ae_nonneg_even hkHat_int hkHat_nonneg hkHat_even
  refine ⟨hcont, hpsd, him, heven, ?_⟩
  have h0 : bandLimitedBallKernel (d := d) R 0 = ((volume.real B : ℝ) : ℂ) := by
    simp only [bandLimitedBallKernel, Real.fourierInv_eq, inner_zero_right,
      AddChar.map_zero_eq_one, one_smul]
    rw [integral_indicator hB_meas, integral_const, Complex.real_smul, mul_one,
      measureReal_restrict_apply_univ]
  rw [h0, Complex.ofReal_re]
  have hB_pos : 0 < volume B :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hR)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hB_pos.ne' hB_fin.ne

/-- Off-center Gaussian kernel `x ↦ exp (-‖x - x₀‖²)` on `EuclideanSpace ℝ (Fin d)`. -/
def shiftedGaussian {d : ℕ} (x₀ x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-(‖x - x₀‖ ^ 2 : ℝ))

/-- Definitional unfolding of `shiftedGaussian`. -/
theorem shiftedGaussian_def {d : ℕ} (x₀ x : EuclideanSpace ℝ (Fin d)) :
    shiftedGaussian x₀ x = Complex.exp (-(‖x - x₀‖ ^ 2 : ℝ)) := by rfl

/-- Pointwise evaluation formula for `shiftedGaussian`. -/
@[simp, grind =]
theorem shiftedGaussian_apply {d : ℕ} (x₀ x : EuclideanSpace ℝ (Fin d)) :
    shiftedGaussian x₀ x = Complex.exp (-(‖x - x₀‖ ^ 2 : ℝ)) := by rfl

/-- An off-center Gaussian `shiftedGaussian x₀` with `x₀ ≠ 0` is strictly positive everywhere yet
**not** positive semi-definite because its peak occurs at `x₀` rather than `0`. -/
theorem not_isPosSemidefFun_shiftedGaussian {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ≠ 0) : ¬ IsPosSemidefFun (shiftedGaussian x₀) := by
  intro hpsd
  have hbound := hpsd.norm_le_zero_re x₀
  have hx₀_val : ‖shiftedGaussian x₀ x₀‖ = 1 := by simp [shiftedGaussian]
  have h0_val : (shiftedGaussian x₀ 0).re = Real.exp (-‖x₀‖ ^ 2) := by
    change (Complex.exp (-(‖(0 : EuclideanSpace ℝ (Fin d)) - x₀‖ ^ 2 : ℝ))).re = _
    rw [zero_sub, norm_neg, ← Complex.ofReal_neg, Complex.exp_ofReal_re]
  rw [hx₀_val, h0_val] at hbound
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hx₀)))]

/-- Single-point negative spike `-1` at `0` and `0` elsewhere on `EuclideanSpace ℝ (Fin d)`. -/
def originSpikeNeg (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  Set.indicator {0} fun _ ↦ (-1 : ℂ)

/-- Definitional unfolding of `originSpikeNeg`. -/
theorem originSpikeNeg_def (d : ℕ) :
    originSpikeNeg d = Set.indicator {0} fun _ ↦ (-1 : ℂ) := by rfl

/-- For `0 < d`, `originSpikeNeg d` lies in $L^1 \cap L^2$ with `𝓕 (originSpikeNeg d) = 0`, yet is
**not** positive semi-definite, showing that continuity cannot be omitted. -/
theorem not_isPosSemidefFun_originSpikeNeg {d : ℕ} (hd : 0 < d) :
    Integrable (originSpikeNeg d) volume ∧ MemLp (originSpikeNeg d) 2 volume ∧
      𝓕 (originSpikeNeg d) = 0 ∧ ¬ IsPosSemidefFun (originSpikeNeg d) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hae0 : originSpikeNeg d =ᵐ[volume] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))]
      with x hx
    exact Set.indicator_of_notMem hx _
  have hint : Integrable (originSpikeNeg d) volume := (integrable_zero _ _ _).congr hae0.symm
  have hmemLp : MemLp (originSpikeNeg d) 2 volume :=
    (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume).ae_eq hae0.symm
  have hfourier : 𝓕 (originSpikeNeg d) = 0 := by
    ext ξ; rw [Real.fourier_eq, Pi.zero_apply]
    refine (integral_congr_ae (hae0.mono fun x hx ↦ ?_)).trans
      (integral_zero (EuclideanSpace ℝ (Fin d)) ℂ)
    rw [hx, Pi.zero_apply, smul_zero]
  refine ⟨hint, hmemLp, hfourier, fun hpsd ↦ ?_⟩
  have h0 := hpsd.zero_re_nonneg
  rw [show originSpikeNeg d 0 = -1 from Set.indicator_of_mem (Set.mem_singleton 0) _] at h0
  norm_num at h0

end BenchmarkWitnesses

end Papers.arxiv_2409_08734
