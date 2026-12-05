module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Achievable Rate
   Optimization for Large Stacked Intelligent Metasurfaces Based on Statistical CSI",
   arXiv:2405.18920 (v1), https://arxiv.org/abs/2405.18920v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18920.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Three-Dimensional Isotropic Sinc Spatial Correlation and Proper Complex Gaussian Channels

This module formalizes Equation (4) (`\label{corC}`, `LargeSIMRateDouble.tex:148-153`) and the
proper complex Gaussian fading channel model $\mathbf{h}_{k,\mathrm{NLoS}} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{R})$ (`LargeSIMRateDouble.tex:146-152`) on canonical
`PaperLib` and `TauCeti` carriers:

1. **Three-dimensional normalized sinc kernel matrices and sphere integral representation**:
   - `sinc3DMatrix` and `sinc3DMatrixC` with entries
     $\mathrm{sinc}(c \|\mathbf{u}_i - \mathbf{u}_j\|) =
     \frac{\sin(\pi c \|\mathbf{u}_i - \mathbf{u}_j\|)}{\pi c \|\mathbf{u}_i - \mathbf{u}_j\|}$.
   - Spectral representation `normalizedSinc_norm_eq_integral_uniformSphereMeasure` expressing
     $\mathrm{sinc}(c \|\mathbf{v}\|)$ as the integral of
     $\exp(j \pi c \langle \mathbf{v}, \mathbf{y} \rangle)$ against the uniform probability
     measure on the unit sphere $S^2 \subset \mathbb{R}^3$.
   - Quadratic form identity `dotProduct_mulVec_sinc3DMatrixC` and unconditional positive
     semidefiniteness `posSemidef_sinc3DMatrixC` and `posSemidef_sinc3DMatrix`.
2. **SIM spatial correlation matrix $\mathbf{R}_{\mathrm{SIM}}$ (Eq. (4))**:
   - `simCorrelationMatrix` and `simCorrelationMatrixC` built on `metaAtomPosition` from
     `SystemModel.lean` with $c = 2 / \lambda$, together with symmetry, Hermiticity, trace,
     and unconditional positive semidefiniteness.
   - Half-wavelength decorrelation along rows
     (`simCorrelationMatrix_half_wavelength_same_row`) and columns
     (`simCorrelationMatrix_half_wavelength_same_col`), and strictly positive off-diagonal
     correlation under quarter-wavelength spacing
     (`simCorrelationMatrix_quarter_wavelength_offdiag_ne_zero`).
3. **Proper complex Gaussian channel law**:
   - Moment and integrability identities (`integrable_eval_of_hasLaw_properComplexGaussian`,
     `integral_eval_of_hasLaw_properComplexGaussian`,
     `integrable_mul_conj_of_hasLaw_properComplexGaussian`,
     `integral_mul_conj_of_hasLaw_properComplexGaussian`) for
     $\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$ via
     `TauCeti.Probability.properComplexGaussianMeasure`.
   - Exact affine law `hasLaw_ricianChannel_properComplexGaussian` showing that the correlated
     Rician channel $\mathbf{h}_k$ (Eq. (3)) is distributed as
     $\mathcal{CN}(\sqrt{\beta_k \kappa_k / (1 + \kappa_k)} \mathbf{h}_{k,\mathrm{LoS}},
     (\beta_k / (1 + \kappa_k)) \mathbf{R})$.

## Main declarations

- `Papers.arxiv_2405_18920.sinc3DMatrix`
- `Papers.arxiv_2405_18920.sinc3DMatrixC`
- `Papers.arxiv_2405_18920.normalizedSinc_norm_eq_integral_uniformSphereMeasure`
- `Papers.arxiv_2405_18920.dotProduct_mulVec_sinc3DMatrixC`
- `Papers.arxiv_2405_18920.posSemidef_sinc3DMatrixC`
- `Papers.arxiv_2405_18920.posSemidef_sinc3DMatrix`
- `Papers.arxiv_2405_18920.simCorrelationMatrix`
- `Papers.arxiv_2405_18920.simCorrelationMatrixC`
- `Papers.arxiv_2405_18920.posSemidef_simCorrelationMatrixC`
- `Papers.arxiv_2405_18920.posSemidef_simCorrelationMatrix`
- `Papers.arxiv_2405_18920.simCorrelationMatrix_half_wavelength_same_row`
- `Papers.arxiv_2405_18920.simCorrelationMatrix_half_wavelength_same_col`
- `Papers.arxiv_2405_18920.simCorrelationMatrix_quarter_wavelength_offdiag_ne_zero`
- `Papers.arxiv_2405_18920.integral_eval_of_hasLaw_properComplexGaussian`
- `Papers.arxiv_2405_18920.integral_mul_conj_of_hasLaw_properComplexGaussian`
- `Papers.arxiv_2405_18920.hasLaw_ricianChannel_properComplexGaussian`

## Source correspondence

- `LargeSIMRateDouble.tex:146-148` — Eq. (3) and
  $\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$
- `LargeSIMRateDouble.tex:149-153` — Eq. (4), 3D sinc spatial correlation
  matrix $[\mathbf{R}_{\mathrm{SIM}}]_{\tilde{n},n} =
  \mathrm{sinc}(2 \|\mathbf{u}_n - \mathbf{u}_{\tilde{n}}\| / \lambda)$

## Formalization Notes

None.
-/

@[expose] public section

namespace Real

/-- Normalized sinc function $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$
with $\mathrm{sinc}(0) = 1$. -/
noncomputable def normalizedSinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

@[simp]
theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by
  simp [normalizedSinc]

theorem normalizedSinc_neg (x : ℝ) : normalizedSinc (-x) = normalizedSinc x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [normalizedSinc, hx, mul_neg, Real.sin_neg, neg_div_neg_eq]

theorem normalizedSinc_int (k : ℤ) : normalizedSinc (k : ℝ) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    simp only [normalizedSinc, hkr, ↓reduceIte, hk]
    rw [mul_comm, Real.sin_int_mul_pi, zero_div]

theorem normalizedSinc_pos {x : ℝ} (hx : |x| < 1) : 0 < normalizedSinc x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · suffices h : ∀ y : ℝ, 0 < y → y < 1 → 0 < normalizedSinc y by
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · rw [← normalizedSinc_neg]
        exact h (-x) (neg_pos.mpr hneg) (by simpa [abs_of_neg hneg] using hx)
      · exact h x hpos (by simpa [abs_of_pos hpos] using hx)
    intro y hy0 hy1
    simp only [normalizedSinc, hy0.ne', ↓reduceIte]
    have hpy0 : 0 < Real.pi * y := mul_pos Real.pi_pos hy0
    have hpy1 : Real.pi * y < Real.pi := by nlinarith [Real.pi_pos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpy0 hpy1) hpy0

theorem normalizedSinc_lt_one {x : ℝ} (hx : x ≠ 0) : normalizedSinc x < 1 := by
  suffices h : ∀ y : ℝ, 0 < y → normalizedSinc y < 1 by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [← normalizedSinc_neg]; exact h (-x) (neg_pos.mpr hneg)
    · exact h x hpos
  intro y hy
  simp only [normalizedSinc, hy.ne', ↓reduceIte]
  have hpy : 0 < Real.pi * y := mul_pos Real.pi_pos hy
  exact (div_lt_one hpy).mpr (Real.sin_lt hpy)

theorem normalizedSinc_eq_integral_exp (x : ℝ) :
    (normalizedSinc x : ℂ) =
      (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
        Complex.exp (Complex.I * Real.pi * (x : ℂ) * (t : ℂ)) := by
  by_cases hx : x = 0
  · simp [hx]
    norm_num
  · simp only [normalizedSinc, hx, ↓reduceIte]
    set a : ℂ := Complex.I * Real.pi * (x : ℂ)
    have ha : a ≠ 0 := by
      simp [a, Complex.I_ne_zero, Real.pi_ne_zero, hx]
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (a * (s : ℂ)) / a)
          (Complex.exp (a * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ a * (s : ℂ)) a t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
      have h2 := h1.cexp.div_const a
      simpa [mul_div_cancel_right₀ _ ha] using h2
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)))
        MeasureTheory.volume (-1 : ℝ) 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_pos : Complex.exp (a * (1 : ℂ)) =
        Complex.cos ((Real.pi * x : ℝ) : ℂ) +
          Complex.sin ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.exp_mul_I]
      congr 1
      simp only [a, Complex.ofReal_mul]
      ring
    have hexp_neg : Complex.exp (a * (-1 : ℂ)) =
        Complex.cos ((Real.pi * x : ℝ) : ℂ) -
          Complex.sin ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
      have hneg : a * (-1 : ℂ) = -(((Real.pi * x : ℝ) : ℂ) * Complex.I) := by
        simp only [a, Complex.ofReal_mul]
        ring
      rw [hneg, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    have hnum : Complex.exp (a * (1 : ℂ)) / a - Complex.exp (a * (-1 : ℂ)) / a =
        (2 * Complex.sin ((Real.pi * x : ℝ) : ℂ) * Complex.I) / a := by
      rw [← sub_div, hexp_pos, hexp_neg]
      ring
    simp only [Complex.ofReal_one, Complex.ofReal_neg]
    rw [hnum, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul]
    have hpi : ((Real.pi : ℂ) * (x : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, hx]
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    simp only [a]
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hx]

end Real

namespace Papers.arxiv_2405_18920

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### 1. 3D Normalized Sinc Matrix and Sphere Integral Representation -/

/-- Real 3D isotropic normalized sinc Gram matrix with entries
$\mathrm{sinc}(c \|\mathbf{u}_i - \mathbf{u}_j\|) = \mathrm{Real.normalizedSinc}(c \|\mathbf{u}_i
- \mathbf{u}_j\|)$ for node positions `u : ι → EuclideanSpace ℝ (Fin 3)` and bandwidth parameter
`c : ℝ`. -/
noncomputable def sinc3DMatrix {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ Real.normalizedSinc (c * ‖u i - u j‖)

/-- Definitional unfolding of `sinc3DMatrix`. -/
theorem sinc3DMatrix_def {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    sinc3DMatrix u c = Matrix.of fun i j ↦ Real.normalizedSinc (c * ‖u i - u j‖) := rfl

/-- Entrywise evaluation of `sinc3DMatrix`. -/
@[simp]
theorem sinc3DMatrix_apply {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (i j : ι) :
    sinc3DMatrix u c i j = Real.normalizedSinc (c * ‖u i - u j‖) := rfl

/-- Complex lift of `sinc3DMatrix u c` into `Matrix ι ι ℂ`. -/
noncomputable def sinc3DMatrixC {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) : Matrix ι ι ℂ :=
  (sinc3DMatrix u c).map Complex.ofReal

/-- Definitional unfolding of `sinc3DMatrixC`. -/
theorem sinc3DMatrixC_def {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    sinc3DMatrixC u c = (sinc3DMatrix u c).map Complex.ofReal := rfl

/-- Entrywise evaluation of `sinc3DMatrixC`. -/
@[simp]
theorem sinc3DMatrixC_apply {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (i j : ι) :
    sinc3DMatrixC u c i j = (Real.normalizedSinc (c * ‖u i - u j‖) : ℂ) := rfl

/-- `sinc3DMatrix u c` is symmetric for any 3D node positions `u` and parameter `c`. -/
theorem isSymm_sinc3DMatrix {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (sinc3DMatrix u c).IsSymm := by
  ext i j
  simp [norm_sub_rev]

/-- `sinc3DMatrix u c` is Hermitian for any 3D node positions `u` and parameter `c`. -/
theorem isHermitian_sinc3DMatrix {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (sinc3DMatrix u c).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_sinc3DMatrix u c)

/-- `sinc3DMatrixC u c` is Hermitian for any 3D node positions `u` and parameter `c`. -/
theorem isHermitian_sinc3DMatrixC {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (sinc3DMatrixC u c).IsHermitian := by
  ext i j
  simp [norm_sub_rev]

/-- Every diagonal entry of `sinc3DMatrix u c` equals `1`. -/
theorem sinc3DMatrix_diag {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (i : ι) :
    sinc3DMatrix u c i i = 1 := by
  simp

/-- Every diagonal entry of `sinc3DMatrixC u c` equals `1`. -/
theorem sinc3DMatrixC_diag {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (i : ι) :
    sinc3DMatrixC u c i i = 1 := by
  simp

/-- Three-dimensional isotropic spectral representation of the normalized sinc kernel:
$$\mathrm{sinc}(c \|\mathbf{v}\|) = \int_{S^2} e^{j \pi c \langle \mathbf{v}, \mathbf{y}
\rangle} \, d\sigma(\mathbf{y}),$$
where $\sigma$ is the uniform probability measure on the unit sphere $S^2 \subset \mathbb{R}^3$.
The proof pushes forward `uniformSphereMeasure` along $\mathbf{y} \mapsto \langle \mathbf{v},
\mathbf{y} \rangle$, identifies the projected law via `map_inner_uniformSphereMeasure` and
`betaMeasure_one_one = uniformMeasure 0 1`, and transforms the resulting uniform integral to
`Real.normalizedSinc_eq_integral_exp`. -/
theorem normalizedSinc_norm_eq_integral_uniformSphereMeasure
    (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (Real.normalizedSinc (c * ‖v‖) : ℂ) =
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (Complex.I * Real.pi * c * (⟪v, (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let μ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let g : Metric.sphere (0 : E) 1 → ℝ := fun y ↦ ⟪v, (y : E)⟫_ℝ
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * Real.pi * c * (s : ℂ))
  have hg_cont : Continuous g := continuous_const.inner continuous_subtype_val
  have hf_cont : Continuous f := by fun_prop
  have hd : 2 ≤ Module.finrank ℝ E := by
    simp [E]
  have hshape : ((Module.finrank ℝ E : ℝ) - 1) / 2 = 1 := by
    simp [E]
    norm_num
  have hmap : μ.map g =
      (TauCeti.Probability.uniformMeasure 0 1).map (fun x ↦ ‖v‖ * (-1 + 2 * x)) := by
    have hinner := TauCeti.Probability.map_inner_uniformSphereMeasure hd v
    rw [hshape, TauCeti.Probability.betaMeasure_one_one] at hinner
    exact hinner
  have h1 : (∫ y : Metric.sphere (0 : E) 1, f (g y) ∂μ) = ∫ s, f s ∂(μ.map g) :=
    (integral_map hg_cont.measurable.aemeasurable hf_cont.aestronglyMeasurable).symm
  have h2 : ∫ s, f s ∂(μ.map g) =
      ∫ x, f (‖v‖ * (-1 + 2 * x)) ∂TauCeti.Probability.uniformMeasure 0 1 := by
    rw [hmap]
    exact integral_map (by fun_prop) hf_cont.aestronglyMeasurable
  have h3 : ∫ x, f (‖v‖ * (-1 + 2 * x)) ∂TauCeti.Probability.uniformMeasure 0 1 =
      ∫ x in (0 : ℝ)..1, f (‖v‖ * (-1 + 2 * x)) := by
    rw [TauCeti.Probability.integral_uniformMeasure (zero_le_one : (0 : ℝ) ≤ 1)]
    simp
  have hcomp :
      (fun x : ℝ ↦ f (‖v‖ * (-1 + 2 * x))) =
        fun x : ℝ ↦ Complex.exp (Complex.I * Real.pi * ((c * ‖v‖ : ℝ) : ℂ) *
          ((2 * x + (-1) : ℝ) : ℂ)) := by
    ext x
    simp only [f]
    congr 1
    push_cast
    ring
  have h4 : ∫ x in (0 : ℝ)..1, f (‖v‖ * (-1 + 2 * x)) =
      (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
        Complex.exp (Complex.I * Real.pi * ((c * ‖v‖ : ℝ) : ℂ) * (t : ℂ)) := by
    rw [hcomp]
    have hsub := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ ↦ Complex.exp (Complex.I * Real.pi * ((c * ‖v‖ : ℝ) : ℂ) * (t : ℂ)))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (2 : ℝ)) two_ne_zero (-1 : ℝ)
    norm_num only at hsub
    rw [hsub, Complex.real_smul]
    norm_num
  symm
  change (∫ y : Metric.sphere (0 : E) 1, f (g y) ∂μ) = (Real.normalizedSinc (c * ‖v‖) : ℂ)
  rw [h1, h2, h3, h4, ← Real.normalizedSinc_eq_integral_exp (c * ‖v‖)]

/-- Spectral sphere integral representation for the complex quadratic form of `sinc3DMatrixC`:
$$\mathbf{v}^{\mathsf{H}} \mathbf{R} \mathbf{v} = \int_{S^2} \left\| \sum_i \overline{v_i}
  e^{j \pi c \langle \mathbf{u}_i, \mathbf{y} \rangle} \right\|^2 d\sigma(\mathbf{y}).$$ -/
theorem dotProduct_mulVec_sinc3DMatrixC {ι : Type*} [Fintype ι]
    (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (v : ι → ℂ) :
    star v ⬝ᵥ (sinc3DMatrixC u c *ᵥ v) =
      ((∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖∑ i : ι, star (v i) *
          Complex.exp (Complex.I * Real.pi * c *
            (⟪u i, (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ))‖ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let μ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let φ : ι → Metric.sphere (0 : E) 1 → ℂ := fun i y ↦
    star (v i) * Complex.exp (Complex.I * Real.pi * c * (⟪u i, (y : E)⟫_ℝ : ℂ))
  let ψ : ι → ι → Metric.sphere (0 : E) 1 → ℂ := fun i j y ↦
    star (v i) * v j *
      Complex.exp (Complex.I * Real.pi * c * (⟪u i - u j, (y : E)⟫_ℝ : ℂ))
  have hterm : ∀ i j : ι, ∀ y : Metric.sphere (0 : E) 1, φ i y * star (φ j y) = ψ i j y := by
    intro i j y
    have hconj_exp :
        star (Complex.exp (Complex.I * Real.pi * c * (⟪u j, (y : E)⟫_ℝ : ℂ))) =
          Complex.exp (-Complex.I * Real.pi * c * (⟪u j, (y : E)⟫_ℝ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [map_mul]
    simp only [φ, ψ, star_mul, star_star, hconj_exp]
    calc
      star (v i) * Complex.exp (Complex.I * Real.pi * c * (⟪u i, (y : E)⟫_ℝ : ℂ)) *
          (Complex.exp (-Complex.I * Real.pi * c * (⟪u j, (y : E)⟫_ℝ : ℂ)) * v j)
          = star (v i) * v j *
              (Complex.exp (Complex.I * Real.pi * c * (⟪u i, (y : E)⟫_ℝ : ℂ)) *
                Complex.exp (-Complex.I * Real.pi * c * (⟪u j, (y : E)⟫_ℝ : ℂ))) := by ring
      _ = star (v i) * v j *
            Complex.exp (Complex.I * Real.pi * c * (⟪u i - u j, (y : E)⟫_ℝ : ℂ)) := by
            rw [← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
            congr 2
            ring
  have hnormSq : ∀ y : Metric.sphere (0 : E) 1,
      ((‖∑ i : ι, φ i y‖ ^ 2 : ℝ) : ℂ) = ∑ i : ι, ∑ j : ι, ψ i j y := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact hterm i j y
  have hint_inner : ∀ i j : ι, Integrable (ψ i j) μ := by
    intro i j
    have hcont : Continuous (ψ i j) := by
      refine Continuous.mul continuous_const ?_
      refine Complex.continuous_exp.comp ?_
      refine Continuous.mul continuous_const ?_
      exact Complex.continuous_ofReal.comp (continuous_const.inner continuous_subtype_val)
    refine Integrable.of_bound hcont.aestronglyMeasurable ‖star (v i) * v j‖ ?_
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hexp_norm :
        ‖Complex.exp (Complex.I * Real.pi * c * (⟪u i - u j, (y : E)⟫_ℝ : ℂ))‖ = 1 := by
      have harg : Complex.I * Real.pi * c * (⟪u i - u j, (y : E)⟫_ℝ : ℂ) =
          ((Real.pi * c * ⟪u i - u j, (y : E)⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp only [ψ, norm_mul, hexp_norm, mul_one, le_refl]
  have hint_outer : ∀ i : ι, Integrable (fun y ↦ ∑ j : ι, ψ i j y) μ :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦ hint_inner i j
  change star v ⬝ᵥ (sinc3DMatrixC u c *ᵥ v) =
    ((∫ y : Metric.sphere (0 : E) 1, ‖∑ i : ι, φ i y‖ ^ 2 ∂μ : ℝ) : ℂ)
  rw [← integral_complex_ofReal]
  simp_rw [hnormSq]
  rw [integral_finsetSum _ fun i _ ↦ hint_outer i]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint_inner _ j]
  have hid : ∀ i j : ι, (∫ y : Metric.sphere (0 : E) 1, ψ i j y ∂μ) =
      star (v i) * (sinc3DMatrixC u c i j * v j) := by
    intro i j
    calc
      ∫ y : Metric.sphere (0 : E) 1, ψ i j y ∂μ
          = (star (v i) * v j) *
              ∫ y : Metric.sphere (0 : E) 1,
                Complex.exp (Complex.I * Real.pi * c * (⟪u i - u j, (y : E)⟫_ℝ : ℂ)) ∂μ :=
            integral_const_mul _ _
      _ = (star (v i) * v j) * (Real.normalizedSinc (c * ‖u i - u j‖) : ℂ) := by
            rw [← normalizedSinc_norm_eq_integral_uniformSphereMeasure (u i - u j) c]
      _ = star (v i) * (sinc3DMatrixC u c i j * v j) := by
            simp only [sinc3DMatrixC_apply]
            ring
  simp_rw [hid]
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

private lemma finsupp_sum_sinc3DMatrixC_eq {ι : Type*}
    (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (x : ι →₀ ℂ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * sinc3DMatrixC u c i j * xj) =
      star (fun i : x.support ↦ x i.1) ⬝ᵥ
        (sinc3DMatrixC (fun i : x.support ↦ u i.1) c *ᵥ (fun i : x.support ↦ x i.1)) := by
  simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_coe_sort x.support]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort x.support]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sinc3DMatrixC_apply, mul_assoc]

private lemma finsupp_sum_sinc3DMatrix_eq {ι : Type*}
    (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (x : ι →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * sinc3DMatrix u c i j * xj) =
      star (fun i : x.support ↦ x i.1) ⬝ᵥ
        (sinc3DMatrix (fun i : x.support ↦ u i.1) c *ᵥ (fun i : x.support ↦ x i.1)) := by
  simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_coe_sort x.support]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort x.support]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sinc3DMatrix_apply, mul_assoc]

/-- Unconditional positive semidefiniteness of `sinc3DMatrixC u c` for arbitrary 3D node
configurations `u : ι → EuclideanSpace ℝ (Fin 3)` and bandwidth parameter `c : ℝ`. -/
theorem posSemidef_sinc3DMatrixC {ι : Type*}
    (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (sinc3DMatrixC u c).PosSemidef := by
  refine ⟨isHermitian_sinc3DMatrixC u c, fun x ↦ ?_⟩
  rw [finsupp_sum_sinc3DMatrixC_eq, dotProduct_mulVec_sinc3DMatrixC]
  exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Unconditional positive semidefiniteness of `sinc3DMatrix u c` for arbitrary 3D node
configurations `u : ι → EuclideanSpace ℝ (Fin 3)` and bandwidth parameter `c : ℝ`. -/
theorem posSemidef_sinc3DMatrix {ι : Type*}
    (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (sinc3DMatrix u c).PosSemidef := by
  refine ⟨isHermitian_sinc3DMatrix u c, fun x ↦ ?_⟩
  rw [finsupp_sum_sinc3DMatrix_eq]
  let vC : x.support → ℂ := fun i ↦ (x i.1 : ℂ)
  have hLHS :
      ((star (fun i : x.support ↦ x i.1) ⬝ᵥ
          (sinc3DMatrix (fun i : x.support ↦ u i.1) c *ᵥ
            (fun i : x.support ↦ x i.1)) : ℝ) : ℂ) =
        star vC ⬝ᵥ (sinc3DMatrixC (fun i : x.support ↦ u i.1) c *ᵥ vC) := by
    simp [vC, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hnonnegC :
      0 ≤ star vC ⬝ᵥ (sinc3DMatrixC (fun i : x.support ↦ u i.1) c *ᵥ vC) := by
    rw [dotProduct_mulVec_sinc3DMatrixC]
    exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [← hLHS] at hnonnegC
  exact Complex.zero_le_real.mp hnonnegC

/-! ### 2. SIM Spatial Correlation Matrix (Eq. (4)) -/

/-- Real SIM spatial correlation matrix $\mathbf{R}_{\mathrm{SIM}} \in \mathbb{R}^{N \times N}$
from Eq. (4) (`LargeSIMRateDouble.tex:150`):
$$[\mathbf{R}_{\mathrm{SIM}}]_{\tilde{n},n} =
  \mathrm{sinc}\!\left(\frac{2 \|\mathbf{u}_n - \mathbf{u}_{\tilde{n}}\|}{\lambda}\right).$$ -/
noncomputable def simCorrelationMatrix (N N_x : ℕ) (d_H d_V lam : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  sinc3DMatrix (metaAtomPosition N_x d_H d_V) (2 / lam)

/-- Definitional unfolding of `simCorrelationMatrix`. -/
theorem simCorrelationMatrix_def (N N_x : ℕ) (d_H d_V lam : ℝ) :
    simCorrelationMatrix N N_x d_H d_V lam =
      sinc3DMatrix (metaAtomPosition N_x d_H d_V) (2 / lam) := rfl

/-- Entrywise formula Eq. (4) for `simCorrelationMatrix`. -/
@[simp]
theorem simCorrelationMatrix_apply (N N_x : ℕ) (d_H d_V lam : ℝ)
    (n_tilde n : Fin N) :
    simCorrelationMatrix N N_x d_H d_V lam n_tilde n =
      Real.normalizedSinc
        (2 * ‖metaAtomPosition N_x d_H d_V n -
          metaAtomPosition N_x d_H d_V n_tilde‖ / lam) := by
  simp only [simCorrelationMatrix, sinc3DMatrix_apply]
  rw [norm_sub_rev, div_mul_eq_mul_div]

/-- Every diagonal entry of `simCorrelationMatrix` equals `1`. -/
theorem simCorrelationMatrix_apply_self (N N_x : ℕ) (d_H d_V lam : ℝ) (n : Fin N) :
    simCorrelationMatrix N N_x d_H d_V lam n n = 1 := by
  simp

/-- Symmetry of `simCorrelationMatrix`: $\mathbf{R}_{\mathrm{SIM}}^{\mathsf{T}} =
\mathbf{R}_{\mathrm{SIM}}$. -/
@[simp]
theorem simCorrelationMatrix_transpose (N N_x : ℕ) (d_H d_V lam : ℝ) :
    (simCorrelationMatrix N N_x d_H d_V lam)ᵀ =
      simCorrelationMatrix N N_x d_H d_V lam :=
  (isSymm_sinc3DMatrix (metaAtomPosition N_x d_H d_V) (2 / lam)).eq

/-- Complex SIM spatial correlation matrix $\mathbf{R}_{\mathrm{SIM}} \in \mathbb{C}^{N \times N}$
from Eq. (4) (`LargeSIMRateDouble.tex:150`). -/
noncomputable def simCorrelationMatrixC (N N_x : ℕ) (d_H d_V lam : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (simCorrelationMatrix N N_x d_H d_V lam).map Complex.ofReal

/-- Definitional unfolding of `simCorrelationMatrixC`. -/
theorem simCorrelationMatrixC_def (N N_x : ℕ) (d_H d_V lam : ℝ) :
    simCorrelationMatrixC N N_x d_H d_V lam =
      (simCorrelationMatrix N N_x d_H d_V lam).map Complex.ofReal := rfl

/-- `simCorrelationMatrixC` equals `sinc3DMatrixC` on `metaAtomPosition`. -/
theorem simCorrelationMatrixC_eq_sinc3DMatrixC (N N_x : ℕ) (d_H d_V lam : ℝ) :
    simCorrelationMatrixC N N_x d_H d_V lam =
      sinc3DMatrixC (metaAtomPosition N_x d_H d_V) (2 / lam) := rfl

/-- Entrywise evaluation of `simCorrelationMatrixC`. -/
@[simp]
theorem simCorrelationMatrixC_apply (N N_x : ℕ) (d_H d_V lam : ℝ)
    (n_tilde n : Fin N) :
    simCorrelationMatrixC N N_x d_H d_V lam n_tilde n =
      (simCorrelationMatrix N N_x d_H d_V lam n_tilde n : ℂ) := rfl

/-- Transpose symmetry of `simCorrelationMatrixC`:
$\mathbf{R}_{\mathrm{SIM}}^{\mathsf{T}} = \mathbf{R}_{\mathrm{SIM}}$. -/
@[simp]
theorem simCorrelationMatrixC_transpose (N N_x : ℕ) (d_H d_V lam : ℝ) :
    (simCorrelationMatrixC N N_x d_H d_V lam)ᵀ =
      simCorrelationMatrixC N N_x d_H d_V lam := by
  ext i j
  simp [norm_sub_rev]

/-- Hermiticity of `simCorrelationMatrixC`: `simCorrelationMatrixC` is Hermitian. -/
theorem isHermitian_simCorrelationMatrixC (N N_x : ℕ) (d_H d_V lam : ℝ) :
    (simCorrelationMatrixC N N_x d_H d_V lam).IsHermitian :=
  isHermitian_sinc3DMatrixC (metaAtomPosition N_x d_H d_V) (2 / lam)

/-- Conjugate-transpose invariance of `simCorrelationMatrixC`:
$\mathbf{R}_{\mathrm{SIM}}^{\mathsf{H}} = \mathbf{R}_{\mathrm{SIM}}$. -/
@[simp]
theorem simCorrelationMatrixC_conjTranspose (N N_x : ℕ) (d_H d_V lam : ℝ) :
    (simCorrelationMatrixC N N_x d_H d_V lam)ᴴ =
      simCorrelationMatrixC N N_x d_H d_V lam :=
  (isHermitian_simCorrelationMatrixC N N_x d_H d_V lam).eq

/-- Unconditional positive semidefiniteness of `simCorrelationMatrixC` for all grid dimensions
`N`, `N_x`, spacings `d_H`, `d_V`, and wavelength `lam`. -/
theorem posSemidef_simCorrelationMatrixC (N N_x : ℕ) (d_H d_V lam : ℝ) :
    (simCorrelationMatrixC N N_x d_H d_V lam).PosSemidef :=
  posSemidef_sinc3DMatrixC (metaAtomPosition N_x d_H d_V) (2 / lam)

/-- Unconditional positive semidefiniteness of `simCorrelationMatrix` for all grid dimensions
`N`, `N_x`, spacings `d_H`, `d_V`, and wavelength `lam`. -/
theorem posSemidef_simCorrelationMatrix (N N_x : ℕ) (d_H d_V lam : ℝ) :
    (simCorrelationMatrix N N_x d_H d_V lam).PosSemidef :=
  posSemidef_sinc3DMatrix (metaAtomPosition N_x d_H d_V) (2 / lam)

/-- Trace of `simCorrelationMatrix`: $\mathrm{tr}(\mathbf{R}_{\mathrm{SIM}}) = N$. -/
theorem trace_simCorrelationMatrix (N N_x : ℕ) (d_H d_V lam : ℝ) :
    Matrix.trace (simCorrelationMatrix N N_x d_H d_V lam) = N := by
  simp [Matrix.trace]

/-- Trace of `simCorrelationMatrixC`: $\mathrm{tr}(\mathbf{R}_{\mathrm{SIM}}) = N$. -/
theorem trace_simCorrelationMatrixC (N N_x : ℕ) (d_H d_V lam : ℝ) :
    Matrix.trace (simCorrelationMatrixC N N_x d_H d_V lam) = N := by
  simp [Matrix.trace]

/-! ### 3. Half-Wavelength Decorrelation and Quarter-Wavelength Correlation -/

private lemma norm_toLp_zero_middle_zero (x : ℝ) :
    ‖WithLp.toLp 2 (![0, x, 0] : Fin 3 → ℝ)‖ = |x| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

private lemma norm_toLp_zero_zero_last (x : ℝ) :
    ‖WithLp.toLp 2 (![0, 0, x] : Fin 3 → ℝ)‖ = |x| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

private lemma normalizedSinc_abs_int_mul_abs_div {k : ℤ} {lam : ℝ} (hlam : lam ≠ 0) :
    Real.normalizedSinc (2 * (|(k : ℝ)| * |lam / 2|) / lam) =
      if k = 0 then 1 else 0 := by
  have h1 : 2 * (|(k : ℝ)| * |lam / 2|) / lam = |(k : ℝ)| * (|lam| / lam) := by
    rw [abs_div, abs_two]
    field_simp
  rw [h1]
  have heven : ∀ s : ℝ, Real.normalizedSinc |s| = Real.normalizedSinc s := fun s ↦ by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, Real.normalizedSinc_neg]
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · rw [abs_of_neg hneg, neg_div, div_self hlam, mul_neg_one, Real.normalizedSinc_neg,
      heven, Real.normalizedSinc_int]
  · rw [abs_of_pos hpos, div_self hlam, mul_one, heven, Real.normalizedSinc_int]

/-- Half-wavelength decorrelation along a row: when two meta-atoms $\tilde{n}, n$ lie in the
same horizontal row ($j(\tilde{n}) = j(n)$) and $d_{\mathrm{H}} = \lambda / 2$ ($\lambda \neq
0$), $[\mathbf{R}_{\mathrm{SIM}}]_{\tilde{n}, n} = \delta_{\tilde{n}, n}$. -/
theorem simCorrelationMatrix_half_wavelength_same_row {N : ℕ} (N_x : ℕ)
    {lam : ℝ} (hlam : lam ≠ 0) (d_V : ℝ) {n_tilde n : Fin N}
    (hrow : metaAtomVertIndex N_x n_tilde = metaAtomVertIndex N_x n) :
    simCorrelationMatrix N N_x (lam / 2) d_V lam n_tilde n =
      if n_tilde = n then 1 else 0 := by
  rw [simCorrelationMatrix_apply]
  have hdiff :
      metaAtomPosition N_x (lam / 2) d_V n - metaAtomPosition N_x (lam / 2) d_V n_tilde =
        WithLp.toLp 2
          (![0, (((metaAtomHorizIndex N_x n : ℤ) -
              (metaAtomHorizIndex N_x n_tilde : ℤ) : ℤ) : ℝ) * (lam / 2), 0] :
            Fin 3 → ℝ) := by
    rw [metaAtomPosition_def, metaAtomPosition_def]
    ext i
    fin_cases i <;> simp [hrow]
    ring
  rw [hdiff, norm_toLp_zero_middle_zero, abs_mul,
    normalizedSinc_abs_int_mul_abs_div hlam]
  have hiff :
      ((metaAtomHorizIndex N_x n : ℤ) - (metaAtomHorizIndex N_x n_tilde : ℤ) = 0) ↔
        n_tilde = n := by
    constructor
    · intro h
      have hi : metaAtomHorizIndex N_x n = metaAtomHorizIndex N_x n_tilde := by omega
      apply Fin.ext
      rw [← metaAtomVertIndex_mul_add_horizIndex N_x n_tilde,
        ← metaAtomVertIndex_mul_add_horizIndex N_x n, hrow, hi]
    · intro h
      subst h
      simp
  by_cases h : n_tilde = n
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- Half-wavelength decorrelation along a column: when two meta-atoms $\tilde{n}, n$ lie in the
same vertical column ($i(\tilde{n}) = i(n)$) and $d_{\mathrm{V}} = \lambda / 2$ ($\lambda \neq
0$), $[\mathbf{R}_{\mathrm{SIM}}]_{\tilde{n}, n} = \delta_{\tilde{n}, n}$. -/
theorem simCorrelationMatrix_half_wavelength_same_col {N : ℕ} (N_x : ℕ)
    (d_H : ℝ) {lam : ℝ} (hlam : lam ≠ 0) {n_tilde n : Fin N}
    (hcol : metaAtomHorizIndex N_x n_tilde = metaAtomHorizIndex N_x n) :
    simCorrelationMatrix N N_x d_H (lam / 2) lam n_tilde n =
      if n_tilde = n then 1 else 0 := by
  rw [simCorrelationMatrix_apply]
  have hdiff :
      metaAtomPosition N_x d_H (lam / 2) n - metaAtomPosition N_x d_H (lam / 2) n_tilde =
        WithLp.toLp 2
          (![0, 0, (((metaAtomVertIndex N_x n : ℤ) -
              (metaAtomVertIndex N_x n_tilde : ℤ) : ℤ) : ℝ) * (lam / 2)] :
            Fin 3 → ℝ) := by
    rw [metaAtomPosition_def, metaAtomPosition_def]
    ext i
    fin_cases i <;> simp [hcol]
    ring
  rw [hdiff, norm_toLp_zero_zero_last, abs_mul,
    normalizedSinc_abs_int_mul_abs_div hlam]
  have hiff :
      ((metaAtomVertIndex N_x n : ℤ) - (metaAtomVertIndex N_x n_tilde : ℤ) = 0) ↔
        n_tilde = n := by
    constructor
    · intro h
      have hj : metaAtomVertIndex N_x n = metaAtomVertIndex N_x n_tilde := by omega
      apply Fin.ext
      rw [← metaAtomVertIndex_mul_add_horizIndex N_x n_tilde,
        ← metaAtomVertIndex_mul_add_horizIndex N_x n, hj, hcol]
    · intro h
      subst h
      simp
  by_cases h : n_tilde = n
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- Under quarter-wavelength spacing ($N = 4$, $N_x = 2$, $d_{\mathrm{H}} = d_{\mathrm{V}} =
1/4$, $\lambda = 1$), adjacent meta-atoms $0$ and $1$ exhibit strictly positive, non-trivial
spatial correlation $0 < [\mathbf{R}_{\mathrm{SIM}}]_{0,1} < 1$. -/
theorem simCorrelationMatrix_quarter_wavelength_offdiag_ne_zero :
    0 < simCorrelationMatrix 4 2 (1 / 4) (1 / 4) 1 0 1 ∧
      simCorrelationMatrix 4 2 (1 / 4) (1 / 4) 1 0 1 < 1 := by
  have hdiff :
      metaAtomPosition 2 (1 / 4 : ℝ) (1 / 4 : ℝ) (1 : Fin 4) -
          metaAtomPosition 2 (1 / 4 : ℝ) (1 / 4 : ℝ) (0 : Fin 4) =
        WithLp.toLp 2 (![0, 1 / 4, 0] : Fin 3 → ℝ) := by
    have h1h : metaAtomHorizIndex 2 (1 : Fin 4) = 1 := rfl
    have h0h : metaAtomHorizIndex 2 (0 : Fin 4) = 0 := rfl
    have h1v : metaAtomVertIndex 2 (1 : Fin 4) = 0 := rfl
    have h0v : metaAtomVertIndex 2 (0 : Fin 4) = 0 := rfl
    rw [metaAtomPosition_def, metaAtomPosition_def, h1h, h0h, h1v, h0v]
    ext i
    fin_cases i <;> simp
  have hentry :
      simCorrelationMatrix 4 2 (1 / 4) (1 / 4) 1 0 1 = Real.normalizedSinc (1 / 2) := by
    rw [simCorrelationMatrix_apply, hdiff, norm_toLp_zero_middle_zero]
    norm_num
  rw [hentry]
  exact ⟨Real.normalizedSinc_pos (by norm_num), Real.normalizedSinc_lt_one (by norm_num)⟩

/-! ### 4. Proper Complex Gaussian Channel Law -/

/-- Every coordinate of a random vector with a `TauCeti.Probability.properComplexGaussianMeasure`
law is Bochner integrable. -/
theorem integrable_eval_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {Z : Ω → Fin N → ℂ} {m : Fin N → ℂ}
    {R : Matrix (Fin N) (Fin N) ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure m R) μ) (n : Fin N) :
    Integrable (fun ω ↦ Z ω n) μ := by
  have hmem :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m R n 1 (by simp)
  exact hZ.integrable_fun_comp (memLp_one_iff_integrable.mp hmem)

/-- A centered proper complex Gaussian NLoS channel
$\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$ has zero mean in
every coordinate: $\mathbb{E}[h_{k,\mathrm{NLoS}, n}] = 0$. -/
theorem integral_eval_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {h_NLoS : Ω → Fin N → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hZ : HasLaw h_NLoS (TauCeti.Probability.properComplexGaussianMeasure 0 R) μ)
    (n : Fin N) :
    ∫ ω, h_NLoS ω n ∂μ = 0 := by
  have hcomp :
      ∫ ω, h_NLoS ω n ∂μ =
        ∫ z : Fin N → ℂ, z n ∂TauCeti.Probability.properComplexGaussianMeasure 0 R :=
    hZ.integral_comp (by fun_prop : Continuous fun z : Fin N → ℂ ↦ z n).aestronglyMeasurable
  have hint_id :
      Integrable (fun z : Fin N → ℂ ↦ z)
        (TauCeti.Probability.properComplexGaussianMeasure 0 R) :=
    integrable_pi_iff.mpr fun k ↦
      memLp_one_iff_integrable.mp
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R k 1 (by simp))
  rw [hcomp]
  simpa [ContinuousLinearMap.proj_apply] using
    (ContinuousLinearMap.proj n : (Fin N → ℂ) →L[ℝ] ℂ).integral_comp_comm hint_id

/-- Every pairwise product $Z_n \overline{Z_m}$ of coordinates of a proper complex Gaussian
random vector is Bochner integrable. -/
theorem integrable_mul_conj_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {Z : Ω → Fin N → ℂ} {m : Fin N → ℂ}
    {R : Matrix (Fin N) (Fin N) ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure m R) μ)
    (n m_idx : Fin N) :
    Integrable (fun ω ↦ Z ω n * star (Z ω m_idx)) μ := by
  have hn :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m R n 2 (by simp)
  have hm :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m R m_idx 2 (by simp)
  exact hZ.integrable_fun_comp (hn.integrable_mul hm.star)

/-- Second-moment covariance identity for a centered proper complex Gaussian NLoS channel
$\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$ with positive
semidefinite covariance $\mathbf{R}$:
$$\mathbb{E}\!\left[h_{k,\mathrm{NLoS}, n} \overline{h_{k,\mathrm{NLoS}, m}}\right] =
  R_{n,m}.$$ -/
theorem integral_mul_conj_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {h_NLoS : Ω → Fin N → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hZ : HasLaw h_NLoS (TauCeti.Probability.properComplexGaussianMeasure 0 R) μ)
    (hR : R.PosSemidef) (n m : Fin N) :
    ∫ ω, h_NLoS ω n * star (h_NLoS ω m) ∂μ = R n m := by
  have hcomp :
      ∫ ω, h_NLoS ω n * star (h_NLoS ω m) ∂μ =
        ∫ z : Fin N → ℂ, z n * star (z m)
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 R :=
    hZ.integral_comp
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦ z n * star (z m)).aestronglyMeasurable
  rw [hcomp]
  simpa only [Pi.zero_apply, sub_zero] using
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hR n m

/-- Complex affine Gaussian law of the correlated Rician fading channel $\mathbf{h}_k$ (Eq. (3),
`LargeSIMRateDouble.tex:146`): if $\mathbf{h}_{k,\mathrm{NLoS}} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{R})$ with $\mathbf{R} \succeq \mathbf{0}$, $\beta_k \ge 0$,
and $\kappa_k \ge 0$, then
$$\mathbf{h}_k = \sqrt{\beta_k}\left(\sqrt{\frac{\kappa_k}{1+\kappa_k}}
  \mathbf{h}_{k,\mathrm{LoS}} + \sqrt{\frac{1}{1+\kappa_k}} \mathbf{h}_{k,\mathrm{NLoS}}\right)
  \sim \mathcal{CN}\!\left(\sqrt{\beta_k}\sqrt{\frac{\kappa_k}{1+\kappa_k}}
  \mathbf{h}_{k,\mathrm{LoS}}, \;\frac{\beta_k}{1+\kappa_k} \mathbf{R}\right).$$ -/
theorem hasLaw_ricianChannel_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {h_NLoS : Ω → Fin N → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hZ : HasLaw h_NLoS (TauCeti.Probability.properComplexGaussianMeasure 0 R) μ)
    (hR : R.PosSemidef) {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k)
    (h_LoS : Fin N → ℂ) :
    HasLaw (fun ω ↦ ricianChannel β_k κ_k h_LoS (h_NLoS ω))
      (TauCeti.Probability.properComplexGaussianMeasure
        ((((Real.sqrt β_k : ℝ) : ℂ) * ((Real.sqrt (κ_k / (1 + κ_k)) : ℝ) : ℂ)) • h_LoS)
        (((β_k / (1 + κ_k) : ℝ) : ℂ) • R)) μ := by
  let b : ℝ := Real.sqrt β_k * Real.sqrt (1 / (1 + κ_k))
  let L : Matrix (Fin N) (Fin N) ℂ := (b : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let c : Fin N → ℂ :=
    (((Real.sqrt β_k : ℝ) : ℂ) * ((Real.sqrt (κ_k / (1 + κ_k)) : ℝ) : ℂ)) • h_LoS
  have hfun : (fun ω ↦ ricianChannel β_k κ_k h_LoS (h_NLoS ω)) = fun ω ↦ L *ᵥ h_NLoS ω + c := by
    funext ω
    ext n
    simp only [ricianChannel_apply, L, c, b, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hmean : L *ᵥ (0 : Fin N → ℂ) + c = c := by
    simp
  have hb2 : b * b = β_k / (1 + κ_k) := by
    have h1 : 0 ≤ 1 / (1 + κ_k) := div_nonneg zero_le_one (by linarith)
    calc
      b * b = (Real.sqrt β_k * Real.sqrt β_k) *
          (Real.sqrt (1 / (1 + κ_k)) * Real.sqrt (1 / (1 + κ_k))) := by
        dsimp [b]
        ring
      _ = β_k * (1 / (1 + κ_k)) := by
        rw [Real.mul_self_sqrt hβ, Real.mul_self_sqrt h1]
      _ = β_k / (1 + κ_k) := mul_one_div β_k (1 + κ_k)
  have hcov : L * R * Lᴴ = ((β_k / (1 + κ_k) : ℝ) : ℂ) • R := by
    have hLconj : Lᴴ = (b : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      simp [L]
    calc
      L * R * Lᴴ = ((b : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * R *
          ((b : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by rw [hLconj]
      _ = ((b : ℂ) * (b : ℂ)) • R := by
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      _ = (((b * b : ℝ) : ℂ)) • R := by
        rw [← Complex.ofReal_mul]
      _ = ((β_k / (1 + κ_k) : ℝ) : ℂ) • R := by
        rw [hb2]
  have haff := hZ.affine_properComplexGaussianMeasure hR L c
  rw [hmean, hcov] at haff
  rw [hfun]
  exact haff

/-- Specialization of `hasLaw_ricianChannel_properComplexGaussian` to the SIM spatial
correlation matrix $\mathbf{R}_{\mathrm{SIM}}$ (`simCorrelationMatrixC`) using unconditional
positive semidefiniteness `posSemidef_simCorrelationMatrixC`. -/
theorem hasLaw_ricianChannel_simCorrelationMatrixC {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} (N_x : ℕ) (d_H d_V lam : ℝ) {h_NLoS : Ω → Fin N → ℂ}
    (hZ : HasLaw h_NLoS
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (simCorrelationMatrixC N N_x d_H d_V lam)) μ)
    {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ) :
    HasLaw (fun ω ↦ ricianChannel β_k κ_k h_LoS (h_NLoS ω))
      (TauCeti.Probability.properComplexGaussianMeasure
        ((((Real.sqrt β_k : ℝ) : ℂ) * ((Real.sqrt (κ_k / (1 + κ_k)) : ℝ) : ℂ)) • h_LoS)
        (((β_k / (1 + κ_k) : ℝ) : ℂ) • simCorrelationMatrixC N N_x d_H d_V lam)) μ :=
  hasLaw_ricianChannel_properComplexGaussian hZ
    (posSemidef_simCorrelationMatrixC N N_x d_H d_V lam) hβ hκ h_LoS

/-- Canonical probability-space realization of the spatially correlated NLoS channel
$\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{\mathrm{SIM}})$
as the identity random vector on $(\mathbb{C}^N, \mathcal{CN}(\mathbf{0},
\mathbf{R}_{\mathrm{SIM}}))$. -/
theorem hasLaw_canonicalNLoS_simCorrelationMatrixC (N N_x : ℕ) (d_H d_V lam : ℝ) :
    HasLaw (id : (Fin N → ℂ) → Fin N → ℂ)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (simCorrelationMatrixC N N_x d_H d_V lam))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (simCorrelationMatrixC N N_x d_H d_V lam)) :=
  HasLaw.id

end Papers.arxiv_2405_18920
