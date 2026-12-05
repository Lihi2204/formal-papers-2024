module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Alberto Reyes Peña, Olimpio Hiroshi
   Miyagaki, Rodrigo da Silva Rodrigues, "Nonexistence results for a degenerate Goursat type
   Problem", arXiv:2411.03970 (v1), https://arxiv.org/abs/2411.03970. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.GellerstedtPohozaev
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Green.Orientation

/-!
# Core Definitions and Characteristic Curves for `arXiv:2411.03970v1`

Formalizes the weighted Sobolev exponents and norms, `D`-starlike boundary geometry,
characteristic curve equation, and characteristic vertices/arcs `AC, BC, AC', BC', AC'', BC''` for
the degenerate Goursat/Tricomi-type problems in `arXiv:2411.03970v1`.

## Main declarations

* `Papers.arxiv_2411_03970.criticalExponent`, `Papers.arxiv_2411_03970.criticalPower`:
  weighted critical exponent `2*(m₁, m₂)` and nonlinearity threshold `2*(m₁, m₂) - 1`.
* `Papers.arxiv_2411_03970.weightedGrad`, `Papers.arxiv_2411_03970.weightedGradL2NormSq`,
  `Papers.arxiv_2411_03970.weightedSobolevNormSq`,
  `Papers.arxiv_2411_03970.weightedSobolevNorm`:
  weighted gradient `∇_{m₁, m₂} u` and `H¹_{m₁, m₂}(Ω)` norm.
* `Papers.arxiv_2411_03970.IsDStarlikeArc`,
  `Papers.arxiv_2411_03970.dStarlike_of_dStarShaped`:
  starlike boundary condition `(α x, β y) · η ≥ 0` and Lemma 1.
* `Papers.arxiv_2411_03970.IsCharacteristicCurve`,
  `Papers.arxiv_2411_03970.IsGellerstedtCharacteristic`:
  characteristic curves for second-order PDEs and `𝒪` (Definition 3).
* `Papers.arxiv_2411_03970.vertexC1X` .. `Papers.arxiv_2411_03970.paramBC3`:
  vertices, characteristic sets, `C¹` parametrizations, curve-equation memberships, and ODE checks.

## Source correspondence

* Sections 1–2: operators `MixedTypePDE.gellerstedtOp`,
  `MixedTypePDE.gellerstedtFlux`, `MixedTypePDE.gellerstedtEulerDeriv`,
  `MixedTypePDE.nonhomogeneousDilate`, `MixedTypePDE.nonhomogeneousFlow`,
  `MixedTypePDE.IsDStarShaped`, Lemma 1, Definition 2, weighted norms `\eqref{N1}`–`\eqref{N2}`.
* Section 3: Definition 3, characteristic curves
  `\eqref{AC1}`–`\eqref{nBC3}`.

## Formalization notes

Notation and boundary-label conventions for Sections 3–4 are documented in
`Papers/arxiv_2411_03970/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03970

open Complex Filter MeasureTheory Metric MixedTypePDE Set TauCeti TauCeti.Contour
open scoped InnerProductSpace Topology

/-! ### 1. Critical Exponents, Weighted Gradient, and Weighted Sobolev Norm -/

section WeightedSobolev

/-- The critical weighted Sobolev exponent `2*(m₁, m₂) = (2(m₁ + m₂) + 8) / (m₁ + m₂ + m₁ m₂)`. -/
def criticalExponent (m₁ m₂ : ℕ) : ℝ :=
  (2 * ((m₁ : ℝ) + m₂) + 8) / ((m₁ : ℝ) + m₂ + m₁ * m₂)

/-- Definitional unfolding for `criticalExponent`. -/
theorem criticalExponent_def (m₁ m₂ : ℕ) :
    criticalExponent m₁ m₂ = (2 * ((m₁ : ℝ) + m₂) + 8) / ((m₁ : ℝ) + m₂ + m₁ * m₂) := by
  unfold criticalExponent; rfl

/-- The critical nonlinearity power `2*(m₁, m₂) - 1`. -/
def criticalPower (m₁ m₂ : ℕ) : ℝ :=
  criticalExponent m₁ m₂ - 1

/-- Definitional unfolding for `criticalPower`. -/
theorem criticalPower_def (m₁ m₂ : ℕ) :
    criticalPower m₁ m₂ = criticalExponent m₁ m₂ - 1 := by
  unfold criticalPower; rfl

/-- Explicit rational formula for `2*(m₁, m₂) - 1` when `0 < m₁ + m₂`. -/
theorem criticalPower_eq {m₁ m₂ : ℕ} (hm : 0 < m₁ + m₂) :
    criticalPower m₁ m₂ =
      ((m₁ : ℝ) + m₂ - m₁ * m₂ + 8) / ((m₁ : ℝ) + m₂ + m₁ * m₂) := by
  have hsum : (0 : ℝ) < (m₁ : ℝ) + m₂ := by exact_mod_cast hm
  have hden : (0 : ℝ) < (m₁ : ℝ) + m₂ + m₁ * m₂ := by positivity
  rw [criticalPower_def, criticalExponent_def]
  field_simp [hden.ne']
  ring

/-- Positivity of `2*(m₁, m₂)` whenever `0 < m₁ + m₂`. -/
theorem criticalExponent_pos {m₁ m₂ : ℕ} (hm : 0 < m₁ + m₂) :
    0 < criticalExponent m₁ m₂ := by
  have hsum : (0 : ℝ) < (m₁ : ℝ) + m₂ := by exact_mod_cast hm
  have hnum : (0 : ℝ) < 2 * ((m₁ : ℝ) + m₂) + 8 := by positivity
  have hden : (0 : ℝ) < (m₁ : ℝ) + m₂ + m₁ * m₂ := by positivity
  rw [criticalExponent_def]
  exact div_pos hnum hden

/-- The weighted gradient `∇_{m₁, m₂} u(x, y) = (|y|^{m₁/2} u_x, |x|^{m₂/2} u_y)` viewed in `ℂ`. -/
def weightedGrad (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨|z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1,
    |z.re| ^ ((m₂ : ℝ) / 2) * fderiv ℝ u z Complex.I⟩

/-- Definitional unfolding for `weightedGrad`. -/
theorem weightedGrad_def (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    weightedGrad m₁ m₂ u z =
      ⟨|z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1,
        |z.re| ^ ((m₂ : ℝ) / 2) * fderiv ℝ u z Complex.I⟩ := by
  unfold weightedGrad; rfl

/-- Evaluation formula for `weightedGrad`. -/
theorem weightedGrad_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    weightedGrad m₁ m₂ u z =
      ⟨|z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1,
        |z.re| ^ ((m₂ : ℝ) / 2) * fderiv ℝ u z Complex.I⟩ :=
  weightedGrad_def m₁ m₂ u z

/-- Real part of `weightedGrad`. -/
theorem weightedGrad_re (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    (weightedGrad m₁ m₂ u z).re = |z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1 := by
  rw [weightedGrad_def]

/-- Imaginary part of `weightedGrad`. -/
theorem weightedGrad_im (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    (weightedGrad m₁ m₂ u z).im = |z.re| ^ ((m₂ : ℝ) / 2) * fderiv ℝ u z Complex.I := by
  rw [weightedGrad_def]

/-- Squared Euclidean norm of `weightedGrad` equals `MixedTypePDE.gellerstedtWeightedGradSq`. -/
theorem norm_sq_weightedGrad_eq (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    ‖weightedGrad m₁ m₂ u z‖ ^ 2 = gellerstedtWeightedGradSq m₁ m₂ u z := by
  have hy : (|z.im| ^ ((m₁ : ℝ) / 2)) ^ 2 = |z.im| ^ m₁ := by
    rw [← Real.rpow_natCast (|z.im| ^ ((m₁ : ℝ) / 2)) 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num [Real.rpow_natCast]
  have hx : (|z.re| ^ ((m₂ : ℝ) / 2)) ^ 2 = |z.re| ^ m₂ := by
    rw [← Real.rpow_natCast (|z.re| ^ ((m₂ : ℝ) / 2)) 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num [Real.rpow_natCast]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, weightedGrad_re, weightedGrad_im,
    gellerstedtWeightedGradSq_apply]
  calc (|z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1) * (|z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1) +
        (|z.re| ^ ((m₂ : ℝ) / 2) * fderiv ℝ u z Complex.I) *
          (|z.re| ^ ((m₂ : ℝ) / 2) * fderiv ℝ u z Complex.I)
      = (|z.im| ^ ((m₁ : ℝ) / 2)) ^ 2 * (fderiv ℝ u z 1) ^ 2 +
          (|z.re| ^ ((m₂ : ℝ) / 2)) ^ 2 * (fderiv ℝ u z Complex.I) ^ 2 := by ring
    _ = |z.im| ^ m₁ * (fderiv ℝ u z 1) ^ 2 + |z.re| ^ m₂ * (fderiv ℝ u z Complex.I) ^ 2 := by
        rw [hy, hx]

/-- Squared `L²(Ω)` norm of the weighted gradient `∇_{m₁, m₂} u`. -/
def weightedGradL2NormSq (m₁ m₂ : ℕ) (Ω : Set ℂ) (u : ℂ → ℝ) : ℝ :=
  ∫ z in Ω, gellerstedtWeightedGradSq m₁ m₂ u z

/-- Definitional unfolding for `weightedGradL2NormSq`. -/
theorem weightedGradL2NormSq_def (m₁ m₂ : ℕ) (Ω : Set ℂ) (u : ℂ → ℝ) :
    weightedGradL2NormSq m₁ m₂ Ω u = ∫ z in Ω, gellerstedtWeightedGradSq m₁ m₂ u z := by
  unfold weightedGradL2NormSq; rfl

/-- Squared weighted Sobolev norm `‖u‖²_{H¹_{m₁, m₂}(Ω)} = ‖∇_{m₁, m₂} u‖²_{L²} + ‖u‖²_{L²}`. -/
def weightedSobolevNormSq (m₁ m₂ : ℕ) (Ω : Set ℂ) (u : ℂ → ℝ) : ℝ :=
  weightedGradL2NormSq m₁ m₂ Ω u + ∫ z in Ω, (u z) ^ 2

/-- Definitional unfolding for `weightedSobolevNormSq`. -/
theorem weightedSobolevNormSq_def (m₁ m₂ : ℕ) (Ω : Set ℂ) (u : ℂ → ℝ) :
    weightedSobolevNormSq m₁ m₂ Ω u =
      weightedGradL2NormSq m₁ m₂ Ω u + ∫ z in Ω, (u z) ^ 2 := by
  unfold weightedSobolevNormSq; rfl

/-- Weighted Sobolev norm `‖u‖_{H¹_{m₁, m₂}(Ω)}`. -/
def weightedSobolevNorm (m₁ m₂ : ℕ) (Ω : Set ℂ) (u : ℂ → ℝ) : ℝ :=
  Real.sqrt (weightedSobolevNormSq m₁ m₂ Ω u)

/-- Definitional unfolding for `weightedSobolevNorm`. -/
theorem weightedSobolevNorm_def (m₁ m₂ : ℕ) (Ω : Set ℂ) (u : ℂ → ℝ) :
    weightedSobolevNorm m₁ m₂ Ω u = Real.sqrt (weightedSobolevNormSq m₁ m₂ Ω u) := by
  unfold weightedSobolevNorm; rfl

end WeightedSobolev

/-! ### 2. `D`-Star-Shaped Domains, Lemma 1, and Definition 2 -/

section DStarGeometry

/-- A boundary arc `γ` parametrized on `(a, b)` with orientation sign `σ` is `D`-starlike
(`D = -α x ∂ₓ - β y ∂ᵧ`) if `α x dy - β y dx ≥ 0` almost everywhere with respect to positive
domain orientation, equivalently `(α x, β y) · η ≥ 0`. -/
def IsDStarlikeArc (α β : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (σ : ℤ) : Prop :=
  MixedTypePDE.IsDStarlikeCurve α β γ a b σ

/-- Definitional unfolding for `IsDStarlikeArc`. -/
theorem isDStarlikeArc_def (α β : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (σ : ℤ) :
    IsDStarlikeArc α β γ a b σ = MixedTypePDE.IsDStarlikeCurve α β γ a b σ := by
  unfold IsDStarlikeArc; rfl

/-- Unfolding characterization of `IsDStarlikeArc` in terms of `α x dy - β y dx ≥ 0`. -/
theorem isDStarlikeArc_iff (α β : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (σ : ℤ) :
    IsDStarlikeArc α β γ a b σ ↔
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        0 ≤ (σ : ℝ) * (α * (γ t).re * (deriv γ t).im - β * (γ t).im * (deriv γ t).re) := by
  rw [isDStarlikeArc_def]
  exact MixedTypePDE.isDStarlikeCurve_iff α β γ a b σ

/-- Equivalence between `α x dy - β y dx ≥ 0` and `(α x, β y) · η ≥ 0` for the exterior normal
vector `η = (σ : ℝ) • (‖v‖⁻¹ • (-Complex.I * v))`. -/
theorem dStarlike_dot_normal_iff (α β : ℝ) (z v : ℂ) (σ : ℤ) (hv : v ≠ 0) :
    0 ≤ (σ : ℝ) * (α * z.re * v.im - β * z.im * v.re) ↔
      0 ≤ ⟪(⟨α * z.re, β * z.im⟩ : ℂ), (σ : ℝ) • (‖v‖⁻¹ • (-Complex.I * v))⟫_ℝ := by
  have hnorm_pos : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hid : ⟪(⟨α * z.re, β * z.im⟩ : ℂ), (σ : ℝ) • (‖v‖⁻¹ • (-Complex.I * v))⟫_ℝ =
      ‖v‖⁻¹ * ((σ : ℝ) * (α * z.re * v.im - β * z.im * v.re)) := by
    rw [inner_smul_right, inner_smul_right]
    have him : ⟪(⟨α * z.re, β * z.im⟩ : ℂ), -Complex.I * v⟫_ℝ =
        α * z.re * v.im - β * z.im * v.re := by
      simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [him]
    ring
  rw [hid]
  constructor
  · intro h
    exact mul_nonneg hnorm_pos.le h
  · intro h
    exact (mul_nonneg_iff_of_pos_left hnorm_pos).mp h

/-- **Lemma 1**: if a bounded Jordan domain `Ω = filledHull C \ C` with simple
closed piecewise `C¹` boundary `γ` (`a < b`) is `D`-star-shaped (`IsDStarShaped α β Ω`), then its
boundary `γ` is `D`-starlike. -/
theorem dStarlike_of_dStarShaped {α β : ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b))
    (hstar : IsDStarShaped α β (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))) :
    IsDStarlikeArc α β γ a b (jordanSign γ a b) := by
  rw [isDStarlikeArc_def]
  exact MixedTypePDE.isDStarlikeCurve_of_isDStarShaped hab hγ hclosed hinj hstar

end DStarGeometry

/-! ### 3. Characteristic Curves (Definition 3) -/

section Characteristics

/-- **Definition 3**: a differentiable curve `Γ(t) = (α(t), β(t))` is a
characteristic curve of `a u_{xx} + 2 b u_{xy} + c u_{yy} = d` at `t` when
`a(t) (β'(t))² - 2 b(t) α'(t) β'(t) + c(t) (α'(t))² = 0`. -/
def IsCharacteristicCurve (a b c : ℝ → ℝ) (Γ : ℝ → ℂ) (t : ℝ) : Prop :=
  a t * (deriv (fun s ↦ (Γ s).im) t) ^ 2 -
      2 * b t * deriv (fun s ↦ (Γ s).re) t * deriv (fun s ↦ (Γ s).im) t +
      c t * (deriv (fun s ↦ (Γ s).re) t) ^ 2 = 0

/-- Definitional unfolding for `IsCharacteristicCurve`. -/
theorem isCharacteristicCurve_def (a b c : ℝ → ℝ) (Γ : ℝ → ℂ) (t : ℝ) :
    IsCharacteristicCurve a b c Γ t =
      (a t * (deriv (fun s ↦ (Γ s).im) t) ^ 2 -
        2 * b t * deriv (fun s ↦ (Γ s).re) t * deriv (fun s ↦ (Γ s).im) t +
        c t * (deriv (fun s ↦ (Γ s).re) t) ^ 2 = 0) := by
  unfold IsCharacteristicCurve; rfl

/-- Evaluation identity for `IsCharacteristicCurve`. -/
theorem isCharacteristicCurve_iff (a b c : ℝ → ℝ) (Γ : ℝ → ℂ) (t : ℝ) :
    IsCharacteristicCurve a b c Γ t ↔
      a t * (deriv (fun s ↦ (Γ s).im) t) ^ 2 -
        2 * b t * deriv (fun s ↦ (Γ s).re) t * deriv (fun s ↦ (Γ s).im) t +
        c t * (deriv (fun s ↦ (Γ s).re) t) ^ 2 = 0 := by
  rw [isCharacteristicCurve_def]

/-- Specialization of `IsCharacteristicCurve` to the Gellerstedt operator
`𝒪(u) = -y^{m₁} u_{xx} - x^{m₂} u_{yy}`. -/
def IsGellerstedtCharacteristic (m₁ m₂ : ℕ) (Γ : ℝ → ℂ) (t : ℝ) : Prop :=
  IsCharacteristicCurve (fun s ↦ -((Γ s).im ^ m₁)) (fun _ ↦ 0) (fun s ↦ -((Γ s).re ^ m₂)) Γ t

/-- Definitional unfolding for `IsGellerstedtCharacteristic`. -/
theorem isGellerstedtCharacteristic_def (m₁ m₂ : ℕ) (Γ : ℝ → ℂ) (t : ℝ) :
    IsGellerstedtCharacteristic m₁ m₂ Γ t =
      IsCharacteristicCurve (fun s ↦ -((Γ s).im ^ m₁)) (fun _ ↦ 0)
        (fun s ↦ -((Γ s).re ^ m₂)) Γ t := by
  unfold IsGellerstedtCharacteristic; rfl

/-- Simplified characteristic equation `\eqref{CCC}` for the operator `𝒪`. -/
theorem isGellerstedtCharacteristic_iff (m₁ m₂ : ℕ) (Γ : ℝ → ℂ) (t : ℝ) :
    IsGellerstedtCharacteristic m₁ m₂ Γ t ↔
      -((Γ t).im ^ m₁) * (deriv (fun s ↦ (Γ s).im) t) ^ 2 -
        ((Γ t).re ^ m₂) * (deriv (fun s ↦ (Γ s).re) t) ^ 2 = 0 := by
  rw [isGellerstedtCharacteristic_def, isCharacteristicCurve_iff]
  ring_nf

end Characteristics

/-! ### 4. Characteristic Vertices, Curves `AC, BC, AC', BC', AC'', BC''`, and Parametrizations -/

section CharacteristicCurves

/-- `x`-coordinate of the characteristic intersection vertex `C` in `Ω₁` (`x₀ < 0`):
`x_c = (1 / 2)^{2 / (m₂ + 2)} (2 x₀)`. -/
def vertexC1X (m₂ : ℕ) (x₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) * (2 * x₀)

/-- Definitional unfolding for `vertexC1X`. -/
theorem vertexC1X_def (m₂ : ℕ) (x₀ : ℝ) :
    vertexC1X m₂ x₀ = (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) * (2 * x₀) := by
  unfold vertexC1X; rfl

/-- `y`-coordinate of the characteristic intersection vertex `C` in `Ω₁` (`x₀ < 0`):
`y_c = -[ (1 / 2) ((m₁ + 2)/(m₂ + 2)) (-2 x₀)^{(m₂ + 2)/2} ]^{2 / (m₁ + 2)}`. -/
def vertexC1Y (m₁ m₂ : ℕ) (x₀ : ℝ) : ℝ :=
  -(((1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) *
    (-2 * x₀) ^ (((m₂ : ℝ) + 2) / 2)) ^ ((2 : ℝ) / ((m₁ : ℝ) + 2)))

/-- Definitional unfolding for `vertexC1Y`. -/
theorem vertexC1Y_def (m₁ m₂ : ℕ) (x₀ : ℝ) :
    vertexC1Y m₁ m₂ x₀ = -(((1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) *
      (-2 * x₀) ^ (((m₂ : ℝ) + 2) / 2)) ^ ((2 : ℝ) / ((m₁ : ℝ) + 2))) := by
  unfold vertexC1Y; rfl

/-- Strict negativity of `vertexC1X` when `x₀ < 0`. -/
theorem vertexC1X_neg {m₂ : ℕ} {x₀ : ℝ} (hx₀ : x₀ < 0) : vertexC1X m₂ x₀ < 0 := by
  rw [vertexC1X_def]
  have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) := by positivity
  nlinarith

/-- Strict negativity of `vertexC1Y` when `x₀ < 0`. -/
theorem vertexC1Y_neg {m₁ m₂ : ℕ} {x₀ : ℝ} (hx₀ : x₀ < 0) : vertexC1Y m₁ m₂ x₀ < 0 := by
  rw [vertexC1Y_def]
  have hx : 0 < -2 * x₀ := by linarith
  have hbase : 0 < (1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) *
      (-2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by positivity
  linarith [Real.rpow_pos_of_pos hbase ((2 : ℝ) / ((m₁ : ℝ) + 2))]

/-- Characteristic curve `AC` of `Ω₁` (`\eqref{AC1}`) in `{x ≤ 0, y ≤ 0}` for `m₁` odd and
`4 ∣ m₂` (`m₂ / 2` even, written via integer odd power `m₂ / 2 + 1`). -/
def arcAC1 (m₁ m₂ : ℕ) (x₀ : ℝ) : Set ℂ :=
  {z : ℂ | z.re ≤ 0 ∧ vertexC1Y m₁ m₂ x₀ ≤ z.im ∧ z.im ≤ 0 ∧
    (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
      (2 / ((m₂ : ℝ) + 2)) * (z.re ^ (m₂ / 2 + 1) - (2 * x₀) ^ (m₂ / 2 + 1))}

/-- Definitional unfolding for `arcAC1`. -/
theorem arcAC1_def (m₁ m₂ : ℕ) (x₀ : ℝ) :
    arcAC1 m₁ m₂ x₀ =
      {z : ℂ | z.re ≤ 0 ∧ vertexC1Y m₁ m₂ x₀ ≤ z.im ∧ z.im ≤ 0 ∧
        (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
          (2 / ((m₂ : ℝ) + 2)) * (z.re ^ (m₂ / 2 + 1) - (2 * x₀) ^ (m₂ / 2 + 1))} := by
  unfold arcAC1; rfl

/-- Characteristic curve `BC` of `Ω₁` (`\eqref{BC1}`) in `{x ≤ 0, y ≤ 0}`. -/
def arcBC1 (m₁ m₂ : ℕ) (x₀ : ℝ) : Set ℂ :=
  {z : ℂ | z.re ≤ 0 ∧ vertexC1Y m₁ m₂ x₀ ≤ z.im ∧ z.im ≤ 0 ∧
    (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
      -(2 / ((m₂ : ℝ) + 2)) * z.re ^ (m₂ / 2 + 1)}

/-- Definitional unfolding for `arcBC1`. -/
theorem arcBC1_def (m₁ m₂ : ℕ) (x₀ : ℝ) :
    arcBC1 m₁ m₂ x₀ =
      {z : ℂ | z.re ≤ 0 ∧ vertexC1Y m₁ m₂ x₀ ≤ z.im ∧ z.im ≤ 0 ∧
        (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
          -(2 / ((m₂ : ℝ) + 2)) * z.re ^ (m₂ / 2 + 1)} := by
  unfold arcBC1; rfl

/-- Smooth (`C¹`) parametrization of `AC` from `A = (2 x₀, 0)` (`s = 0`) to `C` (`s = 1`). -/
def paramAC1 (m₁ m₂ : ℕ) (x₀ : ℝ) (s : ℝ) : ℂ :=
  ⟨2 * x₀ * (1 - (1 / 2 : ℝ) * s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)),
    vertexC1Y m₁ m₂ x₀ * s ^ 2⟩

/-- Definitional unfolding for `paramAC1`. -/
theorem paramAC1_def (m₁ m₂ : ℕ) (x₀ : ℝ) (s : ℝ) :
    paramAC1 m₁ m₂ x₀ s =
      ⟨2 * x₀ * (1 - (1 / 2 : ℝ) * s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)),
        vertexC1Y m₁ m₂ x₀ * s ^ 2⟩ := by
  unfold paramAC1; rfl

/-- Evaluation formula for `paramAC1`. -/
theorem paramAC1_apply (m₁ m₂ : ℕ) (x₀ : ℝ) (s : ℝ) :
    paramAC1 m₁ m₂ x₀ s =
      ⟨2 * x₀ * (1 - (1 / 2 : ℝ) * s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)),
        vertexC1Y m₁ m₂ x₀ * s ^ 2⟩ :=
  paramAC1_def m₁ m₂ x₀ s

/-- Smooth polynomial parametrization of `BC` from `C` (`t = 0`) to `B = (0, 0)` (`t = 1`). -/
def paramBC1 (m₁ m₂ : ℕ) (x₀ : ℝ) (t : ℝ) : ℂ :=
  ⟨vertexC1X m₂ x₀ * (1 - t) ^ (m₁ + 2), vertexC1Y m₁ m₂ x₀ * (1 - t) ^ (m₂ + 2)⟩

/-- Definitional unfolding for `paramBC1`. -/
theorem paramBC1_def (m₁ m₂ : ℕ) (x₀ : ℝ) (t : ℝ) :
    paramBC1 m₁ m₂ x₀ t =
      ⟨vertexC1X m₂ x₀ * (1 - t) ^ (m₁ + 2), vertexC1Y m₁ m₂ x₀ * (1 - t) ^ (m₂ + 2)⟩ := by
  unfold paramBC1; rfl

/-- Evaluation formula for `paramBC1`. -/
theorem paramBC1_apply (m₁ m₂ : ℕ) (x₀ : ℝ) (t : ℝ) :
    paramBC1 m₁ m₂ x₀ t =
      ⟨vertexC1X m₂ x₀ * (1 - t) ^ (m₁ + 2), vertexC1Y m₁ m₂ x₀ * (1 - t) ^ (m₂ + 2)⟩ :=
  paramBC1_def m₁ m₂ x₀ t

/-- `x`-coordinate of vertex `C'` in `Ω₂` (`x₀ > 0`). -/
def vertexC2X (m₂ : ℕ) (x₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) * (2 * x₀)

/-- Definitional unfolding for `vertexC2X`. -/
theorem vertexC2X_def (m₂ : ℕ) (x₀ : ℝ) :
    vertexC2X m₂ x₀ = (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) * (2 * x₀) := by
  unfold vertexC2X; rfl

/-- `y`-coordinate of vertex `C'` in `Ω₂` (`x₀ > 0`). -/
def vertexC2Y (m₁ m₂ : ℕ) (x₀ : ℝ) : ℝ :=
  -(((1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) *
    (2 * x₀) ^ (((m₂ : ℝ) + 2) / 2)) ^ ((2 : ℝ) / ((m₁ : ℝ) + 2)))

/-- Definitional unfolding for `vertexC2Y`. -/
theorem vertexC2Y_def (m₁ m₂ : ℕ) (x₀ : ℝ) :
    vertexC2Y m₁ m₂ x₀ = -(((1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) *
      (2 * x₀) ^ (((m₂ : ℝ) + 2) / 2)) ^ ((2 : ℝ) / ((m₁ : ℝ) + 2))) := by
  unfold vertexC2Y; rfl

/-- Strict positivity of `vertexC2X` when `0 < x₀`. -/
theorem vertexC2X_pos {m₂ : ℕ} {x₀ : ℝ} (hx₀ : 0 < x₀) : 0 < vertexC2X m₂ x₀ := by
  rw [vertexC2X_def]; positivity

/-- Strict negativity of `vertexC2Y` when `0 < x₀`. -/
theorem vertexC2Y_neg {m₁ m₂ : ℕ} {x₀ : ℝ} (hx₀ : 0 < x₀) : vertexC2Y m₁ m₂ x₀ < 0 := by
  rw [vertexC2Y_def]
  have hbase : 0 < (1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) *
      (2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by positivity
  linarith [Real.rpow_pos_of_pos hbase ((2 : ℝ) / ((m₁ : ℝ) + 2))]

/-- Characteristic curve `AC'` of `Ω₂` (`\eqref{AC2}`) in `{x ≥ 0, y ≤ 0}`. -/
def arcAC2 (m₁ m₂ : ℕ) (x₀ : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ vertexC2Y m₁ m₂ x₀ ≤ z.im ∧ z.im ≤ 0 ∧
    (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
      -(2 / ((m₂ : ℝ) + 2)) * (z.re ^ (((m₂ : ℝ) + 2) / 2) - (2 * x₀) ^ (((m₂ : ℝ) + 2) / 2))}

/-- Definitional unfolding for `arcAC2`. -/
theorem arcAC2_def (m₁ m₂ : ℕ) (x₀ : ℝ) :
    arcAC2 m₁ m₂ x₀ =
      {z : ℂ | 0 ≤ z.re ∧ vertexC2Y m₁ m₂ x₀ ≤ z.im ∧ z.im ≤ 0 ∧
        (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
          -(2 / ((m₂ : ℝ) + 2)) *
            (z.re ^ (((m₂ : ℝ) + 2) / 2) - (2 * x₀) ^ (((m₂ : ℝ) + 2) / 2))} := by
  unfold arcAC2; rfl

/-- Characteristic curve `BC'` of `Ω₂` (`\eqref{BC2}`) in `{x ≥ 0, y ≤ 0}`. -/
def arcBC2 (m₁ m₂ : ℕ) (x₀ : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ vertexC2Y m₁ m₂ x₀ ≤ z.im ∧ z.im ≤ 0 ∧
    (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
      (2 / ((m₂ : ℝ) + 2)) * z.re ^ (((m₂ : ℝ) + 2) / 2)}

/-- Definitional unfolding for `arcBC2`. -/
theorem arcBC2_def (m₁ m₂ : ℕ) (x₀ : ℝ) :
    arcBC2 m₁ m₂ x₀ =
      {z : ℂ | 0 ≤ z.re ∧ vertexC2Y m₁ m₂ x₀ ≤ z.im ∧ z.im ≤ 0 ∧
        (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
          (2 / ((m₂ : ℝ) + 2)) * z.re ^ (((m₂ : ℝ) + 2) / 2)} := by
  unfold arcBC2; rfl

/-- Smooth polynomial parametrization of `BC'` from `B' = (0, 0)` (`t = 0`) to `C'` (`t = 1`). -/
def paramBC2 (m₁ m₂ : ℕ) (x₀ : ℝ) (t : ℝ) : ℂ :=
  ⟨vertexC2X m₂ x₀ * t ^ (m₁ + 2), vertexC2Y m₁ m₂ x₀ * t ^ (m₂ + 2)⟩

/-- Definitional unfolding for `paramBC2`. -/
theorem paramBC2_def (m₁ m₂ : ℕ) (x₀ : ℝ) (t : ℝ) :
    paramBC2 m₁ m₂ x₀ t =
      ⟨vertexC2X m₂ x₀ * t ^ (m₁ + 2), vertexC2Y m₁ m₂ x₀ * t ^ (m₂ + 2)⟩ := by
  unfold paramBC2; rfl

/-- Evaluation formula for `paramBC2`. -/
theorem paramBC2_apply (m₁ m₂ : ℕ) (x₀ : ℝ) (t : ℝ) :
    paramBC2 m₁ m₂ x₀ t =
      ⟨vertexC2X m₂ x₀ * t ^ (m₁ + 2), vertexC2Y m₁ m₂ x₀ * t ^ (m₂ + 2)⟩ :=
  paramBC2_def m₁ m₂ x₀ t

/-- Smooth parametrization of `AC'` from `C'` (`s = 0`) to `A' = (2 x₀, 0)` (`s = 1`). -/
def paramAC2 (m₁ m₂ : ℕ) (x₀ : ℝ) (s : ℝ) : ℂ :=
  ⟨2 * x₀ * (1 - (1 / 2 : ℝ) * (1 - s) ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)),
    vertexC2Y m₁ m₂ x₀ * (1 - s) ^ 2⟩

/-- Definitional unfolding for `paramAC2`. -/
theorem paramAC2_def (m₁ m₂ : ℕ) (x₀ : ℝ) (s : ℝ) :
    paramAC2 m₁ m₂ x₀ s =
      ⟨2 * x₀ * (1 - (1 / 2 : ℝ) * (1 - s) ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)),
        vertexC2Y m₁ m₂ x₀ * (1 - s) ^ 2⟩ := by
  unfold paramAC2; rfl

/-- Evaluation formula for `paramAC2`. -/
theorem paramAC2_apply (m₁ m₂ : ℕ) (x₀ : ℝ) (s : ℝ) :
    paramAC2 m₁ m₂ x₀ s =
      ⟨2 * x₀ * (1 - (1 / 2 : ℝ) * (1 - s) ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)),
        vertexC2Y m₁ m₂ x₀ * (1 - s) ^ 2⟩ :=
  paramAC2_def m₁ m₂ x₀ s

/-- `x`-coordinate of vertex `C''` in `Ω₃, Ω₄` (`y₀ < 0`). -/
def vertexC3X (m₁ m₂ : ℕ) (y₀ : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)) *
    (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2)) ^ ((2 : ℝ) / ((m₂ : ℝ) + 2))

/-- Definitional unfolding for `vertexC3X`. -/
theorem vertexC3X_def (m₁ m₂ : ℕ) (y₀ : ℝ) :
    vertexC3X m₁ m₂ y₀ = ((1 / 2 : ℝ) * (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)) *
      (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2)) ^ ((2 : ℝ) / ((m₂ : ℝ) + 2)) := by
  unfold vertexC3X; rfl

/-- `y`-coordinate of vertex `C''` in `Ω₃, Ω₄` (`y₀ < 0`). -/
def vertexC3Y (m₁ : ℕ) (y₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₁ + 2)) * (2 * y₀)

/-- Definitional unfolding for `vertexC3Y`. -/
theorem vertexC3Y_def (m₁ : ℕ) (y₀ : ℝ) :
    vertexC3Y m₁ y₀ = (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₁ + 2)) * (2 * y₀) := by
  unfold vertexC3Y; rfl

/-- Strict positivity of `vertexC3X` when `y₀ < 0`. -/
theorem vertexC3X_pos {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) : 0 < vertexC3X m₁ m₂ y₀ := by
  rw [vertexC3X_def]
  have hy : 0 < -2 * y₀ := by linarith
  positivity

/-- Strict negativity of `vertexC3Y` when `y₀ < 0`. -/
theorem vertexC3Y_neg {m₁ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) : vertexC3Y m₁ y₀ < 0 := by
  rw [vertexC3Y_def]
  have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₁ + 2)) := by positivity
  nlinarith

/-- Characteristic curve `AC''` of `Ω₃, Ω₄` (`\eqref{AC3}`) in `{x ≥ 0, y ≤ 0}`. -/
def arcAC3 (m₁ m₂ : ℕ) (y₀ : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ z.re ≤ vertexC3X m₁ m₂ y₀ ∧ z.im ≤ 0 ∧
    -(2 / ((m₁ : ℝ) + 2)) * ((-z.im) ^ (((m₁ : ℝ) + 2) / 2) - (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2)) =
      (2 / ((m₂ : ℝ) + 2)) * z.re ^ (((m₂ : ℝ) + 2) / 2)}

/-- Definitional unfolding for `arcAC3`. -/
theorem arcAC3_def (m₁ m₂ : ℕ) (y₀ : ℝ) :
    arcAC3 m₁ m₂ y₀ =
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ vertexC3X m₁ m₂ y₀ ∧ z.im ≤ 0 ∧
        -(2 / ((m₁ : ℝ) + 2)) *
            ((-z.im) ^ (((m₁ : ℝ) + 2) / 2) - (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2)) =
          (2 / ((m₂ : ℝ) + 2)) * z.re ^ (((m₂ : ℝ) + 2) / 2)} := by
  unfold arcAC3; rfl

/-- Characteristic curve `BC''` of `Ω₃, Ω₄` (`\eqref{BC3}`) in `{x ≥ 0, y ≤ 0}`. -/
def arcBC3 (m₁ m₂ : ℕ) (y₀ : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ z.re ≤ vertexC3X m₁ m₂ y₀ ∧ z.im ≤ 0 ∧
    (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
      (2 / ((m₂ : ℝ) + 2)) * z.re ^ (((m₂ : ℝ) + 2) / 2)}

/-- Definitional unfolding for `arcBC3`. -/
theorem arcBC3_def (m₁ m₂ : ℕ) (y₀ : ℝ) :
    arcBC3 m₁ m₂ y₀ =
      {z : ℂ | 0 ≤ z.re ∧ z.re ≤ vertexC3X m₁ m₂ y₀ ∧ z.im ≤ 0 ∧
        (2 / ((m₁ : ℝ) + 2)) * (-z.im) ^ (((m₁ : ℝ) + 2) / 2) =
          (2 / ((m₂ : ℝ) + 2)) * z.re ^ (((m₂ : ℝ) + 2) / 2)} := by
  unfold arcBC3; rfl

/-- Smooth parametrization of `AC''` from `A'' = (0, 2 y₀)` (`s = 0`) to `C''` (`s = 1`). -/
def paramAC3 (m₁ m₂ : ℕ) (y₀ : ℝ) (s : ℝ) : ℂ :=
  ⟨vertexC3X m₁ m₂ y₀ * s ^ 2,
    2 * y₀ * (1 - (1 / 2 : ℝ) * s ^ (m₂ + 2)) ^ ((2 : ℝ) / (m₁ + 2))⟩

/-- Definitional unfolding for `paramAC3`. -/
theorem paramAC3_def (m₁ m₂ : ℕ) (y₀ : ℝ) (s : ℝ) :
    paramAC3 m₁ m₂ y₀ s =
      ⟨vertexC3X m₁ m₂ y₀ * s ^ 2,
        2 * y₀ * (1 - (1 / 2 : ℝ) * s ^ (m₂ + 2)) ^ ((2 : ℝ) / (m₁ + 2))⟩ := by
  unfold paramAC3; rfl

/-- Evaluation formula for `paramAC3`. -/
theorem paramAC3_apply (m₁ m₂ : ℕ) (y₀ : ℝ) (s : ℝ) :
    paramAC3 m₁ m₂ y₀ s =
      ⟨vertexC3X m₁ m₂ y₀ * s ^ 2,
        2 * y₀ * (1 - (1 / 2 : ℝ) * s ^ (m₂ + 2)) ^ ((2 : ℝ) / (m₁ + 2))⟩ :=
  paramAC3_def m₁ m₂ y₀ s

/-- Smooth polynomial parametrization of `BC''` from `C''` (`t = 0`) to `B'' = (0, 0)` (`t = 1`). -/
def paramBC3 (m₁ m₂ : ℕ) (y₀ : ℝ) (t : ℝ) : ℂ :=
  ⟨vertexC3X m₁ m₂ y₀ * (1 - t) ^ (m₁ + 2), vertexC3Y m₁ y₀ * (1 - t) ^ (m₂ + 2)⟩

/-- Definitional unfolding for `paramBC3`. -/
theorem paramBC3_def (m₁ m₂ : ℕ) (y₀ : ℝ) (t : ℝ) :
    paramBC3 m₁ m₂ y₀ t =
      ⟨vertexC3X m₁ m₂ y₀ * (1 - t) ^ (m₁ + 2), vertexC3Y m₁ y₀ * (1 - t) ^ (m₂ + 2)⟩ := by
  unfold paramBC3; rfl

/-- Evaluation formula for `paramBC3`. -/
theorem paramBC3_apply (m₁ m₂ : ℕ) (y₀ : ℝ) (t : ℝ) :
    paramBC3 m₁ m₂ y₀ t =
      ⟨vertexC3X m₁ m₂ y₀ * (1 - t) ^ (m₁ + 2), vertexC3Y m₁ y₀ * (1 - t) ^ (m₂ + 2)⟩ :=
  paramBC3_def m₁ m₂ y₀ t

/-! ### 5. Endpoint, Curve-Equation Membership, Characteristic, and Regularity Lemmas -/

private lemma pow_odd_eq_neg_pow_neg (r : ℝ) {k : ℕ} (hk : Odd k) : r ^ k = -((-r) ^ k) := by
  have hr' : r = -(-r) := by ring
  conv_lhs => rw [hr', hk.neg_pow]

private lemma rpow_cancel_two_div {a : ℝ} (ha : 0 ≤ a) {k : ℕ} :
    (a ^ ((2 : ℝ) / (k + 2))) ^ (((k : ℝ) + 2) / 2) = a := by
  rw [← Real.rpow_mul ha]
  have hk0 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h : ((2 : ℝ) / (k + 2)) * (((k : ℝ) + 2) / 2) = 1 := by field_simp [hk0]
  rw [h, Real.rpow_one]

private lemma rpow_sq_half_add_two {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    (s ^ 2) ^ (((k : ℝ) + 2) / 2) = s ^ (k + 2) := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs]
  have he : ((2 : ℕ) : ℝ) * (((k : ℝ) + 2) / 2) = ((k + 2 : ℕ) : ℝ) := by
    norm_num; ring
  rw [he, Real.rpow_natCast]

private lemma contDiffOn_complex_mk {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s) :
    ContDiffOn ℝ 1 (fun t ↦ (⟨f t, g t⟩ : ℂ)) s := by
  have heq : (fun t ↦ (⟨f t, g t⟩ : ℂ)) =
      fun t ↦ ((f t : ℂ)) + ((g t : ℂ)) * Complex.I := by
    funext t; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.contDiffOn.comp hf (mapsTo_univ _ _)).add
    ((Complex.ofRealCLM.contDiff.contDiffOn.comp hg (mapsTo_univ _ _)).mul contDiffOn_const)

private lemma contDiff_complex_mk {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun t ↦ (⟨f t, g t⟩ : ℂ)) := by
  have heq : (fun t ↦ (⟨f t, g t⟩ : ℂ)) =
      fun t ↦ ((f t : ℂ)) + ((g t : ℂ)) * Complex.I := by
    funext t; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hf).add ((Complex.ofRealCLM.contDiff.comp hg).mul
    contDiff_const)

/-- Endpoint `paramAC1 0 = A`. -/
theorem paramAC1_zero (m₁ m₂ : ℕ) (x₀ : ℝ) : paramAC1 m₁ m₂ x₀ 0 = (2 * x₀ : ℂ) := by
  apply Complex.ext <;> simp [paramAC1_apply]

/-- Endpoint `paramAC1 1 = C`. -/
theorem paramAC1_one {m₁ m₂ : ℕ} {x₀ : ℝ} :
    paramAC1 m₁ m₂ x₀ 1 = ⟨vertexC1X m₂ x₀, vertexC1Y m₁ m₂ x₀⟩ := by
  apply Complex.ext
  · simp [paramAC1_apply, vertexC1X_def]; norm_num; ring
  · simp [paramAC1_apply]

/-- Endpoint `paramBC1 0 = C`. -/
theorem paramBC1_zero (m₁ m₂ : ℕ) (x₀ : ℝ) :
    paramBC1 m₁ m₂ x₀ 0 = ⟨vertexC1X m₂ x₀, vertexC1Y m₁ m₂ x₀⟩ := by
  apply Complex.ext <;> simp [paramBC1_apply]

/-- Endpoint `paramBC1 1 = B`. -/
theorem paramBC1_one (m₁ m₂ : ℕ) (x₀ : ℝ) : paramBC1 m₁ m₂ x₀ 1 = 0 := by
  apply Complex.ext <;> simp [paramBC1_apply]

/-- Endpoint `paramBC2 0 = B'`. -/
theorem paramBC2_zero (m₁ m₂ : ℕ) (x₀ : ℝ) : paramBC2 m₁ m₂ x₀ 0 = 0 := by
  apply Complex.ext <;> simp [paramBC2_apply]

/-- Endpoint `paramBC2 1 = C'`. -/
theorem paramBC2_one (m₁ m₂ : ℕ) (x₀ : ℝ) :
    paramBC2 m₁ m₂ x₀ 1 = ⟨vertexC2X m₂ x₀, vertexC2Y m₁ m₂ x₀⟩ := by
  apply Complex.ext <;> simp [paramBC2_apply]

/-- Endpoint `paramAC2 0 = C'`. -/
theorem paramAC2_zero (m₁ m₂ : ℕ) (x₀ : ℝ) :
    paramAC2 m₁ m₂ x₀ 0 = ⟨vertexC2X m₂ x₀, vertexC2Y m₁ m₂ x₀⟩ := by
  apply Complex.ext
  · simp [paramAC2_apply, vertexC2X_def]; norm_num; ring
  · simp [paramAC2_apply]

/-- Endpoint `paramAC2 1 = A'`. -/
theorem paramAC2_one (m₁ m₂ : ℕ) (x₀ : ℝ) : paramAC2 m₁ m₂ x₀ 1 = (2 * x₀ : ℂ) := by
  apply Complex.ext <;> simp [paramAC2_apply]

/-- Endpoint `paramAC3 0 = A''`. -/
theorem paramAC3_zero (m₁ m₂ : ℕ) (y₀ : ℝ) : paramAC3 m₁ m₂ y₀ 0 = ⟨0, 2 * y₀⟩ := by
  apply Complex.ext <;> simp [paramAC3_apply]

/-- Endpoint `paramAC3 1 = C''`. -/
theorem paramAC3_one (m₁ m₂ : ℕ) (y₀ : ℝ) :
    paramAC3 m₁ m₂ y₀ 1 = ⟨vertexC3X m₁ m₂ y₀, vertexC3Y m₁ y₀⟩ := by
  apply Complex.ext
  · simp [paramAC3_apply]
  · simp [paramAC3_apply, vertexC3Y_def]; norm_num; ring

/-- Endpoint `paramBC3 0 = C''`. -/
theorem paramBC3_zero (m₁ m₂ : ℕ) (y₀ : ℝ) :
    paramBC3 m₁ m₂ y₀ 0 = ⟨vertexC3X m₁ m₂ y₀, vertexC3Y m₁ y₀⟩ := by
  apply Complex.ext <;> simp [paramBC3_apply]

/-- Endpoint `paramBC3 1 = B''`. -/
theorem paramBC3_one (m₁ m₂ : ℕ) (y₀ : ℝ) : paramBC3 m₁ m₂ y₀ 1 = 0 := by
  apply Complex.ext <;> simp [paramBC3_apply]

/-- `paramAC1` parametrizes `arcAC1` when `4 ∣ m₂` (`m₂ / 2` is even) and `x₀ < 0`. -/
theorem paramAC1_mem_arcAC1 {m₁ m₂ : ℕ} {x₀ : ℝ} (hm₂ : 4 ∣ m₂) (hx₀ : x₀ < 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    paramAC1 m₁ m₂ x₀ s ∈ arcAC1 m₁ m₂ x₀ := by
  have hm₂_odd : Odd (m₂ / 2 + 1) := by rcases hm₂ with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hexp_eq : ((m₂ / 2 + 1 : ℕ) : ℝ) = ((m₂ : ℝ) + 2) / 2 := by
    rcases hm₂ with ⟨k, rfl⟩
    have hnat : 2 * ((4 * k) / 2 + 1) = 4 * k + 2 := by omega
    have hreal : (2 : ℝ) * ((4 * k / 2 + 1 : ℕ) : ℝ) = ((4 * k : ℕ) : ℝ) + 2 := by
      exact_mod_cast hnat
    linarith
  have h1s : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * s ^ (m₁ + 2) := by
    have : s ^ (m₁ + 2) ≤ 1 := pow_le_one₀ hs0 hs1
    linarith
  have h1s_pos : 0 < 1 - (1 / 2 : ℝ) * s ^ (m₁ + 2) := by linarith
  have hyc_neg := vertexC1Y_neg (m₁ := m₁) (m₂ := m₂) hx₀
  have hre : (paramAC1 m₁ m₂ x₀ s).re ≤ 0 := by
    simp only [paramAC1_apply]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg h1s_pos.le _)
  have him_le : (paramAC1 m₁ m₂ x₀ s).im ≤ 0 := by
    simp only [paramAC1_apply]
    exact mul_nonpos_of_nonpos_of_nonneg hyc_neg.le (sq_nonneg s)
  have him_ge : vertexC1Y m₁ m₂ x₀ ≤ (paramAC1 m₁ m₂ x₀ s).im := by
    simp only [paramAC1_apply]
    have hsq : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [hyc_neg]
  rw [arcAC1_def]
  refine ⟨hre, him_ge, him_le, ?_⟩
  simp only [paramAC1_apply]
  have hy_pos : 0 < -vertexC1Y m₁ m₂ x₀ := by linarith
  have h_neg_y : -(vertexC1Y m₁ m₂ x₀ * s ^ 2) = (-vertexC1Y m₁ m₂ x₀) * s ^ 2 := by ring
  rw [h_neg_y, Real.mul_rpow hy_pos.le (sq_nonneg s), rpow_sq_half_add_two hs0 m₁]
  have hyc_pow : (-vertexC1Y m₁ m₂ x₀) ^ (((m₁ : ℝ) + 2) / 2) =
      (1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) * (-2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by
    rw [vertexC1Y_def, neg_neg]
    exact rpow_cancel_two_div
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  rw [hyc_pow]
  have h2x_neg : 2 * x₀ < 0 := by linarith
  have h_re_neg : 2 * x₀ * (1 - (1 / 2 : ℝ) * s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h2x_neg.le (Real.rpow_nonneg h1s_pos.le _)
  rw [pow_odd_eq_neg_pow_neg _ hm₂_odd, pow_odd_eq_neg_pow_neg (2 * x₀) hm₂_odd]
  have hneg_mul : -(2 * x₀ * (1 - (1 / 2 : ℝ) * s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2))) =
      (-2 * x₀) * (1 - (1 / 2 : ℝ) * s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)) := by ring
  rw [hneg_mul, mul_pow]
  have hrpow_canc :
      ((1 - (1 / 2 : ℝ) * s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2))) ^ (m₂ / 2 + 1) =
        1 - (1 / 2 : ℝ) * s ^ (m₁ + 2) := by
    rw [← Real.rpow_natCast _ (m₂ / 2 + 1), hexp_eq]
    exact rpow_cancel_two_div h1s_pos.le
  rw [hrpow_canc, show -(2 * x₀) = -2 * x₀ by ring,
    ← Real.rpow_natCast (-2 * x₀) (m₂ / 2 + 1), hexp_eq]
  have hm₁0 : ((m₁ : ℝ) + 2) ≠ 0 := by positivity
  have hm₂0 : ((m₂ : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hm₁0, hm₂0]
  ring

/-- `paramBC1` parametrizes `arcBC1` when `4 ∣ m₂` (`m₂ / 2` is even) and `x₀ < 0`. -/
theorem paramBC1_mem_arcBC1 {m₁ m₂ : ℕ} {x₀ : ℝ} (hm₂ : 4 ∣ m₂) (hx₀ : x₀ < 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    paramBC1 m₁ m₂ x₀ t ∈ arcBC1 m₁ m₂ x₀ := by
  have hm₂_odd : Odd (m₂ / 2 + 1) := by rcases hm₂ with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hexp_eq : ((m₂ / 2 + 1 : ℕ) : ℝ) = ((m₂ : ℝ) + 2) / 2 := by
    rcases hm₂ with ⟨k, rfl⟩
    have hnat : 2 * ((4 * k) / 2 + 1) = 4 * k + 2 := by omega
    have hreal : (2 : ℝ) * ((4 * k / 2 + 1 : ℕ) : ℝ) = ((4 * k : ℕ) : ℝ) + 2 := by
      exact_mod_cast hnat
    linarith
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hxc_neg := vertexC1X_neg (m₂ := m₂) hx₀
  have hyc_neg := vertexC1Y_neg (m₁ := m₁) (m₂ := m₂) hx₀
  have hre : (paramBC1 m₁ m₂ x₀ t).re ≤ 0 := by
    simp only [paramBC1_apply]
    exact mul_nonpos_of_nonpos_of_nonneg hxc_neg.le (pow_nonneg h1t _)
  have him_le : (paramBC1 m₁ m₂ x₀ t).im ≤ 0 := by
    simp only [paramBC1_apply]
    exact mul_nonpos_of_nonpos_of_nonneg hyc_neg.le (pow_nonneg h1t _)
  have him_ge : vertexC1Y m₁ m₂ x₀ ≤ (paramBC1 m₁ m₂ x₀ t).im := by
    simp only [paramBC1_apply]
    have hpow : (1 - t) ^ (m₂ + 2) ≤ 1 := pow_le_one₀ h1t (by linarith)
    nlinarith [hyc_neg]
  rw [arcBC1_def]
  refine ⟨hre, him_ge, him_le, ?_⟩
  simp only [paramBC1_apply]
  have hy_pos : 0 < -vertexC1Y m₁ m₂ x₀ := by linarith
  have h_neg_y : -(vertexC1Y m₁ m₂ x₀ * (1 - t) ^ (m₂ + 2)) =
      (-vertexC1Y m₁ m₂ x₀) * (1 - t) ^ (m₂ + 2) := by ring
  rw [h_neg_y, Real.mul_rpow hy_pos.le (pow_nonneg h1t _)]
  have hyc_pow : (-vertexC1Y m₁ m₂ x₀) ^ (((m₁ : ℝ) + 2) / 2) =
      (1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) * (-2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by
    rw [vertexC1Y_def, neg_neg]
    exact rpow_cancel_two_div
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  have ht_pow_y : ((1 - t) ^ (m₂ + 2)) ^ (((m₁ : ℝ) + 2) / 2) =
      (1 - t) ^ (((m₂ : ℝ) + 2) * (((m₁ : ℝ) + 2) / 2)) := by
    rw [← Real.rpow_natCast (1 - t) (m₂ + 2), ← Real.rpow_mul h1t]
    push_cast; rfl
  rw [hyc_pow, ht_pow_y, pow_odd_eq_neg_pow_neg _ hm₂_odd]
  have hneg_x : -(vertexC1X m₂ x₀ * (1 - t) ^ (m₁ + 2)) =
      (-vertexC1X m₂ x₀) * (1 - t) ^ (m₁ + 2) := by ring
  rw [hneg_x, mul_pow]
  have hxc_pow : (-vertexC1X m₂ x₀) ^ (m₂ / 2 + 1) =
      (1 / 2 : ℝ) * (-2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by
    rw [← Real.rpow_natCast (-vertexC1X m₂ x₀) (m₂ / 2 + 1), hexp_eq]
    have hneg_xc : -vertexC1X m₂ x₀ = (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₂ + 2)) * (-2 * x₀) := by
      rw [vertexC1X_def]; ring
    rw [hneg_xc, Real.mul_rpow (by positivity) (by linarith), rpow_cancel_two_div (by norm_num)]
  have ht_pow_x : ((1 - t) ^ (m₁ + 2)) ^ (m₂ / 2 + 1) =
      (1 - t) ^ (((m₂ : ℝ) + 2) * (((m₁ : ℝ) + 2) / 2)) := by
    rw [← Real.rpow_natCast _ (m₂ / 2 + 1), ← Real.rpow_natCast (1 - t) (m₁ + 2),
      ← Real.rpow_mul h1t, hexp_eq]
    congr 1; push_cast; ring
  rw [hxc_pow, ht_pow_x]
  have hm₁0 : ((m₁ : ℝ) + 2) ≠ 0 := by positivity
  have hm₂0 : ((m₂ : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hm₁0, hm₂0]

/-- `paramBC2` parametrizes `arcBC2` for `0 < x₀`. -/
theorem paramBC2_mem_arcBC2 {m₁ m₂ : ℕ} {x₀ : ℝ} (hx₀ : 0 < x₀) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    paramBC2 m₁ m₂ x₀ t ∈ arcBC2 m₁ m₂ x₀ := by
  have hxc_pos := vertexC2X_pos (m₂ := m₂) hx₀
  have hyc_neg := vertexC2Y_neg (m₁ := m₁) (m₂ := m₂) hx₀
  have hre : 0 ≤ (paramBC2 m₁ m₂ x₀ t).re := by
    simp only [paramBC2_apply]; exact mul_nonneg hxc_pos.le (pow_nonneg ht0 _)
  have him_le : (paramBC2 m₁ m₂ x₀ t).im ≤ 0 := by
    simp only [paramBC2_apply]; exact mul_nonpos_of_nonpos_of_nonneg hyc_neg.le (pow_nonneg ht0 _)
  have him_ge : vertexC2Y m₁ m₂ x₀ ≤ (paramBC2 m₁ m₂ x₀ t).im := by
    simp only [paramBC2_apply]
    have hpow : t ^ (m₂ + 2) ≤ 1 := pow_le_one₀ ht0 ht1
    nlinarith [hyc_neg]
  rw [arcBC2_def]
  refine ⟨hre, him_ge, him_le, ?_⟩
  simp only [paramBC2_apply]
  have hy_pos : 0 < -vertexC2Y m₁ m₂ x₀ := by linarith
  have h_neg_y : -(vertexC2Y m₁ m₂ x₀ * t ^ (m₂ + 2)) =
      (-vertexC2Y m₁ m₂ x₀) * t ^ (m₂ + 2) := by ring
  rw [h_neg_y, Real.mul_rpow hy_pos.le (pow_nonneg ht0 _),
    Real.mul_rpow hxc_pos.le (pow_nonneg ht0 _)]
  have hyc_pow : (-vertexC2Y m₁ m₂ x₀) ^ (((m₁ : ℝ) + 2) / 2) =
      (1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) * (2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by
    rw [vertexC2Y_def, neg_neg]
    exact rpow_cancel_two_div
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  have hxc_pow : (vertexC2X m₂ x₀) ^ (((m₂ : ℝ) + 2) / 2) =
      (1 / 2 : ℝ) * (2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by
    rw [vertexC2X_def, Real.mul_rpow (by positivity) (by linarith),
      rpow_cancel_two_div (by norm_num)]
  have ht_pow_y : (t ^ (m₂ + 2)) ^ (((m₁ : ℝ) + 2) / 2) =
      t ^ (((m₂ : ℝ) + 2) * (((m₁ : ℝ) + 2) / 2)) := by
    rw [← Real.rpow_natCast t (m₂ + 2), ← Real.rpow_mul ht0]; push_cast; rfl
  have ht_pow_x : (t ^ (m₁ + 2)) ^ (((m₂ : ℝ) + 2) / 2) =
      t ^ (((m₂ : ℝ) + 2) * (((m₁ : ℝ) + 2) / 2)) := by
    rw [← Real.rpow_natCast t (m₁ + 2), ← Real.rpow_mul ht0]
    congr 1; push_cast; ring
  rw [hyc_pow, hxc_pow, ht_pow_y, ht_pow_x]
  have hm₁0 : ((m₁ : ℝ) + 2) ≠ 0 := by positivity
  have hm₂0 : ((m₂ : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hm₁0, hm₂0]

/-- `paramAC2` parametrizes `arcAC2` for `0 < x₀`. -/
theorem paramAC2_mem_arcAC2 {m₁ m₂ : ℕ} {x₀ : ℝ} (hx₀ : 0 < x₀) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    paramAC2 m₁ m₂ x₀ s ∈ arcAC2 m₁ m₂ x₀ := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hbase_le : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * (1 - s) ^ (m₁ + 2) := by
    have : (1 - s) ^ (m₁ + 2) ≤ 1 := pow_le_one₀ h1s (by linarith)
    linarith
  have hbase_pos : 0 < 1 - (1 / 2 : ℝ) * (1 - s) ^ (m₁ + 2) := by linarith
  have hyc_neg := vertexC2Y_neg (m₁ := m₁) (m₂ := m₂) hx₀
  have hre : 0 ≤ (paramAC2 m₁ m₂ x₀ s).re := by
    simp only [paramAC2_apply]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hbase_pos.le _)
  have him_le : (paramAC2 m₁ m₂ x₀ s).im ≤ 0 := by
    simp only [paramAC2_apply]; exact mul_nonpos_of_nonpos_of_nonneg hyc_neg.le (sq_nonneg _)
  have him_ge : vertexC2Y m₁ m₂ x₀ ≤ (paramAC2 m₁ m₂ x₀ s).im := by
    simp only [paramAC2_apply]
    have hsq : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ h1s (by linarith)
    nlinarith [hyc_neg]
  rw [arcAC2_def]
  refine ⟨hre, him_ge, him_le, ?_⟩
  simp only [paramAC2_apply]
  have hy_pos : 0 < -vertexC2Y m₁ m₂ x₀ := by linarith
  have h_neg_y : -(vertexC2Y m₁ m₂ x₀ * (1 - s) ^ 2) = (-vertexC2Y m₁ m₂ x₀) * (1 - s) ^ 2 := by
    ring
  rw [h_neg_y, Real.mul_rpow hy_pos.le (sq_nonneg _), rpow_sq_half_add_two h1s m₁]
  have hyc_pow : (-vertexC2Y m₁ m₂ x₀) ^ (((m₁ : ℝ) + 2) / 2) =
      (1 / 2 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) * (2 * x₀) ^ (((m₂ : ℝ) + 2) / 2) := by
    rw [vertexC2Y_def, neg_neg]
    exact rpow_cancel_two_div
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  rw [hyc_pow, Real.mul_rpow (by linarith) (Real.rpow_nonneg hbase_pos.le _),
    rpow_cancel_two_div hbase_pos.le]
  have hm₁0 : ((m₁ : ℝ) + 2) ≠ 0 := by positivity
  have hm₂0 : ((m₂ : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hm₁0, hm₂0]
  ring

/-- `paramAC3` parametrizes `arcAC3` for `y₀ < 0`. -/
theorem paramAC3_mem_arcAC3 {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    paramAC3 m₁ m₂ y₀ s ∈ arcAC3 m₁ m₂ y₀ := by
  have h1s : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * s ^ (m₂ + 2) := by
    have : s ^ (m₂ + 2) ≤ 1 := pow_le_one₀ hs0 hs1
    linarith
  have h1s_pos : 0 < 1 - (1 / 2 : ℝ) * s ^ (m₂ + 2) := by linarith
  have hxc_pos := vertexC3X_pos (m₁ := m₁) (m₂ := m₂) hy₀
  have hre0 : 0 ≤ (paramAC3 m₁ m₂ y₀ s).re := by
    simp only [paramAC3_apply]; exact mul_nonneg hxc_pos.le (sq_nonneg _)
  have hre1 : (paramAC3 m₁ m₂ y₀ s).re ≤ vertexC3X m₁ m₂ y₀ := by
    simp only [paramAC3_apply]
    have hsq : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [hxc_pos]
  have him : (paramAC3 m₁ m₂ y₀ s).im ≤ 0 := by
    simp only [paramAC3_apply]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg h1s_pos.le _)
  rw [arcAC3_def]
  refine ⟨hre0, hre1, him, ?_⟩
  simp only [paramAC3_apply]
  have h_neg_y : -(2 * y₀ * (1 - (1 / 2 : ℝ) * s ^ (m₂ + 2)) ^ ((2 : ℝ) / (m₁ + 2))) =
      (-2 * y₀) * (1 - (1 / 2 : ℝ) * s ^ (m₂ + 2)) ^ ((2 : ℝ) / (m₁ + 2)) := by ring
  rw [h_neg_y, Real.mul_rpow (by linarith) (Real.rpow_nonneg h1s_pos.le _),
    rpow_cancel_two_div h1s_pos.le, Real.mul_rpow hxc_pos.le (sq_nonneg _),
    rpow_sq_half_add_two hs0 m₂]
  have hxc_pow : (vertexC3X m₁ m₂ y₀) ^ (((m₂ : ℝ) + 2) / 2) =
      (1 / 2 : ℝ) * (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)) * (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := by
    rw [vertexC3X_def]
    exact rpow_cancel_two_div
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  rw [hxc_pow]
  have hm₁0 : ((m₁ : ℝ) + 2) ≠ 0 := by positivity
  have hm₂0 : ((m₂ : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hm₁0, hm₂0]
  ring

/-- `paramBC3` parametrizes `arcBC3` for `y₀ < 0`. -/
theorem paramBC3_mem_arcBC3 {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    paramBC3 m₁ m₂ y₀ t ∈ arcBC3 m₁ m₂ y₀ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hxc_pos := vertexC3X_pos (m₁ := m₁) (m₂ := m₂) hy₀
  have hyc_neg := vertexC3Y_neg (m₁ := m₁) hy₀
  have hre0 : 0 ≤ (paramBC3 m₁ m₂ y₀ t).re := by
    simp only [paramBC3_apply]; exact mul_nonneg hxc_pos.le (pow_nonneg h1t _)
  have hre1 : (paramBC3 m₁ m₂ y₀ t).re ≤ vertexC3X m₁ m₂ y₀ := by
    simp only [paramBC3_apply]
    have hpow : (1 - t) ^ (m₁ + 2) ≤ 1 := pow_le_one₀ h1t (by linarith)
    nlinarith [hxc_pos]
  have him : (paramBC3 m₁ m₂ y₀ t).im ≤ 0 := by
    simp only [paramBC3_apply]; exact mul_nonpos_of_nonpos_of_nonneg hyc_neg.le (pow_nonneg h1t _)
  rw [arcBC3_def]
  refine ⟨hre0, hre1, him, ?_⟩
  simp only [paramBC3_apply]
  have hy_pos : 0 < -vertexC3Y m₁ y₀ := by linarith
  have h_neg_y : -(vertexC3Y m₁ y₀ * (1 - t) ^ (m₂ + 2)) =
      (-vertexC3Y m₁ y₀) * (1 - t) ^ (m₂ + 2) := by ring
  rw [h_neg_y, Real.mul_rpow hy_pos.le (pow_nonneg h1t _),
    Real.mul_rpow hxc_pos.le (pow_nonneg h1t _)]
  have hyc_pow : (-vertexC3Y m₁ y₀) ^ (((m₁ : ℝ) + 2) / 2) =
      (1 / 2 : ℝ) * (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := by
    have hny : -vertexC3Y m₁ y₀ = (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₁ + 2)) * (-2 * y₀) := by
      rw [vertexC3Y_def]; ring
    rw [hny, Real.mul_rpow (by positivity) (by linarith), rpow_cancel_two_div (by norm_num)]
  have hxc_pow : (vertexC3X m₁ m₂ y₀) ^ (((m₂ : ℝ) + 2) / 2) =
      (1 / 2 : ℝ) * (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)) * (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := by
    rw [vertexC3X_def]
    exact rpow_cancel_two_div
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
  have ht_pow_y : ((1 - t) ^ (m₂ + 2)) ^ (((m₁ : ℝ) + 2) / 2) =
      (1 - t) ^ (((m₁ : ℝ) + 2) * (((m₂ : ℝ) + 2) / 2)) := by
    rw [← Real.rpow_natCast (1 - t) (m₂ + 2), ← Real.rpow_mul h1t]
    congr 1; push_cast; ring
  have ht_pow_x : ((1 - t) ^ (m₁ + 2)) ^ (((m₂ : ℝ) + 2) / 2) =
      (1 - t) ^ (((m₁ : ℝ) + 2) * (((m₂ : ℝ) + 2) / 2)) := by
    rw [← Real.rpow_natCast (1 - t) (m₁ + 2), ← Real.rpow_mul h1t]; push_cast; rfl
  rw [hyc_pow, hxc_pow, ht_pow_y, ht_pow_x]
  have hm₁0 : ((m₁ : ℝ) + 2) ≠ 0 := by positivity
  have hm₂0 : ((m₂ : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hm₁0, hm₂0]

/-- `C¹` regularity of `paramAC1` on `[0, 1]`. -/
theorem contDiff_paramAC1 (m₁ m₂ : ℕ) (x₀ : ℝ) :
    ContDiffOn ℝ 1 (paramAC1 m₁ m₂ x₀) (Icc 0 1) := by
  have heq : paramAC1 m₁ m₂ x₀ =
      fun s ↦ ⟨2 * x₀ * (1 - (1 / 2 : ℝ) * s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)),
        vertexC1Y m₁ m₂ x₀ * s ^ 2⟩ :=
    funext (paramAC1_apply m₁ m₂ x₀)
  rw [heq]
  refine contDiffOn_complex_mk (contDiffOn_const.mul ?_)
    (contDiffOn_const.mul (contDiff_id.pow 2).contDiffOn)
  refine ContDiffOn.rpow
    (contDiffOn_const.sub (contDiffOn_const.mul (contDiff_id.pow (m₁ + 2)).contDiffOn))
    contDiffOn_const (fun s hs ↦ ?_)
  have hs_pow : s ^ (m₁ + 2) ≤ 1 := pow_le_one₀ hs.1 hs.2
  linarith

/-- Global `C¹` regularity of `paramBC1`. -/
theorem contDiff_paramBC1 (m₁ m₂ : ℕ) (x₀ : ℝ) : ContDiff ℝ 1 (paramBC1 m₁ m₂ x₀) := by
  have heq : paramBC1 m₁ m₂ x₀ =
      fun t ↦ ⟨vertexC1X m₂ x₀ * (1 - t) ^ (m₁ + 2),
        vertexC1Y m₁ m₂ x₀ * (1 - t) ^ (m₂ + 2)⟩ :=
    funext (paramBC1_apply m₁ m₂ x₀)
  rw [heq]
  exact contDiff_complex_mk
    (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow (m₁ + 2)))
    (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow (m₂ + 2)))

/-- Global `C¹` regularity of `paramBC2`. -/
theorem contDiff_paramBC2 (m₁ m₂ : ℕ) (x₀ : ℝ) : ContDiff ℝ 1 (paramBC2 m₁ m₂ x₀) := by
  have heq : paramBC2 m₁ m₂ x₀ =
      fun t ↦ ⟨vertexC2X m₂ x₀ * t ^ (m₁ + 2), vertexC2Y m₁ m₂ x₀ * t ^ (m₂ + 2)⟩ :=
    funext (paramBC2_apply m₁ m₂ x₀)
  rw [heq]
  exact contDiff_complex_mk (contDiff_const.mul (contDiff_id.pow (m₁ + 2)))
    (contDiff_const.mul (contDiff_id.pow (m₂ + 2)))

/-- `C¹` regularity of `paramAC2` on `[0, 1]`. -/
theorem contDiff_paramAC2 (m₁ m₂ : ℕ) (x₀ : ℝ) :
    ContDiffOn ℝ 1 (paramAC2 m₁ m₂ x₀) (Icc 0 1) := by
  have heq : paramAC2 m₁ m₂ x₀ =
      fun s ↦ ⟨2 * x₀ * (1 - (1 / 2 : ℝ) * (1 - s) ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)),
        vertexC2Y m₁ m₂ x₀ * (1 - s) ^ 2⟩ :=
    funext (paramAC2_apply m₁ m₂ x₀)
  rw [heq]
  refine contDiffOn_complex_mk (contDiffOn_const.mul ?_)
    (contDiffOn_const.mul ((contDiff_const.sub contDiff_id).pow 2).contDiffOn)
  refine ContDiffOn.rpow
    (contDiffOn_const.sub
      (contDiffOn_const.mul ((contDiff_const.sub contDiff_id).pow (m₁ + 2)).contDiffOn))
    contDiffOn_const (fun s hs ↦ ?_)
  have hs_pow : (1 - s) ^ (m₁ + 2) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hs.2) (by linarith [hs.1])
  linarith

/-- `C¹` regularity of `paramAC3` on `[0, 1]`. -/
theorem contDiff_paramAC3 (m₁ m₂ : ℕ) (y₀ : ℝ) :
    ContDiffOn ℝ 1 (paramAC3 m₁ m₂ y₀) (Icc 0 1) := by
  have heq : paramAC3 m₁ m₂ y₀ =
      fun s ↦ ⟨vertexC3X m₁ m₂ y₀ * s ^ 2,
        2 * y₀ * (1 - (1 / 2 : ℝ) * s ^ (m₂ + 2)) ^ ((2 : ℝ) / (m₁ + 2))⟩ :=
    funext (paramAC3_apply m₁ m₂ y₀)
  rw [heq]
  refine contDiffOn_complex_mk (contDiffOn_const.mul (contDiff_id.pow 2).contDiffOn)
    (contDiffOn_const.mul ?_)
  refine ContDiffOn.rpow
    (contDiffOn_const.sub (contDiffOn_const.mul (contDiff_id.pow (m₂ + 2)).contDiffOn))
    contDiffOn_const (fun s hs ↦ ?_)
  have hs_pow : s ^ (m₂ + 2) ≤ 1 := pow_le_one₀ hs.1 hs.2
  linarith

/-- Global `C¹` regularity of `paramBC3`. -/
theorem contDiff_paramBC3 (m₁ m₂ : ℕ) (y₀ : ℝ) : ContDiff ℝ 1 (paramBC3 m₁ m₂ y₀) := by
  have heq : paramBC3 m₁ m₂ y₀ =
      fun t ↦ ⟨vertexC3X m₁ m₂ y₀ * (1 - t) ^ (m₁ + 2),
        vertexC3Y m₁ y₀ * (1 - t) ^ (m₂ + 2)⟩ :=
    funext (paramBC3_apply m₁ m₂ y₀)
  rw [heq]
  exact contDiff_complex_mk
    (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow (m₁ + 2)))
    (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow (m₂ + 2)))

end CharacteristicCurves

end Papers.arxiv_2411_03970
