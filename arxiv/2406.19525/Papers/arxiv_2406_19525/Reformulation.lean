module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, Arnaud. G. Malan, "An Energy
   Stable Nonlinear Incompressible Multi-Phase Flow Formulation", arXiv:2406.19525v2,
   https://arxiv.org/abs/2406.19525, DOI: https://doi.org/10.1016/j.jcp.2024.113685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Skew-Symmetric Square-Root-Density Reformulation of Two-Phase VOF Flow

Formalization of Section 2 of Jan Nordström and Arnaud G. Malan, *An Energy Stable Nonlinear
Incompressible Multi-Phase Flow Formulation* (`arXiv:2406.19525v2`), under standard Lean axioms
on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Mixture properties: `mixtureDensity`, `mixtureViscosity`, `volumeFractionOfDensity`,
  `mixtureDensity_pos`, `partialDeriv_mixtureDensity`, `deriv_mixtureDensity`.
- Stress and flux operators: `viscousStress`, `totalStress`, `fluxTensorS`, `fluxVecS`.
- Transformed variables and matrices: `transformedState`, `densityOfState`, `velocityOfState`,
  `pressureOfState`, `tildeIMatrix`, `tildeAMatrix`, `tildeBMatrix`,
  `sum_partialDeriv_tildeAMatrix_eq_zero_iff`.
- Governing PDEs and equivalences: `IsClassicalVOFAt`, `IsClassicalVOFSolutionOn`,
  `IsDensityVOFAt`, `IsDensityVOFSolutionOn`, `IsSqrtDensityVOFAt`,
  `IsSqrtDensityVOFSolutionOn`, `IsSkewSymmetricVOFAt`, `IsSkewSymmetricVOFSolutionOn`,
  `isClassicalVOFAt_iff_isDensityVOFAt`, `isDensityVOFAt_iff_isSqrtDensityVOFAt`,
  `isSqrtDensityVOFAt_iff_isSkewSymmetricVOFAt`,
  `isClassicalVOFSolutionOn_iff_isSkewSymmetricVOFSolutionOn`.
- Smooth 2D solutions: `stagnationVel`, `stagnationPressure`,
  `isClassicalVOFSolutionOn_stagnation`, `isSkewSymmetricVOFSolutionOn_stagnation`,
  `poiseuilleVel`, `poiseuillePressure`, `isClassicalVOFSolutionOn_poiseuille`,
  `isSkewSymmetricVOFSolutionOn_poiseuille`, `stratifiedAlpha`,
  `isClassicalVOFSolutionOn_stratified`, `isSkewSymmetricVOFSolutionOn_stratified`.

## Source correspondence

- `VOF.v21_clean.tex`, Section 2 (lines 162–217): Eqs. (2.1)–(2.4) and Remark 2.1.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2406_19525
open ContinuousLinearMap Filter PaperLib.Analysis.PDE Set TopologicalSpace
open scoped Matrix Topology
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

section CoordHelpers
private lemma partialDeriv_eq_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₂ → F} {f' : E₂ →L[ℝ] F} {x : E₂} (hf : HasFDerivAt f f' x) (j : Fin 2) :
    partialDeriv j f x = f' (EuclideanSpace.single j 1) := by rw [partialDeriv_apply, hf.fderiv]
private lemma partialDeriv_comp_coord {g : ℝ → ℝ} {g' : ℝ} {x : E₂}
    (k j : Fin 2) (hg : HasDerivAt g g' (x k)) :
    partialDeriv j (fun y : E₂ ↦ g (y k)) x = if j = k then g' else 0 := by
  have hf : HasFDerivAt (fun y : E₂ ↦ g (y k)) (g' • EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  rw [partialDeriv_eq_of_hasFDerivAt hf j, smul_apply, smul_eq_mul]
  change g' * (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) k) = if j = k then g' else 0
  by_cases hjk : j = k <;> simp [hjk]
private lemma differentiableAt_comp_coord {g : ℝ → ℝ} {g' : ℝ} {x : E₂}
    (k : Fin 2) (hg : HasDerivAt g g' (x k)) : DifferentiableAt ℝ (fun y : E₂ ↦ g (y k)) x :=
  (hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt :
    HasFDerivAt (fun y : E₂ ↦ g (y k)) _ x).differentiableAt
private lemma hasDerivAt_linear (c a r : ℝ) : HasDerivAt (fun s : ℝ ↦ c + a * s) a r := by
  convert ((hasDerivAt_id' r).const_mul a).const_add c using 1; ring
private lemma hasDerivAt_const_mul_id (a r : ℝ) : HasDerivAt (fun s : ℝ ↦ a * s) a r := by
  simpa only [zero_add] using hasDerivAt_linear 0 a r
private lemma partialDeriv_affine_scalar (c m : ℝ) (f : E₂ → ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ c + m * f y) x = m * partialDeriv j f x := by
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · rw [partialDeriv_eq_of_hasFDerivAt ((hf.hasFDerivAt.const_mul m).const_add c) j,
        smul_apply, smul_eq_mul, partialDeriv_apply]
    · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ c + m * f y) x := fun h ↦ hf <| by
        refine ((h.sub_const c).const_mul m⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ ?_); dsimp only; field_simp [hm]; ring
      rw [partialDeriv_apply, partialDeriv_apply, fderiv_zero_of_not_differentiableAt hf,
        fderiv_zero_of_not_differentiableAt hnot]; simp
end CoordHelpers

/-! ### 1. Two-Phase Volume-Averaged Mixture Properties -/

section MixtureProperties
/-- Volume-averaged mixture density `ρ = α ρ_l + (1 - α) ρ_g`. -/
def mixtureDensity (ρL ρG α : ℝ) : ℝ := α * ρL + (1 - α) * ρG
theorem mixtureDensity_def (ρL ρG α : ℝ) : mixtureDensity ρL ρG α = α * ρL + (1 - α) * ρG := by rfl
/-- Affine form `ρ_g + (ρ_l - ρ_g) α` of `mixtureDensity`. -/
theorem mixtureDensity_eq_add_mul_sub (ρL ρG α : ℝ) :
    mixtureDensity ρL ρG α = ρG + (ρL - ρG) * α := by rw [mixtureDensity_def]; ring
@[simp, grind =] theorem mixtureDensity_zero (ρL ρG : ℝ) : mixtureDensity ρL ρG 0 = ρG := by
  rw [mixtureDensity_def]; ring
@[simp, grind =] theorem mixtureDensity_one (ρL ρG : ℝ) : mixtureDensity ρL ρG 1 = ρL := by
  rw [mixtureDensity_def]; ring
@[simp, grind =] theorem mixtureDensity_self (ρ α : ℝ) : mixtureDensity ρ ρ α = ρ := by
  rw [mixtureDensity_def]; ring

/-- Volume-averaged mixture dynamic viscosity `μ = α μ_l + (1 - α) μ_g`. -/
def mixtureViscosity (μL μG α : ℝ) : ℝ := α * μL + (1 - α) * μG
theorem mixtureViscosity_def (μL μG α : ℝ) : mixtureViscosity μL μG α = α * μL + (1 - α) * μG :=
  by rfl
/-- Affine form `μ_g + (μ_l - μ_g) α` of `mixtureViscosity`. -/
theorem mixtureViscosity_eq_add_mul_sub (μL μG α : ℝ) :
    mixtureViscosity μL μG α = μG + (μL - μG) * α := mixtureDensity_eq_add_mul_sub μL μG α
@[simp, grind =] theorem mixtureViscosity_zero (μL μG : ℝ) : mixtureViscosity μL μG 0 = μG :=
  mixtureDensity_zero μL μG
@[simp, grind =] theorem mixtureViscosity_one (μL μG : ℝ) : mixtureViscosity μL μG 1 = μL :=
  mixtureDensity_one μL μG
@[simp, grind =] theorem mixtureViscosity_self (μ α : ℝ) : mixtureViscosity μ μ α = μ :=
  mixtureDensity_self μ α

/-- Inverse recovery `α = (ρ - ρ_g) / (ρ_l - ρ_g)` of liquid volume fraction from density `ρ`. -/
noncomputable def volumeFractionOfDensity (ρL ρG ρ : ℝ) : ℝ := (ρ - ρG) / (ρL - ρG)
theorem volumeFractionOfDensity_def (ρL ρG ρ : ℝ) :
    volumeFractionOfDensity ρL ρG ρ = (ρ - ρG) / (ρL - ρG) := by rfl
@[simp, grind =] theorem volumeFractionOfDensity_gas (ρL ρG : ℝ) :
    volumeFractionOfDensity ρL ρG ρG = 0 := by rw [volumeFractionOfDensity_def, sub_self, zero_div]
/-- At pure liquid density `ρ = ρL` with `ρL ≠ ρG`, `volumeFractionOfDensity` recovers `1`. -/
theorem volumeFractionOfDensity_liquid {ρL ρG : ℝ} (h : ρL ≠ ρG) :
    volumeFractionOfDensity ρL ρG ρL = 1 := by
  rw [volumeFractionOfDensity_def, div_self (sub_ne_zero.mpr h)]

/-- Nonnegativity of `mixtureDensity ρL ρG α` for nonnegative phase densities and `α ∈ [0, 1]`. -/
theorem mixtureDensity_nonneg {ρL ρG α : ℝ} (hL : 0 ≤ ρL) (hG : 0 ≤ ρG) (hα : α ∈ Icc (0 : ℝ) 1) :
    0 ≤ mixtureDensity ρL ρG α :=
  add_nonneg (mul_nonneg hα.1 hL) (mul_nonneg (sub_nonneg.mpr hα.2) hG)
/-- Strict positivity of `mixtureDensity ρL ρG α` for positive phase densities and `α ∈ [0, 1]`. -/
theorem mixtureDensity_pos {ρL ρG α : ℝ} (hL : 0 < ρL) (hG : 0 < ρG) (hα : α ∈ Icc (0 : ℝ) 1) :
    0 < mixtureDensity ρL ρG α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · simp [hG]
  · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos hL) (mul_nonneg (sub_nonneg.mpr hα.2) hG.le)
/-- Nonnegativity of `mixtureViscosity μL μG α` for nonnegative viscosities and `α ∈ [0, 1]`. -/
theorem mixtureViscosity_nonneg {μL μG α : ℝ} (hL : 0 ≤ μL) (hG : 0 ≤ μG) (hα : α ∈ Icc (0 : ℝ) 1) :
    0 ≤ mixtureViscosity μL μG α := mixtureDensity_nonneg hL hG hα
/-- Strict positivity of `mixtureViscosity μL μG α` for positive viscosities and `α ∈ [0, 1]`. -/
theorem mixtureViscosity_pos {μL μG α : ℝ} (hL : 0 < μL) (hG : 0 < μG) (hα : α ∈ Icc (0 : ℝ) 1) :
    0 < mixtureViscosity μL μG α := mixtureDensity_pos hL hG hα

/-- Recovering `α` from `mixtureDensity ρL ρG α` when `ρL ≠ ρG`. -/
@[simp, grind =] theorem volumeFractionOfDensity_mixtureDensity {ρL ρG : ℝ} (h : ρL ≠ ρG) (α : ℝ) :
    volumeFractionOfDensity ρL ρG (mixtureDensity ρL ρG α) = α := by
  rw [volumeFractionOfDensity_def, mixtureDensity_eq_add_mul_sub]; field_simp [sub_ne_zero.mpr h]
  ring
/-- Recovering `ρ` from `volumeFractionOfDensity ρL ρG ρ` when `ρL ≠ ρG`. -/
@[simp, grind =] theorem mixtureDensity_volumeFractionOfDensity {ρL ρG : ℝ} (h : ρL ≠ ρG) (ρ : ℝ) :
    mixtureDensity ρL ρG (volumeFractionOfDensity ρL ρG ρ) = ρ := by
  rw [mixtureDensity_eq_add_mul_sub, volumeFractionOfDensity_def]; field_simp [sub_ne_zero.mpr h]
  ring
/-- When `ρG < ρL`, `volumeFractionOfDensity ρL ρG ρ ∈ [0, 1]` iff `ρ ∈ [ρG, ρL]`. -/
theorem volumeFractionOfDensity_mem_Icc_iff {ρL ρG ρ : ℝ} (h : ρG < ρL) :
    volumeFractionOfDensity ρL ρG ρ ∈ Icc (0 : ℝ) 1 ↔ ρ ∈ Icc ρG ρL := by
  have hpos : 0 < ρL - ρG := sub_pos.mpr h
  rw [volumeFractionOfDensity_def, mem_Icc, mem_Icc, div_nonneg_iff, div_le_one hpos]
  exact ⟨fun ⟨h1, h3⟩ ↦ ⟨by rcases h1 with ⟨a, _⟩ | ⟨_, b⟩ <;> linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨sub_nonneg.mpr h1, hpos.le⟩, by linarith⟩⟩

/-- Spatial coordinate partial derivative chain rule for `mixtureDensity`. -/
theorem partialDeriv_mixtureDensity (ρL ρG : ℝ) (α : E₂ → ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ mixtureDensity ρL ρG (α y)) x = (ρL - ρG) * partialDeriv j α x := by
  simpa only [mixtureDensity_eq_add_mul_sub] using partialDeriv_affine_scalar ρG (ρL - ρG) α j x
/-- Spatial coordinate partial derivative chain rule for `mixtureViscosity`. -/
theorem partialDeriv_mixtureViscosity (μL μG : ℝ) (α : E₂ → ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ mixtureViscosity μL μG (α y)) x = (μL - μG) * partialDeriv j α x :=
  partialDeriv_mixtureDensity μL μG α j x
/-- Temporal `HasDerivAt` chain rule for `mixtureDensity`. -/
theorem hasDerivAt_mixtureDensity (ρL ρG : ℝ) {α : ℝ → ℝ} {α' t : ℝ} (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s ↦ mixtureDensity ρL ρG (α s)) ((ρL - ρG) * α') t := by
  simpa only [mixtureDensity_eq_add_mul_sub] using (hα.const_mul (ρL - ρG)).const_add ρG
/-- Temporal `HasDerivAt` chain rule for `mixtureViscosity`. -/
theorem hasDerivAt_mixtureViscosity (μL μG : ℝ) {α : ℝ → ℝ} {α' t : ℝ} (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s ↦ mixtureViscosity μL μG (α s)) ((μL - μG) * α') t :=
  hasDerivAt_mixtureDensity μL μG hα
/-- Temporal `deriv` chain rule for `mixtureDensity`. -/
theorem deriv_mixtureDensity (ρL ρG : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ mixtureDensity ρL ρG (α s)) t = (ρL - ρG) * deriv α t := by
  simp only [mixtureDensity_eq_add_mul_sub, deriv_const_add, deriv_const_mul_field]
/-- Temporal `deriv` chain rule for `mixtureViscosity`. -/
theorem deriv_mixtureViscosity (μL μG : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ mixtureViscosity μL μG (α s)) t = (μL - μG) * deriv α t :=
  deriv_mixtureDensity μL μG α t
private lemma volumeFractionOfDensity_eq_affine (ρL ρG ρ : ℝ) :
    volumeFractionOfDensity ρL ρG ρ = -ρG / (ρL - ρG) + (ρL - ρG)⁻¹ * ρ := by
  rw [volumeFractionOfDensity_def]; ring
/-- Spatial coordinate partial derivative chain rule for `volumeFractionOfDensity`. -/
theorem partialDeriv_volumeFractionOfDensity (ρL ρG : ℝ) (ρ : E₂ → ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ volumeFractionOfDensity ρL ρG (ρ y)) x =
      partialDeriv j ρ x / (ρL - ρG) := by
  simp only [volumeFractionOfDensity_eq_affine, partialDeriv_affine_scalar, div_eq_inv_mul]
/-- Temporal `deriv` chain rule for `volumeFractionOfDensity`. -/
theorem deriv_volumeFractionOfDensity (ρL ρG : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ volumeFractionOfDensity ρL ρG (ρ s)) t = deriv ρ t / (ρL - ρG) := by
  simp only [volumeFractionOfDensity_eq_affine, deriv_const_add, deriv_const_mul_field,
    div_eq_inv_mul]
end MixtureProperties

/-! ### 2. Viscous Stress, Total Stress, and Flux Tensors/Vectors -/

section StressAndFlux
variable (μ p : E₂ → ℝ) (u : E₂ → E₂)
section AtPoint
variable (x : E₂)
/-- Viscous stress tensor `τ*_{ij}(x) = μ(x) (∂_j u_i(x) + ∂_i u_j(x))`. -/
noncomputable def viscousStress : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ μ x * (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x)
theorem viscousStress_def : viscousStress μ u x = Matrix.of fun i j ↦
    μ x * (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x) := by rfl
@[simp, grind =] theorem viscousStress_apply (i j : Fin 2) : viscousStress μ u x i j =
    μ x * (partialDeriv j (fun y ↦ u y i) x + partialDeriv i (fun y ↦ u y j) x) := by rfl
/-- The viscous stress tensor `τ*(x)` is symmetric at every point `x`. -/
theorem isSymm_viscousStress : (viscousStress μ u x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, viscousStress_apply, add_comm]
@[simp] theorem viscousStress_transpose : (viscousStress μ u x)ᵀ = viscousStress μ u x :=
  (isSymm_viscousStress μ u x).eq
/-- Identification `viscousStress μ u x = (2 * μ x) • symmGrad u x`. -/
theorem viscousStress_eq_two_smul_symmGrad : viscousStress μ u x = (2 * μ x) • symmGrad u x := by
  ext i j; rw [viscousStress_apply, Matrix.smul_apply, symmGrad_apply, smul_eq_mul]; ring
/-- Total Cauchy stress tensor `τ(x) = τ*(x) - p(x) I`. -/
noncomputable def totalStress : Matrix (Fin 2) (Fin 2) ℝ :=
  viscousStress μ u x - p x • (1 : Matrix (Fin 2) (Fin 2) ℝ)
theorem totalStress_def :
    totalStress μ p u x = viscousStress μ u x - p x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
@[simp, grind =] theorem totalStress_apply (i j : Fin 2) :
    totalStress μ p u x i j = viscousStress μ u x i j - if i = j then p x else 0 := by
  rw [totalStress_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
/-- The total Cauchy stress tensor `τ(x)` is symmetric at every point `x`. -/
theorem isSymm_totalStress : (totalStress μ p u x).IsSymm :=
  (isSymm_viscousStress μ u x).sub (Matrix.isSymm_one.smul (p x))
@[simp] theorem totalStress_transpose : (totalStress μ p u x)ᵀ = totalStress μ p u x :=
  (isSymm_totalStress μ p u x).eq
/-- The `3 × 2` flux matrix `S(x)` with rows `τ_{1j}`, `τ_{2j}`, and `-u_j`. -/
noncomputable def fluxTensorS : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![totalStress μ p u x 0, totalStress μ p u x 1, fun j ↦ -u x j]
theorem fluxTensorS_def : fluxTensorS μ p u x =
    Matrix.of ![totalStress μ p u x 0, totalStress μ p u x 1, fun j ↦ -u x j] := by rfl
@[simp, grind =] theorem fluxTensorS_zero (j : Fin 2) :
    fluxTensorS μ p u x 0 j = totalStress μ p u x 0 j := by rfl
@[simp, grind =] theorem fluxTensorS_one (j : Fin 2) :
    fluxTensorS μ p u x 1 j = totalStress μ p u x 1 j := by rfl
@[simp, grind =] theorem fluxTensorS_two (j : Fin 2) : fluxTensorS μ p u x 2 j = -u x j := by rfl
/-- Row `i.castSucc` (`i : Fin 2`) of `fluxTensorS` equals row `i` of `totalStress`. -/
theorem fluxTensorS_castSucc (i j : Fin 2) :
    fluxTensorS μ p u x i.castSucc j = totalStress μ p u x i j := by fin_cases i <;> rfl
end AtPoint
/-- Four-component directional flux vector `S_j(x) = (0, τ_{1j}(x), τ_{2j}(x), -u_j(x))ᵀ`. -/
noncomputable def fluxVecS (j : Fin 2) (x : E₂) : Fin 4 → ℝ :=
  ![0, totalStress μ p u x 0 j, totalStress μ p u x 1 j, -u x j]
theorem fluxVecS_def (j : Fin 2) (x : E₂) :
    fluxVecS μ p u j x = ![0, totalStress μ p u x 0 j, totalStress μ p u x 1 j, -u x j] := by rfl
@[simp, grind =] theorem fluxVecS_zero (j : Fin 2) (x : E₂) : fluxVecS μ p u j x 0 = 0 := by rfl
@[simp, grind =] theorem fluxVecS_one (j : Fin 2) (x : E₂) :
    fluxVecS μ p u j x 1 = totalStress μ p u x 0 j := by rfl
@[simp, grind =] theorem fluxVecS_two (j : Fin 2) (x : E₂) :
    fluxVecS μ p u j x 2 = totalStress μ p u x 1 j := by rfl
@[simp, grind =] theorem fluxVecS_three (j : Fin 2) (x : E₂) : fluxVecS μ p u j x 3 = -u x j :=
  by rfl
/-- Components `1, 2, 3` of `fluxVecS` match column `j` of `fluxTensorS`. -/
theorem fluxVecS_succ (j : Fin 2) (x : E₂) (a : Fin 3) :
    fluxVecS μ p u j x a.succ = fluxTensorS μ p u x a j := by fin_cases a <;> rfl
end StressAndFlux
/-! ### 3. Square-Root-Density State Vector `Φ` and System Matrices `Ĩ`, `Ã_j`, `B̃` -/
section TransformedVariablesAndMatrices

/-- Square-root-density state vector `Φ = [√ρ, √ρ u_0, √ρ u_1, p]ᵀ`. -/
noncomputable def transformedState (ρ : ℝ) (u : E₂) (p : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt ρ, Real.sqrt ρ * u 0, Real.sqrt ρ * u 1, p]
theorem transformedState_def (ρ : ℝ) (u : E₂) (p : ℝ) :
    transformedState ρ u p = ![Real.sqrt ρ, Real.sqrt ρ * u 0, Real.sqrt ρ * u 1, p] := by rfl
@[simp, grind =] theorem transformedState_zero (ρ : ℝ) (u : E₂) (p : ℝ) :
    transformedState ρ u p 0 = Real.sqrt ρ := by rfl
@[simp, grind =] theorem transformedState_one (ρ : ℝ) (u : E₂) (p : ℝ) :
    transformedState ρ u p 1 = Real.sqrt ρ * u 0 := by rfl
@[simp, grind =] theorem transformedState_two (ρ : ℝ) (u : E₂) (p : ℝ) :
    transformedState ρ u p 2 = Real.sqrt ρ * u 1 := by rfl
@[simp, grind =] theorem transformedState_three (ρ : ℝ) (u : E₂) (p : ℝ) :
    transformedState ρ u p 3 = p := by rfl
/-- Momentum components `1` and `2` of `transformedState ρ u p` equal `√ρ * u i`. -/
theorem transformedState_castSucc_succ (ρ : ℝ) (u : E₂) (p : ℝ) (i : Fin 2) :
    transformedState ρ u p i.castSucc.succ = Real.sqrt ρ * u i := by fin_cases i <;> rfl

/-- Density `ρ = ϕ_0²` recovered from a state vector `Φ : Fin 4 → ℝ`. -/
def densityOfState (Φ : Fin 4 → ℝ) : ℝ := Φ 0 ^ 2
theorem densityOfState_def (Φ : Fin 4 → ℝ) : densityOfState Φ = Φ 0 ^ 2 := by rfl
/-- `densityOfState Φ` is always nonnegative. -/
theorem densityOfState_nonneg (Φ : Fin 4 → ℝ) : 0 ≤ densityOfState Φ := sq_nonneg (Φ 0)
/-- `densityOfState Φ` is strictly positive whenever `Φ 0 ≠ 0`. -/
theorem densityOfState_pos {Φ : Fin 4 → ℝ} (h : Φ 0 ≠ 0) : 0 < densityOfState Φ :=
  sq_pos_of_ne_zero h

/-- Velocity `u = (ϕ_1 / ϕ_0, ϕ_2 / ϕ_0)` recovered from a state vector `Φ`. -/
noncomputable def velocityOfState (Φ : Fin 4 → ℝ) : E₂ := WithLp.toLp 2 ![Φ 1 / Φ 0, Φ 2 / Φ 0]
theorem velocityOfState_def (Φ : Fin 4 → ℝ) :
    velocityOfState Φ = WithLp.toLp 2 ![Φ 1 / Φ 0, Φ 2 / Φ 0] := by rfl
@[simp, grind =] theorem velocityOfState_zero (Φ : Fin 4 → ℝ) : velocityOfState Φ 0 = Φ 1 / Φ 0 :=
  by rfl
@[simp, grind =] theorem velocityOfState_one (Φ : Fin 4 → ℝ) : velocityOfState Φ 1 = Φ 2 / Φ 0 :=
  by rfl
/-- Component `i : Fin 2` of `velocityOfState Φ` equals `Φ (i.castSucc.succ) / Φ 0`. -/
theorem velocityOfState_apply (Φ : Fin 4 → ℝ) (i : Fin 2) :
    velocityOfState Φ i = Φ i.castSucc.succ / Φ 0 := by fin_cases i <;> rfl

/-- Pressure `p = ϕ_3` recovered from a state vector `Φ`. -/
def pressureOfState (Φ : Fin 4 → ℝ) : ℝ := Φ 3
theorem pressureOfState_def (Φ : Fin 4 → ℝ) : pressureOfState Φ = Φ 3 := by rfl
/-- Round-trip recovery of `ρ` from `transformedState ρ u p` for `0 ≤ ρ`. -/
@[simp, grind =] theorem densityOfState_transformedState {ρ : ℝ} (hρ : 0 ≤ ρ) (u : E₂) (p : ℝ) :
    densityOfState (transformedState ρ u p) = ρ := by
  rw [densityOfState_def, transformedState_zero, Real.sq_sqrt hρ]
/-- Round-trip recovery of `u` from `transformedState ρ u p` for `0 < ρ`. -/
@[simp, grind =] theorem velocityOfState_transformedState {ρ : ℝ} (hρ : 0 < ρ) (u : E₂) (p : ℝ) :
    velocityOfState (transformedState ρ u p) = u := by
  ext i; fin_cases i <;> simp [(Real.sqrt_pos.mpr hρ).ne']
/-- Round-trip recovery of `p` from `transformedState ρ u p`. -/
@[simp, grind =] theorem pressureOfState_transformedState (ρ : ℝ) (u : E₂) (p : ℝ) :
    pressureOfState (transformedState ρ u p) = p := by rfl
/-- Round-trip recovery of `Φ` when `0 < Φ 0`. -/
@[simp, grind =] theorem transformedState_ofState {Φ : Fin 4 → ℝ} (hΦ : 0 < Φ 0) :
    transformedState (densityOfState Φ) (velocityOfState Φ) (pressureOfState Φ) = Φ := by
  have hsqrt : Real.sqrt (densityOfState Φ) = Φ 0 := by rw [densityOfState_def, Real.sqrt_sq hΦ.le]
  ext a; fin_cases a <;> simp [hsqrt, mul_div_cancel₀ _ hΦ.ne', pressureOfState_def]

/-- Singular temporal mass matrix `Ĩ = diag(1, 1, 1, 0)`. -/
def tildeIMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, 0]
theorem tildeIMatrix_def : tildeIMatrix = Matrix.diagonal ![1, 1, 1, 0] := by rfl
/-- Diagonal advection matrix `Ã_j(u) = diag(u_j, u_j, u_j, 0)`. -/
def tildeAMatrix (u : E₂) (j : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![u j, u j, u j, 0]
theorem tildeAMatrix_def (u : E₂) (j : Fin 2) :
    tildeAMatrix u j = Matrix.diagonal ![u j, u j, u j, 0] := by rfl
/-- Diagonal right-hand-side scaling matrix `B̃(ϕ_0) = diag(0, 1 / ϕ_0, 1 / ϕ_0, 1)`. -/
noncomputable def tildeBMatrix (φ₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![0, 1 / φ₀, 1 / φ₀, 1]
theorem tildeBMatrix_def (φ₀ : ℝ) : tildeBMatrix φ₀ = Matrix.diagonal ![0, 1 / φ₀, 1 / φ₀, 1] :=
  by rfl
/-- `tildeIMatrix` is symmetric. -/
theorem isSymm_tildeIMatrix : tildeIMatrix.IsSymm := Matrix.isSymm_diagonal _
@[simp] theorem tildeIMatrix_transpose : tildeIMatrixᵀ = tildeIMatrix := isSymm_tildeIMatrix.eq
/-- `tildeAMatrix u j` is symmetric. -/
theorem isSymm_tildeAMatrix (u : E₂) (j : Fin 2) : (tildeAMatrix u j).IsSymm :=
  Matrix.isSymm_diagonal _
@[simp] theorem tildeAMatrix_transpose (u : E₂) (j : Fin 2) :
    (tildeAMatrix u j)ᵀ = tildeAMatrix u j := (isSymm_tildeAMatrix u j).eq
/-- `tildeBMatrix φ₀` is symmetric. -/
theorem isSymm_tildeBMatrix (φ₀ : ℝ) : (tildeBMatrix φ₀).IsSymm := Matrix.isSymm_diagonal _
@[simp] theorem tildeBMatrix_transpose (φ₀ : ℝ) : (tildeBMatrix φ₀)ᵀ = tildeBMatrix φ₀ :=
  (isSymm_tildeBMatrix φ₀).eq
@[simp, grind =] theorem tildeIMatrix_mulVec (v : Fin 4 → ℝ) :
    tildeIMatrix *ᵥ v = ![v 0, v 1, v 2, 0] := by
  ext a; rw [tildeIMatrix_def, Matrix.mulVec_diagonal]; fin_cases a <;> simp
@[simp, grind =] theorem tildeAMatrix_mulVec (u : E₂) (j : Fin 2) (v : Fin 4 → ℝ) :
    tildeAMatrix u j *ᵥ v = ![u j * v 0, u j * v 1, u j * v 2, 0] := by
  ext a; rw [tildeAMatrix_def, Matrix.mulVec_diagonal]; fin_cases a <;> simp
@[simp, grind =] theorem tildeBMatrix_mulVec (φ₀ : ℝ) (v : Fin 4 → ℝ) :
    tildeBMatrix φ₀ *ᵥ v = ![0, v 1 / φ₀, v 2 / φ₀, v 3] := by
  ext a; rw [tildeBMatrix_def, Matrix.mulVec_diagonal]; fin_cases a <;> simp [div_eq_inv_mul]

/-- Explicit diagonal form of `∑ j, ∂_j Ã_j(u)(x)` in terms of `spatialDiv u x`. -/
theorem sum_partialDeriv_tildeAMatrix_eq (u : E₂ → E₂) (x : E₂) :
    (∑ j : Fin 2, Matrix.of fun a b ↦ partialDeriv j (fun y ↦ tildeAMatrix (u y) j a b) x) =
      Matrix.diagonal ![spatialDiv u x, spatialDiv u x, spatialDiv u x, 0] := by
  ext a b; rw [Matrix.sum_apply, spatialDiv_apply]
  by_cases hab : a = b
  · subst hab; rw [Matrix.diagonal_apply_eq]; fin_cases a <;> simp [tildeAMatrix_def]
  · rw [Matrix.diagonal_apply_ne _ hab]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [tildeAMatrix_def, Matrix.diagonal_apply_ne _ hab]
/-- Matrix divergence `∑ j, ∂_j Ã_j(u)(x)` vanishes iff `spatialDiv u x = 0`. -/
theorem sum_partialDeriv_tildeAMatrix_eq_zero_iff (u : E₂ → E₂) (x : E₂) :
    (∑ j : Fin 2, Matrix.of fun a b ↦ partialDeriv j (fun y ↦ tildeAMatrix (u y) j a b) x) = 0 ↔
      spatialDiv u x = 0 := by
  rw [sum_partialDeriv_tildeAMatrix_eq]
  refine ⟨fun h ↦ by simpa using congr_fun (congr_fun h 0) 0, fun hdiv ↦ ?_⟩
  rw [hdiv]; ext a b; by_cases hab : a = b
  · subst hab; fin_cases a <;> simp
  · simp [Matrix.diagonal_apply_ne _ hab]
end TransformedVariablesAndMatrices

/-! ### 4. Governing PDE Formulations and Bidirectional Equivalence Chain -/
section GoverningFormulations

/-- Pointwise classical one-fluid VOF equations at `(x, t)`:
`∂_t α + u_j ∂_j α = 0`, `∂_t u_i + u_j ∂_j u_i = ∂_j τ_{ij} / ρ`, and `∂_j u_j = 0`. -/
def IsClassicalVOFAt (ρL ρG μL μG : ℝ) (α : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ)
    (x : E₂) (t : ℝ) : Prop :=
  deriv (fun s ↦ α x s) t + ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ α y t) x = 0 ∧
    (∀ i : Fin 2, deriv (fun s ↦ u x s i) t +
        ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ u y t i) x =
      (∑ j : Fin 2, partialDeriv j (fun y ↦ totalStress (fun z ↦ mixtureViscosity μL μG (α z t))
        (fun z ↦ p z t) (fun z ↦ u z t) y i j) x) / mixtureDensity ρL ρG (α x t)) ∧
    spatialDiv (fun y ↦ u y t) x = 0
@[grind =] theorem isClassicalVOFAt_iff (ρL ρG μL μG : ℝ) (α : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂)
    (p : E₂ → ℝ → ℝ) (x : E₂) (t : ℝ) :
    IsClassicalVOFAt ρL ρG μL μG α u p x t ↔
      deriv (fun s ↦ α x s) t + ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ α y t) x = 0 ∧
        (∀ i : Fin 2, deriv (fun s ↦ u x s i) t +
            ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ u y t i) x =
          (∑ j : Fin 2, partialDeriv j
            (fun y ↦ totalStress (fun z ↦ mixtureViscosity μL μG (α z t))
              (fun z ↦ p z t) (fun z ↦ u z t) y i j) x) / mixtureDensity ρL ρG (α x t)) ∧
        spatialDiv (fun y ↦ u y t) x = 0 := by exact Iff.rfl

/-- Domain-level classical one-fluid VOF solution predicate on `Ω × Tset`. -/
def IsClassicalVOFSolutionOn (ρL ρG μL μG : ℝ) (α : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂)
    (p : E₂ → ℝ → ℝ) (Ω : Set E₂) (Tset : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Tset, IsClassicalVOFAt ρL ρG μL μG α u p x t
@[grind =] theorem isClassicalVOFSolutionOn_iff (ρL ρG μL μG : ℝ) (α : E₂ → ℝ → ℝ)
    (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ) (Ω : Set E₂) (Tset : Set ℝ) :
    IsClassicalVOFSolutionOn ρL ρG μL μG α u p Ω Tset ↔
      ∀ x ∈ Ω, ∀ t ∈ Tset, IsClassicalVOFAt ρL ρG μL μG α u p x t := by exact Iff.rfl
/-- Pointwise density-form VOF equations at `(x, t)`:
`∂_t ρ + u_j ∂_j ρ = 0`, `∂_t u_i + u_j ∂_j u_i = ∂_j S_{ij} / ρ`, and `0 = ∂_j S_{3j}`. -/
def IsDensityVOFAt (ρ μ : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ) (x : E₂) (t : ℝ) : Prop :=
  deriv (fun s ↦ ρ x s) t + ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ ρ y t) x = 0 ∧
    (∀ i : Fin 2, deriv (fun s ↦ u x s i) t +
        ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ u y t i) x =
      (∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS (fun z ↦ μ z t) (fun z ↦ p z t)
        (fun z ↦ u z t) y i.castSucc j) x) / ρ x t) ∧
    0 = ∑ j : Fin 2, partialDeriv j
      (fun y ↦ fluxTensorS (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y 2 j) x
@[grind =] theorem isDensityVOFAt_iff (ρ μ : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ)
    (x : E₂) (t : ℝ) : IsDensityVOFAt ρ μ u p x t ↔
      deriv (fun s ↦ ρ x s) t + ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ ρ y t) x = 0 ∧
        (∀ i : Fin 2, deriv (fun s ↦ u x s i) t +
            ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ u y t i) x =
          (∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS (fun z ↦ μ z t) (fun z ↦ p z t)
            (fun z ↦ u z t) y i.castSucc j) x) / ρ x t) ∧
        0 = ∑ j : Fin 2, partialDeriv j
          (fun y ↦ fluxTensorS (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y 2 j) x :=
  by exact Iff.rfl
/-- Domain-level density-form VOF solution predicate on `Ω × Tset`. -/
def IsDensityVOFSolutionOn (ρ μ : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ)
    (Ω : Set E₂) (Tset : Set ℝ) : Prop := ∀ x ∈ Ω, ∀ t ∈ Tset, IsDensityVOFAt ρ μ u p x t
@[grind =] theorem isDensityVOFSolutionOn_iff (ρ μ : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂)
    (p : E₂ → ℝ → ℝ) (Ω : Set E₂) (Tset : Set ℝ) :
    IsDensityVOFSolutionOn ρ μ u p Ω Tset ↔
      ∀ x ∈ Ω, ∀ t ∈ Tset, IsDensityVOFAt ρ μ u p x t := by exact Iff.rfl
/-- Pointwise square-root-density VOF equations at `(x, t)` in `Φ = [ϕ_0, ϕ_1, ϕ_2, ϕ_3]ᵀ`. -/
def IsSqrtDensityVOFAt (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ) (x : E₂) (t : ℝ) : Prop :=
  deriv (fun s ↦ Φ x s 0) t +
      ∑ j : Fin 2, velocityOfState (Φ x t) j * partialDeriv j (fun y ↦ Φ y t 0) x = 0 ∧
    (∀ i : Fin 2, deriv (fun s ↦ Φ x s i.castSucc.succ) t +
        ∑ j : Fin 2, velocityOfState (Φ x t) j * partialDeriv j (fun y ↦ Φ y t i.castSucc.succ) x =
      (∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS (fun z ↦ μ z t)
        (fun z ↦ pressureOfState (Φ z t)) (fun z ↦ velocityOfState (Φ z t)) y i.castSucc j) x) /
        Φ x t 0) ∧
    0 = ∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS (fun z ↦ μ z t)
      (fun z ↦ pressureOfState (Φ z t)) (fun z ↦ velocityOfState (Φ z t)) y 2 j) x
@[grind =] theorem isSqrtDensityVOFAt_iff (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ)
    (x : E₂) (t : ℝ) : IsSqrtDensityVOFAt μ Φ x t ↔
      deriv (fun s ↦ Φ x s 0) t +
          ∑ j : Fin 2, velocityOfState (Φ x t) j * partialDeriv j (fun y ↦ Φ y t 0) x = 0 ∧
        (∀ i : Fin 2, deriv (fun s ↦ Φ x s i.castSucc.succ) t +
            ∑ j : Fin 2, velocityOfState (Φ x t) j *
              partialDeriv j (fun y ↦ Φ y t i.castSucc.succ) x =
          (∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS (fun z ↦ μ z t)
            (fun z ↦ pressureOfState (Φ z t)) (fun z ↦ velocityOfState (Φ z t)) y i.castSucc j) x) /
            Φ x t 0) ∧
        0 = ∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS (fun z ↦ μ z t)
          (fun z ↦ pressureOfState (Φ z t)) (fun z ↦ velocityOfState (Φ z t)) y 2 j) x :=
  by exact Iff.rfl
/-- Domain-level square-root-density VOF solution predicate on `Ω × Tset`. -/
def IsSqrtDensityVOFSolutionOn (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ)
    (Ω : Set E₂) (Tset : Set ℝ) : Prop := ∀ x ∈ Ω, ∀ t ∈ Tset, IsSqrtDensityVOFAt μ Φ x t
@[grind =] theorem isSqrtDensityVOFSolutionOn_iff (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ)
    (Ω : Set E₂) (Tset : Set ℝ) :
    IsSqrtDensityVOFSolutionOn μ Φ Ω Tset ↔
      ∀ x ∈ Ω, ∀ t ∈ Tset, IsSqrtDensityVOFAt μ Φ x t := by exact Iff.rfl
/-- Pointwise skew-symmetric matrix-vector VOF system at `(x, t)`:
`Ĩ ∂_t Φ + (1 / 2) ∑_j [∂_j (Ã_j Φ) + Ã_j ∂_j Φ] = B̃ ∂_j S_j`. -/
def IsSkewSymmetricVOFAt (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ) (x : E₂) (t : ℝ) : Prop :=
  tildeIMatrix *ᵥ (fun a ↦ deriv (fun s ↦ Φ x s a) t) + (1 / 2 : ℝ) • ∑ j : Fin 2,
      ((fun a ↦ partialDeriv j (fun y ↦ (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
        tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
          (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x)) =
    tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, (fun a ↦ partialDeriv j
      (fun y ↦ fluxVecS (fun z ↦ μ z t) (fun z ↦ pressureOfState (Φ z t))
        (fun z ↦ velocityOfState (Φ z t)) j y a) x)
@[simp, grind =] theorem isSkewSymmetricVOFAt_iff (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ)
    (x : E₂) (t : ℝ) : IsSkewSymmetricVOFAt μ Φ x t ↔
      tildeIMatrix *ᵥ (fun a ↦ deriv (fun s ↦ Φ x s a) t) + (1 / 2 : ℝ) • ∑ j : Fin 2,
          ((fun a ↦ partialDeriv j
              (fun y ↦ (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
            tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
              (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x)) =
        tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, (fun a ↦ partialDeriv j
          (fun y ↦ fluxVecS (fun z ↦ μ z t) (fun z ↦ pressureOfState (Φ z t))
            (fun z ↦ velocityOfState (Φ z t)) j y a) x) := by exact Iff.rfl
/-- Domain-level skew-symmetric matrix-vector VOF solution predicate on `Ω × Tset`. -/
def IsSkewSymmetricVOFSolutionOn (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ)
    (Ω : Set E₂) (Tset : Set ℝ) : Prop := ∀ x ∈ Ω, ∀ t ∈ Tset, IsSkewSymmetricVOFAt μ Φ x t
@[grind =] theorem isSkewSymmetricVOFSolutionOn_iff (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ)
    (Ω : Set E₂) (Tset : Set ℝ) :
    IsSkewSymmetricVOFSolutionOn μ Φ Ω Tset ↔
      ∀ x ∈ Ω, ∀ t ∈ Tset, IsSkewSymmetricVOFAt μ Φ x t := by exact Iff.rfl

private lemma zero_eq_sum_fluxTensorS_two_iff (μ p : E₂ → ℝ) (u : E₂ → E₂) (x : E₂) :
    (0 = ∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS μ p u y 2 j) x) ↔ spatialDiv u x = 0 := by
  simp only [fluxTensorS_two, partialDeriv_neg, Finset.sum_neg_distrib, spatialDiv_apply]
  constructor <;> intro h <;> linarith
/-- Forward Step 1 (valid unconditionally, even when `ρL = ρG`). -/
theorem IsClassicalVOFAt.isDensityVOFAt {ρL ρG μL μG : ℝ} {α : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂}
    {p : E₂ → ℝ → ℝ} {x : E₂} {t : ℝ} (h : IsClassicalVOFAt ρL ρG μL μG α u p x t) :
    IsDensityVOFAt (fun y s ↦ mixtureDensity ρL ρG (α y s))
      (fun y s ↦ mixtureViscosity μL μG (α y s)) u p x t := by
  rcases h with ⟨hα, hu, hdiv⟩
  refine ⟨?_, fun i ↦ by simpa only [fluxTensorS_castSucc] using hu i,
    (zero_eq_sum_fluxTensorS_two_iff _ _ _ x).mpr hdiv⟩
  simp only [deriv_mixtureDensity, partialDeriv_mixtureDensity]
  rw [Fin.sum_univ_two] at hα ⊢; linear_combination (ρL - ρG) * hα
/-- Step 1 bidirectional equivalence (`ρL ≠ ρG`) between classical and density-form VOF. -/
theorem isClassicalVOFAt_iff_isDensityVOFAt {ρL ρG : ℝ} (hρ_ne : ρL ≠ ρG) (μL μG : ℝ)
    (α : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ) (x : E₂) (t : ℝ) :
    IsClassicalVOFAt ρL ρG μL μG α u p x t ↔
      IsDensityVOFAt (fun y s ↦ mixtureDensity ρL ρG (α y s))
        (fun y s ↦ mixtureViscosity μL μG (α y s)) u p x t := by
  refine ⟨IsClassicalVOFAt.isDensityVOFAt, fun ⟨hρ, hu, hdiv⟩ ↦ ?_⟩
  refine ⟨?_, fun i ↦ by simpa only [fluxTensorS_castSucc] using hu i,
    (zero_eq_sum_fluxTensorS_two_iff _ _ _ x).mp hdiv⟩
  simp only [deriv_mixtureDensity, partialDeriv_mixtureDensity] at hρ
  rw [Fin.sum_univ_two] at hρ ⊢
  have hmul : (ρL - ρG) * (deriv (fun s ↦ α x s) t +
      (u x t 0 * partialDeriv 0 (fun y ↦ α y t) x +
        u x t 1 * partialDeriv 1 (fun y ↦ α y t) x)) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hρ_ne)
/-- Inverse Step 1 starting from a density field `ρ` via `volumeFractionOfDensity` (`ρL ≠ ρG`). -/
theorem isDensityVOFAt_iff_isClassicalVOFAt_volumeFraction {ρL ρG : ℝ} (hρ_ne : ρL ≠ ρG)
    (μL μG : ℝ) (ρ : E₂ → ℝ → ℝ) (u : E₂ → ℝ → E₂) (p : E₂ → ℝ → ℝ) (x : E₂) (t : ℝ) :
    IsDensityVOFAt ρ (fun y s ↦ mixtureViscosity μL μG (volumeFractionOfDensity ρL ρG (ρ y s)))
        u p x t ↔
      IsClassicalVOFAt ρL ρG μL μG (fun y s ↦ volumeFractionOfDensity ρL ρG (ρ y s)) u p x t := by
  have hrec : (fun y s ↦ mixtureDensity ρL ρG (volumeFractionOfDensity ρL ρG (ρ y s))) = ρ := by
    funext y s; exact mixtureDensity_volumeFractionOfDensity hρ_ne (ρ y s)
  simpa only [hrec] using (isClassicalVOFAt_iff_isDensityVOFAt hρ_ne μL μG
    (fun y s ↦ volumeFractionOfDensity ρL ρG (ρ y s)) u p x t).symm
/-- Spatial Fréchet differentiability of `y ↦ transformedState (ρ y) (u y) (p y)` at `x`. -/
theorem differentiableAt_transformedState {ρ p : E₂ → ℝ} {u : E₂ → E₂} {x : E₂}
    (hρ_pos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x)
    (hp : DifferentiableAt ℝ p x) :
    DifferentiableAt ℝ (fun y ↦ transformedState (ρ y) (u y) (p y)) x := by
  rw [differentiableAt_pi]
  have hsqrt := hρ.sqrt hρ_pos.ne'; have hui := (differentiableAt_piLp 2).mp hu
  intro a; fin_cases a
  · exact hsqrt
  · exact hsqrt.fun_mul (hui 0)
  · exact hsqrt.fun_mul (hui 1)
  · exact hp
private lemma fluxTensorS_transformedState_eventuallyEq {ρ μ : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂}
    {p : E₂ → ℝ → ℝ} {x : E₂} {t : ℝ}
    (hρ_pos : 0 < ρ x t) (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (a : Fin 3) (j : Fin 2) :
    (fun y ↦ fluxTensorS (fun z ↦ μ z t)
        (fun z ↦ pressureOfState (transformedState (ρ z t) (u z t) (p z t)))
        (fun z ↦ velocityOfState (transformedState (ρ z t) (u z t) (p z t))) y a j) =ᶠ[𝓝 x]
      (fun y ↦ fluxTensorS (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y a j) := by
  set Φ := fun z ↦ transformedState (ρ z t) (u z t) (p z t)
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp (hρ_x.continuousAt (Ioi_mem_nhds hρ_pos))
  filter_upwards [hV_open.mem_nhds hxV] with y hyV
  have hvel : (fun z ↦ velocityOfState (Φ z)) =ᶠ[𝓝 y] (fun z ↦ u z t) := by
    filter_upwards [hV_open.mem_nhds hyV] with z hzV
    exact velocityOfState_transformedState (hV_sub hzV) (u z t) (p z t)
  have hvisc : viscousStress (fun z ↦ μ z t) (fun z ↦ velocityOfState (Φ z)) y =
      viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y := by
    ext i k; simp only [viscousStress_apply]
    rw [partialDeriv_congr_nhds k (hvel.mono fun z hz ↦ congr_arg (· i) hz),
      partialDeriv_congr_nhds i (hvel.mono fun z hz ↦ congr_arg (· k) hz)]
  have htot : totalStress (fun z ↦ μ z t) (fun z ↦ pressureOfState (Φ z))
      (fun z ↦ velocityOfState (Φ z)) y = totalStress (fun z ↦ μ z t) (fun z ↦ p z t)
        (fun z ↦ u z t) y := by
    simp only [totalStress_def, hvisc, Φ, pressureOfState_transformedState]
  fin_cases a
  · exact congr_fun (congr_fun htot 0) j
  · exact congr_fun (congr_fun htot 1) j
  · exact congr_arg (fun w : E₂ ↦ -w j) hvel.self_of_nhds

/-- Step 2 bidirectional equivalence between density-form and square-root-density VOF. -/
theorem isDensityVOFAt_iff_isSqrtDensityVOFAt {ρ μ : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂}
    {p : E₂ → ℝ → ℝ} {x : E₂} {t : ℝ} (hρ_pos : 0 < ρ x t)
    (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ x s) t) (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t) (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    IsDensityVOFAt ρ μ u p x t ↔
      IsSqrtDensityVOFAt μ (fun y s ↦ transformedState (ρ y s) (u y s) (p y s)) x t := by
  let Φ := fun y s ↦ transformedState (ρ y s) (u y s) (p y s)
  have hsqrt_ne : Real.sqrt (ρ x t) ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
  have h2sqrt_ne : 2 * Real.sqrt (ρ x t) ≠ 0 := mul_ne_zero two_ne_zero hsqrt_ne
  have hd_x_phi0 : ∀ j : Fin 2, partialDeriv j (fun y ↦ Real.sqrt (ρ y t)) x =
      partialDeriv j (fun y ↦ ρ y t) x / (2 * Real.sqrt (ρ x t)) := fun j ↦ by
    rw [partialDeriv_eq_of_hasFDerivAt (hρ_x.hasFDerivAt.sqrt hρ_pos.ne') j, smul_apply,
      smul_eq_mul, partialDeriv_apply, one_div_mul_eq_div]
  have hmass_iff : (deriv (fun s ↦ Real.sqrt (ρ x s)) t + ∑ j : Fin 2, u x t j *
      partialDeriv j (fun y ↦ Real.sqrt (ρ y t)) x = 0) ↔
      deriv (fun s ↦ ρ x s) t + ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ ρ y t) x = 0 := by
    rw [(hρ_t.hasDerivAt.sqrt hρ_pos.ne').deriv, Fin.sum_univ_two, Fin.sum_univ_two,
      hd_x_phi0 0, hd_x_phi0 1]
    have hfac : deriv (fun s ↦ ρ x s) t / (2 * Real.sqrt (ρ x t)) +
        (u x t 0 * (partialDeriv 0 (fun y ↦ ρ y t) x / (2 * Real.sqrt (ρ x t))) +
          u x t 1 * (partialDeriv 1 (fun y ↦ ρ y t) x / (2 * Real.sqrt (ρ x t)))) =
        (deriv (fun s ↦ ρ x s) t + (u x t 0 * partialDeriv 0 (fun y ↦ ρ y t) x +
          u x t 1 * partialDeriv 1 (fun y ↦ ρ y t) x)) / (2 * Real.sqrt (ρ x t)) := by ring
    rw [hfac, div_eq_zero_iff]; exact ⟨fun h ↦ h.resolve_right h2sqrt_ne, Or.inl⟩
  have hmom_rel : ∀ i : Fin 2, deriv (fun s ↦ Φ x s i.castSucc.succ) t +
      ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ Φ y t i.castSucc.succ) x =
      u x t i * (deriv (fun s ↦ Real.sqrt (ρ x s)) t +
          ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ Real.sqrt (ρ y t)) x) +
        Real.sqrt (ρ x t) * (deriv (fun s ↦ u x s i) t +
          ∑ j : Fin 2, u x t j * partialDeriv j (fun y ↦ u y t i) x) := fun i ↦ by
    have hui_t := (differentiableAt_piLp 2).mp hu_t i
    have hui_x := (differentiableAt_piLp 2).mp hu_x i
    simp only [Φ, transformedState_castSucc_succ]
    rw [(((hρ_t.sqrt hρ_pos.ne').hasDerivAt.fun_mul hui_t.hasDerivAt).deriv), Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, partialDeriv_fun_mul 0 (hρ_x.sqrt hρ_pos.ne') hui_x,
      partialDeriv_fun_mul 1 (hρ_x.sqrt hρ_pos.ne') hui_x]; ring
  have hrhs_eq : ∀ a : Fin 3, (∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS (fun z ↦ μ z t)
      (fun z ↦ pressureOfState (Φ z t)) (fun z ↦ velocityOfState (Φ z t)) y a j) x) =
      ∑ j : Fin 2, partialDeriv j
        (fun y ↦ fluxTensorS (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y a j) x :=
    fun a ↦ Finset.sum_congr rfl fun j _ ↦
      partialDeriv_congr_nhds j (fluxTensorS_transformedState_eventuallyEq hρ_pos hρ_x a j)
  have hsq : Real.sqrt (ρ x t) * Real.sqrt (ρ x t) = ρ x t := Real.mul_self_sqrt hρ_pos.le
  have hdiv_sqrt : ∀ s : ℝ, Real.sqrt (ρ x t) * (s / ρ x t) = s / Real.sqrt (ρ x t) := fun s ↦ by
    rw [mul_div_assoc', div_eq_div_iff hρ_pos.ne' hsqrt_ne]
    linear_combination s * hsq
  change IsDensityVOFAt ρ μ u p x t ↔ IsSqrtDensityVOFAt μ Φ x t
  rw [isDensityVOFAt_iff, isSqrtDensityVOFAt_iff]
  simp only [Φ, transformedState_zero, velocityOfState_transformedState hρ_pos, hrhs_eq]
  refine ⟨fun ⟨hρ_eq, hu_eq, hdiv_eq⟩ ↦ ?_, fun ⟨hphi0, hphii, hdiv_eq⟩ ↦ ?_⟩
  · have hphi0 := hmass_iff.mpr hρ_eq
    exact ⟨hphi0, fun i ↦ by rw [hmom_rel i, hphi0, mul_zero, zero_add, hu_eq i, hdiv_sqrt],
      hdiv_eq⟩
  · refine ⟨hmass_iff.mp hphi0, fun i ↦ ?_, hdiv_eq⟩
    have hi := hphii i; rw [hmom_rel i, hphi0, mul_zero, zero_add] at hi
    have hmul := congr_arg (· * Real.sqrt (ρ x t)) hi; dsimp only at hmul
    rw [div_mul_cancel₀ _ hsqrt_ne] at hmul; rw [eq_div_iff hρ_pos.ne', ← hsq]; linarith

/-- Step 3 bidirectional equivalence between square-root-density and skew-symmetric VOF. -/
theorem isSqrtDensityVOFAt_iff_isSkewSymmetricVOFAt {μ : E₂ → ℝ → ℝ} {Φ : E₂ → ℝ → Fin 4 → ℝ}
    {x : E₂} {t : ℝ} (hΦ0 : 0 < Φ x t 0) (hΦ_x : DifferentiableAt ℝ (fun y ↦ Φ y t) x) :
    IsSqrtDensityVOFAt μ Φ x t ↔ IsSkewSymmetricVOFAt μ Φ x t := by
  let uΦ : E₂ → E₂ := fun z ↦ velocityOfState (Φ z t)
  let pΦ : E₂ → ℝ := fun z ↦ pressureOfState (Φ z t)
  let μt : E₂ → ℝ := fun z ↦ μ z t
  have hcomp_diff := differentiableAt_pi.mp hΦ_x
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ (Φ y t 0)⁻¹) x :=
    ((hasDerivAt_inv hΦ0.ne').comp_hasFDerivAt x (hcomp_diff 0).hasFDerivAt).differentiableAt
  have hu_diff : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ uΦ y j) x := fun j ↦ by
    have hfun : (fun y ↦ uΦ y j) = fun y ↦ Φ y t j.castSucc.succ * (Φ y t 0)⁻¹ :=
      funext fun y ↦ by rw [velocityOfState_apply, div_eq_mul_inv]
    rw [hfun]; exact (hcomp_diff j.castSucc.succ).fun_mul hinv_diff
  have hlhs : ∀ a : Fin 3,
      ((tildeIMatrix *ᵥ fun b ↦ deriv (fun s ↦ Φ x s b) t) + (1 / 2 : ℝ) • ∑ j : Fin 2,
        ((fun b ↦ partialDeriv j (fun y ↦ (tildeAMatrix (uΦ y) j *ᵥ Φ y t) b) x) +
          tildeAMatrix (uΦ x) j *ᵥ fun b ↦ partialDeriv j (fun y ↦ Φ y t b) x)) a.castSucc =
      deriv (fun s ↦ Φ x s a.castSucc) t +
        ((1 / 2 : ℝ) * spatialDiv uΦ x * Φ x t a.castSucc +
          ∑ j : Fin 2, uΦ x j * partialDeriv j (fun y ↦ Φ y t a.castSucc) x) := fun a ↦ by
    have hI : (tildeIMatrix *ᵥ fun b ↦ deriv (fun s ↦ Φ x s b) t) a.castSucc =
        deriv (fun s ↦ Φ x s a.castSucc) t := by fin_cases a <;> simp
    have hA_d : ∀ j : Fin 2, (tildeAMatrix (uΦ x) j *ᵥ
        fun b ↦ partialDeriv j (fun y ↦ Φ y t b) x) a.castSucc =
        uΦ x j * partialDeriv j (fun y ↦ Φ y t a.castSucc) x := fun j ↦ by fin_cases a <;> simp
    have hprod : ∀ j : Fin 2, partialDeriv j (fun y ↦ (tildeAMatrix (uΦ y) j *ᵥ Φ y t) a.castSucc)
        x = partialDeriv j (fun y ↦ uΦ y j) x * Φ x t a.castSucc +
          uΦ x j * partialDeriv j (fun y ↦ Φ y t a.castSucc) x := fun j ↦ by
      have hfun : (fun y ↦ (tildeAMatrix (uΦ y) j *ᵥ Φ y t) a.castSucc) =
          fun y ↦ uΦ y j * Φ y t a.castSucc := by funext y; fin_cases a <;> simp
      rw [hfun]; exact partialDeriv_fun_mul j (hu_diff j) (hcomp_diff a.castSucc)
    rw [Pi.add_apply, hI, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, spatialDiv_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Pi.add_apply, hprod 0, hprod 1, hA_d 0, hA_d 1]; ring
  have hlhs3 : ((tildeIMatrix *ᵥ fun b ↦ deriv (fun s ↦ Φ x s b) t) + (1 / 2 : ℝ) • ∑ j : Fin 2,
      ((fun b ↦ partialDeriv j (fun y ↦ (tildeAMatrix (uΦ y) j *ᵥ Φ y t) b) x) +
        tildeAMatrix (uΦ x) j *ᵥ fun b ↦ partialDeriv j (fun y ↦ Φ y t b) x)) 3 = 0 := by
    have hA3 : ∀ j y, (tildeAMatrix (uΦ y) j *ᵥ Φ y t) 3 = 0 := fun _ _ ↦ by
      rw [tildeAMatrix_mulVec]; rfl
    have hI3 : (tildeIMatrix *ᵥ fun b ↦ deriv (fun s ↦ Φ x s b) t) 3 = 0 := by
      rw [tildeIMatrix_mulVec]; rfl
    have hAd3 : ∀ j, (tildeAMatrix (uΦ x) j *ᵥ fun b ↦ partialDeriv j (fun y ↦ Φ y t b) x) 3 = 0 :=
      fun _ ↦ by rw [tildeAMatrix_mulVec]; rfl
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hI3, hA3, hAd3, partialDeriv_const,
      add_zero, Finset.sum_const_zero, smul_zero]
  have hrhs12 : ∀ i : Fin 2, (tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, fun b ↦
      partialDeriv j (fun y ↦ fluxVecS μt pΦ uΦ j y b) x) i.castSucc.succ =
      (∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS μt pΦ uΦ y i.castSucc j) x) / Φ x t 0 :=
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two]
  have hrhs3 : (tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, fun b ↦
      partialDeriv j (fun y ↦ fluxVecS μt pΦ uΦ j y b) x) 3 =
      ∑ j : Fin 2, partialDeriv j (fun y ↦ fluxTensorS μt pΦ uΦ y 2 j) x := by
    rw [tildeBMatrix_mulVec]
    change (∑ j : Fin 2, fun b ↦ partialDeriv j (fun y ↦ fluxVecS μt pΦ uΦ j y b) x) 3 = _
    simp only [Finset.sum_apply, fluxVecS_three, fluxTensorS_two]
  have hlhs0 := hlhs 0; rw [Fin.castSucc_zero] at hlhs0
  have hlhs1 := hlhs 1; rw [Fin.castSucc_one] at hlhs1
  have hlhs2 := hlhs 2; rw [show ((2 : Fin 3).castSucc : Fin 4) = 2 from rfl] at hlhs2
  have hrhs1 := hrhs12 0; rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hrhs1
  have hrhs2 := hrhs12 1; rw [Fin.castSucc_one, Fin.succ_one_eq_two] at hrhs2
  rw [isSkewSymmetricVOFAt_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_two]; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change IsSqrtDensityVOFAt μ Φ x t ↔ _ ∧ _ ∧ _ ∧ _
  rw [show ((2 : Fin 3).succ : Fin 4) = 3 from rfl,
    hlhs0, hlhs1, hlhs2, hlhs3, hrhs1, hrhs2, hrhs3]
  refine ⟨fun ⟨h0, hm, hdiv⟩ ↦ ?_, fun ⟨h0, h1, h2, hdiv⟩ ↦ ?_⟩
  · rw [(zero_eq_sum_fluxTensorS_two_iff μt pΦ uΦ x).mp hdiv]
    exact ⟨by simp only [mul_zero, zero_mul, zero_add, tildeBMatrix_mulVec, Matrix.cons_val_zero]
              exact h0,
      by simp only [mul_zero, zero_mul, zero_add]; exact hm 0,
      by simp only [mul_zero, zero_mul, zero_add]; exact hm 1, hdiv⟩
  · rw [(zero_eq_sum_fluxTensorS_two_iff μt pΦ uΦ x).mp hdiv] at h0 h1 h2
    simp only [mul_zero, zero_mul, zero_add, tildeBMatrix_mulVec, Matrix.cons_val_zero] at h0 h1 h2
    exact ⟨h0, Fin.forall_fin_two.mpr ⟨h1, h2⟩, hdiv⟩

/-- Forward composition from classical VOF to skew-symmetric VOF at `(x, t)`. -/
theorem IsClassicalVOFAt.isSkewSymmetricVOFAt {ρL ρG μL μG : ℝ} {α : E₂ → ℝ → ℝ}
    {u : E₂ → ℝ → E₂} {p : E₂ → ℝ → ℝ} {x : E₂} {t : ℝ}
    (hsol : IsClassicalVOFAt ρL ρG μL μG α u p x t) (hρ_pos : 0 < mixtureDensity ρL ρG (α x t))
    (hα_t : DifferentiableAt ℝ (fun s ↦ α x s) t) (hα_x : DifferentiableAt ℝ (fun y ↦ α y t) x)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t) (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hp_x : DifferentiableAt ℝ (fun y ↦ p y t) x) :
    IsSkewSymmetricVOFAt (fun y s ↦ mixtureViscosity μL μG (α y s))
      (fun y s ↦ transformedState (mixtureDensity ρL ρG (α y s)) (u y s) (p y s)) x t := by
  have hρ_x : DifferentiableAt ℝ (fun y ↦ mixtureDensity ρL ρG (α y t)) x := by
    simpa only [mixtureDensity_eq_add_mul_sub] using (hα_x.const_mul (ρL - ρG)).const_add ρG
  exact (isSqrtDensityVOFAt_iff_isSkewSymmetricVOFAt
    (Φ := fun y s ↦ transformedState (mixtureDensity ρL ρG (α y s)) (u y s) (p y s))
    (Real.sqrt_pos.mpr hρ_pos) (differentiableAt_transformedState hρ_pos hρ_x hu_x hp_x)).mp
    ((isDensityVOFAt_iff_isSqrtDensityVOFAt hρ_pos
      (hasDerivAt_mixtureDensity ρL ρG hα_t.hasDerivAt).differentiableAt hρ_x hu_t hu_x).mp
      hsol.isDensityVOFAt)

/-- Pointwise master equivalence between classical VOF and skew-symmetric VOF (`ρL ≠ ρG`). -/
theorem isClassicalVOFAt_iff_isSkewSymmetricVOFAt {ρL ρG : ℝ} (hρ_ne : ρL ≠ ρG) (μL μG : ℝ)
    {α : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂} {p : E₂ → ℝ → ℝ} {x : E₂} {t : ℝ}
    (hρ_pos : 0 < mixtureDensity ρL ρG (α x t))
    (hα_t : DifferentiableAt ℝ (fun s ↦ α x s) t) (hα_x : DifferentiableAt ℝ (fun y ↦ α y t) x)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t) (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hp_x : DifferentiableAt ℝ (fun y ↦ p y t) x) :
    IsClassicalVOFAt ρL ρG μL μG α u p x t ↔
      IsSkewSymmetricVOFAt (fun y s ↦ mixtureViscosity μL μG (α y s))
        (fun y s ↦ transformedState (mixtureDensity ρL ρG (α y s)) (u y s) (p y s)) x t := by
  have hρ_x : DifferentiableAt ℝ (fun y ↦ mixtureDensity ρL ρG (α y t)) x := by
    simpa only [mixtureDensity_eq_add_mul_sub] using (hα_x.const_mul (ρL - ρG)).const_add ρG
  exact (isClassicalVOFAt_iff_isDensityVOFAt hρ_ne μL μG α u p x t).trans <|
    (isDensityVOFAt_iff_isSqrtDensityVOFAt hρ_pos
      (hasDerivAt_mixtureDensity ρL ρG hα_t.hasDerivAt).differentiableAt hρ_x hu_t hu_x).trans <|
      isSqrtDensityVOFAt_iff_isSkewSymmetricVOFAt
        (Φ := fun y s ↦ transformedState (mixtureDensity ρL ρG (α y s)) (u y s) (p y s))
        (Real.sqrt_pos.mpr hρ_pos) (differentiableAt_transformedState hρ_pos hρ_x hu_x hp_x)

/-- Domain-level master equivalence on open `Ω` and open `Tset` (`ρL ≠ ρG`). -/
theorem isClassicalVOFSolutionOn_iff_isSkewSymmetricVOFSolutionOn
    {ρL ρG : ℝ} (hρ_ne : ρL ≠ ρG) (μL μG : ℝ) {α : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂}
    {p : E₂ → ℝ → ℝ} {Ω : Set E₂} {Tset : Set ℝ} (hΩ : IsOpen Ω) (hT : IsOpen Tset)
    (hρ_pos : ∀ x ∈ Ω, ∀ t ∈ Tset, 0 < mixtureDensity ρL ρG (α x t))
    (hα_t : ∀ x ∈ Ω, DifferentiableOn ℝ (fun s ↦ α x s) Tset)
    (hα_x : ∀ t ∈ Tset, DifferentiableOn ℝ (fun y ↦ α y t) Ω)
    (hu_t : ∀ x ∈ Ω, DifferentiableOn ℝ (fun s ↦ u x s) Tset)
    (hu_x : ∀ t ∈ Tset, DifferentiableOn ℝ (fun y ↦ u y t) Ω)
    (hp_x : ∀ t ∈ Tset, DifferentiableOn ℝ (fun y ↦ p y t) Ω) :
    IsClassicalVOFSolutionOn ρL ρG μL μG α u p Ω Tset ↔
      IsSkewSymmetricVOFSolutionOn (fun y s ↦ mixtureViscosity μL μG (α y s))
        (fun y s ↦ transformedState (mixtureDensity ρL ρG (α y s)) (u y s) (p y s)) Ω Tset := by
  simp only [isClassicalVOFSolutionOn_iff, isSkewSymmetricVOFSolutionOn_iff]
  exact forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦
    isClassicalVOFAt_iff_isSkewSymmetricVOFAt hρ_ne μL μG (hρ_pos x hx t ht)
      ((hα_t x hx).differentiableAt (hT.mem_nhds ht))
      ((hα_x t ht).differentiableAt (hΩ.mem_nhds hx))
      ((hu_t x hx).differentiableAt (hT.mem_nhds ht))
      ((hu_x t ht).differentiableAt (hΩ.mem_nhds hx))
      ((hp_x t ht).differentiableAt (hΩ.mem_nhds hx))

end GoverningFormulations

/-! ### 5. Smooth Non-Degenerate 2D Classical and Skew-Symmetric VOF Solution Families -/

section BenchmarkSolutions

private lemma differentiableAt_vec2 {f₀ f₁ : E₂ → ℝ} {x : E₂}
    (h₀ : DifferentiableAt ℝ f₀ x) (h₁ : DifferentiableAt ℝ f₁ x) :
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 ![f₀ y, f₁ y]) x :=
  (differentiableAt_piLp 2).mpr (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)

/-- Planar stagnation-point straining velocity field `u(x) = (c + a x_0, -a x_1)`. -/
def stagnationVel (c a : ℝ) (x : E₂) : E₂ := WithLp.toLp 2 ![c + a * x 0, -a * x 1]
theorem stagnationVel_def (c a : ℝ) (x : E₂) :
    stagnationVel c a x = WithLp.toLp 2 ![c + a * x 0, -a * x 1] := by rfl
@[simp, grind =] theorem stagnationVel_zero (c a : ℝ) (x : E₂) :
    stagnationVel c a x 0 = c + a * x 0 := by rfl
@[simp, grind =] theorem stagnationVel_one (c a : ℝ) (x : E₂) :
    stagnationVel c a x 1 = -a * x 1 := by rfl
/-- Bernoulli stagnation pressure field `p(x) = p_0 - (ρ_0 / 2) ((c + a x_0)² + (a x_1)²)`. -/
noncomputable def stagnationPressure (p₀ ρ₀ c a : ℝ) (x : E₂) : ℝ :=
  p₀ - (ρ₀ / 2) * ((c + a * x 0) ^ 2 + (a * x 1) ^ 2)
theorem stagnationPressure_def (p₀ ρ₀ c a : ℝ) (x : E₂) :
    stagnationPressure p₀ ρ₀ c a x = p₀ - (ρ₀ / 2) * ((c + a * x 0) ^ 2 + (a * x 1) ^ 2) := by rfl
private lemma partialDeriv_stagnationVel_zero (c a : ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ stagnationVel c a y 0) x = if j = 0 then a else 0 :=
  partialDeriv_comp_coord 0 j (hasDerivAt_linear c a (x 0))
private lemma partialDeriv_stagnationVel_one (c a : ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ stagnationVel c a y 1) x = if j = 1 then -a else 0 :=
  partialDeriv_comp_coord 1 j (hasDerivAt_const_mul_id (-a) (x 1))
/-- `stagnationVel c a` is divergence-free everywhere on `ℝ²`. -/
theorem spatialDiv_stagnationVel (c a : ℝ) (x : E₂) :
    spatialDiv (stagnationVel c a) x = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_two,
    partialDeriv_stagnationVel_zero, partialDeriv_stagnationVel_one]; simp
/-- Explicit viscous stress matrix of `stagnationVel c a` for constant viscosity `μ₀`. -/
theorem viscousStress_stagnationVel (μ₀ c a : ℝ) (x : E₂) :
    viscousStress (fun _ ↦ μ₀) (stagnationVel c a) x =
      Matrix.diagonal ![2 * μ₀ * a, -2 * μ₀ * a] := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    rw [viscousStress_apply]
  · rw [partialDeriv_stagnationVel_zero]; simp; ring
  · rw [partialDeriv_stagnationVel_zero, partialDeriv_stagnationVel_one]; simp
  · rw [partialDeriv_stagnationVel_one, partialDeriv_stagnationVel_zero]; simp
  · rw [partialDeriv_stagnationVel_one]; simp; ring
private lemma partialDeriv_stagnationPressure (p₀ ρ₀ c a : ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (stagnationPressure p₀ ρ₀ c a) x =
      if j = 0 then -(ρ₀ * a * (c + a * x 0)) else -(ρ₀ * a ^ 2 * x 1) := by
  have hf0 : HasDerivAt (fun r : ℝ ↦ p₀ + -((ρ₀ / 2) * (c + a * r) ^ 2))
      (-(ρ₀ * a * (c + a * x 0))) (x 0) := by
    convert (((hasDerivAt_linear c a (x 0)).pow 2).const_mul (ρ₀ / 2)).neg.const_add p₀ using 1
    ring
  have hf1 : HasDerivAt (fun r : ℝ ↦ -((ρ₀ / 2) * (a * r) ^ 2)) (-(ρ₀ * a ^ 2 * x 1)) (x 1) := by
    convert (((hasDerivAt_const_mul_id a (x 1)).pow 2).const_mul (ρ₀ / 2)).neg using 1; ring
  have hsplit : stagnationPressure p₀ ρ₀ c a =
      fun y ↦ (p₀ + -((ρ₀ / 2) * (c + a * y 0) ^ 2)) + (-((ρ₀ / 2) * (a * y 1) ^ 2)) := by
    funext y; rw [stagnationPressure_def]; ring
  rw [hsplit, partialDeriv_add j (differentiableAt_comp_coord 0 hf0)
    (differentiableAt_comp_coord 1 hf1), partialDeriv_comp_coord 0 j hf0,
    partialDeriv_comp_coord 1 j hf1]; fin_cases j <;> simp

/-- Stationary planar stagnation-point flow satisfies the classical VOF equations. -/
theorem isClassicalVOFSolutionOn_stagnation {ρL ρG α₀ : ℝ} (μL μG p₀ c a : ℝ)
    (hρ : 0 < mixtureDensity ρL ρG α₀) (Ω : Set E₂) (Tset : Set ℝ) :
    IsClassicalVOFSolutionOn ρL ρG μL μG (fun _ _ ↦ α₀) (fun x _ ↦ stagnationVel c a x)
      (fun x _ ↦ stagnationPressure p₀ (mixtureDensity ρL ρG α₀) c a x) Ω Tset := by
  intro x _ t _; rw [isClassicalVOFAt_iff]
  set ρ₀ := mixtureDensity ρL ρG α₀; set μ₀ := mixtureViscosity μL μG α₀
  set P := stagnationPressure p₀ ρ₀ c a; set U := stagnationVel c a
  have hdiv_tau : ∀ i : Fin 2,
      (∑ j : Fin 2, partialDeriv j (fun y ↦ totalStress (fun _ ↦ μ₀) P U y i j) x) =
        -partialDeriv i P x := fun i ↦ by
    have htot : ∀ j : Fin 2, (fun y ↦ totalStress (fun _ ↦ μ₀) P U y i j) =
        fun y ↦ Matrix.diagonal ![2 * μ₀ * a, -2 * μ₀ * a] i j +
          (-(if i = j then (1 : ℝ) else 0)) * P y := fun j ↦ by
      funext y; rw [totalStress_apply, viscousStress_stagnationVel]; split_ifs <;> ring
    rw [Fin.sum_univ_two, htot 0, htot 1, partialDeriv_affine_scalar _ _ P 0 x,
      partialDeriv_affine_scalar _ _ P 1 x]; fin_cases i <;> simp
  refine ⟨by simp, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, spatialDiv_stagnationVel c a x⟩
  · rw [Fin.sum_univ_two, hdiv_tau 0, partialDeriv_stagnationPressure,
      partialDeriv_stagnationVel_zero, partialDeriv_stagnationVel_zero]
    simp only [deriv_const, U, stagnationVel_zero, stagnationVel_one, ↓reduceIte, Fin.isValue,
      one_ne_zero]; field_simp [hρ.ne']; ring
  · rw [Fin.sum_univ_two, hdiv_tau 1, partialDeriv_stagnationPressure,
      partialDeriv_stagnationVel_one, partialDeriv_stagnationVel_one]
    simp only [deriv_const, U, stagnationVel_zero, stagnationVel_one, ↓reduceIte, Fin.isValue,
      zero_ne_one, one_ne_zero]; field_simp [hρ.ne']; ring

/-- Stationary planar stagnation-point flow satisfies the skew-symmetric VOF system. -/
theorem isSkewSymmetricVOFSolutionOn_stagnation {ρL ρG α₀ : ℝ} (μL μG p₀ c a : ℝ)
    (hρ : 0 < mixtureDensity ρL ρG α₀) (Ω : Set E₂) (Tset : Set ℝ) :
    IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity μL μG α₀)
      (fun x _ ↦ transformedState (mixtureDensity ρL ρG α₀) (stagnationVel c a x)
        (stagnationPressure p₀ (mixtureDensity ρL ρG α₀) c a x)) Ω Tset := by
  intro x hx t ht
  have hx0 := differentiableAt_comp_coord (x := x) 0 (hasDerivAt_id' (x 0))
  have hx1 := differentiableAt_comp_coord (x := x) 1 (hasDerivAt_id' (x 1))
  have hcl := isClassicalVOFSolutionOn_stagnation μL μG p₀ c a hρ Ω Tset x hx t ht
  exact hcl.isSkewSymmetricVOFAt hρ (differentiableAt_const α₀) (differentiableAt_const α₀)
    (differentiableAt_const _)
    (differentiableAt_vec2 ((hx0.const_mul a).const_add c) (hx1.const_mul (-a)))
    ((differentiableAt_const p₀).fun_sub <|
      ((((hx0.const_mul a).const_add c).pow 2).fun_add ((hx1.const_mul a).pow 2)).const_mul _)

/-- Planar Poiseuille parabolic channel velocity field `u(x) = (0, κ x_0 (1 - x_0))`. -/
def poiseuilleVel (κ : ℝ) (x : E₂) : E₂ := WithLp.toLp 2 ![0, κ * x 0 * (1 - x 0)]
theorem poiseuilleVel_def (κ : ℝ) (x : E₂) :
    poiseuilleVel κ x = WithLp.toLp 2 ![0, κ * x 0 * (1 - x 0)] := by rfl
@[simp, grind =] theorem poiseuilleVel_zero (κ : ℝ) (x : E₂) : poiseuilleVel κ x 0 = 0 := by rfl
@[simp, grind =] theorem poiseuilleVel_one (κ : ℝ) (x : E₂) :
    poiseuilleVel κ x 1 = κ * x 0 * (1 - x 0) := by rfl
/-- Linear Poiseuille channel pressure profile `p(x) = -2 μ_0 κ x_1`. -/
def poiseuillePressure (μ₀ κ : ℝ) (x : E₂) : ℝ := -2 * μ₀ * κ * x 1
theorem poiseuillePressure_def (μ₀ κ : ℝ) (x : E₂) :
    poiseuillePressure μ₀ κ x = -2 * μ₀ * κ * x 1 := by rfl
private lemma partialDeriv_poiseuilleVel_one (κ : ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (fun y ↦ poiseuilleVel κ y 1) x = if j = 0 then κ * (1 - 2 * x 0) else 0 := by
  have h2 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) (x 0) := by
    simpa only [sub_eq_add_neg, neg_one_mul] using hasDerivAt_linear 1 (-1) (x 0)
  have hd : HasDerivAt (fun r : ℝ ↦ κ * r * (1 - r)) (κ * (1 - 2 * x 0)) (x 0) := by
    convert (hasDerivAt_const_mul_id κ (x 0)).mul h2 using 1; ring
  exact partialDeriv_comp_coord 0 j hd
/-- `poiseuilleVel κ` is divergence-free everywhere on `ℝ²`. -/
theorem spatialDiv_poiseuilleVel (κ : ℝ) (x : E₂) : spatialDiv (poiseuilleVel κ) x = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_two, partialDeriv_poiseuilleVel_one]; simp
/-- Explicit viscous stress matrix of `poiseuilleVel κ` for constant viscosity `μ₀`. -/
theorem viscousStress_poiseuilleVel (μ₀ κ : ℝ) (x : E₂) :
    viscousStress (fun _ ↦ μ₀) (poiseuilleVel κ) x =
      Matrix.of fun i j ↦ if i = j then 0 else μ₀ * κ * (1 - 2 * x 0) := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    rw [viscousStress_apply]
  · simp
  · rw [partialDeriv_poiseuilleVel_one]; simp; ring
  · rw [partialDeriv_poiseuilleVel_one]; simp; ring
  · rw [partialDeriv_poiseuilleVel_one]; simp
private lemma partialDeriv_poiseuillePressure (μ₀ κ : ℝ) (j : Fin 2) (x : E₂) :
    partialDeriv j (poiseuillePressure μ₀ κ) x = if j = 1 then -2 * μ₀ * κ else 0 :=
  partialDeriv_comp_coord 1 j (hasDerivAt_const_mul_id (-2 * μ₀ * κ) (x 1))

/-- Stationary planar Poiseuille channel flow satisfies the classical VOF equations. -/
theorem isClassicalVOFSolutionOn_poiseuille (ρL ρG μL μG α₀ κ : ℝ) (Ω : Set E₂) (Tset : Set ℝ) :
    IsClassicalVOFSolutionOn ρL ρG μL μG (fun _ _ ↦ α₀) (fun x _ ↦ poiseuilleVel κ x)
      (fun x _ ↦ poiseuillePressure (mixtureViscosity μL μG α₀) κ x) Ω Tset := by
  intro x _ t _; rw [isClassicalVOFAt_iff]; set μ₀ := mixtureViscosity μL μG α₀
  have htot : ∀ k l : Fin 2,
      (fun y ↦ totalStress (fun _ ↦ μ₀) (poiseuillePressure μ₀ κ) (poiseuilleVel κ) y k l) =
        if k = l then fun y ↦ 0 + (-1 : ℝ) * poiseuillePressure μ₀ κ y
        else fun y ↦ μ₀ * κ * (1 - 2 * y 0) := fun k l ↦ by
    funext y; rw [totalStress_apply, viscousStress_poiseuilleVel]
    dsimp only [Matrix.of_apply]; split_ifs <;> simp
  have hd_shear : ∀ j : Fin 2, partialDeriv j (fun y : E₂ ↦ μ₀ * κ * (1 - 2 * y 0)) x =
      if j = 0 then -2 * μ₀ * κ else 0 := fun j ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ μ₀ * κ * (1 - 2 * r)) (-2 * μ₀ * κ) (x 0) := by
      convert (hasDerivAt_linear (μ₀ * κ) (-2 * μ₀ * κ) (x 0)) using 1; ext r; ring
    exact partialDeriv_comp_coord 0 j hd
  refine ⟨by simp, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, spatialDiv_poiseuilleVel κ x⟩
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, htot 0 0, htot 0 1]
    simp only [↓reduceIte, Fin.isValue, zero_ne_one]
    rw [partialDeriv_affine_scalar 0 (-1) (poiseuillePressure μ₀ κ) 0 x,
      partialDeriv_poiseuillePressure, hd_shear 1]; simp
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, htot 1 0, htot 1 1]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    rw [hd_shear 0, partialDeriv_affine_scalar 0 (-1) (poiseuillePressure μ₀ κ) 1 x,
      partialDeriv_poiseuillePressure, partialDeriv_poiseuilleVel_one,
      partialDeriv_poiseuilleVel_one]; simp

/-- Stationary planar Poiseuille channel flow satisfies the skew-symmetric VOF system. -/
theorem isSkewSymmetricVOFSolutionOn_poiseuille {ρL ρG α₀ : ℝ} (μL μG κ : ℝ)
    (hρ : 0 < mixtureDensity ρL ρG α₀) (Ω : Set E₂) (Tset : Set ℝ) :
    IsSkewSymmetricVOFSolutionOn (fun _ _ ↦ mixtureViscosity μL μG α₀)
      (fun x _ ↦ transformedState (mixtureDensity ρL ρG α₀) (poiseuilleVel κ x)
        (poiseuillePressure (mixtureViscosity μL μG α₀) κ x)) Ω Tset := by
  intro x hx t ht
  have hx0 := differentiableAt_comp_coord (x := x) 0 (hasDerivAt_id' (x 0))
  have hx1 := differentiableAt_comp_coord (x := x) 1 (hasDerivAt_id' (x 1))
  have hcl := isClassicalVOFSolutionOn_poiseuille ρL ρG μL μG α₀ κ Ω Tset x hx t ht
  exact hcl.isSkewSymmetricVOFAt hρ (differentiableAt_const α₀) (differentiableAt_const α₀)
    (differentiableAt_const _)
    (differentiableAt_vec2 (differentiableAt_const 0)
      ((hx0.const_mul κ).fun_mul ((differentiableAt_const 1).fun_sub hx0)))
    (hx1.const_mul (-2 * mixtureViscosity μL μG α₀ * κ))

/-- Spatially varying two-phase stratified liquid volume-fraction profile `(1 + sin(x_1)) / 2`. -/
noncomputable def stratifiedAlpha (x : E₂) : ℝ := (1 + Real.sin (x 1)) / 2
theorem stratifiedAlpha_def (x : E₂) : stratifiedAlpha x = (1 + Real.sin (x 1)) / 2 := by rfl
/-- `stratifiedAlpha x` lies in `[0, 1]` at every `x ∈ ℝ²`. -/
theorem stratifiedAlpha_mem_Icc (x : E₂) : stratifiedAlpha x ∈ Icc (0 : ℝ) 1 := by
  rw [stratifiedAlpha_def, mem_Icc]
  exact ⟨by linarith [Real.neg_one_le_sin (x 1)], by linarith [Real.sin_le_one (x 1)]⟩
/-- `stratifiedAlpha` is non-constant (`stratifiedAlpha 0 = 1 / 2` and `1` at `(0, π / 2)`). -/
theorem stratifiedAlpha_nonconst :
    stratifiedAlpha 0 = 1 / 2 ∧ stratifiedAlpha (WithLp.toLp 2 ![0, Real.pi / 2]) = 1 := by
  simp [stratifiedAlpha_def]
private lemma partialDeriv_stratifiedAlpha (j : Fin 2) (x : E₂) :
    partialDeriv j stratifiedAlpha x = if j = 1 then Real.cos (x 1) / 2 else 0 :=
  partialDeriv_comp_coord 1 j (((Real.hasDerivAt_sin (x 1)).const_add 1).div_const (2 : ℝ))
/-- Non-constant two-phase stratified advection satisfies the classical VOF equations. -/
theorem isClassicalVOFSolutionOn_stratified (ρL ρG μL μG U₀ p₀ : ℝ) (Ω : Set E₂) (Tset : Set ℝ) :
    IsClassicalVOFSolutionOn ρL ρG μL μG (fun x _ ↦ stratifiedAlpha x)
      (fun _ _ ↦ WithLp.toLp 2 ![U₀, 0]) (fun _ _ ↦ p₀) Ω Tset := by
  intro x _ t _
  have htot : ∀ i j : Fin 2,
      (fun y ↦ totalStress (fun z ↦ mixtureViscosity μL μG (stratifiedAlpha z))
        (fun _ ↦ p₀) (fun _ ↦ WithLp.toLp 2 ![U₀, 0]) y i j) = fun _ ↦ -(if i = j then p₀ else 0) :=
    fun i j ↦ by funext y; rw [totalStress_apply, viscousStress_apply]; simp
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_two, partialDeriv_stratifiedAlpha, partialDeriv_stratifiedAlpha]; simp
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, htot i 0, htot i 1]; simp
  · rw [spatialDiv_apply, Fin.sum_univ_two]; simp
/-- Non-constant two-phase stratified flow (`0 < ρL`, `0 < ρG`) satisfies skew-symmetric VOF. -/
theorem isSkewSymmetricVOFSolutionOn_stratified {ρL ρG : ℝ} (μL μG U₀ p₀ : ℝ)
    (hL : 0 < ρL) (hG : 0 < ρG) (Ω : Set E₂) (Tset : Set ℝ) :
    IsSkewSymmetricVOFSolutionOn (fun x _ ↦ mixtureViscosity μL μG (stratifiedAlpha x))
      (fun x _ ↦ transformedState (mixtureDensity ρL ρG (stratifiedAlpha x))
        (WithLp.toLp 2 ![U₀, 0]) p₀) Ω Tset := by
  intro x hx t ht
  have hcl := isClassicalVOFSolutionOn_stratified ρL ρG μL μG U₀ p₀ Ω Tset x hx t ht
  exact hcl.isSkewSymmetricVOFAt (mixtureDensity_pos hL hG (stratifiedAlpha_mem_Icc x))
    (differentiableAt_const _)
    (differentiableAt_comp_coord 1 (((Real.hasDerivAt_sin (x 1)).const_add 1).div_const (2 : ℝ)))
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const p₀)
end BenchmarkSolutions
end Papers.arxiv_2406_19525
