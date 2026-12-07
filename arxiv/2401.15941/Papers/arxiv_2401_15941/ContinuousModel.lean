module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Continuous Two-Temperature Radiation Diffusion Model and Reformulations

This module formalizes under standard Lean axioms the continuous non-equilibrium two-temperature
(2T) radiation diffusion system and its predictor and corrector reformulations from Sections 1 and
2.1 of Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

On `EuclideanSpace ℝ (Fin d)` (using Mathlib's canonical `gradient` and `Laplacian.laplacian`
together with `MeasureTheory.fderivDivergence`), the 2T system couples radiation energy `E(t, x)`
and material temperature `T(t, x)` via the photon absorption cross-section `σ(z, T) = z³ / T³`,
the flux-limited radiation diffusion coefficient `D_r = (3σ + |∇E| / E)⁻¹`, and the Spitzer
material conduction coefficient `D_t = κ T^{5/2}`. Adding the two equations cancels the stiff
exchange terms and yields total-energy conservation for `Q = E + T`, which reduces in
thermodynamic equilibrium `E = T⁴` to the gray radiative diffusion equation. Multiplying the
temperature equation by `4 T³` and setting `B = T⁴` yields the non-conservative predictor system
with linear-in-`(E, B)` exchange term `4 z³ (E - B)`, while pairing the radiation equation with
total-energy conservation yields the conservative corrector system.

## Main declarations

- Constitutive coefficients: `Papers.arxiv_2401_15941.absorptionCrossSection`,
  `Papers.arxiv_2401_15941.absorptionCrossSection_pos`,
  `Papers.arxiv_2401_15941.absorptionCrossSection_mul_fourth_pow_sub`,
  `Papers.arxiv_2401_15941.four_mul_cube_source_ne_cube_source`,
  `Papers.arxiv_2401_15941.fluxLimitedDiffusion`,
  `Papers.arxiv_2401_15941.fluxLimitedDiffusion_pos`,
  `Papers.arxiv_2401_15941.fluxLimitedDiffusion_le_inv_three_mul`,
  `Papers.arxiv_2401_15941.fluxLimitedDiffusion_zero_grad`,
  `Papers.arxiv_2401_15941.materialConduction`,
  `Papers.arxiv_2401_15941.materialConduction_nonneg`,
  `Papers.arxiv_2401_15941.materialConduction_pos`.
- Spatial divergence calculus on `EuclideanSpace ℝ (Fin d)` (for `MeasureTheory.fderivDivergence`):
  `Papers.arxiv_2401_15941.fderivDivergence_zero`,
  `Papers.arxiv_2401_15941.fderivDivergence_const_smul`,
  `Papers.arxiv_2401_15941.fderivDivergence_smul`.
- Two-temperature PDE, conservation law, and gray equilibrium limit:
  `Papers.arxiv_2401_15941.IsTwoTempSolution`,
  `Papers.arxiv_2401_15941.isTwoTempSolution_add_conservation`,
  `Papers.arxiv_2401_15941.isTwoTempSolution_equilibrium_gray`.
- Predictor (`B = T⁴`) and corrector (`Q = E + T`) reformulations:
  `Papers.arxiv_2401_15941.nonconservativeConductionOp`,
  `Papers.arxiv_2401_15941.hasDerivAt_pow_four`,
  `Papers.arxiv_2401_15941.four_mul_cube_mul_div_materialConduction_eq`,
  `Papers.arxiv_2401_15941.IsPredictorReformulation`,
  `Papers.arxiv_2401_15941.isPredictorReformulation_of_isTwoTempSolution`,
  `Papers.arxiv_2401_15941.IsCorrectorReformulation`,
  `Papers.arxiv_2401_15941.isCorrectorReformulation_iff_isTwoTempSolution`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Eq. (1.1): `IsTwoTempSolution`.
  - Eq. (1.2): `absorptionCrossSection`, `absorptionCrossSection_pos`,
    `absorptionCrossSection_mul_fourth_pow_sub`.
  - Eq. (1.3): `fluxLimitedDiffusion`, `fluxLimitedDiffusion_pos`,
    `fluxLimitedDiffusion_le_inv_three_mul`, `fluxLimitedDiffusion_zero_grad`.
  - Eq. (1.4): `materialConduction`, `materialConduction_nonneg`, `materialConduction_pos`.
  - Eq. (1.5): `isTwoTempSolution_add_conservation`.
  - Eq. (1.6): `isTwoTempSolution_equilibrium_gray`.
  - Eqs. (2.1) and (2.3): `nonconservativeConductionOp`,
    `hasDerivAt_pow_four`, `four_mul_cube_mul_div_materialConduction_eq`,
    `IsPredictorReformulation`, `isPredictorReformulation_of_isTwoTempSolution`.
  - Eq. (2.4): `IsCorrectorReformulation`,
    `isCorrectorReformulation_iff_isTwoTempSolution`.

## Formalization Notes

- In Eq. (2.1b) and Eq. (2.2b), multiplying the second equation of Eq. (1.1)
  by `4 T³` cancels the `T³` denominator of `σ = z³ / T³` and yields `4 z³ (E - B)` on the
  right-hand side of the `B`-equation. In the subsequent multi-stage equations
  Eq. (2.9b), `RHS_B^{(i)}` (line 360), Eq. (2.11b), and Eq. (2.12b),
  the factor `4` is omitted (`z³ (E - B)` instead of `4 z³ (E - B)`). Both the exact
  cancellation (`absorptionCrossSection_mul_fourth_pow_sub`) and the strict inequality
  `4 z³ (E - B) ≠ z³ (E - B)` for `z ≠ 0` and `E ≠ B`
  (`four_mul_cube_source_ne_cube_source`, `four_mul_cube_source_ne_cube_source_witness`) are
  formalized below.
-/

public section

namespace Papers.arxiv_2401_15941

open MeasureTheory (fderivDivergence fderivDivergence_apply)
open scoped InnerProductSpace

/-! ### Constitutive Coefficients -/

section Coefficients

/-- Photon absorption cross-section `σ(z, T) = z³ / T³`. -/
noncomputable def absorptionCrossSection (z T : ℝ) : ℝ := z ^ 3 / T ^ 3

/-- Definitional unfolding of `absorptionCrossSection`. -/
theorem absorptionCrossSection_def (z T : ℝ) :
    absorptionCrossSection z T = z ^ 3 / T ^ 3 := by rfl

/-- The photon absorption cross-section is strictly positive when `z > 0` and `T > 0`. -/
theorem absorptionCrossSection_pos {z T : ℝ} (hz : 0 < z) (hT : 0 < T) :
    0 < absorptionCrossSection z T :=
  div_pos (pow_pos hz 3) (pow_pos hT 3)

/-- The photon absorption cross-section is nonnegative when `z ≥ 0` and `T > 0`. -/
theorem absorptionCrossSection_nonneg {z T : ℝ} (hz : 0 ≤ z) (hT : 0 < T) :
    0 ≤ absorptionCrossSection z T :=
  div_nonneg (pow_nonneg hz 3) (pow_nonneg hT.le 3)

/-- Homogeneity of `absorptionCrossSection`: scaling both `z` and `T` by `c ≠ 0` leaves `σ`
unchanged. -/
theorem absorptionCrossSection_scale {c z T : ℝ} (hc : c ≠ 0) :
    absorptionCrossSection (c * z) (c * T) = absorptionCrossSection z T := by
  rw [absorptionCrossSection_def, absorptionCrossSection_def, mul_pow, mul_pow]
  exact mul_div_mul_left (z ^ 3) (T ^ 3) (pow_ne_zero 3 hc)

/-- Exact cancellation of the `T³` singularity in the material exchange term upon multiplying
by `4 T³`: `4 T³ (σ(z, T) (E - T⁴)) = 4 z³ (E - T⁴)` whenever `T ≠ 0`. -/
theorem absorptionCrossSection_mul_fourth_pow_sub {z T E : ℝ} (hT : T ≠ 0) :
    4 * T ^ 3 * (absorptionCrossSection z T * (E - T ^ 4)) = 4 * z ^ 3 * (E - T ^ 4) := by
  rw [absorptionCrossSection_def]
  have hT3 : T ^ 3 ≠ 0 := pow_ne_zero 3 hT
  field_simp [hT3]

/-- Omitting the factor `4` in the predictor source term changes the right-hand side strictly
whenever `z ≠ 0` and `E ≠ B`. -/
theorem four_mul_cube_source_ne_cube_source {z E B : ℝ} (hz : z ≠ 0) (hEB : E ≠ B) :
    4 * z ^ 3 * (E - B) ≠ z ^ 3 * (E - B) := by
  intro h
  have hprod : z ^ 3 * (E - B) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hz3 | hsub
  · exact hz (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp hz3)
  · exact hEB (sub_eq_zero.mp hsub)

/-- Concrete numerical witness that `4 z³ (E - B) ≠ z³ (E - B)` for `z = 1`, `E = 2`, `B = 1`. -/
theorem four_mul_cube_source_ne_cube_source_witness :
    (4 : ℝ) * 1 ^ 3 * (2 - 1) ≠ 1 ^ 3 * (2 - 1) := by
  norm_num

/-- Flux-limited radiation energy diffusion coefficient `D_r = (3 σ + |∇E| / E)⁻¹`. -/
noncomputable def fluxLimitedDiffusion (σ E gradNorm : ℝ) : ℝ := (3 * σ + gradNorm / E)⁻¹

/-- Definitional unfolding of `fluxLimitedDiffusion`. -/
theorem fluxLimitedDiffusion_def (σ E gradNorm : ℝ) :
    fluxLimitedDiffusion σ E gradNorm = (3 * σ + gradNorm / E)⁻¹ := by rfl

/-- The flux-limited radiation diffusion coefficient is strictly positive when `σ > 0`, `E > 0`,
and `gradNorm ≥ 0`. -/
theorem fluxLimitedDiffusion_pos {σ E gradNorm : ℝ} (hσ : 0 < σ) (hE : 0 < E)
    (hg : 0 ≤ gradNorm) : 0 < fluxLimitedDiffusion σ E gradNorm := by
  rw [fluxLimitedDiffusion_def]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg (by linarith) (div_nonneg hg hE.le))

/-- The flux-limited diffusion coefficient is bounded above by the non-flux-limited diffusion
coefficient `(3 σ)⁻¹` whenever `σ > 0`, `E > 0`, and `gradNorm ≥ 0`. -/
theorem fluxLimitedDiffusion_le_inv_three_mul {σ E gradNorm : ℝ} (hσ : 0 < σ) (hE : 0 < E)
    (hg : 0 ≤ gradNorm) : fluxLimitedDiffusion σ E gradNorm ≤ (3 * σ)⁻¹ := by
  rw [fluxLimitedDiffusion_def]
  have h3σ : 0 < 3 * σ := by linarith
  have hden : 3 * σ ≤ 3 * σ + gradNorm / E := le_add_of_nonneg_right (div_nonneg hg hE.le)
  exact inv_anti₀ h3σ hden

/-- When the radiation gradient norm vanishes (`gradNorm = 0`), `fluxLimitedDiffusion` reduces
to the non-flux-limited radiation diffusion coefficient `(3 σ)⁻¹`. -/
@[simp, grind =]
theorem fluxLimitedDiffusion_zero_grad (σ E : ℝ) :
    fluxLimitedDiffusion σ E 0 = (3 * σ)⁻¹ := by
  simp [fluxLimitedDiffusion_def]

/-- Spitzer material heat conduction coefficient `D_t = κ T^{5/2}`. -/
noncomputable def materialConduction (κ T : ℝ) : ℝ := κ * T ^ ((5 : ℝ) / 2)

/-- Definitional unfolding of `materialConduction`. -/
theorem materialConduction_def (κ T : ℝ) :
    materialConduction κ T = κ * T ^ ((5 : ℝ) / 2) := by rfl

/-- The material conduction coefficient is nonnegative when `κ ≥ 0` and `T ≥ 0`. -/
theorem materialConduction_nonneg {κ T : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) :
    0 ≤ materialConduction κ T :=
  mul_nonneg hκ (Real.rpow_nonneg hT _)

/-- The material conduction coefficient is strictly positive when `κ > 0` and `T > 0`. -/
theorem materialConduction_pos {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) :
    0 < materialConduction κ T :=
  mul_pos hκ (Real.rpow_pos_of_pos hT _)

end Coefficients

/-! ### Spatial Calculus on `EuclideanSpace ℝ (Fin d)` -/

section SpatialOperators

variable {d : ℕ}

/-- The divergence of the zero vector field vanishes everywhere. -/
theorem fderivDivergence_zero (x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
  simp [fderivDivergence_apply]

private lemma gradient_coord_eq_fderiv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left]
  simpa using (EuclideanSpace.inner_single_right i (1 : ℝ) (gradient f x)).symm

/-- Pull a constant scalar factor out of `MeasureTheory.fderivDivergence` at a point where every
component is differentiable. -/
theorem fderivDivergence_const_smul {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ)
    (hv : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ v y i) x) :
    fderivDivergence (fun y ↦ c • v y) x = c * fderivDivergence v x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (c • v y) i) = fun y ↦ c * v y i := by
    ext y
    simp [PiLp.smul_apply]
  rw [hfun]
  have hfd : HasFDerivAt (fun y ↦ c * v y i) (c • fderiv ℝ (fun y ↦ v y i) x) x :=
    (hv i).hasFDerivAt.const_mul c
  rw [hfd.fderiv]
  simp

/-- Product rule for `MeasureTheory.fderivDivergence (φ • v)` when the scalar weight `φ` and every
coordinate of `v` are differentiable at `x`:
`div (φ • v)(x) = ⟪∇φ(x), v(x)⟫ + φ(x) * div v(x)`. -/
theorem fderivDivergence_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hv : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ v y i) x) :
    fderivDivergence (fun y ↦ φ y • v y) x =
      ⟪gradient φ x, v x⟫_ℝ + φ x * fderivDivergence v x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (φ y • v y) i) = fun y ↦ φ y * v y i := by
    ext y
    simp [PiLp.smul_apply]
  rw [hfun, fderiv_fun_mul hφ (hv i)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ← gradient_coord_eq_fderiv, RCLike.inner_apply, conj_trivial]
  ring

end SpatialOperators

/-! ### Continuous 2T Radiation Diffusion System, Conservation Law, and Gray Limit -/

section TwoTempSystem

variable {d : ℕ}

/-- Pointwise flux-limited radiation diffusion coefficient `D_r(z(x), E(t, x), T(t, x))`
evaluated at `(t, x)`. -/
noncomputable def radiationDiffusionCoeff (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (E T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fluxLimitedDiffusion (absorptionCrossSection (z x) (T t x)) (E t x) ‖gradient (E t) x‖

/-- Definitional unfolding of `radiationDiffusionCoeff`. -/
theorem radiationDiffusionCoeff_def (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (E T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radiationDiffusionCoeff z E T t x =
      fluxLimitedDiffusion (absorptionCrossSection (z x) (T t x)) (E t x) ‖gradient (E t) x‖ := by
  rfl

/-- Classical pointwise solution predicate for the continuous two-temperature non-equilibrium
radiation diffusion system:
`∂_t E - div (D_r ∇E) = σ (T⁴ - E)` and `∂_t T - div (D_t ∇T) = σ (E - T⁴)`. -/
def IsTwoTempSolution (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℝ)
    (E T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  deriv (fun s ↦ E s x) t -
      fderivDivergence (fun y ↦ radiationDiffusionCoeff z E T t y • gradient (E t) y) x =
    absorptionCrossSection (z x) (T t x) * ((T t x) ^ 4 - E t x) ∧
  deriv (fun s ↦ T s x) t -
      fderivDivergence (fun y ↦ materialConduction κ (T t y) • gradient (T t) y) x =
    absorptionCrossSection (z x) (T t x) * (E t x - (T t x) ^ 4)

/-- Definitional unfolding of `IsTwoTempSolution`. -/
theorem isTwoTempSolution_iff (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℝ)
    (E T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsTwoTempSolution z κ E T t x ↔
      deriv (fun s ↦ E s x) t -
          fderivDivergence (fun y ↦ radiationDiffusionCoeff z E T t y • gradient (E t) y) x =
        absorptionCrossSection (z x) (T t x) * ((T t x) ^ 4 - E t x) ∧
      deriv (fun s ↦ T s x) t -
          fderivDivergence (fun y ↦ materialConduction κ (T t y) • gradient (T t) y) x =
        absorptionCrossSection (z x) (T t x) * (E t x - (T t x) ^ 4) :=
  Iff.rfl

/-- **Total-energy conservation law**: adding the radiation and material equations of
`IsTwoTempSolution` cancels the stiff exchange source terms and yields
`∂_t (E + T) = div (D_r ∇E) + div (D_t ∇T)`. -/
theorem isTwoTempSolution_add_conservation {z : EuclideanSpace ℝ (Fin d) → ℝ} {κ : ℝ}
    {E T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hsol : IsTwoTempSolution z κ E T t x)
    (hE : DifferentiableAt ℝ (fun s ↦ E s x) t)
    (hT : DifferentiableAt ℝ (fun s ↦ T s x) t) :
    deriv (fun s ↦ E s x + T s x) t =
      fderivDivergence (fun y ↦ radiationDiffusionCoeff z E T t y • gradient (E t) y) x +
      fderivDivergence (fun y ↦ materialConduction κ (T t y) • gradient (T t) y) x := by
  rw [isTwoTempSolution_iff] at hsol
  rcases hsol with ⟨h1, h2⟩
  rw [deriv_fun_add hE hT]
  linarith

/-- **Gray radiative diffusion limit**: if a solution `(E, T)` of the 2T model satisfies thermal
equilibrium `E = T⁴` identically in space and time, the total-energy conservation law reduces to
`∂_t (T⁴ + T) = div (D_r ∇(T⁴)) + div (D_t ∇T)`. -/
theorem isTwoTempSolution_equilibrium_gray {z : EuclideanSpace ℝ (Fin d) → ℝ} {κ : ℝ}
    {E T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hsol : IsTwoTempSolution z κ E T t x)
    (hT : DifferentiableAt ℝ (fun s ↦ T s x) t)
    (heq : ∀ s y, E s y = (T s y) ^ 4) :
    deriv (fun s ↦ (T s x) ^ 4 + T s x) t =
      fderivDivergence (fun y ↦ radiationDiffusionCoeff z (fun s w ↦ (T s w) ^ 4) T t y •
        gradient (fun w ↦ (T t w) ^ 4) y) x +
      fderivDivergence (fun y ↦ materialConduction κ (T t y) • gradient (T t) y) x := by
  have hE_eq : E = fun s y ↦ (T s y) ^ 4 := funext fun s ↦ funext fun y ↦ heq s y
  have hE_diff : DifferentiableAt ℝ (fun s ↦ E s x) t := by
    rw [hE_eq]
    exact hT.pow 4
  have hcons := isTwoTempSolution_add_conservation hsol hE_diff hT
  simpa only [hE_eq] using hcons

end TwoTempSystem

/-! ### Non-Conservative Predictor (`B = T⁴`) and Conservative Corrector (`Q = E + T`) -/

section Reformulations

variable {d : ℕ}

/-- Non-conservative material conduction operator appearing in the `B = T⁴` predictor equation:
`ℋ(κ, T)(x) = 4 κ (div (T^{11/2} ∇T)(x) - 3 T(x)^{9/2} ‖∇T(x)‖²)`. -/
noncomputable def nonconservativeConductionOp (κ : ℝ)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * κ * (fderivDivergence (fun y ↦ T y ^ ((11 : ℝ) / 2) • gradient T y) x -
    3 * T x ^ ((9 : ℝ) / 2) * ‖gradient T x‖ ^ 2)

/-- Definitional unfolding of `nonconservativeConductionOp`. -/
theorem nonconservativeConductionOp_def (κ : ℝ)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonconservativeConductionOp κ T x =
      4 * κ * (fderivDivergence (fun y ↦ T y ^ ((11 : ℝ) / 2) • gradient T y) x -
        3 * T x ^ ((9 : ℝ) / 2) * ‖gradient T x‖ ^ 2) := by
  rfl

/-- Chain rule for `B = T⁴`: if `T` has derivative `T'` at `t`, then `s ↦ (T s)⁴` has derivative
`4 * (T t)³ * T'` at `t`. -/
theorem hasDerivAt_pow_four {T : ℝ → ℝ} {T' t : ℝ} (hT : HasDerivAt T T' t) :
    HasDerivAt (fun s ↦ (T s) ^ 4) (4 * (T t) ^ 3 * T') t := by
  have h := hT.pow 4
  have hder : ((4 : ℕ) : ℝ) * T t ^ (4 - 1) * T' = 4 * (T t) ^ 3 * T' := by norm_num
  rw [hder] at h
  exact h

/-- `deriv` form of the chain rule `∂_t (T⁴) = 4 T³ ∂_t T`. -/
theorem deriv_pow_four {T : ℝ → ℝ} {t : ℝ} (hT : DifferentiableAt ℝ T t) :
    deriv (fun s ↦ (T s) ^ 4) t = 4 * (T t) ^ 3 * deriv T t :=
  (hasDerivAt_pow_four hT.hasDerivAt).deriv

/-- Coordinate partial differentiability of `gradient T` from `C²` regularity of `T` at `x`. -/
private lemma differentiableAt_gradient_coord {T : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hT : ContDiffAt ℝ 2 T x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ gradient T y i) x := by
  have hfderiv : ContDiffAt ℝ 1 (fderiv ℝ T) x :=
    hT.fderiv_right (m := 1) (by norm_num)
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have hcd : ContDiffAt ℝ 1 (fun y ↦ ev (fderiv ℝ T y)) x :=
    ev.contDiff.contDiffAt.comp x hfderiv
  have hfun : (fun y ↦ gradient T y i) = fun y ↦ ev (fderiv ℝ T y) := by
    ext y
    exact gradient_coord_eq_fderiv T y i
  rw [hfun]
  exact hcd.differentiableAt (by norm_num)

/-- Gradient of `T^p` at a positive differentiability point `x`. -/
private lemma gradient_rpow_const {T : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {p : ℝ}
    (hT : DifferentiableAt ℝ T x) (hpos : 0 < T x) :
    gradient (fun y ↦ T y ^ p) x = (p * T x ^ (p - 1)) • gradient T x := by
  have hfd : HasFDerivAt (fun y ↦ T y ^ p) ((p * T x ^ (p - 1)) • fderiv ℝ T x) x :=
    hT.hasFDerivAt.rpow_const (Or.inl hpos.ne')
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, gradient_coord_eq_fderiv, hfd.fderiv,
    smul_apply, smul_eq_mul, gradient_coord_eq_fderiv]

/-- **Exact non-conservative conduction identity**: for a strictly positive `C²` temperature field
`T` at `x`, multiplying `div (κ T^{5/2} ∇T)` by `4 T³` satisfies
`4 T(x)³ div (κ T^{5/2} ∇T)(x) = 4 κ (div (T^{11/2} ∇T)(x) - 3 T(x)^{9/2} ‖∇T(x)‖²)`. -/
theorem four_mul_cube_mul_div_materialConduction_eq {κ : ℝ}
    {T : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hT : ContDiffAt ℝ 2 T x) (hpos : 0 < T x) :
    4 * (T x) ^ 3 * fderivDivergence (fun y ↦ materialConduction κ (T y) • gradient T y) x =
      nonconservativeConductionOp κ T x := by
  have hTdiff : DifferentiableAt ℝ T x := hT.differentiableAt (by norm_num)
  have hgrad_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ gradient T y i) x :=
    differentiableAt_gradient_coord hT
  have h52_diff : DifferentiableAt ℝ (fun y ↦ T y ^ ((5 : ℝ) / 2)) x :=
    hTdiff.rpow_const (Or.inl hpos.ne')
  have h112_diff : DifferentiableAt ℝ (fun y ↦ T y ^ ((11 : ℝ) / 2)) x :=
    hTdiff.rpow_const (Or.inl hpos.ne')
  have hvec52_diff : ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ (T y ^ ((5 : ℝ) / 2) • gradient T y) i) x := by
    intro i
    have hfun : (fun y ↦ (T y ^ ((5 : ℝ) / 2) • gradient T y) i) =
        fun y ↦ T y ^ ((5 : ℝ) / 2) * gradient T y i := by
      ext y; simp [PiLp.smul_apply]
    rw [hfun]
    exact h52_diff.mul (hgrad_diff i)
  have hcond_eq : (fun y ↦ materialConduction κ (T y) • gradient T y) =
      fun y ↦ κ • (T y ^ ((5 : ℝ) / 2) • gradient T y) := by
    ext y i
    simp [materialConduction_def, PiLp.smul_apply, mul_assoc]
  rw [hcond_eq, fderivDivergence_const_smul κ hvec52_diff,
    fderivDivergence_smul h52_diff hgrad_diff, nonconservativeConductionOp_def,
    fderivDivergence_smul h112_diff hgrad_diff]
  have hinner52 : ⟪gradient (fun y ↦ T y ^ ((5 : ℝ) / 2)) x, gradient T x⟫_ℝ =
      ((5 : ℝ) / 2) * T x ^ ((3 : ℝ) / 2) * ‖gradient T x‖ ^ 2 := by
    rw [gradient_rpow_const hTdiff hpos, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hexp : (5 : ℝ) / 2 - 1 = (3 : ℝ) / 2 := by norm_num
    rw [hexp]
  have hinner112 : ⟪gradient (fun y ↦ T y ^ ((11 : ℝ) / 2)) x, gradient T x⟫_ℝ =
      ((11 : ℝ) / 2) * T x ^ ((9 : ℝ) / 2) * ‖gradient T x‖ ^ 2 := by
    rw [gradient_rpow_const hTdiff hpos, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hexp : (11 : ℝ) / 2 - 1 = (9 : ℝ) / 2 := by norm_num
    rw [hexp]
  rw [hinner52, hinner112]
  have hpow3 : (T x) ^ (3 : ℕ) = T x ^ (3 : ℝ) := (Real.rpow_natCast (T x) 3).symm
  have h3_add_32 : T x ^ (3 : ℝ) * T x ^ ((3 : ℝ) / 2) = T x ^ ((9 : ℝ) / 2) := by
    rw [← Real.rpow_add hpos]
    congr 1; norm_num
  have h3_add_52 : T x ^ (3 : ℝ) * T x ^ ((5 : ℝ) / 2) = T x ^ ((11 : ℝ) / 2) := by
    rw [← Real.rpow_add hpos]
    congr 1; norm_num
  rw [hpow3]
  calc
    4 * T x ^ (3 : ℝ) *
        (κ * (((5 : ℝ) / 2) * T x ^ ((3 : ℝ) / 2) * ‖gradient T x‖ ^ 2 +
          T x ^ ((5 : ℝ) / 2) * fderivDivergence (gradient T) x))
      = 4 * κ * (((5 : ℝ) / 2) * (T x ^ (3 : ℝ) * T x ^ ((3 : ℝ) / 2)) *
            ‖gradient T x‖ ^ 2 +
          (T x ^ (3 : ℝ) * T x ^ ((5 : ℝ) / 2)) * fderivDivergence (gradient T) x) := by ring
    _ = 4 * κ * (((5 : ℝ) / 2) * T x ^ ((9 : ℝ) / 2) * ‖gradient T x‖ ^ 2 +
          T x ^ ((11 : ℝ) / 2) * fderivDivergence (gradient T) x) := by
        rw [h3_add_32, h3_add_52]
    _ = 4 * κ * (((11 : ℝ) / 2) * T x ^ ((9 : ℝ) / 2) * ‖gradient T x‖ ^ 2 +
          T x ^ ((11 : ℝ) / 2) * fderivDivergence (gradient T) x -
          3 * T x ^ ((9 : ℝ) / 2) * ‖gradient T x‖ ^ 2) := by ring

/-- Pointwise non-conservative predictor reformulation in `(E, B, T)` with `B = T⁴` and
`T = B^{1/4}`:
`∂_t E - div (D_r ∇E) = σ (B - E)`,
`∂_t B - ℋ(κ, T) = 4 z³ (E - B)`,
`T = B^{1/4}`. -/
def IsPredictorReformulation (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℝ)
    (E B T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  deriv (fun s ↦ E s x) t -
      fderivDivergence (fun y ↦ radiationDiffusionCoeff z E T t y • gradient (E t) y) x =
    absorptionCrossSection (z x) (T t x) * (B t x - E t x) ∧
  deriv (fun s ↦ B s x) t - nonconservativeConductionOp κ (T t) x =
    4 * (z x) ^ 3 * (E t x - B t x) ∧
  T t x = (B t x) ^ ((1 : ℝ) / 4)

/-- Definitional unfolding of `IsPredictorReformulation`. -/
theorem isPredictorReformulation_iff (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℝ)
    (E B T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsPredictorReformulation z κ E B T t x ↔
      deriv (fun s ↦ E s x) t -
          fderivDivergence (fun y ↦ radiationDiffusionCoeff z E T t y • gradient (E t) y) x =
        absorptionCrossSection (z x) (T t x) * (B t x - E t x) ∧
      deriv (fun s ↦ B s x) t - nonconservativeConductionOp κ (T t) x =
        4 * (z x) ^ 3 * (E t x - B t x) ∧
      T t x = (B t x) ^ ((1 : ℝ) / 4) :=
  Iff.rfl

/-- Any smooth positive solution `(E, T)` of the 2T system satisfies the non-conservative
predictor reformulation with `B = T⁴`, `T = B^{1/4}`, and `4 z³ (E - B)` on the RHS. -/
theorem isPredictorReformulation_of_isTwoTempSolution {z : EuclideanSpace ℝ (Fin d) → ℝ} {κ : ℝ}
    {E T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hsol : IsTwoTempSolution z κ E T t x)
    (hTt : DifferentiableAt ℝ (fun s ↦ T s x) t)
    (hTx : ContDiffAt ℝ 2 (T t) x)
    (hpos : 0 < T t x) :
    IsPredictorReformulation z κ E (fun s y ↦ (T s y) ^ 4) T t x := by
  rw [isTwoTempSolution_iff] at hsol
  rw [isPredictorReformulation_iff]
  rcases hsol with ⟨h1, h2⟩
  refine ⟨h1, ?_, ?_⟩
  · have hdt : deriv (fun s ↦ (T s x) ^ 4) t =
        4 * (T t x) ^ 3 * deriv (fun s ↦ T s x) t :=
      deriv_pow_four hTt
    have hdiv := four_mul_cube_mul_div_materialConduction_eq (κ := κ) hTx hpos
    have hsrc := absorptionCrossSection_mul_fourth_pow_sub (z := z x) (E := E t x) hpos.ne'
    have hmul : 4 * (T t x) ^ 3 * (deriv (fun s ↦ T s x) t -
        fderivDivergence (fun y ↦ materialConduction κ (T t y) • gradient (T t) y) x) =
        4 * (T t x) ^ 3 * (absorptionCrossSection (z x) (T t x) * (E t x - (T t x) ^ 4)) :=
      congrArg (4 * (T t x) ^ 3 * ·) h2
    rw [hsrc] at hmul
    rw [hdt, ← hdiv]
    linarith
  · have hpow : ((T t x) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = T t x := by
      rw [← Real.rpow_natCast (T t x) 4, ← Real.rpow_mul hpos.le]
      norm_num
    exact hpow.symm

/-- Pointwise conservative corrector reformulation in `(E, Q, T)` with `Q = E + T`:
`∂_t E - div (D_r ∇E) = σ (T⁴ - E)`,
`∂_t Q = div (D_r ∇E) + div (D_t ∇T)`,
`T = Q - E`. -/
def IsCorrectorReformulation (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℝ)
    (E Q T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  deriv (fun s ↦ E s x) t -
      fderivDivergence (fun y ↦ radiationDiffusionCoeff z E T t y • gradient (E t) y) x =
    absorptionCrossSection (z x) (T t x) * ((T t x) ^ 4 - E t x) ∧
  deriv (fun s ↦ Q s x) t =
    fderivDivergence (fun y ↦ radiationDiffusionCoeff z E T t y • gradient (E t) y) x +
    fderivDivergence (fun y ↦ materialConduction κ (T t y) • gradient (T t) y) x ∧
  T t x = Q t x - E t x

/-- Definitional unfolding of `IsCorrectorReformulation`. -/
theorem isCorrectorReformulation_iff (z : EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℝ)
    (E Q T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsCorrectorReformulation z κ E Q T t x ↔
      deriv (fun s ↦ E s x) t -
          fderivDivergence (fun y ↦ radiationDiffusionCoeff z E T t y • gradient (E t) y) x =
        absorptionCrossSection (z x) (T t x) * ((T t x) ^ 4 - E t x) ∧
      deriv (fun s ↦ Q s x) t =
        fderivDivergence (fun y ↦ radiationDiffusionCoeff z E T t y • gradient (E t) y) x +
        fderivDivergence (fun y ↦ materialConduction κ (T t y) • gradient (T t) y) x ∧
      T t x = Q t x - E t x :=
  Iff.rfl

/-- **Equivalence of the conservative corrector reformulation**: with `Q = E + T`, `(E, Q, T)`
satisfies the corrector system at `(t, x)` if and only if `(E, T)` solves the 2T system at
`(t, x)`. -/
theorem isCorrectorReformulation_iff_isTwoTempSolution {z : EuclideanSpace ℝ (Fin d) → ℝ} {κ : ℝ}
    {E T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hE : DifferentiableAt ℝ (fun s ↦ E s x) t)
    (hT : DifferentiableAt ℝ (fun s ↦ T s x) t) :
    IsCorrectorReformulation z κ E (fun s y ↦ E s y + T s y) T t x ↔
      IsTwoTempSolution z κ E T t x := by
  rw [isCorrectorReformulation_iff, isTwoTempSolution_iff]
  constructor
  · rintro ⟨h1, h2, _⟩
    refine ⟨h1, ?_⟩
    rw [deriv_fun_add hE hT] at h2
    linarith
  · intro hsol
    refine ⟨hsol.1, isTwoTempSolution_add_conservation hsol hE hT, ?_⟩
    ring

end Reformulations

end Papers.arxiv_2401_15941
