module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Bilayer one-dimensional Convection-Diffusion-Reaction-Source
   problem. Analytical and numerical solution", arXiv:2410.19018 (v1),
   https://arxiv.org/abs/2410.19018, DOI: https://doi.org/10.1016/j.ijthermalsci.2024.109471.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilayer 1D Convection-Diffusion-Reaction-Source Model and Transformations

Formalization of Sections 2 and 3 (first half) of Guillermo Federico Umbricht, Diana Rubio,
and Domingo Alberto Tarzia, *Bilayer one-dimensional Convection-Diffusion-Reaction-Source
problem. Analytical and numerical solution*, `arXiv:2410.19018v1`
(DOI: `10.1016/j.ijthermalsci.2024.109471`).

## Main declarations

- `Papers.arxiv_2410_19018.PhysicalParams`: physical geometry, thermophysical properties,
  convective coefficients, flow velocities, reaction rates, and interfacial contact resistance.
- `Papers.arxiv_2410_19018.IsLayerSmooth`,
  `Papers.arxiv_2410_19018.IsLayerSmooth.differentiableAt_x`,
  `Papers.arxiv_2410_19018.IsLayerSmooth.differentiableAt_deriv_x`,
  `Papers.arxiv_2410_19018.IsLayerSmooth.differentiableAt_t`,
  `Papers.arxiv_2410_19018.derivWithin_Icc_eq_deriv`: parabolic layer regularity predicate and
  interior/boundary derivative extraction helpers.
- `Papers.arxiv_2410_19018.PhysicalParams.diffOp1`,
  `Papers.arxiv_2410_19018.PhysicalParams.diffOp2`: parabolic CDRS differential operators
  (`\eqref{Operator_D}`).
- `Papers.arxiv_2410_19018.PhysicalParams.IsDimensionalSolution`: dimensional bilayer CDRS PDE,
  Robin boundary conditions, interfacial jump/flux conditions, and initial conditions
  (`\eqref{Ec_Parab}`--`\eqref{Cond_Inicial}`).
- `Papers.arxiv_2410_19018.PhysicalParams.IsDimensionlessSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.dimensional_iff_dimensionless`: dimensionless
  reduction (`\eqref{Aux0}`--`\eqref{Par_nuevos}`).
- `Papers.arxiv_2410_19018.PhysicalParams.IsAdvRemovedSolution`,
  `Papers.arxiv_2410_19018.PhysicalParams.dimensionless_iff_advRemoved`: exponential moving-frame
  change of variables eliminating advection (`\eqref{Def_w}`--`\eqref{Aux1}`).
- `Papers.arxiv_2410_19018.PhysicalParams.weight_det_eq`,
  `Papers.arxiv_2410_19018.PhysicalParams.weight_det_pos`: interface Sturm-Liouville weight
  determinant $(\varphi\phi - \eta\mu)/\bar{\alpha}$.
- `Papers.arxiv_2410_19018.PhysicalParams.erratum_aux12_bi1Star_discrepancy`: formal
  verification that the restatement of $Bi_1^*$ with $Pe_2$ in `\eqref{Aux12}` disagrees with
  `\eqref{Par_nuevos}` whenever $Pe_1 \neq Pe_2$.

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex`:
  - Section 2 (`\eqref{Ec_Parab}`--`\eqref{Cond_Inicial}`, lines 254--313): `PhysicalParams`,
    `diffOp1`, `diffOp2`, `IsDimensionalSolution`.
  - Section 3 (`\eqref{Aux0}`--`\eqref{Aux1}`, lines 327--416): `IsDimensionlessSolution`,
    `dimensional_iff_dimensionless`, `IsAdvRemovedSolution`, `dimensionless_iff_advRemoved`.
  - Section 8 (`\eqref{upartida}`, lines 1075--1082): `compositeTemp`.

## Formalization notes

- In `\eqref{Aux12}` (`Paper_GUDRDT_23Oct2024.tex`, line 614), $Bi_1^*$ is printed as
  $Pe_2/\bar{\alpha} + Bi_1/\bar{\kappa}$ instead of $Pe_1/\bar{\alpha} + Bi_1/\bar{\kappa}$ from
  `\eqref{Par_nuevos}` (line 365); see `erratum_aux12_bi1Star_discrepancy`.
-/

namespace Papers.arxiv_2410_19018

public section

/-- Physical parameters for a one-dimensional bilayer Convection-Diffusion-Reaction-Source
problem on `[0, L]` with material interface at `l ∈ (0, L)`. -/
@[ext]
structure PhysicalParams where
  /-- Total length `L > 0` of the bilayer body `[m]`. -/
  L : ℝ
  /-- Interface location `l ∈ (0, L)` separating layer 1 and layer 2 `[m]`. -/
  l : ℝ
  /-- Thermal diffusivity `α₁ > 0` of layer 1 `[m²/s]`. -/
  α₁ : ℝ
  /-- Thermal diffusivity `α₂ > 0` of layer 2 `[m²/s]`. -/
  α₂ : ℝ
  /-- Fluid advection velocity `β₁` in layer 1 `[m/s]`. -/
  β₁ : ℝ
  /-- Fluid advection velocity `β₂` in layer 2 `[m/s]`. -/
  β₂ : ℝ
  /-- Internal heat generation/consumption coefficient `ν₁` in layer 1 `[1/s]`. -/
  ν₁ : ℝ
  /-- Internal heat generation/consumption coefficient `ν₂` in layer 2 `[1/s]`. -/
  ν₂ : ℝ
  /-- Thermal conductivity `κ₁ > 0` of layer 1 `[W/(m·°C)]`. -/
  κ₁ : ℝ
  /-- Thermal conductivity `κ₂ > 0` of layer 2 `[W/(m·°C)]`. -/
  κ₂ : ℝ
  /-- Convective heat transfer coefficient `h₁` at `x = 0` `[W/(m²·°C)]`. -/
  h₁ : ℝ
  /-- Convective heat transfer coefficient `h₂` at `x = L` `[W/(m²·°C)]`. -/
  h₂ : ℝ
  /-- Mass density `ρ₁ > 0` of layer 1 `[kg/m³]`. -/
  ρ₁ : ℝ
  /-- Mass density `ρ₂ > 0` of layer 2 `[kg/m³]`. -/
  ρ₂ : ℝ
  /-- Specific heat at constant pressure `C₁ > 0` of layer 1 `[J/(kg·°C)]`. -/
  C₁ : ℝ
  /-- Specific heat at constant pressure `C₂ > 0` of layer 2 `[J/(kg·°C)]`. -/
  C₂ : ℝ
  /-- Interfacial thermal contact resistance `R ≥ 0` at `x = l` `[m]`. -/
  R : ℝ
  /-- Reference temperature `T_r > 0` used for nondimensionalization `[°C]`. -/
  T_r : ℝ
  /-- Positivity of total length `L`. -/
  hL : 0 < L
  /-- Positivity of interface position `l`. -/
  hl₀ : 0 < l
  /-- Interface lies strictly inside `(0, L)`. -/
  hlL : l < L
  /-- Positivity of layer 1 thermal diffusivity `α₁`. -/
  hα₁ : 0 < α₁
  /-- Positivity of layer 2 thermal diffusivity `α₂`. -/
  hα₂ : 0 < α₂
  /-- Positivity of layer 1 thermal conductivity `κ₁`. -/
  hκ₁ : 0 < κ₁
  /-- Positivity of layer 2 thermal conductivity `κ₂`. -/
  hκ₂ : 0 < κ₂
  /-- Positivity of layer 1 density `ρ₁`. -/
  hρ₁ : 0 < ρ₁
  /-- Positivity of layer 2 density `ρ₂`. -/
  hρ₂ : 0 < ρ₂
  /-- Positivity of layer 1 specific heat `C₁`. -/
  hC₁ : 0 < C₁
  /-- Positivity of layer 2 specific heat `C₂`. -/
  hC₂ : 0 < C₂
  /-- Nonnegativity of interfacial thermal contact resistance `R`. -/
  hR : 0 ≤ R
  /-- Positivity of reference temperature `T_r`. -/
  hTr : 0 < T_r
  /-- Thermal diffusivity identity `α₁ = κ₁ / (ρ₁ C₁)` in layer 1. -/
  hdiff₁ : α₁ * (ρ₁ * C₁) = κ₁
  /-- Thermal diffusivity identity `α₂ = κ₂ / (ρ₂ C₂)` in layer 2. -/
  hdiff₂ : α₂ * (ρ₂ * C₂) = κ₂

/-- Smoothness regularity required on a spatial layer `[a, b]` for `t > 0`:
differentiable in `x` up to endpoints `[a, b]`, `C²` in `x` on `(a, b)`, and `C¹` in `t` on
`(0, ∞)`. -/
@[expose] def IsLayerSmooth (a b : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, DifferentiableOn ℝ (fun x' ↦ u x' t) (Set.Icc a b)) ∧
  (∀ t > 0, ContDiffOn ℝ 2 (fun x' ↦ u x' t) (Set.Ioo a b)) ∧
  (∀ x ∈ Set.Ioo a b, ContDiffOn ℝ 1 (fun t' ↦ u x t') (Set.Ioi 0))

/-- Unapplied definition lemma for `IsLayerSmooth`. -/
theorem isLayerSmooth_def (a b : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLayerSmooth a b u ↔
      (∀ t > 0, DifferentiableOn ℝ (fun x' ↦ u x' t) (Set.Icc a b)) ∧
      (∀ t > 0, ContDiffOn ℝ 2 (fun x' ↦ u x' t) (Set.Ioo a b)) ∧
      (∀ x ∈ Set.Ioo a b, ContDiffOn ℝ 1 (fun t' ↦ u x t') (Set.Ioi 0)) := Iff.rfl

/-- Extract interior spatial differentiability from `IsLayerSmooth`. -/
theorem IsLayerSmooth.differentiableAt_x {a b : ℝ} {u : ℝ → ℝ → ℝ} (h : IsLayerSmooth a b u)
    {x t : ℝ} (hx : x ∈ Set.Ioo a b) (ht : 0 < t) :
    DifferentiableAt ℝ (fun x' ↦ u x' t) x :=
  ((h.1 t ht).mono Set.Ioo_subset_Icc_self).differentiableAt (isOpen_Ioo.mem_nhds hx)

/-- Extract interior spatial differentiability of the first derivative from `IsLayerSmooth`. -/
theorem IsLayerSmooth.differentiableAt_deriv_x {a b : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsLayerSmooth a b u) {x t : ℝ} (hx : x ∈ Set.Ioo a b) (ht : 0 < t) :
    DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x := by
  have hd : ContDiffOn ℝ 1 (deriv (fun x'' ↦ u x'' t)) (Set.Ioo a b) :=
    (h.2.1 t ht).deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact hd.differentiableOn_one.differentiableAt (isOpen_Ioo.mem_nhds hx)

/-- Extract interior time differentiability from `IsLayerSmooth`. -/
theorem IsLayerSmooth.differentiableAt_t {a b : ℝ} {u : ℝ → ℝ → ℝ} (h : IsLayerSmooth a b u)
    {x t : ℝ} (hx : x ∈ Set.Ioo a b) (ht : 0 < t) :
    DifferentiableAt ℝ (fun t' ↦ u x t') t :=
  (h.2.2 x hx).differentiableOn_one.differentiableAt (isOpen_Ioi.mem_nhds ht)

/-- On a non-degenerate closed interval `[a, b]`, `derivWithin` agrees with `deriv` wherever
the function is differentiable. -/
theorem derivWithin_Icc_eq_deriv {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc a b) (hf : DifferentiableAt ℝ f x) :
    derivWithin f (Set.Icc a b) x = deriv f x :=
  hf.derivWithin (uniqueDiffOn_Icc hab x hx)

namespace PhysicalParams

/-- Parabolic CDRS differential operator `D₁` in layer 1 (`\eqref{Operator_D}`). -/
@[expose] noncomputable def diffOp1 (p : PhysicalParams) (T₁ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  p.α₁ * deriv (fun x' ↦ deriv (fun x'' ↦ T₁ x'' t) x') x -
    p.β₁ * deriv (fun x' ↦ T₁ x' t) x + p.ν₁ * T₁ x t

/-- Parabolic CDRS differential operator `D₂` in layer 2 (`\eqref{Operator_D}`). -/
@[expose] noncomputable def diffOp2 (p : PhysicalParams) (T₂ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  p.α₂ * deriv (fun x' ↦ deriv (fun x'' ↦ T₂ x'' t) x') x -
    p.β₂ * deriv (fun x' ↦ T₂ x' t) x + p.ν₂ * T₂ x t

/-- Unapplied definition lemma for `diffOp1`. -/
theorem diffOp1_def (p : PhysicalParams) (T₁ : ℝ → ℝ → ℝ) (x t : ℝ) :
    p.diffOp1 T₁ x t = p.α₁ * deriv (fun x' ↦ deriv (fun x'' ↦ T₁ x'' t) x') x -
      p.β₁ * deriv (fun x' ↦ T₁ x' t) x + p.ν₁ * T₁ x t := rfl

/-- Unapplied definition lemma for `diffOp2`. -/
theorem diffOp2_def (p : PhysicalParams) (T₂ : ℝ → ℝ → ℝ) (x t : ℝ) :
    p.diffOp2 T₂ x t = p.α₂ * deriv (fun x' ↦ deriv (fun x'' ↦ T₂ x'' t) x') x -
      p.β₂ * deriv (fun x' ↦ T₂ x' t) x + p.ν₂ * T₂ x t := rfl

/-- Composite bilayer temperature field `T(x, t)` defined piecewise on `[0, l]` and `(l, L]`
(`\eqref{upartida}`). -/
@[expose] noncomputable def compositeTemp (p : PhysicalParams) (T₁ T₂ : ℝ → ℝ → ℝ) (x t : ℝ) :
    ℝ :=
  if x ≤ p.l then T₁ x t else T₂ x t

/-- Unapplied definition lemma for `compositeTemp`. -/
theorem compositeTemp_def (p : PhysicalParams) (T₁ T₂ : ℝ → ℝ → ℝ) (x t : ℝ) :
    p.compositeTemp T₁ T₂ x t = if x ≤ p.l then T₁ x t else T₂ x t := rfl

/-- On `[0, l]`, `compositeTemp` equals `T₁`. -/
@[simp]
theorem compositeTemp_of_le (p : PhysicalParams) (T₁ T₂ : ℝ → ℝ → ℝ) {x : ℝ} (hx : x ≤ p.l)
    (t : ℝ) : p.compositeTemp T₁ T₂ x t = T₁ x t := by
  simp [compositeTemp, hx]

/-- On `(l, L]`, `compositeTemp` equals `T₂`. -/
@[simp]
theorem compositeTemp_of_gt (p : PhysicalParams) (T₁ T₂ : ℝ → ℝ → ℝ) {x : ℝ} (hx : p.l < x)
    (t : ℝ) : p.compositeTemp T₁ T₂ x t = T₂ x t := by
  simp [compositeTemp, not_le.mpr hx]

/-- Predicate stating that `(T₁, T₂)` is a classical solution to the dimensional bilayer CDRS
problem `\eqref{Ec_Parab}`--`\eqref{Cond_Inicial}`. -/
@[expose] def IsDimensionalSolution (p : PhysicalParams) (s₁ s₂ : ℝ → ℝ → ℝ) (T₁₀ T₂₀ : ℝ → ℝ)
    (T₁ T₂ : ℝ → ℝ → ℝ) : Prop :=
  IsLayerSmooth 0 p.l T₁ ∧
  IsLayerSmooth p.l p.L T₂ ∧
  (∀ x ∈ Set.Ioo 0 p.l, ∀ t > 0, deriv (fun t' ↦ T₁ x t') t = p.diffOp1 T₁ x t + s₁ x t) ∧
  (∀ x ∈ Set.Ioo p.l p.L, ∀ t > 0, deriv (fun t' ↦ T₂ x t') t = p.diffOp2 T₂ x t + s₂ x t) ∧
  (∀ t > 0, p.κ₁ * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) 0 =
    p.h₁ * T₁ 0 t + p.ρ₁ * p.C₁ * p.β₁ * T₁ 0 t) ∧
  (∀ t > 0, p.κ₂ * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.L =
    -p.h₂ * T₂ p.L t + p.ρ₂ * p.C₂ * p.β₂ * T₂ p.L t) ∧
  (∀ t > 0, T₂ p.l t =
    T₁ p.l t + p.R * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) p.l) ∧
  (∀ t > 0, p.κ₂ * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.l -
      p.ρ₂ * p.C₂ * p.β₂ * T₂ p.l t =
    p.κ₁ * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) p.l -
      p.ρ₁ * p.C₁ * p.β₁ * T₁ p.l t) ∧
  (∀ x ∈ Set.Icc 0 p.l, T₁ x 0 = T₁₀ x) ∧
  (∀ x ∈ Set.Icc p.l p.L, T₂ x 0 = T₂₀ x)

/-- Unapplied definition lemma for `IsDimensionalSolution`. -/
theorem isDimensionalSolution_def (p : PhysicalParams) (s₁ s₂ : ℝ → ℝ → ℝ) (T₁₀ T₂₀ : ℝ → ℝ)
    (T₁ T₂ : ℝ → ℝ → ℝ) :
    p.IsDimensionalSolution s₁ s₂ T₁₀ T₂₀ T₁ T₂ ↔
      IsLayerSmooth 0 p.l T₁ ∧
      IsLayerSmooth p.l p.L T₂ ∧
      (∀ x ∈ Set.Ioo 0 p.l, ∀ t > 0,
        deriv (fun t' ↦ T₁ x t') t = p.diffOp1 T₁ x t + s₁ x t) ∧
      (∀ x ∈ Set.Ioo p.l p.L, ∀ t > 0,
        deriv (fun t' ↦ T₂ x t') t = p.diffOp2 T₂ x t + s₂ x t) ∧
      (∀ t > 0, p.κ₁ * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) 0 =
        p.h₁ * T₁ 0 t + p.ρ₁ * p.C₁ * p.β₁ * T₁ 0 t) ∧
      (∀ t > 0, p.κ₂ * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.L =
        -p.h₂ * T₂ p.L t + p.ρ₂ * p.C₂ * p.β₂ * T₂ p.L t) ∧
      (∀ t > 0, T₂ p.l t =
        T₁ p.l t + p.R * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) p.l) ∧
      (∀ t > 0, p.κ₂ * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.l -
          p.ρ₂ * p.C₂ * p.β₂ * T₂ p.l t =
        p.κ₁ * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) p.l -
          p.ρ₁ * p.C₁ * p.β₁ * T₁ p.l t) ∧
      (∀ x ∈ Set.Icc 0 p.l, T₁ x 0 = T₁₀ x) ∧
      (∀ x ∈ Set.Icc p.l p.L, T₂ x 0 = T₂₀ x) := Iff.rfl

/-! ### Dimensionless Variables and Parameters (`\eqref{Aux0}`, `\eqref{Par_nuevos}`) -/

/-- Dimensionless spatial coordinate `y = x / L`. -/
@[expose] noncomputable def yOfX (p : PhysicalParams) (x : ℝ) : ℝ := x / p.L

/-- Dimensional spatial coordinate `x = L * y`. -/
@[expose] noncomputable def xOfY (p : PhysicalParams) (y : ℝ) : ℝ := p.L * y

/-- Dimensionless time coordinate `τ = (α₂ / L²) * t`. -/
@[expose] noncomputable def tauOfT (p : PhysicalParams) (t : ℝ) : ℝ := p.α₂ / p.L ^ 2 * t

/-- Dimensional time coordinate `t = (L² / α₂) * τ`. -/
@[expose] noncomputable def tOfTau (p : PhysicalParams) (τ : ℝ) : ℝ := p.L ^ 2 / p.α₂ * τ

/-- Dimensionless interface location `\bar{l} = l / L`. -/
@[expose] noncomputable def lBar (p : PhysicalParams) : ℝ := p.l / p.L

/-- Dimensionless thermal contact resistance `\bar{R} = R / L`. -/
@[expose] noncomputable def RBar (p : PhysicalParams) : ℝ := p.R / p.L

/-- Dimensionless diffusivity ratio `\bar{α} = α₁ / α₂`. -/
@[expose] noncomputable def alphaBar (p : PhysicalParams) : ℝ := p.α₁ / p.α₂

/-- Péclet number `Pe₁ = (L / α₂) * β₁` for layer 1. -/
@[expose] noncomputable def pe1 (p : PhysicalParams) : ℝ := p.L / p.α₂ * p.β₁

/-- Péclet number `Pe₂ = (L / α₂) * β₂` for layer 2. -/
@[expose] noncomputable def pe2 (p : PhysicalParams) : ℝ := p.L / p.α₂ * p.β₂

/-- Dimensionless generation/consumption rate `\bar{ν}₁ = (L² / α₂) * ν₁` in layer 1. -/
@[expose] noncomputable def nuBar1 (p : PhysicalParams) : ℝ := p.L ^ 2 / p.α₂ * p.ν₁

/-- Dimensionless generation/consumption rate `\bar{ν}₂ = (L² / α₂) * ν₂` in layer 2. -/
@[expose] noncomputable def nuBar2 (p : PhysicalParams) : ℝ := p.L ^ 2 / p.α₂ * p.ν₂

/-- Dimensionless conductivity ratio `\bar{κ} = κ₁ / κ₂`. -/
@[expose] noncomputable def kappaBar (p : PhysicalParams) : ℝ := p.κ₁ / p.κ₂

/-- Biot number `Bi₁ = (L / κ₂) * h₁` at `y = 0`. -/
@[expose] noncomputable def bi1 (p : PhysicalParams) : ℝ := p.L / p.κ₂ * p.h₁

/-- Biot number `Bi₂ = (L / κ₂) * h₂` at `y = 1`. -/
@[expose] noncomputable def bi2 (p : PhysicalParams) : ℝ := p.L / p.κ₂ * p.h₂

/-- Auxiliary dimensionless left boundary parameter `Bi₁* = Pe₁ / \bar{α} + Bi₁ / \bar{κ}`
(`\eqref{Par_nuevos}`). -/
@[expose] noncomputable def bi1Star (p : PhysicalParams) : ℝ :=
  p.pe1 / p.alphaBar + p.bi1 / p.kappaBar

/-- Auxiliary dimensionless right boundary parameter `Bi₂* = Pe₂ - Bi₂` (`\eqref{Par_nuevos}`). -/
@[expose] noncomputable def bi2Star (p : PhysicalParams) : ℝ := p.pe2 - p.bi2

/-- Auxiliary dimensionless interface parameter `γ = Pe₂ - Pe₁ * (\bar{κ} / \bar{α})`
(`\eqref{Par_nuevos}`). -/
@[expose] noncomputable def gamma (p : PhysicalParams) : ℝ :=
  p.pe2 - p.pe1 * (p.kappaBar / p.alphaBar)

/-- Auxiliary dimensionless interface parameter `σ = \bar{κ} + \bar{R} * Pe₂`
(`\eqref{Par_nuevos}`). -/
@[expose] noncomputable def sigma (p : PhysicalParams) : ℝ := p.kappaBar + p.RBar * p.pe2

lemma yOfX_def (p : PhysicalParams) (x : ℝ) : p.yOfX x = x / p.L := rfl
lemma xOfY_def (p : PhysicalParams) (y : ℝ) : p.xOfY y = p.L * y := rfl
lemma tauOfT_def (p : PhysicalParams) (t : ℝ) : p.tauOfT t = p.α₂ / p.L ^ 2 * t := rfl
lemma tOfTau_def (p : PhysicalParams) (τ : ℝ) : p.tOfTau τ = p.L ^ 2 / p.α₂ * τ := rfl
lemma lBar_def (p : PhysicalParams) : p.lBar = p.l / p.L := rfl
lemma RBar_def (p : PhysicalParams) : p.RBar = p.R / p.L := rfl
lemma alphaBar_def (p : PhysicalParams) : p.alphaBar = p.α₁ / p.α₂ := rfl
lemma pe1_def (p : PhysicalParams) : p.pe1 = p.L / p.α₂ * p.β₁ := rfl
lemma pe2_def (p : PhysicalParams) : p.pe2 = p.L / p.α₂ * p.β₂ := rfl
lemma nuBar1_def (p : PhysicalParams) : p.nuBar1 = p.L ^ 2 / p.α₂ * p.ν₁ := rfl
lemma nuBar2_def (p : PhysicalParams) : p.nuBar2 = p.L ^ 2 / p.α₂ * p.ν₂ := rfl
lemma kappaBar_def (p : PhysicalParams) : p.kappaBar = p.κ₁ / p.κ₂ := rfl
lemma bi1_def (p : PhysicalParams) : p.bi1 = p.L / p.κ₂ * p.h₁ := rfl
lemma bi2_def (p : PhysicalParams) : p.bi2 = p.L / p.κ₂ * p.h₂ := rfl
lemma bi1Star_def (p : PhysicalParams) :
    p.bi1Star = p.pe1 / p.alphaBar + p.bi1 / p.kappaBar := rfl
lemma bi2Star_def (p : PhysicalParams) : p.bi2Star = p.pe2 - p.bi2 := rfl
lemma gamma_def (p : PhysicalParams) : p.gamma = p.pe2 - p.pe1 * (p.kappaBar / p.alphaBar) := rfl
lemma sigma_def (p : PhysicalParams) : p.sigma = p.kappaBar + p.RBar * p.pe2 := rfl

lemma lBar_pos (p : PhysicalParams) : 0 < p.lBar := div_pos p.hl₀ p.hL

lemma lBar_lt_one (p : PhysicalParams) : p.lBar < 1 := (div_lt_one p.hL).mpr p.hlL

lemma RBar_nonneg (p : PhysicalParams) : 0 ≤ p.RBar := div_nonneg p.hR (le_of_lt p.hL)

lemma alphaBar_pos (p : PhysicalParams) : 0 < p.alphaBar := div_pos p.hα₁ p.hα₂

lemma kappaBar_pos (p : PhysicalParams) : 0 < p.kappaBar := div_pos p.hκ₁ p.hκ₂

@[simp]
lemma yOfX_xOfY (p : PhysicalParams) (y : ℝ) : p.yOfX (p.xOfY y) = y := by
  simp only [yOfX, xOfY]
  exact mul_div_cancel_left₀ y (ne_of_gt p.hL)

@[simp]
lemma xOfY_yOfX (p : PhysicalParams) (x : ℝ) : p.xOfY (p.yOfX x) = x := by
  simp only [yOfX, xOfY]
  exact mul_div_cancel₀ x (ne_of_gt p.hL)

@[simp]
lemma tauOfT_tOfTau (p : PhysicalParams) (τ : ℝ) : p.tauOfT (p.tOfTau τ) = τ := by
  simp only [tauOfT, tOfTau]
  have hL2 : p.L ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt p.hL)
  have hα2 : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  rw [← mul_assoc, div_mul_div_cancel₀ hL2, div_self hα2, one_mul]

@[simp]
lemma tOfTau_tauOfT (p : PhysicalParams) (t : ℝ) : p.tOfTau (p.tauOfT t) = t := by
  simp only [tauOfT, tOfTau]
  have hL2 : p.L ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt p.hL)
  have hα2 : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  rw [← mul_assoc, div_mul_div_cancel₀ hα2, div_self hL2, one_mul]

/-- Dimensionless temperature `θ(y, τ) = T(L y, L² τ / α₂) / T_r` (`\eqref{Aux0}`). -/
@[expose] noncomputable def thetaOfTemp (p : PhysicalParams) (T : ℝ → ℝ → ℝ) (y τ : ℝ) : ℝ :=
  T (p.xOfY y) (p.tOfTau τ) / p.T_r

/-- Dimensional temperature `T(x, t) = T_r * θ(x / L, α₂ t / L²)` reconstructed from `θ`. -/
@[expose] noncomputable def tempOfTheta (p : PhysicalParams) (θ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  p.T_r * θ (p.yOfX x) (p.tauOfT t)

/-- Dimensionless external source `\bar{s}(y, τ) = (L² / (T_r α₂)) * s(L y, L² τ / α₂)`. -/
@[expose] noncomputable def dimlessSource (p : PhysicalParams) (s : ℝ → ℝ → ℝ) (y τ : ℝ) : ℝ :=
  p.L ^ 2 / (p.T_r * p.α₂) * s (p.xOfY y) (p.tOfTau τ)

/-- Dimensionless initial temperature `θ₀(y) = T₀(L y) / T_r`. -/
@[expose] noncomputable def dimlessInit (p : PhysicalParams) (T₀ : ℝ → ℝ) (y : ℝ) : ℝ :=
  T₀ (p.xOfY y) / p.T_r

/-- Unapplied definition lemma for `dimlessSource`. -/
theorem dimlessSource_def (p : PhysicalParams) (s : ℝ → ℝ → ℝ) (y τ : ℝ) :
    p.dimlessSource s y τ = p.L ^ 2 / (p.T_r * p.α₂) * s (p.xOfY y) (p.tOfTau τ) := rfl

/-- Unapplied definition lemma for `dimlessInit`. -/
theorem dimlessInit_def (p : PhysicalParams) (T₀ : ℝ → ℝ) (y : ℝ) :
    p.dimlessInit T₀ y = T₀ (p.xOfY y) / p.T_r := rfl

@[simp]
lemma tempOfTheta_thetaOfTemp (p : PhysicalParams) (T : ℝ → ℝ → ℝ) (x t : ℝ) :
    p.tempOfTheta (p.thetaOfTemp T) x t = T x t := by
  simp only [tempOfTheta, thetaOfTemp, xOfY_yOfX, tOfTau_tauOfT]
  exact mul_div_cancel₀ (T x t) (ne_of_gt p.hTr)

@[simp]
lemma thetaOfTemp_tempOfTheta (p : PhysicalParams) (θ : ℝ → ℝ → ℝ) (y τ : ℝ) :
    p.thetaOfTemp (p.tempOfTheta θ) y τ = θ y τ := by
  simp only [tempOfTheta, thetaOfTemp, yOfX_xOfY, tauOfT_tOfTau]
  exact mul_div_cancel_left₀ (θ y τ) (ne_of_gt p.hTr)

/-- Dimensionless CDRS differential operator `\bar{D}₁` (`\eqref{Oper_adimen}`). -/
@[expose] noncomputable def dimlessDiffOp1 (p : PhysicalParams) (θ₁ : ℝ → ℝ → ℝ) (y τ : ℝ) : ℝ :=
  p.alphaBar * deriv (fun y' ↦ deriv (fun y'' ↦ θ₁ y'' τ) y') y -
    p.pe1 * deriv (fun y' ↦ θ₁ y' τ) y + p.nuBar1 * θ₁ y τ

/-- Dimensionless CDRS differential operator `\bar{D}₂` (`\eqref{Oper_adimen}`). -/
@[expose] noncomputable def dimlessDiffOp2 (p : PhysicalParams) (θ₂ : ℝ → ℝ → ℝ) (y τ : ℝ) : ℝ :=
  deriv (fun y' ↦ deriv (fun y'' ↦ θ₂ y'' τ) y') y -
    p.pe2 * deriv (fun y' ↦ θ₂ y' τ) y + p.nuBar2 * θ₂ y τ

/-- Unapplied definition lemma for `dimlessDiffOp1`. -/
theorem dimlessDiffOp1_def (p : PhysicalParams) (θ₁ : ℝ → ℝ → ℝ) (y τ : ℝ) :
    p.dimlessDiffOp1 θ₁ y τ =
      p.alphaBar * deriv (fun y' ↦ deriv (fun y'' ↦ θ₁ y'' τ) y') y -
        p.pe1 * deriv (fun y' ↦ θ₁ y' τ) y + p.nuBar1 * θ₁ y τ := rfl

/-- Unapplied definition lemma for `dimlessDiffOp2`. -/
theorem dimlessDiffOp2_def (p : PhysicalParams) (θ₂ : ℝ → ℝ → ℝ) (y τ : ℝ) :
    p.dimlessDiffOp2 θ₂ y τ =
      deriv (fun y' ↦ deriv (fun y'' ↦ θ₂ y'' τ) y') y -
        p.pe2 * deriv (fun y' ↦ θ₂ y' τ) y + p.nuBar2 * θ₂ y τ := rfl

/-- Predicate stating that `(θ₁, θ₂)` solves the dimensionless bilayer CDRS problem
`\eqref{SisT_adimen}`--`\eqref{Par_nuevos}`. -/
@[expose] def IsDimensionlessSolution (p : PhysicalParams) (sBar₁ sBar₂ : ℝ → ℝ → ℝ)
    (θ₁₀ θ₂₀ : ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ → ℝ) : Prop :=
  IsLayerSmooth 0 p.lBar θ₁ ∧
  IsLayerSmooth p.lBar 1 θ₂ ∧
  (∀ y ∈ Set.Ioo 0 p.lBar, ∀ τ > 0,
    deriv (fun τ' ↦ θ₁ y τ') τ = p.dimlessDiffOp1 θ₁ y τ + sBar₁ y τ) ∧
  (∀ y ∈ Set.Ioo p.lBar 1, ∀ τ > 0,
    deriv (fun τ' ↦ θ₂ y τ') τ = p.dimlessDiffOp2 θ₂ y τ + sBar₂ y τ) ∧
  (∀ τ > 0, derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) 0 = p.bi1Star * θ₁ 0 τ) ∧
  (∀ τ > 0, derivWithin (fun y' ↦ θ₂ y' τ) (Set.Icc p.lBar 1) 1 = p.bi2Star * θ₂ 1 τ) ∧
  (∀ τ > 0, θ₂ p.lBar τ =
    θ₁ p.lBar τ + p.RBar * derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
  (∀ τ > 0, derivWithin (fun y' ↦ θ₂ y' τ) (Set.Icc p.lBar 1) p.lBar =
    p.gamma * θ₁ p.lBar τ +
      p.sigma * derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
  (∀ y ∈ Set.Icc 0 p.lBar, θ₁ y 0 = θ₁₀ y) ∧
  (∀ y ∈ Set.Icc p.lBar 1, θ₂ y 0 = θ₂₀ y)

/-- Unapplied definition lemma for `IsDimensionlessSolution`. -/
theorem isDimensionlessSolution_def (p : PhysicalParams) (sBar₁ sBar₂ : ℝ → ℝ → ℝ)
    (θ₁₀ θ₂₀ : ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ → ℝ) :
    p.IsDimensionlessSolution sBar₁ sBar₂ θ₁₀ θ₂₀ θ₁ θ₂ ↔
      IsLayerSmooth 0 p.lBar θ₁ ∧
      IsLayerSmooth p.lBar 1 θ₂ ∧
      (∀ y ∈ Set.Ioo 0 p.lBar, ∀ τ > 0,
        deriv (fun τ' ↦ θ₁ y τ') τ = p.dimlessDiffOp1 θ₁ y τ + sBar₁ y τ) ∧
      (∀ y ∈ Set.Ioo p.lBar 1, ∀ τ > 0,
        deriv (fun τ' ↦ θ₂ y τ') τ = p.dimlessDiffOp2 θ₂ y τ + sBar₂ y τ) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) 0 = p.bi1Star * θ₁ 0 τ) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ θ₂ y' τ) (Set.Icc p.lBar 1) 1 = p.bi2Star * θ₂ 1 τ) ∧
      (∀ τ > 0, θ₂ p.lBar τ =
        θ₁ p.lBar τ + p.RBar * derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ θ₂ y' τ) (Set.Icc p.lBar 1) p.lBar =
        p.gamma * θ₁ p.lBar τ +
          p.sigma * derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
      (∀ y ∈ Set.Icc 0 p.lBar, θ₁ y 0 = θ₁₀ y) ∧
      (∀ y ∈ Set.Icc p.lBar 1, θ₂ y 0 = θ₂₀ y) := Iff.rfl

/-! ### Chain-Rule Helpers for Nondimensionalization -/

private lemma deriv_theta_y (p : PhysicalParams) {T : ℝ → ℝ → ℝ} {y τ : ℝ}
    (h : DifferentiableAt ℝ (fun x' ↦ T x' (p.tOfTau τ)) (p.xOfY y)) :
    deriv (fun y' ↦ p.thetaOfTemp T y' τ) y =
      p.L / p.T_r * deriv (fun x' ↦ T x' (p.tOfTau τ)) (p.xOfY y) := by
  have h1 : HasDerivAt (fun x' ↦ T x' (p.tOfTau τ))
      (deriv (fun x' ↦ T x' (p.tOfTau τ)) (p.xOfY y)) (p.xOfY y) := h.hasDerivAt
  have h2 : HasDerivAt (fun y' ↦ p.xOfY y') p.L y := by
    simpa [xOfY] using (hasDerivAt_id y).const_mul p.L
  have h3 : HasDerivAt (fun y' ↦ p.thetaOfTemp T y' τ)
      (deriv (fun x' ↦ T x' (p.tOfTau τ)) (p.xOfY y) * p.L / p.T_r) y :=
    (h1.comp y h2).div_const p.T_r
  rw [h3.deriv]
  ring

private lemma deriv2_theta_y (p : PhysicalParams) {T : ℝ → ℝ → ℝ} {y τ : ℝ}
    (h1 : ∀ᶠ y' in nhds y,
      DifferentiableAt ℝ (fun x' ↦ T x' (p.tOfTau τ)) (p.xOfY y'))
    (h2 : DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ T x'' (p.tOfTau τ)) x') (p.xOfY y)) :
    deriv (fun y' ↦ deriv (fun y'' ↦ p.thetaOfTemp T y'' τ) y') y =
      p.L ^ 2 / p.T_r *
        deriv (fun x' ↦ deriv (fun x'' ↦ T x'' (p.tOfTau τ)) x') (p.xOfY y) := by
  have heq : ∀ᶠ y' in nhds y,
      deriv (fun y'' ↦ p.thetaOfTemp T y'' τ) y' =
        p.L / p.T_r * deriv (fun x' ↦ T x' (p.tOfTau τ)) (p.xOfY y') := by
    filter_upwards [h1] with y' hy'
    exact deriv_theta_y p hy'
  rw [Filter.EventuallyEq.deriv_eq heq]
  have hd1 : HasDerivAt (fun x' ↦ deriv (fun x'' ↦ T x'' (p.tOfTau τ)) x')
      (deriv (fun x' ↦ deriv (fun x'' ↦ T x'' (p.tOfTau τ)) x') (p.xOfY y)) (p.xOfY y) :=
    h2.hasDerivAt
  have hd2 : HasDerivAt (fun y' ↦ p.xOfY y') p.L y := by
    simpa [xOfY] using (hasDerivAt_id y).const_mul p.L
  have hd3 : HasDerivAt (fun y' ↦ p.L / p.T_r * deriv (fun x' ↦ T x' (p.tOfTau τ)) (p.xOfY y'))
      (p.L / p.T_r *
        (deriv (fun x' ↦ deriv (fun x'' ↦ T x'' (p.tOfTau τ)) x') (p.xOfY y) * p.L)) y :=
    (hd1.comp y hd2).const_mul (p.L / p.T_r)
  rw [hd3.deriv]
  ring

private lemma deriv_theta_tau (p : PhysicalParams) {T : ℝ → ℝ → ℝ} {y τ : ℝ}
    (h : DifferentiableAt ℝ (fun t' ↦ T (p.xOfY y) t') (p.tOfTau τ)) :
    deriv (fun τ' ↦ p.thetaOfTemp T y τ') τ =
      p.L ^ 2 / (p.T_r * p.α₂) * deriv (fun t' ↦ T (p.xOfY y) t') (p.tOfTau τ) := by
  have h1 : HasDerivAt (fun t' ↦ T (p.xOfY y) t')
      (deriv (fun t' ↦ T (p.xOfY y) t') (p.tOfTau τ)) (p.tOfTau τ) := h.hasDerivAt
  have h2 : HasDerivAt (fun τ' ↦ p.tOfTau τ') (p.L ^ 2 / p.α₂) τ := by
    simpa [tOfTau] using (hasDerivAt_id τ).const_mul (p.L ^ 2 / p.α₂)
  have h3 : HasDerivAt (fun τ' ↦ p.thetaOfTemp T y τ')
      (deriv (fun t' ↦ T (p.xOfY y) t') (p.tOfTau τ) * (p.L ^ 2 / p.α₂) / p.T_r) τ :=
    (h1.comp τ h2).div_const p.T_r
  rw [h3.deriv]
  ring

private lemma xOfY_mem_Icc_iff (p : PhysicalParams) {a b y : ℝ} :
    p.xOfY y ∈ Set.Icc a b ↔ y ∈ Set.Icc (p.yOfX a) (p.yOfX b) := by
  simp only [Set.mem_Icc, xOfY, yOfX, le_div_iff₀ p.hL, div_le_iff₀ p.hL, mul_comm p.L]

private lemma xOfY_mem_Ioo_iff (p : PhysicalParams) {a b y : ℝ} :
    p.xOfY y ∈ Set.Ioo a b ↔ y ∈ Set.Ioo (p.yOfX a) (p.yOfX b) := by
  simp only [Set.mem_Ioo, xOfY, yOfX, lt_div_iff₀ p.hL, div_lt_iff₀ p.hL, mul_comm p.L]

private lemma derivWithin_theta_y (p : PhysicalParams) {a b : ℝ} (hab : a < b)
    {T : ℝ → ℝ → ℝ} {y τ : ℝ} (hy : y ∈ Set.Icc (p.yOfX a) (p.yOfX b))
    (h : DifferentiableWithinAt ℝ (fun x' ↦ T x' (p.tOfTau τ)) (Set.Icc a b) (p.xOfY y)) :
    derivWithin (fun y' ↦ p.thetaOfTemp T y' τ) (Set.Icc (p.yOfX a) (p.yOfX b)) y =
      p.L / p.T_r * derivWithin (fun x' ↦ T x' (p.tOfTau τ)) (Set.Icc a b) (p.xOfY y) := by
  have hyab : p.yOfX a < p.yOfX b := div_lt_div_of_pos_right hab p.hL
  have h1 : HasDerivWithinAt (fun x' ↦ T x' (p.tOfTau τ))
      (derivWithin (fun x' ↦ T x' (p.tOfTau τ)) (Set.Icc a b) (p.xOfY y))
      (Set.Icc a b) (p.xOfY y) := h.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun y' ↦ p.xOfY y') p.L (Set.Icc (p.yOfX a) (p.yOfX b)) y := by
    simpa [xOfY] using ((hasDerivAt_id y).const_mul p.L).hasDerivWithinAt
  have h3 : HasDerivWithinAt (fun y' ↦ p.thetaOfTemp T y' τ)
      (derivWithin (fun x' ↦ T x' (p.tOfTau τ)) (Set.Icc a b) (p.xOfY y) * p.L / p.T_r)
      (Set.Icc (p.yOfX a) (p.yOfX b)) y :=
    (h1.comp y h2 (fun _ hz ↦ p.xOfY_mem_Icc_iff.mpr hz)).div_const p.T_r
  rw [h3.derivWithin (uniqueDiffOn_Icc hyab y hy)]
  ring

private lemma layerSmooth_iff_theta (p : PhysicalParams) {a b : ℝ} (T : ℝ → ℝ → ℝ) :
    IsLayerSmooth a b T ↔ IsLayerSmooth (p.yOfX a) (p.yOfX b) (p.thetaOfTemp T) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro τ hτ
      have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
      exact ((h1 (p.tOfTau τ) ht).comp (differentiable_id.const_mul p.L).differentiableOn
        fun _ hy ↦ p.xOfY_mem_Icc_iff.mpr hy).div_const p.T_r
    · intro τ hτ
      have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
      exact ((h2 (p.tOfTau τ) ht).comp (contDiff_const.mul contDiff_id).contDiffOn
        fun _ hy ↦ p.xOfY_mem_Ioo_iff.mpr hy).div_const p.T_r
    · intro y hy
      exact ((h3 (p.xOfY y) (p.xOfY_mem_Ioo_iff.mpr hy)).comp
        (contDiff_const.mul contDiff_id).contDiffOn
        fun τ hτ ↦ mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ).div_const p.T_r
  · rintro ⟨h1, h2, h3⟩
    have hTeq : ∀ t : ℝ, (fun x' ↦ T x' t) =
        (fun x' ↦ p.T_r * p.thetaOfTemp T (p.yOfX x') (p.tauOfT t)) := by
      intro t; ext x'
      simp only [thetaOfTemp, xOfY_yOfX, tOfTau_tauOfT]
      exact (mul_div_cancel₀ (T x' t) (ne_of_gt p.hTr)).symm
    have hyOfX_diff : DifferentiableOn ℝ p.yOfX (Set.Icc a b) :=
      (differentiable_id.div_const p.L).differentiableOn
    have hyOfX_cd : ContDiffOn ℝ 2 p.yOfX (Set.Ioo a b) :=
      contDiff_id.contDiffOn.div_const p.L
    have htauOfT_cd : ContDiffOn ℝ 1 p.tauOfT (Set.Ioi 0) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hτ : 0 < p.tauOfT t := mul_pos (div_pos p.hα₂ (pow_pos p.hL 2)) ht
      rw [hTeq t]
      exact ((h1 (p.tauOfT t) hτ).comp hyOfX_diff
        fun x hx ↦ by rw [← xOfY_mem_Icc_iff, xOfY_yOfX]; exact hx).const_mul p.T_r
    · intro t ht
      have hτ : 0 < p.tauOfT t := mul_pos (div_pos p.hα₂ (pow_pos p.hL 2)) ht
      rw [hTeq t]
      exact contDiff_const.contDiffOn.mul
        ((h2 (p.tauOfT t) hτ).comp hyOfX_cd
          fun x hx ↦ by rw [← xOfY_mem_Ioo_iff, xOfY_yOfX]; exact hx)
    · intro x hx
      have hy : p.yOfX x ∈ Set.Ioo (p.yOfX a) (p.yOfX b) := by
        rw [← xOfY_mem_Ioo_iff, xOfY_yOfX]; exact hx
      have hcd := (contDiff_const (c := p.T_r)).contDiffOn.mul
        ((h3 (p.yOfX x) hy).comp htauOfT_cd
          fun t ht ↦ mul_pos (div_pos p.hα₂ (pow_pos p.hL 2)) ht)
      have hteq : (fun t' ↦ p.T_r * p.thetaOfTemp T (p.yOfX x) (p.tauOfT t')) =
          (fun t' ↦ T x t') := by
        ext t'
        simp only [thetaOfTemp, xOfY_yOfX, tOfTau_tauOfT]
        exact mul_div_cancel₀ (T x t') (ne_of_gt p.hTr)
      exact hcd.congr fun t' _ ↦ (congr_fun hteq t').symm

private lemma dimless_pde1_of_dim (p : PhysicalParams) {s₁ : ℝ → ℝ → ℝ} {T₁ : ℝ → ℝ → ℝ}
    (hsm1 : IsLayerSmooth 0 p.l T₁)
    (hpde1 : ∀ x ∈ Set.Ioo 0 p.l, ∀ t > 0, deriv (fun t' ↦ T₁ x t') t = p.diffOp1 T₁ x t + s₁ x t) :
    ∀ y ∈ Set.Ioo 0 p.lBar, ∀ τ > 0,
      deriv (fun τ' ↦ p.thetaOfTemp T₁ y τ') τ =
        p.dimlessDiffOp1 (p.thetaOfTemp T₁) y τ + p.dimlessSource s₁ y τ := by
  intro y hy τ hτ
  have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
  have hy' : y ∈ Set.Ioo (p.yOfX 0) (p.yOfX p.l) := by
    simpa [yOfX, lBar] using hy
  have hx : p.xOfY y ∈ Set.Ioo 0 p.l := p.xOfY_mem_Ioo_iff.mpr hy'
  have hd1 : ∀ᶠ z in nhds y, DifferentiableAt ℝ (fun x' ↦ T₁ x' (p.tOfTau τ)) (p.xOfY z) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy'] with z hz
    exact hsm1.differentiableAt_x (p.xOfY_mem_Ioo_iff.mpr hz) ht
  rw [deriv_theta_tau p (hsm1.differentiableAt_t hx ht),
    hpde1 (p.xOfY y) hx (p.tOfTau τ) ht, diffOp1, dimlessDiffOp1,
    deriv_theta_y p (hsm1.differentiableAt_x hx ht),
    deriv2_theta_y p hd1 (hsm1.differentiableAt_deriv_x hx ht)]
  simp only [thetaOfTemp, dimlessSource, alphaBar, pe1, nuBar1]
  have hα2 : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  have hTr : p.T_r ≠ 0 := ne_of_gt p.hTr
  field_simp

private lemma dimless_pde2_of_dim (p : PhysicalParams) {s₂ : ℝ → ℝ → ℝ} {T₂ : ℝ → ℝ → ℝ}
    (hsm2 : IsLayerSmooth p.l p.L T₂)
    (hpde2 : ∀ x ∈ Set.Ioo p.l p.L, ∀ t > 0,
      deriv (fun t' ↦ T₂ x t') t = p.diffOp2 T₂ x t + s₂ x t) :
    ∀ y ∈ Set.Ioo p.lBar 1, ∀ τ > 0,
      deriv (fun τ' ↦ p.thetaOfTemp T₂ y τ') τ =
        p.dimlessDiffOp2 (p.thetaOfTemp T₂) y τ + p.dimlessSource s₂ y τ := by
  intro y hy τ hτ
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
  have hy' : y ∈ Set.Ioo (p.yOfX p.l) (p.yOfX p.L) := by
    simpa [yOfX, lBar, div_self hL] using hy
  have hx : p.xOfY y ∈ Set.Ioo p.l p.L := p.xOfY_mem_Ioo_iff.mpr hy'
  have hd1 : ∀ᶠ z in nhds y, DifferentiableAt ℝ (fun x' ↦ T₂ x' (p.tOfTau τ)) (p.xOfY z) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy'] with z hz
    exact hsm2.differentiableAt_x (p.xOfY_mem_Ioo_iff.mpr hz) ht
  rw [deriv_theta_tau p (hsm2.differentiableAt_t hx ht),
    hpde2 (p.xOfY y) hx (p.tOfTau τ) ht, diffOp2, dimlessDiffOp2,
    deriv_theta_y p (hsm2.differentiableAt_x hx ht),
    deriv2_theta_y p hd1 (hsm2.differentiableAt_deriv_x hx ht)]
  simp only [thetaOfTemp, dimlessSource, pe2, nuBar2]
  have hα2 : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  have hTr : p.T_r ≠ 0 := ne_of_gt p.hTr
  field_simp

private lemma dim_pde1_of_dimless (p : PhysicalParams) {s₁ : ℝ → ℝ → ℝ} {T₁ : ℝ → ℝ → ℝ}
    (hsm1' : IsLayerSmooth 0 p.l T₁)
    (hpde1 : ∀ y ∈ Set.Ioo 0 p.lBar, ∀ τ > 0,
      deriv (fun τ' ↦ p.thetaOfTemp T₁ y τ') τ =
        p.dimlessDiffOp1 (p.thetaOfTemp T₁) y τ + p.dimlessSource s₁ y τ) :
    ∀ x ∈ Set.Ioo 0 p.l, ∀ t > 0, deriv (fun t' ↦ T₁ x t') t = p.diffOp1 T₁ x t + s₁ x t := by
  intro x hx t ht
  have hy : p.yOfX x ∈ Set.Ioo 0 p.lBar := ⟨div_pos hx.1 p.hL, div_lt_div_of_pos_right hx.2 p.hL⟩
  have hy' : p.yOfX x ∈ Set.Ioo (p.yOfX 0) (p.yOfX p.l) := by simpa [yOfX, lBar] using hy
  have hτ : 0 < p.tauOfT t := mul_pos (div_pos p.hα₂ (pow_pos p.hL 2)) ht
  have hd1 : ∀ᶠ z in nhds (p.yOfX x),
      DifferentiableAt ℝ (fun x' ↦ T₁ x' (p.tOfTau (p.tauOfT t))) (p.xOfY z) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy'] with z hz
    rw [tOfTau_tauOfT]
    exact hsm1'.differentiableAt_x (p.xOfY_mem_Ioo_iff.mpr hz) ht
  have heq := hpde1 (p.yOfX x) hy (p.tauOfT t) hτ
  rw [deriv_theta_tau p (by rw [xOfY_yOfX, tOfTau_tauOfT]; exact hsm1'.differentiableAt_t hx ht),
    dimlessDiffOp1,
    deriv_theta_y p
      (by rw [xOfY_yOfX, tOfTau_tauOfT]; exact hsm1'.differentiableAt_x hx ht),
    deriv2_theta_y p hd1
      (by rw [xOfY_yOfX, tOfTau_tauOfT]; exact hsm1'.differentiableAt_deriv_x hx ht)] at heq
  simp only [thetaOfTemp, dimlessSource, xOfY_yOfX, tOfTau_tauOfT, alphaBar, pe1, nuBar1] at heq
  rw [diffOp1]
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hα2 : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  have hTr : p.T_r ≠ 0 := ne_of_gt p.hTr
  have hmul := congr_arg (fun z ↦ z * (p.T_r * p.α₂ / p.L ^ 2)) heq
  have hlhs : p.L ^ 2 / (p.T_r * p.α₂) * deriv (fun t' ↦ T₁ x t') t * (p.T_r * p.α₂ / p.L ^ 2) =
      deriv (fun t' ↦ T₁ x t') t := by field_simp
  rw [hlhs] at hmul
  rw [hmul]
  field_simp

private lemma dim_pde2_of_dimless (p : PhysicalParams) {s₂ : ℝ → ℝ → ℝ} {T₂ : ℝ → ℝ → ℝ}
    (hsm2' : IsLayerSmooth p.l p.L T₂)
    (hpde2 : ∀ y ∈ Set.Ioo p.lBar 1, ∀ τ > 0,
      deriv (fun τ' ↦ p.thetaOfTemp T₂ y τ') τ =
        p.dimlessDiffOp2 (p.thetaOfTemp T₂) y τ + p.dimlessSource s₂ y τ) :
    ∀ x ∈ Set.Ioo p.l p.L, ∀ t > 0, deriv (fun t' ↦ T₂ x t') t = p.diffOp2 T₂ x t + s₂ x t := by
  intro x hx t ht
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hy : p.yOfX x ∈ Set.Ioo p.lBar 1 :=
    ⟨div_lt_div_of_pos_right hx.1 p.hL, (div_lt_one p.hL).mpr hx.2⟩
  have hy' : p.yOfX x ∈ Set.Ioo (p.yOfX p.l) (p.yOfX p.L) := by
    simpa [yOfX, lBar, div_self hL] using hy
  have hτ : 0 < p.tauOfT t := mul_pos (div_pos p.hα₂ (pow_pos p.hL 2)) ht
  have hd1 : ∀ᶠ z in nhds (p.yOfX x),
      DifferentiableAt ℝ (fun x' ↦ T₂ x' (p.tOfTau (p.tauOfT t))) (p.xOfY z) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy'] with z hz
    rw [tOfTau_tauOfT]
    exact hsm2'.differentiableAt_x (p.xOfY_mem_Ioo_iff.mpr hz) ht
  have heq := hpde2 (p.yOfX x) hy (p.tauOfT t) hτ
  rw [deriv_theta_tau p (by rw [xOfY_yOfX, tOfTau_tauOfT]; exact hsm2'.differentiableAt_t hx ht),
    dimlessDiffOp2,
    deriv_theta_y p
      (by rw [xOfY_yOfX, tOfTau_tauOfT]; exact hsm2'.differentiableAt_x hx ht),
    deriv2_theta_y p hd1
      (by rw [xOfY_yOfX, tOfTau_tauOfT]; exact hsm2'.differentiableAt_deriv_x hx ht)] at heq
  simp only [thetaOfTemp, dimlessSource, xOfY_yOfX, tOfTau_tauOfT, pe2, nuBar2] at heq
  rw [diffOp2]
  have hα2 : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  have hTr : p.T_r ≠ 0 := ne_of_gt p.hTr
  have hmul := congr_arg (fun z ↦ z * (p.T_r * p.α₂ / p.L ^ 2)) heq
  have hlhs : p.L ^ 2 / (p.T_r * p.α₂) * deriv (fun t' ↦ T₂ x t') t * (p.T_r * p.α₂ / p.L ^ 2) =
      deriv (fun t' ↦ T₂ x t') t := by field_simp
  rw [hlhs] at hmul
  rw [hmul]
  field_simp

private lemma dimless_bcs_iff (p : PhysicalParams) {T₁ T₂ : ℝ → ℝ → ℝ}
    (hsm1 : IsLayerSmooth 0 p.l T₁) (hsm2 : IsLayerSmooth p.l p.L T₂) :
    ((∀ t > 0, p.κ₁ * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) 0 =
        p.h₁ * T₁ 0 t + p.ρ₁ * p.C₁ * p.β₁ * T₁ 0 t) ∧
      (∀ t > 0, p.κ₂ * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.L =
        -p.h₂ * T₂ p.L t + p.ρ₂ * p.C₂ * p.β₂ * T₂ p.L t) ∧
      (∀ t > 0, T₂ p.l t =
        T₁ p.l t + p.R * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) p.l) ∧
      (∀ t > 0, p.κ₂ * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.l -
          p.ρ₂ * p.C₂ * p.β₂ * T₂ p.l t =
        p.κ₁ * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) p.l -
          p.ρ₁ * p.C₁ * p.β₁ * T₁ p.l t)) ↔
    ((∀ τ > 0, derivWithin (fun y' ↦ p.thetaOfTemp T₁ y' τ) (Set.Icc 0 p.lBar) 0 =
        p.bi1Star * p.thetaOfTemp T₁ 0 τ) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ p.thetaOfTemp T₂ y' τ) (Set.Icc p.lBar 1) 1 =
        p.bi2Star * p.thetaOfTemp T₂ 1 τ) ∧
      (∀ τ > 0, p.thetaOfTemp T₂ p.lBar τ =
        p.thetaOfTemp T₁ p.lBar τ +
          p.RBar * derivWithin (fun y' ↦ p.thetaOfTemp T₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ p.thetaOfTemp T₂ y' τ) (Set.Icc p.lBar 1) p.lBar =
        p.gamma * p.thetaOfTemp T₁ p.lBar τ +
          p.sigma * derivWithin (fun y' ↦ p.thetaOfTemp T₁ y' τ) (Set.Icc 0 p.lBar) p.lBar)) := by
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hα₁ : p.α₁ ≠ 0 := ne_of_gt p.hα₁
  have hα₂ : p.α₂ ≠ 0 := ne_of_gt p.hα₂
  have hκ₁ : p.κ₁ ≠ 0 := ne_of_gt p.hκ₁
  have hκ₂ : p.κ₂ ≠ 0 := ne_of_gt p.hκ₂
  have hTr : p.T_r ≠ 0 := ne_of_gt p.hTr
  have hρC1 : p.ρ₁ * p.C₁ = p.κ₁ / p.α₁ := eq_div_of_mul_eq hα₁ (by linarith [p.hdiff₁])
  have hρC2 : p.ρ₂ * p.C₂ = p.κ₂ / p.α₂ := eq_div_of_mul_eq hα₂ (by linarith [p.hdiff₂])
  have hx0 : p.xOfY 0 = 0 := by simp [xOfY]
  have hx1 : p.xOfY 1 = p.L := by simp [xOfY]
  have hxl : p.xOfY p.lBar = p.l := by simp [xOfY, lBar, mul_div_cancel₀ p.l hL]
  have hy0 : p.yOfX 0 = 0 := by simp [yOfX]
  have hyl : p.yOfX p.l = p.lBar := rfl
  have hyL : p.yOfX p.L = 1 := by simp [yOfX, div_self hL]
  have hd0 : ∀ τ > 0, derivWithin (fun y' ↦ p.thetaOfTemp T₁ y' τ) (Set.Icc 0 p.lBar) 0 =
      p.L / p.T_r * derivWithin (fun x' ↦ T₁ x' (p.tOfTau τ)) (Set.Icc 0 p.l) 0 := by
    intro τ hτ
    have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
    have h := derivWithin_theta_y p p.hl₀ (y := 0) (τ := τ) (T := T₁)
      (by rw [hy0, hyl]; exact ⟨le_refl 0, le_of_lt p.lBar_pos⟩)
      (by rw [hx0]; exact hsm1.1 _ ht 0 ⟨le_refl 0, le_of_lt p.hl₀⟩)
    rwa [hy0, hyl, hx0] at h
  have hd1 : ∀ τ > 0, derivWithin (fun y' ↦ p.thetaOfTemp T₂ y' τ) (Set.Icc p.lBar 1) 1 =
      p.L / p.T_r * derivWithin (fun x' ↦ T₂ x' (p.tOfTau τ)) (Set.Icc p.l p.L) p.L := by
    intro τ hτ
    have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
    have h := derivWithin_theta_y p p.hlL (y := 1) (τ := τ) (T := T₂)
      (by rw [hyl, hyL]; exact ⟨le_of_lt p.lBar_lt_one, le_refl 1⟩)
      (by rw [hx1]; exact hsm2.1 _ ht p.L ⟨le_of_lt p.hlL, le_refl p.L⟩)
    rwa [hyl, hyL, hx1] at h
  have hdl1 : ∀ τ > 0, derivWithin (fun y' ↦ p.thetaOfTemp T₁ y' τ) (Set.Icc 0 p.lBar) p.lBar =
      p.L / p.T_r * derivWithin (fun x' ↦ T₁ x' (p.tOfTau τ)) (Set.Icc 0 p.l) p.l := by
    intro τ hτ
    have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
    have h := derivWithin_theta_y p p.hl₀ (y := p.lBar) (τ := τ) (T := T₁)
      (by rw [hy0, hyl]; exact ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩)
      (by rw [hxl]; exact hsm1.1 _ ht p.l ⟨le_of_lt p.hl₀, le_refl p.l⟩)
    rwa [hy0, hyl, hxl] at h
  have hdl2 : ∀ τ > 0, derivWithin (fun y' ↦ p.thetaOfTemp T₂ y' τ) (Set.Icc p.lBar 1) p.lBar =
      p.L / p.T_r * derivWithin (fun x' ↦ T₂ x' (p.tOfTau τ)) (Set.Icc p.l p.L) p.l := by
    intro τ hτ
    have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
    have h := derivWithin_theta_y p p.hlL (y := p.lBar) (τ := τ) (T := T₂)
      (by rw [hyl, hyL]; exact ⟨le_refl p.lBar, le_of_lt p.lBar_lt_one⟩)
      (by rw [hxl]; exact hsm2.1 _ ht p.l ⟨le_refl p.l, le_of_lt p.hlL⟩)
    rwa [hyl, hyL, hxl] at h
  constructor
  · rintro ⟨hbc1, hbc2, hint1, hint2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
      rw [hd0 τ hτ]
      simp only [thetaOfTemp, hx0, bi1Star, pe1, alphaBar, bi1, kappaBar]
      have hb := hbc1 (p.tOfTau τ) ht
      rw [hρC1] at hb
      have hder : derivWithin (fun x' ↦ T₁ x' (p.tOfTau τ)) (Set.Icc 0 p.l) 0 =
          (p.h₁ + p.κ₁ / p.α₁ * p.β₁) / p.κ₁ * T₁ 0 (p.tOfTau τ) := by
        rw [div_mul_eq_mul_div]
        exact eq_div_of_mul_eq hκ₁ (by linarith)
      rw [hder]; field_simp; ring
    · intro τ hτ
      have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
      rw [hd1 τ hτ]
      simp only [thetaOfTemp, hx1, bi2Star, pe2, bi2]
      have hb := hbc2 (p.tOfTau τ) ht
      rw [hρC2] at hb
      have hder : derivWithin (fun x' ↦ T₂ x' (p.tOfTau τ)) (Set.Icc p.l p.L) p.L =
          (-p.h₂ + p.κ₂ / p.α₂ * p.β₂) / p.κ₂ * T₂ p.L (p.tOfTau τ) := by
        rw [div_mul_eq_mul_div]
        exact eq_div_of_mul_eq hκ₂ (by linarith)
      rw [hder]; field_simp; ring
    · intro τ hτ
      have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
      rw [hdl1 τ hτ]
      simp only [thetaOfTemp, hxl, RBar, hint1 (p.tOfTau τ) ht]
      field_simp
    · intro τ hτ
      have ht : 0 < p.tOfTau τ := mul_pos (div_pos (pow_pos p.hL 2) p.hα₂) hτ
      rw [hdl1 τ hτ, hdl2 τ hτ]
      have hj := hint1 (p.tOfTau τ) ht
      have hf := hint2 (p.tOfTau τ) ht
      rw [hρC1, hρC2, hj] at hf
      simp only [thetaOfTemp, hxl, gamma, sigma, pe1, pe2, kappaBar, alphaBar, RBar]
      have hder2 : derivWithin (fun x' ↦ T₂ x' (p.tOfTau τ)) (Set.Icc p.l p.L) p.l =
          (p.κ₂ / p.α₂ * p.β₂ * (T₁ p.l (p.tOfTau τ) +
            p.R * derivWithin (fun x' ↦ T₁ x' (p.tOfTau τ)) (Set.Icc 0 p.l) p.l) +
            p.κ₁ * derivWithin (fun x' ↦ T₁ x' (p.tOfTau τ)) (Set.Icc 0 p.l) p.l -
            p.κ₁ / p.α₁ * p.β₁ * T₁ p.l (p.tOfTau τ)) / p.κ₂ :=
        eq_div_of_mul_eq hκ₂ (by linarith)
      rw [hder2]; field_simp; ring
  · rintro ⟨hbc1, hbc2, hint1, hint2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have hτ : 0 < p.tauOfT t := mul_pos (div_pos p.hα₂ (pow_pos p.hL 2)) ht
      have hb := hbc1 (p.tauOfT t) hτ
      rw [hd0 (p.tauOfT t) hτ, tOfTau_tauOfT] at hb
      simp only [thetaOfTemp, hx0, tOfTau_tauOfT, bi1Star, pe1, alphaBar, bi1, kappaBar] at hb
      rw [hρC1]
      have hmul := congr_arg (fun z ↦ z * (p.T_r * p.κ₁ / p.L)) hb
      have hlhs : p.L / p.T_r * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) 0 *
          (p.T_r * p.κ₁ / p.L) =
          p.κ₁ * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) 0 := by field_simp
      rw [hlhs] at hmul; rw [hmul]; field_simp; ring
    · intro t ht
      have hτ : 0 < p.tauOfT t := mul_pos (div_pos p.hα₂ (pow_pos p.hL 2)) ht
      have hb := hbc2 (p.tauOfT t) hτ
      rw [hd1 (p.tauOfT t) hτ, tOfTau_tauOfT] at hb
      simp only [thetaOfTemp, hx1, tOfTau_tauOfT, bi2Star, pe2, bi2] at hb
      rw [hρC2]
      have hmul := congr_arg (fun z ↦ z * (p.T_r * p.κ₂ / p.L)) hb
      have hlhs : p.L / p.T_r * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.L *
          (p.T_r * p.κ₂ / p.L) =
          p.κ₂ * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.L := by field_simp
      rw [hlhs] at hmul; rw [hmul]; field_simp; ring
    · intro t ht
      have hτ : 0 < p.tauOfT t := mul_pos (div_pos p.hα₂ (pow_pos p.hL 2)) ht
      have hj := hint1 (p.tauOfT t) hτ
      rw [hdl1 (p.tauOfT t) hτ, tOfTau_tauOfT] at hj
      simp only [thetaOfTemp, hxl, tOfTau_tauOfT, RBar] at hj
      have hmul := congr_arg (fun z ↦ z * p.T_r) hj
      rw [div_mul_cancel₀ _ hTr] at hmul; rw [hmul]; field_simp
    · intro t ht
      have hτ : 0 < p.tauOfT t := mul_pos (div_pos p.hα₂ (pow_pos p.hL 2)) ht
      have hj := hint1 (p.tauOfT t) hτ
      rw [hdl1 (p.tauOfT t) hτ, tOfTau_tauOfT] at hj
      simp only [thetaOfTemp, hxl, tOfTau_tauOfT, RBar] at hj
      have hjT : T₂ p.l t =
          T₁ p.l t + p.R * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) p.l := by
        have hmul := congr_arg (fun z ↦ z * p.T_r) hj
        rw [div_mul_cancel₀ _ hTr] at hmul; rw [hmul]; field_simp
      have hf := hint2 (p.tauOfT t) hτ
      rw [hdl1 (p.tauOfT t) hτ, hdl2 (p.tauOfT t) hτ, tOfTau_tauOfT] at hf
      simp only [thetaOfTemp, hxl, tOfTau_tauOfT, gamma, sigma, pe1, pe2, kappaBar,
        alphaBar, RBar] at hf
      rw [hρC1, hρC2, hjT]
      have hmul := congr_arg (fun z ↦ z * (p.T_r * p.κ₂ / p.L)) hf
      have hlhs : p.L / p.T_r * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.l *
          (p.T_r * p.κ₂ / p.L) =
          p.κ₂ * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.l := by field_simp
      rw [hlhs] at hmul
      have hder2 : p.κ₂ * derivWithin (fun x' ↦ T₂ x' t) (Set.Icc p.l p.L) p.l =
          ((p.L / p.α₂ * p.β₂ - p.L / p.α₂ * p.β₁ * (p.κ₁ / p.κ₂ / (p.α₁ / p.α₂))) *
              (T₁ p.l t / p.T_r) +
            (p.κ₁ / p.κ₂ + p.R / p.L * (p.L / p.α₂ * p.β₂)) *
              (p.L / p.T_r * derivWithin (fun x' ↦ T₁ x' t) (Set.Icc 0 p.l) p.l)) *
            (p.T_r * p.κ₂ / p.L) := by linarith
      rw [hder2]; field_simp; ring

/-- **Section 3 Nondimensionalization Equivalence (`\eqref{Ec_Parab}`--`\eqref{Par_nuevos}`)**:
`(T₁, T₂)` is a classical solution of the dimensional bilayer CDRS problem if and only if
`(θ₁, θ₂)` solves the dimensionless bilayer CDRS system. -/
theorem dimensional_iff_dimensionless (p : PhysicalParams) (s₁ s₂ : ℝ → ℝ → ℝ)
    (T₁₀ T₂₀ : ℝ → ℝ) (T₁ T₂ : ℝ → ℝ → ℝ) :
    p.IsDimensionalSolution s₁ s₂ T₁₀ T₂₀ T₁ T₂ ↔
      p.IsDimensionlessSolution (p.dimlessSource s₁) (p.dimlessSource s₂)
        (p.dimlessInit T₁₀) (p.dimlessInit T₂₀)
        (p.thetaOfTemp T₁) (p.thetaOfTemp T₂) := by
  have hL : p.L ≠ 0 := ne_of_gt p.hL
  have hTr : p.T_r ≠ 0 := ne_of_gt p.hTr
  have hs1 : IsLayerSmooth 0 p.l T₁ ↔ IsLayerSmooth 0 p.lBar (p.thetaOfTemp T₁) := by
    have h := layerSmooth_iff_theta p (a := 0) (b := p.l) T₁
    rwa [show p.yOfX 0 = 0 by simp [yOfX], show p.yOfX p.l = p.lBar by rfl] at h
  have hs2 : IsLayerSmooth p.l p.L T₂ ↔ IsLayerSmooth p.lBar 1 (p.thetaOfTemp T₂) := by
    have h := layerSmooth_iff_theta p (a := p.l) (b := p.L) T₂
    rwa [show p.yOfX p.l = p.lBar by rfl, show p.yOfX p.L = 1 by simp [yOfX, div_self hL]] at h
  have hic1 : (∀ x ∈ Set.Icc 0 p.l, T₁ x 0 = T₁₀ x) ↔
      (∀ y ∈ Set.Icc 0 p.lBar, p.thetaOfTemp T₁ y 0 = p.dimlessInit T₁₀ y) := by
    have h0 : p.tOfTau 0 = 0 := by simp [tOfTau]
    simp only [thetaOfTemp, dimlessInit, h0]
    constructor
    · intro h y hy
      have hy' : y ∈ Set.Icc (p.yOfX 0) (p.yOfX p.l) := by simpa [yOfX, lBar] using hy
      rw [h (p.xOfY y) (p.xOfY_mem_Icc_iff.mpr hy')]
    · intro h x hx
      have hy : p.yOfX x ∈ Set.Icc 0 p.lBar := ⟨div_nonneg hx.1 (le_of_lt p.hL),
        div_le_div_of_nonneg_right hx.2 (le_of_lt p.hL)⟩
      have hx' := h (p.yOfX x) hy
      rw [xOfY_yOfX] at hx'
      exact (div_left_inj₀ hTr).mp hx'
  have hic2 : (∀ x ∈ Set.Icc p.l p.L, T₂ x 0 = T₂₀ x) ↔
      (∀ y ∈ Set.Icc p.lBar 1, p.thetaOfTemp T₂ y 0 = p.dimlessInit T₂₀ y) := by
    have h0 : p.tOfTau 0 = 0 := by simp [tOfTau]
    simp only [thetaOfTemp, dimlessInit, h0]
    constructor
    · intro h y hy
      have hy' : y ∈ Set.Icc (p.yOfX p.l) (p.yOfX p.L) := by
        simpa [yOfX, lBar, div_self hL] using hy
      rw [h (p.xOfY y) (p.xOfY_mem_Icc_iff.mpr hy')]
    · intro h x hx
      have hy : p.yOfX x ∈ Set.Icc p.lBar 1 :=
        ⟨div_le_div_of_nonneg_right hx.1 (le_of_lt p.hL), (div_le_one p.hL).mpr hx.2⟩
      have hx' := h (p.yOfX x) hy
      rw [xOfY_yOfX] at hx'
      exact (div_left_inj₀ hTr).mp hx'
  constructor
  · rintro ⟨hsm1, hsm2, hpde1, hpde2, hbc1, hbc2, hint1, hint2, h01, h02⟩
    have hbcs := (dimless_bcs_iff p hsm1 hsm2).mp ⟨hbc1, hbc2, hint1, hint2⟩
    exact ⟨hs1.mp hsm1, hs2.mp hsm2, dimless_pde1_of_dim p hsm1 hpde1,
      dimless_pde2_of_dim p hsm2 hpde2, hbcs.1, hbcs.2.1, hbcs.2.2.1, hbcs.2.2.2,
      hic1.mp h01, hic2.mp h02⟩
  · rintro ⟨hsm1, hsm2, hpde1, hpde2, hbc1, hbc2, hint1, hint2, h01, h02⟩
    have hsm1' := hs1.mpr hsm1
    have hsm2' := hs2.mpr hsm2
    have hbcs := (dimless_bcs_iff p hsm1' hsm2').mpr ⟨hbc1, hbc2, hint1, hint2⟩
    exact ⟨hsm1', hsm2', dim_pde1_of_dimless p hsm1' hpde1,
      dim_pde2_of_dimless p hsm2' hpde2, hbcs.1, hbcs.2.1, hbcs.2.2.1, hbcs.2.2.2,
      hic1.mpr h01, hic2.mpr h02⟩

/-! ### Moving-Frame Transformation Eliminating Advection (`\eqref{Def_w}`--`\eqref{Aux1}`) -/

/-- Exponential spatial shift exponent `χ₁ = Pe₁ / (2 \bar{α})` in layer 1 (`\eqref{chis}`). -/
@[expose] noncomputable def chi1 (p : PhysicalParams) : ℝ := p.pe1 / (2 * p.alphaBar)

/-- Exponential spatial shift exponent `χ₂ = Pe₂ / 2` in layer 2 (`\eqref{chis}`). -/
@[expose] noncomputable def chi2 (p : PhysicalParams) : ℝ := p.pe2 / 2

/-- Effective reaction parameter `ψ₁ = \bar{ν}₁ - \bar{α} χ₁²` in layer 1 (`\eqref{Aux1}`). -/
@[expose] noncomputable def psi1 (p : PhysicalParams) : ℝ := p.nuBar1 - p.alphaBar * p.chi1 ^ 2

/-- Effective reaction parameter `ψ₂ = \bar{ν}₂ - χ₂²` in layer 2 (`\eqref{Aux1}`). -/
@[expose] noncomputable def psi2 (p : PhysicalParams) : ℝ := p.nuBar2 - p.chi2 ^ 2

/-- Shifted left boundary coefficient `\bar{Bi}₁ = Bi₁* - χ₁` (`\eqref{Aux1}`). -/
@[expose] noncomputable def biBar1 (p : PhysicalParams) : ℝ := p.bi1Star - p.chi1

/-- Shifted right boundary coefficient `\bar{Bi}₂ = Bi₂* - χ₂` (`\eqref{Aux1}`). -/
@[expose] noncomputable def biBar2 (p : PhysicalParams) : ℝ := p.bi2Star - p.chi2

/-- Interfacial exponential factor `ξ = \exp(\bar{l} (χ₁ - χ₂))` (`\eqref{Aux1}`). -/
@[expose] noncomputable def xi (p : PhysicalParams) : ℝ := Real.exp (p.lBar * (p.chi1 - p.chi2))

/-- Interfacial auxiliary constant `δ = 1 + \bar{R} χ₁` (`\eqref{Aux1}`). -/
@[expose] noncomputable def delta (p : PhysicalParams) : ℝ := 1 + p.RBar * p.chi1

/-- Interfacial transmission coefficient `φ = ξ δ` (`\eqref{Aux1}`). -/
@[expose] noncomputable def phi (p : PhysicalParams) : ℝ := p.xi * p.delta

/-- Interfacial resistance coefficient `μ = ξ \bar{R}` (`\eqref{Aux1}`). -/
@[expose] noncomputable def mu (p : PhysicalParams) : ℝ := p.xi * p.RBar

/-- Interfacial flux coupling coefficient `η = ξ (γ + σ χ₁ - δ χ₂)` (`\eqref{Aux1}`). -/
@[expose] noncomputable def eta (p : PhysicalParams) : ℝ :=
  p.xi * (p.gamma + p.sigma * p.chi1 - p.delta * p.chi2)

/-- Interfacial flux transmission coefficient `φ_v = ξ (σ - \bar{R} χ₂)` (`\eqref{Aux1}`). -/
@[expose] noncomputable def varphi (p : PhysicalParams) : ℝ := p.xi * (p.sigma - p.RBar * p.chi2)

lemma xi_pos (p : PhysicalParams) : 0 < p.xi := Real.exp_pos _

/-- Advection-removed field `Θ(y, τ) = \exp(-χ y) θ(y, τ)` (`\eqref{Def_w}`). -/
@[expose] noncomputable def advRemovedOfTheta (χ : ℝ) (θ : ℝ → ℝ → ℝ) (y τ : ℝ) : ℝ :=
  Real.exp (-χ * y) * θ y τ

/-- Dimensionless temperature `θ(y, τ) = \exp(χ y) Θ(y, τ)` reconstructed from `Θ`
(`\eqref{Def_w}`). -/
@[expose] noncomputable def thetaOfAdvRemoved (χ : ℝ) (Θ : ℝ → ℝ → ℝ) (y τ : ℝ) : ℝ :=
  Real.exp (χ * y) * Θ y τ

/-- Advection-removed source `\hat{s}(y, τ) = \bar{s}(y, τ) \exp(-χ y)` (`\eqref{Aux1}`). -/
@[expose] noncomputable def advRemovedSource (χ : ℝ) (sBar : ℝ → ℝ → ℝ) (y τ : ℝ) : ℝ :=
  sBar y τ * Real.exp (-χ * y)

/-- Advection-removed initial condition `Θ₀(y) = θ₀(y) \exp(-χ y)` (`\eqref{Aux1}`). -/
@[expose] noncomputable def advRemovedInit (χ : ℝ) (θ₀ : ℝ → ℝ) (y : ℝ) : ℝ :=
  θ₀ y * Real.exp (-χ * y)

/-- Unapplied definition lemma for `thetaOfAdvRemoved`. -/
theorem thetaOfAdvRemoved_def (χ : ℝ) (Θ : ℝ → ℝ → ℝ) (y τ : ℝ) :
    thetaOfAdvRemoved χ Θ y τ = Real.exp (χ * y) * Θ y τ := rfl

/-- Unapplied definition lemma for `advRemovedSource`. -/
theorem advRemovedSource_def (χ : ℝ) (sBar : ℝ → ℝ → ℝ) (y τ : ℝ) :
    advRemovedSource χ sBar y τ = sBar y τ * Real.exp (-χ * y) := rfl

/-- Unapplied definition lemma for `advRemovedInit`. -/
theorem advRemovedInit_def (χ : ℝ) (θ₀ : ℝ → ℝ) (y : ℝ) :
    advRemovedInit χ θ₀ y = θ₀ y * Real.exp (-χ * y) := rfl

@[simp]
lemma thetaOfAdvRemoved_advRemovedOfTheta (χ : ℝ) (θ : ℝ → ℝ → ℝ) (y τ : ℝ) :
    thetaOfAdvRemoved χ (advRemovedOfTheta χ θ) y τ = θ y τ := by
  simp only [thetaOfAdvRemoved, advRemovedOfTheta, ← mul_assoc, ← Real.exp_add]
  ring_nf
  simp

@[simp]
lemma advRemovedOfTheta_thetaOfAdvRemoved (χ : ℝ) (Θ : ℝ → ℝ → ℝ) (y τ : ℝ) :
    advRemovedOfTheta χ (thetaOfAdvRemoved χ Θ) y τ = Θ y τ := by
  simp only [thetaOfAdvRemoved, advRemovedOfTheta, ← mul_assoc, ← Real.exp_add]
  ring_nf
  simp

/-- Predicate stating that `(Θ₁, Θ₂)` solves the advection-removed diffusion-reaction-source
system `\eqref{Sist_w1}`--`\eqref{Aux1}`. -/
@[expose]
def IsAdvRemovedSolution (p : PhysicalParams) (sHat₁ sHat₂ : ℝ → ℝ → ℝ) (Θ₁₀ Θ₂₀ : ℝ → ℝ)
    (Θ₁ Θ₂ : ℝ → ℝ → ℝ) : Prop :=
  IsLayerSmooth 0 p.lBar Θ₁ ∧
  IsLayerSmooth p.lBar 1 Θ₂ ∧
  (∀ y ∈ Set.Ioo 0 p.lBar, ∀ τ > 0,
    deriv (fun τ' ↦ Θ₁ y τ') τ =
      p.alphaBar * deriv (fun y' ↦ deriv (fun y'' ↦ Θ₁ y'' τ) y') y +
        p.psi1 * Θ₁ y τ + sHat₁ y τ) ∧
  (∀ y ∈ Set.Ioo p.lBar 1, ∀ τ > 0,
    deriv (fun τ' ↦ Θ₂ y τ') τ =
      deriv (fun y' ↦ deriv (fun y'' ↦ Θ₂ y'' τ) y') y +
        p.psi2 * Θ₂ y τ + sHat₂ y τ) ∧
  (∀ τ > 0, derivWithin (fun y' ↦ Θ₁ y' τ) (Set.Icc 0 p.lBar) 0 = p.biBar1 * Θ₁ 0 τ) ∧
  (∀ τ > 0, derivWithin (fun y' ↦ Θ₂ y' τ) (Set.Icc p.lBar 1) 1 = p.biBar2 * Θ₂ 1 τ) ∧
  (∀ τ > 0, Θ₂ p.lBar τ =
    p.phi * Θ₁ p.lBar τ + p.mu * derivWithin (fun y' ↦ Θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
  (∀ τ > 0, derivWithin (fun y' ↦ Θ₂ y' τ) (Set.Icc p.lBar 1) p.lBar =
    p.eta * Θ₁ p.lBar τ +
      p.varphi * derivWithin (fun y' ↦ Θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
  (∀ y ∈ Set.Icc 0 p.lBar, Θ₁ y 0 = Θ₁₀ y) ∧
  (∀ y ∈ Set.Icc p.lBar 1, Θ₂ y 0 = Θ₂₀ y)

/-- Unapplied definition lemma for `IsAdvRemovedSolution`. -/
theorem isAdvRemovedSolution_def (p : PhysicalParams) (sHat₁ sHat₂ : ℝ → ℝ → ℝ)
    (Θ₁₀ Θ₂₀ : ℝ → ℝ) (Θ₁ Θ₂ : ℝ → ℝ → ℝ) :
    p.IsAdvRemovedSolution sHat₁ sHat₂ Θ₁₀ Θ₂₀ Θ₁ Θ₂ ↔
      IsLayerSmooth 0 p.lBar Θ₁ ∧
      IsLayerSmooth p.lBar 1 Θ₂ ∧
      (∀ y ∈ Set.Ioo 0 p.lBar, ∀ τ > 0,
        deriv (fun τ' ↦ Θ₁ y τ') τ =
          p.alphaBar * deriv (fun y' ↦ deriv (fun y'' ↦ Θ₁ y'' τ) y') y +
            p.psi1 * Θ₁ y τ + sHat₁ y τ) ∧
      (∀ y ∈ Set.Ioo p.lBar 1, ∀ τ > 0,
        deriv (fun τ' ↦ Θ₂ y τ') τ =
          deriv (fun y' ↦ deriv (fun y'' ↦ Θ₂ y'' τ) y') y +
            p.psi2 * Θ₂ y τ + sHat₂ y τ) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ Θ₁ y' τ) (Set.Icc 0 p.lBar) 0 = p.biBar1 * Θ₁ 0 τ) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ Θ₂ y' τ) (Set.Icc p.lBar 1) 1 = p.biBar2 * Θ₂ 1 τ) ∧
      (∀ τ > 0, Θ₂ p.lBar τ =
        p.phi * Θ₁ p.lBar τ +
          p.mu * derivWithin (fun y' ↦ Θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ Θ₂ y' τ) (Set.Icc p.lBar 1) p.lBar =
        p.eta * Θ₁ p.lBar τ +
          p.varphi * derivWithin (fun y' ↦ Θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
      (∀ y ∈ Set.Icc 0 p.lBar, Θ₁ y 0 = Θ₁₀ y) ∧
      (∀ y ∈ Set.Icc p.lBar 1, Θ₂ y 0 = Θ₂₀ y) := Iff.rfl

/-! ### Chain-Rule Helpers for Advection Removal -/

private lemma deriv_exp_scale_mul {f : ℝ → ℝ} {c y : ℝ} (hf : DifferentiableAt ℝ f y) :
    deriv (fun y' ↦ Real.exp (c * y') * f y') y =
      Real.exp (c * y) * (deriv f y + c * f y) := by
  have hexp : HasDerivAt (fun y' ↦ Real.exp (c * y')) (Real.exp (c * y) * c) y := by
    simpa [mul_comm] using ((hasDerivAt_id y).const_mul c).exp
  have hprod : HasDerivAt (fun y' ↦ Real.exp (c * y') * f y')
      (Real.exp (c * y) * c * f y + Real.exp (c * y) * deriv f y) y :=
    hexp.mul hf.hasDerivAt
  rw [hprod.deriv]
  ring

private lemma derivWithin_exp_scale_mul {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {c y : ℝ}
    (hy : y ∈ Set.Icc a b) (hf : DifferentiableWithinAt ℝ f (Set.Icc a b) y) :
    derivWithin (fun y' ↦ Real.exp (c * y') * f y') (Set.Icc a b) y =
      Real.exp (c * y) * (derivWithin f (Set.Icc a b) y + c * f y) := by
  have hexp : HasDerivWithinAt (fun y' ↦ Real.exp (c * y'))
      (Real.exp (c * y) * c) (Set.Icc a b) y := by
    simpa [mul_comm] using ((hasDerivAt_id y).const_mul c).exp.hasDerivWithinAt
  have hprod : HasDerivWithinAt (fun y' ↦ Real.exp (c * y') * f y')
      (Real.exp (c * y) * c * f y + Real.exp (c * y) * derivWithin f (Set.Icc a b) y)
      (Set.Icc a b) y :=
    hexp.mul hf.hasDerivWithinAt
  rw [hprod.derivWithin (uniqueDiffOn_Icc hab y hy)]
  ring

private lemma deriv2_exp_scale_mul {f : ℝ → ℝ} {c y : ℝ}
    (hf1 : ∀ᶠ y' in nhds y, DifferentiableAt ℝ f y')
    (hf2 : DifferentiableAt ℝ (deriv f) y) :
    deriv (fun y' ↦ deriv (fun y'' ↦ Real.exp (c * y'') * f y'') y') y =
      Real.exp (c * y) * (deriv (deriv f) y + 2 * c * deriv f y + c ^ 2 * f y) := by
  have heq : ∀ᶠ y' in nhds y,
      deriv (fun y'' ↦ Real.exp (c * y'') * f y'') y' =
        Real.exp (c * y') * (deriv f y' + c * f y') := by
    filter_upwards [hf1] with y' hy'
    exact deriv_exp_scale_mul hy'
  rw [Filter.EventuallyEq.deriv_eq heq]
  have hd : DifferentiableAt ℝ (fun y' ↦ deriv f y' + c * f y') y :=
    hf2.add (hf1.self_of_nhds.const_mul c)
  have hsum : deriv (fun y' ↦ deriv f y' + c * f y') y =
      deriv (deriv f) y + c * deriv f y := by
    have h1 := hf2.hasDerivAt.add (hf1.self_of_nhds.hasDerivAt.const_mul c)
    exact h1.deriv
  rw [deriv_exp_scale_mul hd, hsum]
  ring

private lemma layerSmooth_iff_exp_scale (c a b : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLayerSmooth a b u ↔
      IsLayerSmooth a b (fun y τ ↦ Real.exp (c * y) * u y τ) := by
  have hstep : ∀ (k : ℝ) (v : ℝ → ℝ → ℝ),
      IsLayerSmooth a b v → IsLayerSmooth a b (fun y τ ↦ Real.exp (k * y) * v y τ) := by
    intro k v ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro τ hτ
      exact (differentiable_id.const_mul k).exp.differentiableOn.mul (h1 τ hτ)
    · intro τ hτ
      exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.mul (h2 τ hτ)
    · intro y hy
      exact contDiff_const.contDiffOn.mul (h3 y hy)
  refine ⟨hstep c u, fun h ↦ ?_⟩
  have h' := hstep (-c) (fun y τ ↦ Real.exp (c * y) * u y τ) h
  have heq : (fun y τ ↦ Real.exp (-c * y) * (Real.exp (c * y) * u y τ)) = u := by
    ext y τ; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  rwa [heq] at h'

private lemma adv_pde1_iff (p : PhysicalParams) {sBar₁ : ℝ → ℝ → ℝ} {θ₁ : ℝ → ℝ → ℝ}
    (hsm1 : IsLayerSmooth 0 p.lBar θ₁) :
    (∀ y ∈ Set.Ioo 0 p.lBar, ∀ τ > 0,
      deriv (fun τ' ↦ θ₁ y τ') τ = p.dimlessDiffOp1 θ₁ y τ + sBar₁ y τ) ↔
    (∀ y ∈ Set.Ioo 0 p.lBar, ∀ τ > 0,
      deriv (fun τ' ↦ advRemovedOfTheta p.chi1 θ₁ y τ') τ =
        p.alphaBar * deriv (fun y' ↦ deriv (fun y'' ↦ advRemovedOfTheta p.chi1 θ₁ y'' τ) y') y +
          p.psi1 * advRemovedOfTheta p.chi1 θ₁ y τ + advRemovedSource p.chi1 sBar₁ y τ) := by
  have hαbar : p.alphaBar ≠ 0 := ne_of_gt p.alphaBar_pos
  refine forall₂_congr fun y hy ↦ forall₂_congr fun τ hτ ↦ ?_
  have hd1 : ∀ᶠ y' in nhds y, DifferentiableAt ℝ (fun y'' ↦ θ₁ y'' τ) y' := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with y' hy'
    exact hsm1.differentiableAt_x hy' hτ
  have ht : deriv (fun τ' ↦ advRemovedOfTheta p.chi1 θ₁ y τ') τ =
      Real.exp (-p.chi1 * y) * deriv (fun τ' ↦ θ₁ y τ') τ := by
    simp [advRemovedOfTheta]
  have hy2 := deriv2_exp_scale_mul (c := -p.chi1) hd1 (hsm1.differentiableAt_deriv_x hy hτ)
  simp only [advRemovedOfTheta] at ht ⊢
  rw [ht, hy2]
  simp only [dimlessDiffOp1, advRemovedSource, psi1]
  have hexp_ne : Real.exp (-p.chi1 * y) ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro h; rw [h]; simp only [chi1]; field_simp; ring
  · intro h
    apply (mul_right_inj' hexp_ne).mp
    rw [h]; simp only [chi1]; field_simp; ring

private lemma adv_pde2_iff (p : PhysicalParams) {sBar₂ : ℝ → ℝ → ℝ} {θ₂ : ℝ → ℝ → ℝ}
    (hsm2 : IsLayerSmooth p.lBar 1 θ₂) :
    (∀ y ∈ Set.Ioo p.lBar 1, ∀ τ > 0,
      deriv (fun τ' ↦ θ₂ y τ') τ = p.dimlessDiffOp2 θ₂ y τ + sBar₂ y τ) ↔
    (∀ y ∈ Set.Ioo p.lBar 1, ∀ τ > 0,
      deriv (fun τ' ↦ advRemovedOfTheta p.chi2 θ₂ y τ') τ =
        deriv (fun y' ↦ deriv (fun y'' ↦ advRemovedOfTheta p.chi2 θ₂ y'' τ) y') y +
          p.psi2 * advRemovedOfTheta p.chi2 θ₂ y τ + advRemovedSource p.chi2 sBar₂ y τ) := by
  refine forall₂_congr fun y hy ↦ forall₂_congr fun τ hτ ↦ ?_
  have hd1 : ∀ᶠ y' in nhds y, DifferentiableAt ℝ (fun y'' ↦ θ₂ y'' τ) y' := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with y' hy'
    exact hsm2.differentiableAt_x hy' hτ
  have ht : deriv (fun τ' ↦ advRemovedOfTheta p.chi2 θ₂ y τ') τ =
      Real.exp (-p.chi2 * y) * deriv (fun τ' ↦ θ₂ y τ') τ := by
    simp [advRemovedOfTheta]
  have hy2 := deriv2_exp_scale_mul (c := -p.chi2) hd1 (hsm2.differentiableAt_deriv_x hy hτ)
  simp only [advRemovedOfTheta] at ht ⊢
  rw [ht, hy2]
  simp only [dimlessDiffOp2, advRemovedSource, psi2]
  have hexp_ne : Real.exp (-p.chi2 * y) ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro h; rw [h]; simp only [chi2]; ring
  · intro h
    apply (mul_right_inj' hexp_ne).mp
    rw [h]; simp only [chi2]; ring

private lemma adv_bcs_iff (p : PhysicalParams) {θ₁ θ₂ : ℝ → ℝ → ℝ}
    (hsm1 : IsLayerSmooth 0 p.lBar θ₁) (hsm2 : IsLayerSmooth p.lBar 1 θ₂) :
    ((∀ τ > 0, derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) 0 = p.bi1Star * θ₁ 0 τ) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ θ₂ y' τ) (Set.Icc p.lBar 1) 1 = p.bi2Star * θ₂ 1 τ) ∧
      (∀ τ > 0, θ₂ p.lBar τ =
        θ₁ p.lBar τ + p.RBar * derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ θ₂ y' τ) (Set.Icc p.lBar 1) p.lBar =
        p.gamma * θ₁ p.lBar τ +
          p.sigma * derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar)) ↔
    ((∀ τ > 0, derivWithin (fun y' ↦ advRemovedOfTheta p.chi1 θ₁ y' τ) (Set.Icc 0 p.lBar) 0 =
        p.biBar1 * advRemovedOfTheta p.chi1 θ₁ 0 τ) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ advRemovedOfTheta p.chi2 θ₂ y' τ) (Set.Icc p.lBar 1) 1 =
        p.biBar2 * advRemovedOfTheta p.chi2 θ₂ 1 τ) ∧
      (∀ τ > 0, advRemovedOfTheta p.chi2 θ₂ p.lBar τ =
        p.phi * advRemovedOfTheta p.chi1 θ₁ p.lBar τ +
          p.mu * derivWithin (fun y' ↦ advRemovedOfTheta p.chi1 θ₁ y' τ)
            (Set.Icc 0 p.lBar) p.lBar) ∧
      (∀ τ > 0, derivWithin (fun y' ↦ advRemovedOfTheta p.chi2 θ₂ y' τ) (Set.Icc p.lBar 1) p.lBar =
        p.eta * advRemovedOfTheta p.chi1 θ₁ p.lBar τ +
          p.varphi * derivWithin (fun y' ↦ advRemovedOfTheta p.chi1 θ₁ y' τ)
            (Set.Icc 0 p.lBar) p.lBar)) := by
  have hexp : Real.exp (-p.chi2 * p.lBar) =
      Real.exp (p.lBar * (p.chi1 - p.chi2)) * Real.exp (-p.chi1 * p.lBar) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod_ne : Real.exp (p.lBar * (p.chi1 - p.chi2)) * Real.exp (-p.chi1 * p.lBar) ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  constructor
  · rintro ⟨hbc1, hbc2, hint1, hint2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have hy1 := derivWithin_exp_scale_mul p.lBar_pos (c := -p.chi1)
        ⟨le_refl 0, le_of_lt p.lBar_pos⟩ (hsm1.1 τ hτ 0 ⟨le_refl 0, le_of_lt p.lBar_pos⟩)
      simp only [advRemovedOfTheta, biBar1] at hy1 ⊢
      rw [hy1, hbc1 τ hτ]; ring
    · intro τ hτ
      have hy1 := derivWithin_exp_scale_mul p.lBar_lt_one (c := -p.chi2)
        ⟨le_of_lt p.lBar_lt_one, le_refl 1⟩ (hsm2.1 τ hτ 1 ⟨le_of_lt p.lBar_lt_one, le_refl 1⟩)
      simp only [advRemovedOfTheta, biBar2] at hy1 ⊢
      rw [hy1, hbc2 τ hτ]; ring
    · intro τ hτ
      have hy1 := derivWithin_exp_scale_mul p.lBar_pos (c := -p.chi1)
        ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩
        (hsm1.1 τ hτ p.lBar ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩)
      simp only [advRemovedOfTheta, phi, mu, xi, delta] at hy1 ⊢
      rw [hy1, hint1 τ hτ, hexp]; ring
    · intro τ hτ
      have hy1 := derivWithin_exp_scale_mul p.lBar_pos (c := -p.chi1)
        ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩
        (hsm1.1 τ hτ p.lBar ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩)
      have hy2 := derivWithin_exp_scale_mul p.lBar_lt_one (c := -p.chi2)
        ⟨le_refl p.lBar, le_of_lt p.lBar_lt_one⟩
        (hsm2.1 τ hτ p.lBar ⟨le_refl p.lBar, le_of_lt p.lBar_lt_one⟩)
      simp only [advRemovedOfTheta, eta, varphi, xi, delta] at hy1 hy2 ⊢
      rw [hy1, hy2, hint1 τ hτ, hint2 τ hτ, hexp]; ring
  · rintro ⟨hbc1, hbc2, hint1, hint2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have hb := hbc1 τ hτ
      have hy1 := derivWithin_exp_scale_mul p.lBar_pos (c := -p.chi1)
        ⟨le_refl 0, le_of_lt p.lBar_pos⟩ (hsm1.1 τ hτ 0 ⟨le_refl 0, le_of_lt p.lBar_pos⟩)
      simp only [advRemovedOfTheta, biBar1, mul_zero, Real.exp_zero, one_mul] at hy1 hb
      rw [hy1] at hb; linarith
    · intro τ hτ
      have hb := hbc2 τ hτ
      have hy1 := derivWithin_exp_scale_mul p.lBar_lt_one (c := -p.chi2)
        ⟨le_of_lt p.lBar_lt_one, le_refl 1⟩ (hsm2.1 τ hτ 1 ⟨le_of_lt p.lBar_lt_one, le_refl 1⟩)
      simp only [advRemovedOfTheta, biBar2] at hy1 hb
      rw [hy1] at hb
      apply (mul_right_inj' (Real.exp_ne_zero (-p.chi2 * 1))).mp
      linarith
    · intro τ hτ
      have hj := hint1 τ hτ
      have hy1 := derivWithin_exp_scale_mul p.lBar_pos (c := -p.chi1)
        ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩
        (hsm1.1 τ hτ p.lBar ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩)
      simp only [advRemovedOfTheta, phi, mu, xi, delta] at hy1 hj
      rw [hy1, hexp] at hj
      apply (mul_right_inj' hprod_ne).mp
      linarith
    · intro τ hτ
      have hj := hint1 τ hτ
      have hf := hint2 τ hτ
      have hy1 := derivWithin_exp_scale_mul p.lBar_pos (c := -p.chi1)
        ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩
        (hsm1.1 τ hτ p.lBar ⟨le_of_lt p.lBar_pos, le_refl p.lBar⟩)
      have hy2 := derivWithin_exp_scale_mul p.lBar_lt_one (c := -p.chi2)
        ⟨le_refl p.lBar, le_of_lt p.lBar_lt_one⟩
        (hsm2.1 τ hτ p.lBar ⟨le_refl p.lBar, le_of_lt p.lBar_lt_one⟩)
      simp only [advRemovedOfTheta, eta, varphi, xi, delta] at hy1 hy2 hj hf
      rw [hy1, hexp] at hj
      rw [hy1, hy2, hexp] at hf
      apply (mul_right_inj' hprod_ne).mp
      calc
        Real.exp (p.lBar * (p.chi1 - p.chi2)) * Real.exp (-p.chi1 * p.lBar) *
            derivWithin (fun y' ↦ θ₂ y' τ) (Set.Icc p.lBar 1) p.lBar
        _ = Real.exp (p.lBar * (p.chi1 - p.chi2)) * Real.exp (-p.chi1 * p.lBar) *
              (derivWithin (fun x' ↦ θ₂ x' τ) (Set.Icc p.lBar 1) p.lBar + -p.chi2 * θ₂ p.lBar τ) +
            p.chi2 * (Real.exp (p.lBar * (p.chi1 - p.chi2)) * Real.exp (-p.chi1 * p.lBar) *
              θ₂ p.lBar τ) := by ring
        _ = Real.exp (p.lBar * (p.chi1 - p.chi2)) * Real.exp (-p.chi1 * p.lBar) *
              (p.gamma * θ₁ p.lBar τ +
                p.sigma * derivWithin (fun y' ↦ θ₁ y' τ) (Set.Icc 0 p.lBar) p.lBar) := by
            rw [hf, hj]; simp only [phi, mu, xi, delta]; ring

/-- **Section 3 Advection-Removal Equivalence (`\eqref{Def_w}`--`\eqref{Aux1}`)**:
`(θ₁, θ₂)` solves the dimensionless CDRS system if and only if `(Θ₁, Θ₂)` solves the pure
diffusion-reaction-source system `\eqref{Sist_w1}`. -/
theorem dimensionless_iff_advRemoved (p : PhysicalParams) (sBar₁ sBar₂ : ℝ → ℝ → ℝ)
    (θ₁₀ θ₂₀ : ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ → ℝ) :
    p.IsDimensionlessSolution sBar₁ sBar₂ θ₁₀ θ₂₀ θ₁ θ₂ ↔
      p.IsAdvRemovedSolution (advRemovedSource p.chi1 sBar₁)
        (advRemovedSource p.chi2 sBar₂) (advRemovedInit p.chi1 θ₁₀)
        (advRemovedInit p.chi2 θ₂₀) (advRemovedOfTheta p.chi1 θ₁)
        (advRemovedOfTheta p.chi2 θ₂) := by
  have hs1 : IsLayerSmooth 0 p.lBar θ₁ ↔
      IsLayerSmooth 0 p.lBar (advRemovedOfTheta p.chi1 θ₁) :=
    layerSmooth_iff_exp_scale (-p.chi1) 0 p.lBar θ₁
  have hs2 : IsLayerSmooth p.lBar 1 θ₂ ↔
      IsLayerSmooth p.lBar 1 (advRemovedOfTheta p.chi2 θ₂) :=
    layerSmooth_iff_exp_scale (-p.chi2) p.lBar 1 θ₂
  have hic1 : (∀ y ∈ Set.Icc 0 p.lBar, θ₁ y 0 = θ₁₀ y) ↔
      (∀ y ∈ Set.Icc 0 p.lBar, advRemovedOfTheta p.chi1 θ₁ y 0 = advRemovedInit p.chi1 θ₁₀ y) := by
    simp only [advRemovedOfTheta, advRemovedInit]
    refine ⟨fun h y hy ↦ by rw [h y hy, mul_comm], fun h y hy ↦ ?_⟩
    exact (mul_left_inj' (Real.exp_ne_zero _)).mp (by linarith [h y hy])
  have hic2 : (∀ y ∈ Set.Icc p.lBar 1, θ₂ y 0 = θ₂₀ y) ↔
      (∀ y ∈ Set.Icc p.lBar 1, advRemovedOfTheta p.chi2 θ₂ y 0 = advRemovedInit p.chi2 θ₂₀ y) := by
    simp only [advRemovedOfTheta, advRemovedInit]
    refine ⟨fun h y hy ↦ by rw [h y hy, mul_comm], fun h y hy ↦ ?_⟩
    exact (mul_left_inj' (Real.exp_ne_zero _)).mp (by linarith [h y hy])
  constructor
  · rintro ⟨hsm1, hsm2, hpde1, hpde2, hbc1, hbc2, hint1, hint2, h01, h02⟩
    have hbcs := (adv_bcs_iff p hsm1 hsm2).mp ⟨hbc1, hbc2, hint1, hint2⟩
    exact ⟨hs1.mp hsm1, hs2.mp hsm2, (adv_pde1_iff p hsm1).mp hpde1,
      (adv_pde2_iff p hsm2).mp hpde2, hbcs.1, hbcs.2.1, hbcs.2.2.1, hbcs.2.2.2,
      hic1.mp h01, hic2.mp h02⟩
  · rintro ⟨hsm1, hsm2, hpde1, hpde2, hbc1, hbc2, hint1, hint2, h01, h02⟩
    have hsm1' := hs1.mpr hsm1
    have hsm2' := hs2.mpr hsm2
    have hbcs := (adv_bcs_iff p hsm1' hsm2').mpr ⟨hbc1, hbc2, hint1, hint2⟩
    exact ⟨hsm1', hsm2', (adv_pde1_iff p hsm1').mpr hpde1,
      (adv_pde2_iff p hsm2').mpr hpde2, hbcs.1, hbcs.2.1, hbcs.2.2.1, hbcs.2.2.2,
      hic1.mpr h01, hic2.mpr h02⟩

/-! ### Interface Weight Determinant and Discrepancy Witness -/

/-- Closed-form factorization of the Sturm-Liouville interface weight numerator
`φ_v * φ - η * μ = ξ² * \bar{κ} * (1 + \bar{R} * Pe₁ / \bar{α})`. -/
theorem weight_det_eq (p : PhysicalParams) :
    p.varphi * p.phi - p.eta * p.mu =
      p.xi ^ 2 * p.kappaBar * (1 + p.RBar * p.pe1 / p.alphaBar) := by
  simp only [varphi, phi, eta, mu, delta, sigma, gamma]
  have hαbar : p.alphaBar ≠ 0 := ne_of_gt p.alphaBar_pos
  field_simp
  ring

/-- Positivity of the Sturm-Liouville interface weight `(φ_v * φ - η * μ) / \bar{α}` whenever
`1 + \bar{R} * Pe₁ / \bar{α} > 0`. -/
theorem weight_det_pos (p : PhysicalParams)
    (hpos : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) :
    0 < (p.varphi * p.phi - p.eta * p.mu) / p.alphaBar := by
  rw [weight_det_eq]
  exact div_pos (mul_pos (mul_pos (pow_pos p.xi_pos 2) p.kappaBar_pos) hpos) p.alphaBar_pos

/-- Whenever the layer-1 advection velocity satisfies `β₁ ≥ 0` (so `Pe₁ ≥ 0`), the interface
Sturm-Liouville weight `(φ_v * φ - η * μ) / \bar{α}` is strictly positive. -/
theorem weight_det_pos_of_vel1_nonneg (p : PhysicalParams) (hβ₁ : 0 ≤ p.β₁) :
    0 < (p.varphi * p.phi - p.eta * p.mu) / p.alphaBar := by
  apply weight_det_pos
  have hpe1 : 0 ≤ p.pe1 := mul_nonneg (div_nonneg (le_of_lt p.hL) (le_of_lt p.hα₂)) hβ₁
  have hterm : 0 ≤ p.RBar * p.pe1 / p.alphaBar :=
    div_nonneg (mul_nonneg p.RBar_nonneg hpe1) (le_of_lt p.alphaBar_pos)
  linarith

/-- **Source Discrepancy Verification (`\eqref{Aux12}` vs `\eqref{Par_nuevos}`)**:
In `\eqref{Aux12}` (`Paper_GUDRDT_23Oct2024.tex`, line 614), `Bi₁*` is printed with `Pe₂` in place
of `Pe₁`. Whenever `Pe₁ ≠ Pe₂`, that formula differs from the true left boundary parameter
`p.bi1Star = Pe₁ / \bar{α} + Bi₁ / \bar{κ}` derived in `\eqref{Par_nuevos}` (line 365). -/
theorem erratum_aux12_bi1Star_discrepancy (p : PhysicalParams) (hne : p.pe1 ≠ p.pe2) :
    p.pe2 / p.alphaBar + p.bi1 / p.kappaBar ≠ p.bi1Star := by
  simp only [bi1Star, ne_eq, add_left_inj]
  intro h
  exact hne ((div_left_inj₀ (ne_of_gt p.alphaBar_pos)).mp h).symm

/-- Non-vacuity witness showing `PhysicalParams` is inhabited by genuine non-degenerate
physical parameters with distinct layers and positive contact resistance. -/
theorem physicalParams_nonempty : Nonempty PhysicalParams := by
  refine ⟨{
    L := 1, l := 2 / 5, α₁ := 1 / 5, α₂ := 4 / 5,
    β₁ := 1 / 1000, β₂ := 1 / 500, ν₁ := 10, ν₂ := 20,
    κ₁ := 73, κ₂ := 204, h₁ := 12, h₂ := 10,
    ρ₁ := 365, ρ₂ := 255, C₁ := 1, C₂ := 1,
    R := 1 / 20, T_r := 1,
    hL := by norm_num, hl₀ := by norm_num, hlL := by norm_num,
    hα₁ := by norm_num, hα₂ := by norm_num,
    hκ₁ := by norm_num, hκ₂ := by norm_num,
    hρ₁ := by norm_num, hρ₂ := by norm_num,
    hC₁ := by norm_num, hC₂ := by norm_num,
    hR := by norm_num, hTr := by norm_num,
    hdiff₁ := by norm_num, hdiff₂ := by norm_num
  }⟩

end PhysicalParams

end

end Papers.arxiv_2410_19018
