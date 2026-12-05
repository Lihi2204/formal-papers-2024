module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentina Bucur and Bakhtier Vasiev, "Formation of stationary periodic patterns in a model of two
competing populations with chemotaxis", arXiv:2411.00724 (v1), https://arxiv.org/abs/2411.00724v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_00724.LotkaVolterra

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Species Competition-Chemotaxis PDE, Steady States, and Linearization (`arXiv:2411.00724`)

Formalization of the one-dimensional two-species competition-chemotaxis reaction-diffusion-advection
PDE system on `(0, L)` with homogeneous Neumann (no-flux) boundary conditions, its stationary
equations, its four spatially homogeneous steady states, genuine directional linearization of the
nonlinear spatial operator on `C²` perturbations, and derivation of the `3 × 3` characteristic
matrix from exponential-cosine normal modes `exp (λ t) cos (k x)`.

## Main declarations

- **Nonlinear spatial operators and boundary conditions**:
  `Papers.arxiv_2411_00724.chemotaxisSpatial₁`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₁_def`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₁_const`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₂`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₂_def`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₂_const`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₃`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₃_def`,
  `Papers.arxiv_2411_00724.chemotaxisSpatial₃_const`,
  `Papers.arxiv_2411_00724.HasNeumannBC`, `Papers.arxiv_2411_00724.hasNeumannBC_def`,
  `Papers.arxiv_2411_00724.hasNeumannBC_iff`, `Papers.arxiv_2411_00724.hasNeumannBC_const`,
  `Papers.arxiv_2411_00724.hasNeumannBC_const_mul`.
- **Classical evolutionary and stationary solutions**:
  `Papers.arxiv_2411_00724.IsClassicalChemotaxisSol`,
  `Papers.arxiv_2411_00724.isClassicalChemotaxisSol_def`,
  `Papers.arxiv_2411_00724.isClassicalChemotaxisSol_iff`,
  `Papers.arxiv_2411_00724.IsStationaryChemotaxis`,
  `Papers.arxiv_2411_00724.isStationaryChemotaxis_def`,
  `Papers.arxiv_2411_00724.isStationaryChemotaxis_iff`,
  `Papers.arxiv_2411_00724.isClassicalChemotaxisSol_of_isStationaryChemotaxis`,
  `Papers.arxiv_2411_00724.isClassicalChemotaxisSol_timeConst_iff`.
- **Spatially homogeneous steady states**:
  `Papers.arxiv_2411_00724.coexU`, `Papers.arxiv_2411_00724.coexU_def`,
  `Papers.arxiv_2411_00724.coexV`, `Papers.arxiv_2411_00724.coexV_def`,
  `Papers.arxiv_2411_00724.coexU_coexV_eq_coexistenceState`,
  `Papers.arxiv_2411_00724.isStationaryChemotaxis_const_iff`,
  `Papers.arxiv_2411_00724.isClassicalChemotaxisSol_const_of_steadyState`.
- **Neumann cosine wavenumbers**:
  `Papers.arxiv_2411_00724.cos_hasNeumannBC_iff`,
  `Papers.arxiv_2411_00724.cos_hasNeumannBC_iff_exists_int`.
- **Linearization and `3 × 3` characteristic matrix**:
  `Papers.arxiv_2411_00724.linearizedSpatialOp`,
  `Papers.arxiv_2411_00724.linearizedSpatialOp_def`,
  `Papers.arxiv_2411_00724.linearizedSpatialOp_zero`,
  `Papers.arxiv_2411_00724.linearizedSpatialOp_one`,
  `Papers.arxiv_2411_00724.linearizedSpatialOp_two`,
  `Papers.arxiv_2411_00724.linearizedSpatialOp_add`,
  `Papers.arxiv_2411_00724.linearizedSpatialOp_smul`,
  `Papers.arxiv_2411_00724.hasDerivAt_chemotaxisSpatial₁_perturbation`,
  `Papers.arxiv_2411_00724.hasDerivAt_chemotaxisSpatial₂_perturbation`,
  `Papers.arxiv_2411_00724.hasDerivAt_chemotaxisSpatial₃_perturbation`,
  `Papers.arxiv_2411_00724.hasDerivAt_chemotaxisSpatial_perturbation`,
  `Papers.arxiv_2411_00724.charMatrix`, `Papers.arxiv_2411_00724.charMatrix_def`,
  `Papers.arxiv_2411_00724.charMatrix_apply`, `Papers.arxiv_2411_00724.charMatrix_zero_zero`,
  `Papers.arxiv_2411_00724.charMatrix_zero_one`, `Papers.arxiv_2411_00724.charMatrix_zero_two`,
  `Papers.arxiv_2411_00724.charMatrix_one_zero`, `Papers.arxiv_2411_00724.charMatrix_one_one`,
  `Papers.arxiv_2411_00724.charMatrix_one_two`, `Papers.arxiv_2411_00724.charMatrix_two_zero`,
  `Papers.arxiv_2411_00724.charMatrix_two_one`, `Papers.arxiv_2411_00724.charMatrix_two_two`,
  `Papers.arxiv_2411_00724.linearizedSpatialOp_cosMode`,
  `Papers.arxiv_2411_00724.linearizedPDE_exp_cos_iff_mulVec`,
  `Papers.arxiv_2411_00724.hasNeumannBC_exp_cos_of_exists_int`.

## Source correspondence

Read against `manuscript_arxiv.tex`:
- Section 2, Eq. `\eqref{twospecieschem}` (lines 108–116): `chemotaxisSpatial₁`,
  `chemotaxisSpatial₂`, `chemotaxisSpatial₃`, `HasNeumannBC`, `IsClassicalChemotaxisSol`.
- Section 2, lines 116–118 and Eq. `\eqref{coex}` (line 134): `coexU`, `coexV`,
  `coexU_coexV_eq_coexistenceState`, `isStationaryChemotaxis_const_iff`,
  `isClassicalChemotaxisSol_const_of_steadyState`.
- Section 2, Eq. `\eqref{Mrda}` (lines 120–127): `linearizedSpatialOp`,
  `hasDerivAt_chemotaxisSpatial_perturbation`, `charMatrix`, `linearizedSpatialOp_cosMode`,
  `linearizedPDE_exp_cos_iff_mulVec`.
- Section 2.1, line 163 (`k = i π / L` satisfies the boundary conditions):
  `cos_hasNeumannBC_iff`, `cos_hasNeumannBC_iff_exists_int`, `hasNeumannBC_exp_cos_of_exists_int`.
- Section 3, Eq. `\eqref{twospeciestationary}` (lines 320–327): `IsStationaryChemotaxis`,
  `isClassicalChemotaxisSol_of_isStationaryChemotaxis`,
  `isClassicalChemotaxisSol_timeConst_iff`.

## Formalization Notes

Two printed sign discrepancies in Section 2 of `manuscript_arxiv.tex` are normalized to match the
remainder of the paper and the PDE differentiation:
- Eq. `\eqref{twospecieschem}` (line 112) prints `- r_2 v(1 - v - b_2 u)`, whereas lines 71, 94,
  118, 124, 223, 324, 407, 416, 434, and 439 all use `+ r_2 v(1 - v - b_2 u)`. Here
  `chemotaxisSpatial₂` uses `+ r₂ * v x * (1 - v x - b₂ * u x)`.
- Eq. `\eqref{Mrda}` (line 123) prints `-χ u^* k^2` in the `(1, 3)` entry (and likewise `-χ k^2`
  at `(1, 0, 0)` on line 222), whereas differentiating `-χ (u c_x)_x` on `cos (k x)` (as also used
  in lines 405 and 431 and throughout Section 2.1) yields `+χ u^* k^2`. Here `charMatrix` has
  `χ * u₀ * k ^ 2` in entry `(0, 2)`, matching `linearizedSpatialOp_cosMode`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_00724

open scoped Matrix

/-! ### 1. Nonlinear Spatial Differential Operators and Boundary Conditions -/

/-- Spatial differential operator for the first species density `u` in the competition-chemotaxis
PDE: `D₁ u'' - χ (u c')' + r₁ u (1 - u - b₁ v)`. -/
def chemotaxisSpatial₁ (D₁ χ r₁ b₁ : ℝ) (u v c : ℝ → ℝ) (x : ℝ) : ℝ :=
  D₁ * deriv (deriv u) x - χ * deriv (fun y ↦ u y * deriv c y) x +
    r₁ * u x * (1 - u x - b₁ * v x)

/-- Definitional unfolding of `chemotaxisSpatial₁`. -/
theorem chemotaxisSpatial₁_def (D₁ χ r₁ b₁ : ℝ) (u v c : ℝ → ℝ) (x : ℝ) :
    chemotaxisSpatial₁ D₁ χ r₁ b₁ u v c x =
      D₁ * deriv (deriv u) x - χ * deriv (fun y ↦ u y * deriv c y) x +
        r₁ * u x * (1 - u x - b₁ * v x) :=
  rfl

/-- Evaluation of `chemotaxisSpatial₁` on spatially constant profiles. -/
@[simp]
theorem chemotaxisSpatial₁_const (D₁ χ r₁ b₁ u₀ v₀ c₀ x : ℝ) :
    chemotaxisSpatial₁ D₁ χ r₁ b₁ (fun _ ↦ u₀) (fun _ ↦ v₀) (fun _ ↦ c₀) x =
      r₁ * u₀ * (1 - u₀ - b₁ * v₀) := by
  rw [chemotaxisSpatial₁_def, deriv_const', deriv_const']
  simp

/-- Spatial differential operator for the second species density `v` in the competition-chemotaxis
PDE: `D₂ v'' + r₂ v (1 - v - b₂ u)`. -/
def chemotaxisSpatial₂ (D₂ r₂ b₂ : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  D₂ * deriv (deriv v) x + r₂ * v x * (1 - v x - b₂ * u x)

/-- Definitional unfolding of `chemotaxisSpatial₂`. -/
theorem chemotaxisSpatial₂_def (D₂ r₂ b₂ : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    chemotaxisSpatial₂ D₂ r₂ b₂ u v x =
      D₂ * deriv (deriv v) x + r₂ * v x * (1 - v x - b₂ * u x) :=
  rfl

/-- Evaluation of `chemotaxisSpatial₂` on spatially constant profiles. -/
@[simp]
theorem chemotaxisSpatial₂_const (D₂ r₂ b₂ u₀ v₀ x : ℝ) :
    chemotaxisSpatial₂ D₂ r₂ b₂ (fun _ ↦ u₀) (fun _ ↦ v₀) x =
      r₂ * v₀ * (1 - v₀ - b₂ * u₀) := by
  rw [chemotaxisSpatial₂_def, deriv_const']
  simp

/-- Spatial differential operator for the chemical concentration `c`: `c'' + v - c`. -/
def chemotaxisSpatial₃ (v c : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv c) x + v x - c x

/-- Definitional unfolding of `chemotaxisSpatial₃`. -/
theorem chemotaxisSpatial₃_def (v c : ℝ → ℝ) (x : ℝ) :
    chemotaxisSpatial₃ v c x = deriv (deriv c) x + v x - c x :=
  rfl

/-- Evaluation of `chemotaxisSpatial₃` on spatially constant profiles. -/
@[simp]
theorem chemotaxisSpatial₃_const (v₀ c₀ x : ℝ) :
    chemotaxisSpatial₃ (fun _ ↦ v₀) (fun _ ↦ c₀) x = v₀ - c₀ := by
  rw [chemotaxisSpatial₃_def, deriv_const']
  simp

/-- Homogeneous Neumann (no-flux) boundary conditions on `(0, L)`: `f` is differentiable at `0`
and `L` with derivative `0` at both endpoints. -/
def HasNeumannBC (L : ℝ) (f : ℝ → ℝ) : Prop :=
  HasDerivAt f 0 0 ∧ HasDerivAt f 0 L

/-- Definitional unfolding of `HasNeumannBC`. -/
theorem hasNeumannBC_def (L : ℝ) (f : ℝ → ℝ) :
    HasNeumannBC L f = (HasDerivAt f 0 0 ∧ HasDerivAt f 0 L) :=
  rfl

/-- Characterization of homogeneous Neumann boundary conditions on `(0, L)`. -/
@[simp, grind =]
theorem hasNeumannBC_iff (L : ℝ) (f : ℝ → ℝ) :
    HasNeumannBC L f ↔ HasDerivAt f 0 0 ∧ HasDerivAt f 0 L :=
  Iff.rfl

/-- Every spatially constant function satisfies homogeneous Neumann boundary conditions. -/
theorem hasNeumannBC_const (L a : ℝ) : HasNeumannBC L (fun _ ↦ a) :=
  ⟨hasDerivAt_const 0 a, hasDerivAt_const L a⟩

/-- Homogeneous Neumann boundary conditions are preserved under scalar multiplication. -/
theorem hasNeumannBC_const_mul {L : ℝ} {f : ℝ → ℝ} (hf : HasNeumannBC L f) (a : ℝ) :
    HasNeumannBC L (fun x ↦ a * f x) := by
  rw [hasNeumannBC_iff] at hf ⊢
  exact ⟨(hf.1.const_mul a).congr_deriv (by ring), (hf.2.const_mul a).congr_deriv (by ring)⟩

/-! ### 2. Classical Evolutionary and Stationary PDE Solutions -/

/-- A triple `(u, v, c)` of time-dependent spatial profiles is a classical solution of the
two-species competition-chemotaxis PDE on `(0, L)` under homogeneous Neumann boundary conditions if
`0 < L`, each spatial slice for `t ≥ 0` is `C²`, satisfies the three PDEs on `(0, L)`, and
satisfies `HasNeumannBC L`. -/
def IsClassicalChemotaxisSol (D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ) (u v c : ℝ → ℝ → ℝ) : Prop :=
  0 < L ∧
    (∀ t ≥ 0, ContDiff ℝ 2 (u t) ∧ ContDiff ℝ 2 (v t) ∧ ContDiff ℝ 2 (c t)) ∧
    (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 L,
      HasDerivAt (fun s ↦ u s x) (chemotaxisSpatial₁ D₁ χ r₁ b₁ (u t) (v t) (c t) x) t ∧
      HasDerivAt (fun s ↦ v s x) (chemotaxisSpatial₂ D₂ r₂ b₂ (u t) (v t) x) t ∧
      HasDerivAt (fun s ↦ c s x) (chemotaxisSpatial₃ (v t) (c t) x) t) ∧
    (∀ t ≥ 0, HasNeumannBC L (u t) ∧ HasNeumannBC L (v t) ∧ HasNeumannBC L (c t))

/-- Definitional unfolding of `IsClassicalChemotaxisSol`. -/
theorem isClassicalChemotaxisSol_def (D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ) (u v c : ℝ → ℝ → ℝ) :
    IsClassicalChemotaxisSol D₁ D₂ χ r₁ r₂ b₁ b₂ L u v c =
      (0 < L ∧
        (∀ t ≥ 0, ContDiff ℝ 2 (u t) ∧ ContDiff ℝ 2 (v t) ∧ ContDiff ℝ 2 (c t)) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 L,
          HasDerivAt (fun s ↦ u s x) (chemotaxisSpatial₁ D₁ χ r₁ b₁ (u t) (v t) (c t) x) t ∧
          HasDerivAt (fun s ↦ v s x) (chemotaxisSpatial₂ D₂ r₂ b₂ (u t) (v t) x) t ∧
          HasDerivAt (fun s ↦ c s x) (chemotaxisSpatial₃ (v t) (c t) x) t) ∧
        (∀ t ≥ 0, HasNeumannBC L (u t) ∧ HasNeumannBC L (v t) ∧ HasNeumannBC L (c t))) :=
  rfl

/-- Characterization of classical solutions to the competition-chemotaxis PDE. -/
@[grind =]
theorem isClassicalChemotaxisSol_iff (D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ) (u v c : ℝ → ℝ → ℝ) :
    IsClassicalChemotaxisSol D₁ D₂ χ r₁ r₂ b₁ b₂ L u v c ↔
      0 < L ∧
        (∀ t ≥ 0, ContDiff ℝ 2 (u t) ∧ ContDiff ℝ 2 (v t) ∧ ContDiff ℝ 2 (c t)) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 L,
          HasDerivAt (fun s ↦ u s x) (chemotaxisSpatial₁ D₁ χ r₁ b₁ (u t) (v t) (c t) x) t ∧
          HasDerivAt (fun s ↦ v s x) (chemotaxisSpatial₂ D₂ r₂ b₂ (u t) (v t) x) t ∧
          HasDerivAt (fun s ↦ c s x) (chemotaxisSpatial₃ (v t) (c t) x) t) ∧
        (∀ t ≥ 0, HasNeumannBC L (u t) ∧ HasNeumannBC L (v t) ∧ HasNeumannBC L (c t)) :=
  Iff.rfl

/-- A triple `(u, v, c)` of spatial profiles is a classical stationary solution of the
competition-chemotaxis system on `(0, L)` under homogeneous Neumann boundary conditions if `0 < L`,
`u, v, c` are `C²`, all three spatial operators vanish on `(0, L)`, and each profile satisfies
`HasNeumannBC L`. -/
def IsStationaryChemotaxis (D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ) (u v c : ℝ → ℝ) : Prop :=
  0 < L ∧
    (ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c) ∧
    (∀ x ∈ Set.Ioo 0 L,
      chemotaxisSpatial₁ D₁ χ r₁ b₁ u v c x = 0 ∧
      chemotaxisSpatial₂ D₂ r₂ b₂ u v x = 0 ∧
      chemotaxisSpatial₃ v c x = 0) ∧
    (HasNeumannBC L u ∧ HasNeumannBC L v ∧ HasNeumannBC L c)

/-- Definitional unfolding of `IsStationaryChemotaxis`. -/
theorem isStationaryChemotaxis_def (D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ) (u v c : ℝ → ℝ) :
    IsStationaryChemotaxis D₁ D₂ χ r₁ r₂ b₁ b₂ L u v c =
      (0 < L ∧
        (ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c) ∧
        (∀ x ∈ Set.Ioo 0 L,
          chemotaxisSpatial₁ D₁ χ r₁ b₁ u v c x = 0 ∧
          chemotaxisSpatial₂ D₂ r₂ b₂ u v x = 0 ∧
          chemotaxisSpatial₃ v c x = 0) ∧
        (HasNeumannBC L u ∧ HasNeumannBC L v ∧ HasNeumannBC L c)) :=
  rfl

/-- Characterization of stationary solutions to the competition-chemotaxis PDE. -/
@[grind =]
theorem isStationaryChemotaxis_iff (D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ) (u v c : ℝ → ℝ) :
    IsStationaryChemotaxis D₁ D₂ χ r₁ r₂ b₁ b₂ L u v c ↔
      0 < L ∧
        (ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c) ∧
        (∀ x ∈ Set.Ioo 0 L,
          chemotaxisSpatial₁ D₁ χ r₁ b₁ u v c x = 0 ∧
          chemotaxisSpatial₂ D₂ r₂ b₂ u v x = 0 ∧
          chemotaxisSpatial₃ v c x = 0) ∧
        (HasNeumannBC L u ∧ HasNeumannBC L v ∧ HasNeumannBC L c) :=
  Iff.rfl

/-- Any stationary solution `(u, v, c)` yields a time-independent classical evolutionary solution
of the competition-chemotaxis PDE. -/
theorem isClassicalChemotaxisSol_of_isStationaryChemotaxis
    {D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ} {u v c : ℝ → ℝ}
    (hstat : IsStationaryChemotaxis D₁ D₂ χ r₁ r₂ b₁ b₂ L u v c) :
    IsClassicalChemotaxisSol D₁ D₂ χ r₁ r₂ b₁ b₂ L (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ c) := by
  rw [isStationaryChemotaxis_iff] at hstat
  rcases hstat with ⟨hL, hreg, hzero, hbc⟩
  refine ⟨hL, fun _ _ ↦ hreg, fun t _ x hx ↦ ?_, fun _ _ ↦ hbc⟩
  obtain ⟨h1, h2, h3⟩ := hzero x hx
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact hasDerivAt_const t (u x)
  · rw [h2]; exact hasDerivAt_const t (v x)
  · rw [h3]; exact hasDerivAt_const t (c x)

/-- A time-independent triple `(u, v, c)` is a classical evolutionary solution of the
competition-chemotaxis PDE if and only if it is a classical stationary solution. -/
theorem isClassicalChemotaxisSol_timeConst_iff (D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ) (u v c : ℝ → ℝ) :
    IsClassicalChemotaxisSol D₁ D₂ χ r₁ r₂ b₁ b₂ L (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ c) ↔
      IsStationaryChemotaxis D₁ D₂ χ r₁ r₂ b₁ b₂ L u v c := by
  refine ⟨fun h ↦ ?_, isClassicalChemotaxisSol_of_isStationaryChemotaxis⟩
  rw [isClassicalChemotaxisSol_iff] at h
  rcases h with ⟨hL, hreg, hpde, hbc⟩
  refine ⟨hL, hreg 0 le_rfl, fun x hx ↦ ?_, hbc 0 le_rfl⟩
  obtain ⟨h1, h2, h3⟩ := hpde 0 le_rfl x hx
  exact ⟨h1.unique (hasDerivAt_const 0 (u x)),
    h2.unique (hasDerivAt_const 0 (v x)),
    h3.unique (hasDerivAt_const 0 (c x))⟩

/-! ### 3. Spatially Homogeneous Steady States -/

/-- Coexistence steady-state density of species `u`: `(b₁ - 1) / (b₁ * b₂ - 1)`. -/
def coexU (b₁ b₂ : ℝ) : ℝ :=
  (b₁ - 1) / (b₁ * b₂ - 1)

/-- Definitional unfolding of `coexU`. -/
theorem coexU_def (b₁ b₂ : ℝ) : coexU b₁ b₂ = (b₁ - 1) / (b₁ * b₂ - 1) :=
  rfl

/-- Coexistence steady-state density of species `v` (and chemical `c`):
`(b₂ - 1) / (b₁ * b₂ - 1)`. -/
def coexV (b₁ b₂ : ℝ) : ℝ :=
  (b₂ - 1) / (b₁ * b₂ - 1)

/-- Definitional unfolding of `coexV`. -/
theorem coexV_def (b₁ b₂ : ℝ) : coexV b₁ b₂ = (b₂ - 1) / (b₁ * b₂ - 1) :=
  rfl

/-- Bridge connecting `(coexU b₁ b₂, coexV b₁ b₂)` to `coexistenceState b₁ b₂` from the
Lotka–Volterra ODE module. -/
theorem coexU_coexV_eq_coexistenceState (b₁ b₂ : ℝ) :
    ![coexU b₁ b₂, coexV b₁ b₂] = coexistenceState b₁ b₂ := by
  ext i
  fin_cases i <;> rfl

private lemma coex_eq_zero {b₁ b₂ : ℝ} (hb : b₁ * b₂ - 1 ≠ 0) :
    1 - coexU b₁ b₂ - b₁ * coexV b₁ b₂ = 0 ∧
      1 - coexV b₁ b₂ - b₂ * coexU b₁ b₂ = 0 := by
  rw [coexU_def, coexV_def]
  constructor
  · apply mul_right_cancel₀ hb
    calc
      (1 - (b₁ - 1) / (b₁ * b₂ - 1) - b₁ * ((b₂ - 1) / (b₁ * b₂ - 1))) * (b₁ * b₂ - 1)
        = (b₁ * b₂ - 1) - ((b₁ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1) -
            b₁ * (((b₂ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1)) := by ring
      _ = (b₁ * b₂ - 1) - (b₁ - 1) - b₁ * (b₂ - 1) := by
            rw [div_mul_cancel₀ _ hb, div_mul_cancel₀ _ hb]
      _ = 0 := by ring
      _ = 0 * (b₁ * b₂ - 1) := by ring
  · apply mul_right_cancel₀ hb
    calc
      (1 - (b₂ - 1) / (b₁ * b₂ - 1) - b₂ * ((b₁ - 1) / (b₁ * b₂ - 1))) * (b₁ * b₂ - 1)
        = (b₁ * b₂ - 1) - ((b₂ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1) -
            b₂ * (((b₁ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1)) := by ring
      _ = (b₁ * b₂ - 1) - (b₂ - 1) - b₂ * (b₁ - 1) := by
            rw [div_mul_cancel₀ _ hb, div_mul_cancel₀ _ hb]
      _ = 0 := by ring
      _ = 0 * (b₁ * b₂ - 1) := by ring

private lemma isStationaryChemotaxis_const_of_steadyState
    {D₁ D₂ χ r₁ r₂ b₁ b₂ L u₀ v₀ c₀ : ℝ} (hL : 0 < L) (hb : b₁ * b₂ ≠ 1)
    (hss : (u₀, v₀, c₀) = (0, 0, 0) ∨ (u₀, v₀, c₀) = (1, 0, 0) ∨
      (u₀, v₀, c₀) = (0, 1, 1) ∨
      (u₀, v₀, c₀) = (coexU b₁ b₂, coexV b₁ b₂, coexV b₁ b₂)) :
    IsStationaryChemotaxis D₁ D₂ χ r₁ r₂ b₁ b₂ L
      (fun _ ↦ u₀) (fun _ ↦ v₀) (fun _ ↦ c₀) := by
  have hb_sub : b₁ * b₂ - 1 ≠ 0 := sub_ne_zero.mpr hb
  refine ⟨hL, ⟨contDiff_const, contDiff_const, contDiff_const⟩, ?_,
    ⟨hasNeumannBC_const L u₀, hasNeumannBC_const L v₀, hasNeumannBC_const L c₀⟩⟩
  intro x _
  simp only [chemotaxisSpatial₁_const, chemotaxisSpatial₂_const, chemotaxisSpatial₃_const]
  rcases hss with h | h | h | h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hcoex1, hcoex2⟩ := coex_eq_zero hb_sub
    exact ⟨by rw [hcoex1, mul_zero], by rw [hcoex2, mul_zero], sub_self _⟩

/-- Characterization of spatially constant stationary solutions of the competition-chemotaxis PDE
for `0 < L`, `r₁ ≠ 0`, `r₂ ≠ 0`, and `b₁ * b₂ ≠ 1`: the homogeneous steady states are precisely
`(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 1)`, and `(coexU b₁ b₂, coexV b₁ b₂, coexV b₁ b₂)`. -/
theorem isStationaryChemotaxis_const_iff {D₁ D₂ χ r₁ r₂ b₁ b₂ L u₀ v₀ c₀ : ℝ}
    (hL : 0 < L) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hb : b₁ * b₂ ≠ 1) :
    IsStationaryChemotaxis D₁ D₂ χ r₁ r₂ b₁ b₂ L
        (fun _ ↦ u₀) (fun _ ↦ v₀) (fun _ ↦ c₀) ↔
      (u₀, v₀, c₀) = (0, 0, 0) ∨ (u₀, v₀, c₀) = (1, 0, 0) ∨
        (u₀, v₀, c₀) = (0, 1, 1) ∨
        (u₀, v₀, c₀) = (coexU b₁ b₂, coexV b₁ b₂, coexV b₁ b₂) := by
  have hb_sub : b₁ * b₂ - 1 ≠ 0 := sub_ne_zero.mpr hb
  constructor
  · intro hstat
    rw [isStationaryChemotaxis_iff] at hstat
    have hxmem : L / 2 ∈ Set.Ioo 0 L := ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2, h3⟩ := hstat.2.2.1 (L / 2) hxmem
    simp only [chemotaxisSpatial₁_const, chemotaxisSpatial₂_const,
      chemotaxisSpatial₃_const] at h1 h2 h3
    have hc : c₀ = v₀ := (sub_eq_zero.mp h3).symm
    subst c₀
    have hu_eq : u₀ = 0 ∨ 1 - u₀ - b₁ * v₀ = 0 := by
      have hmul : u₀ * (1 - u₀ - b₁ * v₀) = 0 := by
        have h' : r₁ * (u₀ * (1 - u₀ - b₁ * v₀)) = 0 := by linarith
        exact (mul_eq_zero.mp h').resolve_left hr₁
      exact mul_eq_zero.mp hmul
    have hv_eq : v₀ = 0 ∨ 1 - v₀ - b₂ * u₀ = 0 := by
      have hmul : v₀ * (1 - v₀ - b₂ * u₀) = 0 := by
        have h' : r₂ * (v₀ * (1 - v₀ - b₂ * u₀)) = 0 := by linarith
        exact (mul_eq_zero.mp h').resolve_left hr₂
      exact mul_eq_zero.mp hmul
    rcases hu_eq with hu0 | hu1 <;> rcases hv_eq with hv0 | hv1
    · left; simp [hu0, hv0]
    · right; right; left
      rw [hu0, mul_zero, sub_zero] at hv1
      have hv_val : v₀ = 1 := by linarith
      simp [hu0, hv_val]
    · right; left
      rw [hv0, mul_zero, sub_zero] at hu1
      have hu_val : u₀ = 1 := by linarith
      simp [hu_val, hv0]
    · right; right; right
      have hu_val : u₀ = coexU b₁ b₂ := by
        rw [coexU_def, eq_div_iff hb_sub]
        linear_combination 1 * hu1 - b₁ * hv1
      have hv_val : v₀ = coexV b₁ b₂ := by
        rw [coexV_def, eq_div_iff hb_sub]
        linear_combination 1 * hv1 - b₂ * hu1
      simp [hu_val, hv_val]
  · exact isStationaryChemotaxis_const_of_steadyState hL hb

/-- Each of the four homogeneous steady states gives a spatially and temporally constant classical
solution of the competition-chemotaxis PDE on `(0, L)`. -/
theorem isClassicalChemotaxisSol_const_of_steadyState
    {D₁ D₂ χ r₁ r₂ b₁ b₂ L u₀ v₀ c₀ : ℝ} (hL : 0 < L) (hb : b₁ * b₂ ≠ 1)
    (hss : (u₀, v₀, c₀) = (0, 0, 0) ∨ (u₀, v₀, c₀) = (1, 0, 0) ∨
      (u₀, v₀, c₀) = (0, 1, 1) ∨
      (u₀, v₀, c₀) = (coexU b₁ b₂, coexV b₁ b₂, coexV b₁ b₂)) :
    IsClassicalChemotaxisSol D₁ D₂ χ r₁ r₂ b₁ b₂ L
      (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) (fun _ _ ↦ c₀) :=
  isClassicalChemotaxisSol_of_isStationaryChemotaxis
    (isStationaryChemotaxis_const_of_steadyState hL hb hss)

/-! ### 4. Homogeneous Neumann Boundary Conditions for Cosine Modes -/

private lemma hasDerivAt_const_mul_cos (a k x : ℝ) :
    HasDerivAt (fun y ↦ a * Real.cos (k * y)) (-(a * k) * Real.sin (k * x)) x :=
  ((hasDerivAt_const_mul k).cos.const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_const_mul_sin (b k x : ℝ) :
    HasDerivAt (fun y ↦ b * Real.sin (k * y)) (b * k * Real.cos (k * x)) x :=
  ((hasDerivAt_const_mul k).sin.const_mul b).congr_deriv (by ring)

/-- A cosine mode `x ↦ cos (k * x)` satisfies homogeneous Neumann boundary conditions on `(0, L)`
if and only if `sin (k * L) = 0`. -/
theorem cos_hasNeumannBC_iff (L k : ℝ) :
    HasNeumannBC L (fun x ↦ Real.cos (k * x)) ↔ Real.sin (k * L) = 0 := by
  have hd0 : HasDerivAt (fun x ↦ Real.cos (k * x)) 0 0 := by
    have h := hasDerivAt_const_mul_cos 1 k 0
    simpa using h
  have hdL : HasDerivAt (fun x ↦ Real.cos (k * x)) (-k * Real.sin (k * L)) L := by
    have h := hasDerivAt_const_mul_cos 1 k L
    simpa using h
  rw [hasNeumannBC_iff]
  constructor
  · rintro ⟨_, hL⟩
    have heq := hL.unique hdL
    rcases mul_eq_zero.mp heq.symm with hk | hsin
    · have hk0 : k = 0 := by linarith
      simp [hk0]
    · exact hsin
  · intro hsin
    refine ⟨hd0, ?_⟩
    simpa [hsin] using hdL

/-- On an interval `(0, L)` with `0 < L`, a cosine mode `x ↦ cos (k * x)` satisfies homogeneous
Neumann boundary conditions if and only if `k = m * π / L` for some integer `m : ℤ`. -/
theorem cos_hasNeumannBC_iff_exists_int {L : ℝ} (hL : 0 < L) (k : ℝ) :
    HasNeumannBC L (fun x ↦ Real.cos (k * x)) ↔ ∃ m : ℤ, k = (m : ℝ) * Real.pi / L := by
  rw [cos_hasNeumannBC_iff, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, (eq_div_iff hL.ne').mpr hm.symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, (div_mul_cancel₀ ((m : ℝ) * Real.pi) hL.ne').symm⟩

/-! ### 5. Fréchet Linearization of the Spatial Operator -/

/-- Linearization of the three-component competition-chemotaxis spatial operator around a constant
state `(u₀, v₀, c₀)` acting on perturbations `(du, dv, dc)`. -/
def linearizedSpatialOp (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ : ℝ)
    (du dv dc : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ
  | 0 => D₁ * deriv (deriv du) x - χ * u₀ * deriv (deriv dc) x +
      r₁ * (1 - 2 * u₀ - b₁ * v₀) * du x - r₁ * b₁ * u₀ * dv x
  | 1 => D₂ * deriv (deriv dv) x - r₂ * b₂ * v₀ * du x +
      r₂ * (1 - 2 * v₀ - b₂ * u₀) * dv x
  | 2 => deriv (deriv dc) x + dv x - dc x

/-- Definitional unfolding of `linearizedSpatialOp`. -/
theorem linearizedSpatialOp_def (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ : ℝ)
    (du dv dc : ℝ → ℝ) (x : ℝ) :
    linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du dv dc x =
      fun i ↦ match i with
        | 0 => D₁ * deriv (deriv du) x - χ * u₀ * deriv (deriv dc) x +
            r₁ * (1 - 2 * u₀ - b₁ * v₀) * du x - r₁ * b₁ * u₀ * dv x
        | 1 => D₂ * deriv (deriv dv) x - r₂ * b₂ * v₀ * du x +
            r₂ * (1 - 2 * v₀ - b₂ * u₀) * dv x
        | 2 => deriv (deriv dc) x + dv x - dc x := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- Component `0` of `linearizedSpatialOp`. -/
@[simp, grind =]
theorem linearizedSpatialOp_zero (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ : ℝ)
    (du dv dc : ℝ → ℝ) (x : ℝ) :
    linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du dv dc x 0 =
      D₁ * deriv (deriv du) x - χ * u₀ * deriv (deriv dc) x +
        r₁ * (1 - 2 * u₀ - b₁ * v₀) * du x - r₁ * b₁ * u₀ * dv x :=
  rfl

/-- Component `1` of `linearizedSpatialOp`. -/
@[simp, grind =]
theorem linearizedSpatialOp_one (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ : ℝ)
    (du dv dc : ℝ → ℝ) (x : ℝ) :
    linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du dv dc x 1 =
      D₂ * deriv (deriv dv) x - r₂ * b₂ * v₀ * du x +
        r₂ * (1 - 2 * v₀ - b₂ * u₀) * dv x :=
  rfl

/-- Component `2` of `linearizedSpatialOp`. -/
@[simp, grind =]
theorem linearizedSpatialOp_two (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ : ℝ)
    (du dv dc : ℝ → ℝ) (x : ℝ) :
    linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du dv dc x 2 =
      deriv (deriv dc) x + dv x - dc x :=
  rfl

private lemma deriv_deriv_add_of_contDiff {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (fun y ↦ f y + g y)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have hd1 : deriv (fun y ↦ f y + g y) = fun y ↦ deriv f y + deriv g y := by
    funext y
    exact deriv_fun_add (hf.differentiable two_ne_zero y) (hg.differentiable two_ne_zero y)
  rw [hd1]
  exact deriv_fun_add (hf.differentiable_deriv_two x) (hg.differentiable_deriv_two x)

private lemma deriv_deriv_const_mul (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun y ↦ a * f y)) x = a * deriv (deriv f) x := by
  rw [deriv_const_mul_field' a, deriv_const_mul_field]

/-- Additivity of `linearizedSpatialOp` on `C²` perturbations. -/
theorem linearizedSpatialOp_add (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ x : ℝ)
    {du₁ du₂ dv₁ dv₂ dc₁ dc₂ : ℝ → ℝ}
    (hdu₁ : ContDiff ℝ 2 du₁) (hdu₂ : ContDiff ℝ 2 du₂)
    (hdv₁ : ContDiff ℝ 2 dv₁) (hdv₂ : ContDiff ℝ 2 dv₂)
    (hdc₁ : ContDiff ℝ 2 dc₁) (hdc₂ : ContDiff ℝ 2 dc₂) :
    linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀
        (fun y ↦ du₁ y + du₂ y) (fun y ↦ dv₁ y + dv₂ y) (fun y ↦ dc₁ y + dc₂ y) x =
      linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du₁ dv₁ dc₁ x +
        linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du₂ dv₂ dc₂ x := by
  funext i
  match i with
  | 0 =>
    simp only [Pi.add_apply, linearizedSpatialOp_zero,
      deriv_deriv_add_of_contDiff hdu₁ hdu₂, deriv_deriv_add_of_contDiff hdc₁ hdc₂]
    ring
  | 1 =>
    simp only [Pi.add_apply, linearizedSpatialOp_one, deriv_deriv_add_of_contDiff hdv₁ hdv₂]
    ring
  | 2 =>
    simp only [Pi.add_apply, linearizedSpatialOp_two, deriv_deriv_add_of_contDiff hdc₁ hdc₂]
    ring

/-- Scalar homogeneity of `linearizedSpatialOp`. -/
theorem linearizedSpatialOp_smul (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ a x : ℝ)
    (du dv dc : ℝ → ℝ) :
    linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀
        (fun y ↦ a * du y) (fun y ↦ a * dv y) (fun y ↦ a * dc y) x =
      a • linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du dv dc x := by
  funext i
  match i with
  | 0 =>
    simp only [Pi.smul_apply, smul_eq_mul, linearizedSpatialOp_zero, deriv_deriv_const_mul]
    ring
  | 1 =>
    simp only [Pi.smul_apply, smul_eq_mul, linearizedSpatialOp_one, deriv_deriv_const_mul]
    ring
  | 2 =>
    simp only [Pi.smul_apply, smul_eq_mul, linearizedSpatialOp_two, deriv_deriv_const_mul]
    ring

private lemma deriv_const_add_const_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a b : ℝ) :
    deriv (fun y ↦ a + b * f y) = fun y ↦ b * deriv f y := by
  funext y
  exact (((hf y).hasDerivAt.const_mul b).const_add a).deriv

private lemma deriv_deriv_const_add_const_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (a b x : ℝ) :
    deriv (deriv (fun y ↦ a + b * f y)) x = b * deriv (deriv f) x := by
  rw [deriv_const_add_const_mul (hf.differentiable two_ne_zero)]
  exact ((hf.differentiable_deriv_two x).hasDerivAt.const_mul b).deriv

private lemma deriv_perturbation_flux {u c : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hc : ContDiff ℝ 2 c)
    (u₀ c₀ eps x : ℝ) :
    deriv (fun y ↦ (u₀ + eps * u y) * deriv (fun z ↦ c₀ + eps * c z) y) x =
      eps * (u₀ * deriv (deriv c) x) + eps ^ 2 * deriv (fun y ↦ u y * deriv c y) x := by
  rw [deriv_const_add_const_mul (hc.differentiable two_ne_zero)]
  have hfun : (fun y ↦ (u₀ + eps * u y) * (eps * deriv c y)) =
      fun y ↦ eps * (u₀ * deriv c y) + eps ^ 2 * (u y * deriv c y) := by
    funext y; ring
  rw [hfun]
  have h1 : HasDerivAt (fun y ↦ eps * (u₀ * deriv c y)) (eps * (u₀ * deriv (deriv c) x)) x :=
    ((hc.differentiable_deriv_two x).hasDerivAt.const_mul u₀).const_mul eps
  have h2 : HasDerivAt (fun y ↦ eps ^ 2 * (u y * deriv c y))
      (eps ^ 2 * deriv (fun y ↦ u y * deriv c y) x) x :=
    (((hu.differentiable two_ne_zero x).mul
      (hc.differentiable_deriv_two x)).hasDerivAt.const_mul (eps ^ 2))
  exact (h1.add h2).deriv

private lemma hasDerivAt_quadratic_zero (a b c : ℝ) :
    HasDerivAt (fun eps : ℝ ↦ a + eps * b + eps ^ 2 * c) b 0 := by
  have hlin : HasDerivAt (fun eps : ℝ ↦ a + eps * b) b 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have hquad : HasDerivAt (fun eps : ℝ ↦ eps ^ 2 * c) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  exact (hlin.fun_add hquad).congr_deriv (by ring)

/-- Directional Fréchet derivative at `ε = 0` of `chemotaxisSpatial₁` along a `C²` perturbation
`(du, dv, dc)` around a spatially constant state `(u₀, v₀, c₀)`. -/
theorem hasDerivAt_chemotaxisSpatial₁_perturbation (D₁ χ r₁ b₁ u₀ v₀ c₀ x : ℝ)
    {du dc : ℝ → ℝ} (dv : ℝ → ℝ) (hdu : ContDiff ℝ 2 du) (hdc : ContDiff ℝ 2 dc) :
    HasDerivAt (fun eps ↦ chemotaxisSpatial₁ D₁ χ r₁ b₁
      (fun y ↦ u₀ + eps * du y) (fun y ↦ v₀ + eps * dv y) (fun y ↦ c₀ + eps * dc y) x)
      (D₁ * deriv (deriv du) x - χ * u₀ * deriv (deriv dc) x +
        r₁ * (1 - 2 * u₀ - b₁ * v₀) * du x - r₁ * b₁ * u₀ * dv x) 0 := by
  have hquad : (fun eps ↦ chemotaxisSpatial₁ D₁ χ r₁ b₁
      (fun y ↦ u₀ + eps * du y) (fun y ↦ v₀ + eps * dv y) (fun y ↦ c₀ + eps * dc y) x) =
      fun eps ↦ (r₁ * u₀ * (1 - u₀ - b₁ * v₀)) +
        eps * (D₁ * deriv (deriv du) x - χ * u₀ * deriv (deriv dc) x +
          r₁ * (1 - 2 * u₀ - b₁ * v₀) * du x - r₁ * b₁ * u₀ * dv x) +
        eps ^ 2 * (-χ * deriv (fun y ↦ du y * deriv dc y) x -
          r₁ * du x * (du x + b₁ * dv x)) := by
    funext eps
    rw [chemotaxisSpatial₁_def, deriv_deriv_const_add_const_mul hdu,
      deriv_perturbation_flux hdu hdc u₀ c₀ eps x]
    ring
  rw [hquad]
  exact hasDerivAt_quadratic_zero _ _ _

/-- Directional Fréchet derivative at `ε = 0` of `chemotaxisSpatial₂` along a `C²` perturbation
`(du, dv)` around a spatially constant state `(u₀, v₀)`. -/
theorem hasDerivAt_chemotaxisSpatial₂_perturbation (D₂ r₂ b₂ u₀ v₀ x : ℝ)
    (du : ℝ → ℝ) {dv : ℝ → ℝ} (hdv : ContDiff ℝ 2 dv) :
    HasDerivAt (fun eps ↦ chemotaxisSpatial₂ D₂ r₂ b₂
      (fun y ↦ u₀ + eps * du y) (fun y ↦ v₀ + eps * dv y) x)
      (D₂ * deriv (deriv dv) x - r₂ * b₂ * v₀ * du x +
        r₂ * (1 - 2 * v₀ - b₂ * u₀) * dv x) 0 := by
  have hquad : (fun eps ↦ chemotaxisSpatial₂ D₂ r₂ b₂
      (fun y ↦ u₀ + eps * du y) (fun y ↦ v₀ + eps * dv y) x) =
      fun eps ↦ (r₂ * v₀ * (1 - v₀ - b₂ * u₀)) +
        eps * (D₂ * deriv (deriv dv) x - r₂ * b₂ * v₀ * du x +
          r₂ * (1 - 2 * v₀ - b₂ * u₀) * dv x) +
        eps ^ 2 * (-r₂ * dv x * (dv x + b₂ * du x)) := by
    funext eps
    rw [chemotaxisSpatial₂_def, deriv_deriv_const_add_const_mul hdv]
    ring
  rw [hquad]
  exact hasDerivAt_quadratic_zero _ _ _

/-- Directional Fréchet derivative at `ε = 0` of `chemotaxisSpatial₃` along a `C²` perturbation
`(dv, dc)` around a spatially constant state `(v₀, c₀)`. -/
theorem hasDerivAt_chemotaxisSpatial₃_perturbation (v₀ c₀ x : ℝ)
    (dv : ℝ → ℝ) {dc : ℝ → ℝ} (hdc : ContDiff ℝ 2 dc) :
    HasDerivAt (fun eps ↦ chemotaxisSpatial₃
      (fun y ↦ v₀ + eps * dv y) (fun y ↦ c₀ + eps * dc y) x)
      (deriv (deriv dc) x + dv x - dc x) 0 := by
  have hquad : (fun eps ↦ chemotaxisSpatial₃
      (fun y ↦ v₀ + eps * dv y) (fun y ↦ c₀ + eps * dc y) x) =
      fun eps ↦ (v₀ - c₀) + eps * (deriv (deriv dc) x + dv x - dc x) + eps ^ 2 * 0 := by
    funext eps
    rw [chemotaxisSpatial₃_def, deriv_deriv_const_add_const_mul hdc]
    ring
  rw [hquad]
  exact hasDerivAt_quadratic_zero _ _ _

/-- For any `C²` perturbations `du, dv, dc : ℝ → ℝ`, the derivative with respect to `ε` at `0` of
the three nonlinear spatial PDE operators evaluated at `(u₀ + ε du, v₀ + ε dv, c₀ + ε dc)` equals
`linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du dv dc x`. -/
theorem hasDerivAt_chemotaxisSpatial_perturbation
    (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ c₀ x : ℝ) (du dv dc : ℝ → ℝ)
    (hdu : ContDiff ℝ 2 du) (hdv : ContDiff ℝ 2 dv) (hdc : ContDiff ℝ 2 dc) :
    HasDerivAt (fun eps ↦ chemotaxisSpatial₁ D₁ χ r₁ b₁
      (fun y ↦ u₀ + eps * du y) (fun y ↦ v₀ + eps * dv y) (fun y ↦ c₀ + eps * dc y) x)
      (linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du dv dc x 0) 0 ∧
    HasDerivAt (fun eps ↦ chemotaxisSpatial₂ D₂ r₂ b₂
      (fun y ↦ u₀ + eps * du y) (fun y ↦ v₀ + eps * dv y) x)
      (linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du dv dc x 1) 0 ∧
    HasDerivAt (fun eps ↦ chemotaxisSpatial₃
      (fun y ↦ v₀ + eps * dv y) (fun y ↦ c₀ + eps * dc y) x)
      (linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ du dv dc x 2) 0 :=
  ⟨hasDerivAt_chemotaxisSpatial₁_perturbation D₁ χ r₁ b₁ u₀ v₀ c₀ x dv hdu hdc,
   hasDerivAt_chemotaxisSpatial₂_perturbation D₂ r₂ b₂ u₀ v₀ x du hdv,
   hasDerivAt_chemotaxisSpatial₃_perturbation v₀ c₀ x dv hdc⟩

/-! ### 6. Characteristic Matrix and Cosine Normal-Mode Reduction -/

/-- The `3 × 3` characteristic matrix of the linearized competition-chemotaxis system around
`(u₀, v₀, c₀)` at spatial wavenumber `k`. Entry `(0, 2)` is `+χ * u₀ * k ^ 2`, obtained directly
by differentiating `-χ (u c_x)_x` on cosine modes. -/
def charMatrix (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -D₁ * k ^ 2 + r₁ * (1 - 2 * u₀ - b₁ * v₀)
    | 0, 1 => -r₁ * b₁ * u₀
    | 0, 2 => χ * u₀ * k ^ 2
    | 1, 0 => -r₂ * b₂ * v₀
    | 1, 1 => -D₂ * k ^ 2 + r₂ * (1 - 2 * v₀ - b₂ * u₀)
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => -k ^ 2 - 1

/-- Definitional unfolding of `charMatrix`. -/
theorem charMatrix_def (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -D₁ * k ^ 2 + r₁ * (1 - 2 * u₀ - b₁ * v₀)
        | 0, 1 => -r₁ * b₁ * u₀
        | 0, 2 => χ * u₀ * k ^ 2
        | 1, 0 => -r₂ * b₂ * v₀
        | 1, 1 => -D₂ * k ^ 2 + r₂ * (1 - 2 * v₀ - b₂ * u₀)
        | 1, 2 => 0
        | 2, 0 => 0
        | 2, 1 => 1
        | 2, 2 => -k ^ 2 - 1 :=
  rfl

/-- General entry formula for `charMatrix`. -/
theorem charMatrix_apply (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) (i j : Fin 3) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k i j = match i, j with
      | 0, 0 => -D₁ * k ^ 2 + r₁ * (1 - 2 * u₀ - b₁ * v₀)
      | 0, 1 => -r₁ * b₁ * u₀
      | 0, 2 => χ * u₀ * k ^ 2
      | 1, 0 => -r₂ * b₂ * v₀
      | 1, 1 => -D₂ * k ^ 2 + r₂ * (1 - 2 * v₀ - b₂ * u₀)
      | 1, 2 => 0
      | 2, 0 => 0
      | 2, 1 => 1
      | 2, 2 => -k ^ 2 - 1 :=
  rfl

/-- Entry `(0, 0)` of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_zero_zero (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k 0 0 = -D₁ * k ^ 2 + r₁ * (1 - 2 * u₀ - b₁ * v₀) :=
  rfl

/-- Entry `(0, 1)` of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_zero_one (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k 0 1 = -r₁ * b₁ * u₀ :=
  rfl

/-- Entry `(0, 2)` of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_zero_two (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k 0 2 = χ * u₀ * k ^ 2 :=
  rfl

/-- Entry `(1, 0)` of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_one_zero (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k 1 0 = -r₂ * b₂ * v₀ :=
  rfl

/-- Entry `(1, 1)` of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_one_one (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k 1 1 = -D₂ * k ^ 2 + r₂ * (1 - 2 * v₀ - b₂ * u₀) :=
  rfl

/-- Entry `(1, 2)` of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_one_two (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k 1 2 = 0 :=
  rfl

/-- Entry `(2, 0)` of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_two_zero (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k 2 0 = 0 :=
  rfl

/-- Entry `(2, 1)` of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_two_one (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k 2 1 = 1 :=
  rfl

/-- Entry `(2, 2)` of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_two_two (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k 2 2 = -k ^ 2 - 1 :=
  rfl

private lemma deriv_deriv_const_mul_cos (a k x : ℝ) :
    deriv (deriv (fun y ↦ a * Real.cos (k * y))) x = -(a * k ^ 2 * Real.cos (k * x)) := by
  have hd1 : deriv (fun y ↦ a * Real.cos (k * y)) = fun y ↦ -(a * k) * Real.sin (k * y) := by
    funext y
    exact (hasDerivAt_const_mul_cos a k y).deriv
  rw [hd1]
  exact ((hasDerivAt_const_mul_sin (-(a * k)) k x).deriv).trans (by ring)

/-- Action of `linearizedSpatialOp` on cosine spatial modes `y ↦ ξ j * cos (k * y)` reduces
to matrix-vector multiplication by `charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k`. -/
theorem linearizedSpatialOp_cosMode (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k x : ℝ)
    (ξ : Fin 3 → ℝ) (i : Fin 3) :
    linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀
      (fun y ↦ ξ 0 * Real.cos (k * y))
      (fun y ↦ ξ 1 * Real.cos (k * y))
      (fun y ↦ ξ 2 * Real.cos (k * y)) x i =
      (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k *ᵥ ξ) i * Real.cos (k * x) := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  match i with
  | 0 =>
    simp only [linearizedSpatialOp_zero, deriv_deriv_const_mul_cos, charMatrix_zero_zero,
      charMatrix_zero_one, charMatrix_zero_two]
    ring
  | 1 =>
    simp only [linearizedSpatialOp_one, deriv_deriv_const_mul_cos, charMatrix_one_zero,
      charMatrix_one_one, charMatrix_one_two]
    ring
  | 2 =>
    simp only [linearizedSpatialOp_two, deriv_deriv_const_mul_cos, charMatrix_two_zero,
      charMatrix_two_one, charMatrix_two_two]
    ring

private lemma hasDerivAt_exp_cos_mode (lam k t x a : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (lam * s) * Real.cos (k * x) * a)
      (Real.exp (lam * t) * Real.cos (k * x) * (lam * a)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t :=
    ((hasDerivAt_const_mul lam).exp).congr_deriv (by ring)
  have hfun : (fun s ↦ Real.exp (lam * s) * Real.cos (k * x) * a) =
      fun s ↦ Real.exp (lam * s) * (Real.cos (k * x) * a) := by
    funext s; ring
  rw [hfun]
  exact (hexp.mul_const (Real.cos (k * x) * a)).congr_deriv (by ring)

/-- An exponential-cosine ansatz `δ i t x = exp (λ * t) * cos (k * x) * ξ i` satisfies the
linearized competition-chemotaxis PDE everywhere if and only if `ξ` is an eigenvector of
`charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k` with eigenvalue `λ`. -/
theorem linearizedPDE_exp_cos_iff_mulVec (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ lam k : ℝ)
    (ξ : Fin 3 → ℝ) :
    (∀ t x i,
      HasDerivAt (fun s ↦ Real.exp (lam * s) * Real.cos (k * x) * ξ i)
        (linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀
          (fun y ↦ Real.exp (lam * t) * Real.cos (k * y) * ξ 0)
          (fun y ↦ Real.exp (lam * t) * Real.cos (k * y) * ξ 1)
          (fun y ↦ Real.exp (lam * t) * Real.cos (k * y) * ξ 2) x i) t) ↔
      charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k *ᵥ ξ = lam • ξ := by
  have hspatial : ∀ t x i,
      linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀
        (fun y ↦ Real.exp (lam * t) * Real.cos (k * y) * ξ 0)
        (fun y ↦ Real.exp (lam * t) * Real.cos (k * y) * ξ 1)
        (fun y ↦ Real.exp (lam * t) * Real.cos (k * y) * ξ 2) x i =
        Real.exp (lam * t) * Real.cos (k * x) *
          (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k *ᵥ ξ) i := by
    intro t x i
    have hrewrite :
        (fun y ↦ Real.exp (lam * t) * Real.cos (k * y) * ξ 0) =
          (fun y ↦ Real.exp (lam * t) * (ξ 0 * Real.cos (k * y))) ∧
        (fun y ↦ Real.exp (lam * t) * Real.cos (k * y) * ξ 1) =
          (fun y ↦ Real.exp (lam * t) * (ξ 1 * Real.cos (k * y))) ∧
        (fun y ↦ Real.exp (lam * t) * Real.cos (k * y) * ξ 2) =
          (fun y ↦ Real.exp (lam * t) * (ξ 2 * Real.cos (k * y))) := by
      refine ⟨by funext y; ring, by funext y; ring, by funext y; ring⟩
    rw [hrewrite.1, hrewrite.2.1, hrewrite.2.2, linearizedSpatialOp_smul, Pi.smul_apply,
      smul_eq_mul, linearizedSpatialOp_cosMode]
    ring
  constructor
  · intro hpde
    funext i
    have h0 := (hpde 0 0 i).unique (hasDerivAt_exp_cos_mode lam k 0 0 (ξ i))
    rw [hspatial 0 0 i] at h0
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, mul_one, one_mul,
      Pi.smul_apply, smul_eq_mul] at h0 ⊢
    exact h0
  · intro heig t x i
    rw [hspatial t x i, heig, Pi.smul_apply, smul_eq_mul]
    exact hasDerivAt_exp_cos_mode lam k t x (ξ i)

/-- Every exponential-cosine normal mode with `k = m * π / L` (`0 < L`, `m : ℤ`) satisfies
homogeneous Neumann boundary conditions on `(0, L)` at all times `t`. -/
theorem hasNeumannBC_exp_cos_of_exists_int {L : ℝ} (hL : 0 < L) {k : ℝ}
    (hk : ∃ m : ℤ, k = (m : ℝ) * Real.pi / L) (lam t : ℝ) (ξ : Fin 3 → ℝ) (i : Fin 3) :
    HasNeumannBC L (fun x ↦ Real.exp (lam * t) * Real.cos (k * x) * ξ i) := by
  have hbc : HasNeumannBC L (fun x ↦ Real.cos (k * x)) :=
    (cos_hasNeumannBC_iff_exists_int hL k).mpr hk
  have hfun : (fun x ↦ Real.exp (lam * t) * Real.cos (k * x) * ξ i) =
      fun x ↦ (Real.exp (lam * t) * ξ i) * Real.cos (k * x) := by
    funext x; ring
  rw [hfun]
  exact hasNeumannBC_const_mul hbc (Real.exp (lam * t) * ξ i)

end Papers.arxiv_2411_00724
