module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Badahmane, A. Ratnani, H. Sadok, "Novel
   Approach for solving the discrete Stokes problems based on Augmented Lagrangian and Global
   Techniques: Application to Saddle-Point Linear Systems from Incompressible flow",
   arXiv:2409.02652, https://arxiv.org/abs/2409.02652. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.02652/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuous Stokes Problem, Discrete Mixed Assembly, and 3×3 Component Splitting

Formalization of Section 1 (`\section{Introduction}`, `\subsection{The Problem Setting}`, and
`\section*{Motivation:}`, lines 112–289) of A. Badahmane, A. Ratnani, and H. Sadok,
*Novel Approach for solving the discrete Stokes problems based on Augmented Lagrangian and Global
Techniques with applications for Stokes problems* (`arXiv:2409.02652v1`, `CC0 1.0`),
`Novel.tex`.

## Main declarations

* **Continuous Stokes PDE & weak variational formulations**: `Papers.«arxiv-2409.02652».curl2D`,
  `Papers.«arxiv-2409.02652».IsContinuousStokesStrong`,
  `Papers.«arxiv-2409.02652».IsContinuousStokesWeak`,
  `Papers.«arxiv-2409.02652».rhsL2LinearForm`,
  `Papers.«arxiv-2409.02652».exists_linearForm_eq_velocityL2Inner2D`.
* **Discrete weak form & `2×2` saddle-point assembly**: `Papers.«arxiv-2409.02652».viscousMatrix`,
  `Papers.«arxiv-2409.02652».divMatrix`, `Papers.«arxiv-2409.02652».discreteVelocityLift`,
  `Papers.«arxiv-2409.02652».discretePressure`, `Papers.«arxiv-2409.02652».stokesMomentumRhs`,
  `Papers.«arxiv-2409.02652».stokesDivRhs`, `Papers.«arxiv-2409.02652».saddle2x2`,
  `Papers.«arxiv-2409.02652».discreteStokesWeak_iff_saddle2x2_mulVec`,
  `Papers.«arxiv-2409.02652».discreteStokesWeak_velocityL2_iff_saddle2x2_mulVec`,
  `Papers.«arxiv-2409.02652».isSymm_viscousMatrix`,
  `Papers.«arxiv-2409.02652».posDef_viscousMatrix`, `Papers.«arxiv-2409.02652».isUnit_saddle2x2`,
  `Papers.«arxiv-2409.02652».existsUnique_saddle2x2_mulVec`,
  `Papers.«arxiv-2409.02652».existsUnique_discreteStokesWeak`.
* **Componentwise scalar-basis splitting & `3×3` saddle-point system**:
  `Papers.«arxiv-2409.02652».velBasisSplit`,
  `Papers.«arxiv-2409.02652».scalarLaplacianMatrix`,
  `Papers.«arxiv-2409.02652».scalarDivXMatrix`, `Papers.«arxiv-2409.02652».scalarDivYMatrix`,
  `Papers.«arxiv-2409.02652».saddle3x3`,
  `Papers.«arxiv-2409.02652».viscousMatrix_velBasisSplit_eq_fromBlocks`,
  `Papers.«arxiv-2409.02652».divMatrix_velBasisSplit_eq_fromCols`,
  `Papers.«arxiv-2409.02652».saddle2x2_fromBlocks_fromCols_eq_saddle3x3`,
  `Papers.«arxiv-2409.02652».saddle3x3_mulVec_vec3`,
  `Papers.«arxiv-2409.02652».saddle2x2_mulVec_iff_saddle3x3_mulVec`,
  `Papers.«arxiv-2409.02652».discreteStokesWeak_velBasisSplit_iff_saddle3x3_mulVec`,
  `Papers.«arxiv-2409.02652».isSymm_scalarLaplacianMatrix`,
  `Papers.«arxiv-2409.02652».posDef_scalarLaplacianMatrix`,
  `Papers.«arxiv-2409.02652».isUnit_saddle3x3`,
  `Papers.«arxiv-2409.02652».existsUnique_saddle3x3_mulVec`.

## Source correspondence

Corresponds to `Novel.tex`, Section 1 (`\label{sec1}`,
`\label{problem}`, `\label{idea}`), lines 112–289:
- Equations `\eqref{eq:Stokes}`, `\eqref{Neumann}`, `\eqref{vor}`, `\eqref{var}` (lines 155–207)
- Equations `\eqref{disc_var}`, `\eqref{vilos}`, `\eqref{saddle2}` (lines 208–249)
- Equations `\eqref{saddle}` and componentwise splitting (`\section*{Motivation:}`, lines 250–289).
-/

@[expose] public section

namespace Papers.arxiv_2409_02652

open MeasureTheory PaperLib.FiniteElement.TaylorHood
open Matrix (fromBlocks fromCols fromRows fromBlocks3 vec3 stabilizedSaddleMatrix)
open scoped InnerProductSpace Matrix

/-! ### Private API Unfolding & Calculus Helpers -/

private lemma partialX_eq (φ : Vec2 → ℝ) (x : Vec2) :
    partialX φ x = deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 :=
  rfl
private lemma partialY_eq (φ : Vec2 → ℝ) (x : Vec2) :
    partialY φ x = deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 :=
  rfl
private lemma grad2D_eq (φ : Vec2 → ℝ) (x : Vec2) :
    grad2D φ x = vec2 (partialX φ x) (partialY φ x) := rfl
private lemma div2D_eq (u : Vec2 → Vec2) (x : Vec2) :
    div2D u x = partialX (fun y ↦ u y 0) x + partialY (fun y ↦ u y 1) x := rfl
private lemma gradColon2D_eq (u v : Vec2 → Vec2) (x : Vec2) :
    gradColon2D u v x = ⟪grad2D (fun y ↦ u y 0) x, grad2D (fun y ↦ v y 0) x⟫_ℝ +
      ⟪grad2D (fun y ↦ u y 1) x, grad2D (fun y ↦ v y 1) x⟫_ℝ := rfl
private lemma velocityL2Inner2D_eq (Ω : Set Vec2) (μ : Measure Vec2) (u v : Vec2 → Vec2) :
    velocityL2Inner2D Ω μ u v = ∫ x in Ω, ⟪u x, v x⟫_ℝ ∂μ := rfl
private lemma viscousForm2D_eq (Ω : Set Vec2) (μ : Measure Vec2) (u v : Vec2 → Vec2) :
    viscousForm2D Ω μ u v = ∫ x in Ω, gradColon2D u v x ∂μ := rfl
private lemma divPressureForm2D_eq (Ω : Set Vec2) (μ : Measure Vec2) (q : Vec2 → ℝ)
    (v : Vec2 → Vec2) : divPressureForm2D Ω μ q v = ∫ x in Ω, q x * div2D v x ∂μ := rfl
private lemma hasScalarPartialsAt2D_zero (x : Vec2) : HasScalarPartialsAt2D (fun _ ↦ (0 : ℝ)) x :=
  ⟨differentiableAt_const 0, differentiableAt_const 0⟩
private lemma hasCoordPartialsAt2D_zero (x : Vec2) : HasCoordPartialsAt2D 0 x :=
  (hasCoordPartialsAt2D_iff 0 x).mpr ⟨hasScalarPartialsAt2D_zero x, hasScalarPartialsAt2D_zero x⟩
private lemma hasScalarPartialsAt2D_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (φ : ι → Vec2 → ℝ) {x : Vec2} (hφ : ∀ i ∈ s, HasScalarPartialsAt2D (φ i) x) :
    HasScalarPartialsAt2D (fun y ↦ ∑ i ∈ s, c i * φ i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasScalarPartialsAt2D_zero x
  | insert a t ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a t, c i * φ i y) = fun y ↦ c a * φ a y + ∑ i ∈ t, c i * φ i y
      from funext fun _ ↦ Finset.sum_insert ha]
    have ha' := hφ a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    exact ⟨(ha'.1.const_mul _).add ht'.1, (ha'.2.const_mul _).add ht'.2⟩
private lemma hasCoordPartialsAt2D_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (φ : ι → Vec2 → Vec2) {x : Vec2} (hφ : ∀ i ∈ s, HasCoordPartialsAt2D (φ i) x) :
    HasCoordPartialsAt2D (∑ i ∈ s, c i • φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCoordPartialsAt2D_zero x
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hφ a (Finset.mem_insert_self a t)).smul (c a)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))
private lemma grad2D_const_zero (x : Vec2) : grad2D (fun _ ↦ (0 : ℝ)) x = 0 := by
  rw [grad2D_eq, partialX_const, partialY_const, vec2_zero_zero]
private lemma grad2D_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : ι → Vec2 → ℝ) {x : Vec2}
    (hφ : ∀ i ∈ s, HasScalarPartialsAt2D (φ i) x) :
    grad2D (fun y ↦ ∑ i ∈ s, c i * φ i y) x = ∑ i ∈ s, c i • grad2D (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using grad2D_const_zero x
  | insert a t ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a t, c i * φ i y) = fun y ↦ c a * φ a y + ∑ i ∈ t, c i * φ i y
      from funext fun _ ↦ Finset.sum_insert ha]
    have ha' := hφ a (Finset.mem_insert_self a t)
    have ht' := hasScalarPartialsAt2D_sum t c φ fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hca : HasScalarPartialsAt2D (fun y ↦ c a * φ a y) x :=
      ⟨ha'.1.const_mul _, ha'.2.const_mul _⟩
    rw [grad2D_eq, partialX_add hca ht', partialY_add hca ht', partialX_smul (c a) ha',
      partialY_smul (c a) ha', ← vec2_add, ← grad2D_eq, ← vec2_smul, ← grad2D_eq,
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]
private lemma gradColon2D_add_left {u₁ u₂ v : Vec2 → Vec2} {x : Vec2}
    (h₁ : HasCoordPartialsAt2D u₁ x) (h₂ : HasCoordPartialsAt2D u₂ x) :
    gradColon2D (u₁ + u₂) v x = gradColon2D u₁ v x + gradColon2D u₂ v x := by
  have h1 := (hasCoordPartialsAt2D_iff u₁ x).mp h₁; have h2 := (hasCoordPartialsAt2D_iff u₂ x).mp h₂
  rw [gradColon2D_eq, gradColon2D_eq, gradColon2D_eq]; simp_rw [grad2D_eq]
  change ⟪vec2 (partialX (fun y ↦ u₁ y 0 + u₂ y 0) x) (partialY (fun y ↦ u₁ y 0 + u₂ y 0) x),
        vec2 (partialX (fun y ↦ v y 0) x) (partialY (fun y ↦ v y 0) x)⟫_ℝ +
      ⟪vec2 (partialX (fun y ↦ u₁ y 1 + u₂ y 1) x) (partialY (fun y ↦ u₁ y 1 + u₂ y 1) x),
        vec2 (partialX (fun y ↦ v y 1) x) (partialY (fun y ↦ v y 1) x)⟫_ℝ = _
  rw [partialX_add h1.1 h2.1, partialY_add h1.1 h2.1, partialX_add h1.2 h2.2,
    partialY_add h1.2 h2.2, ← vec2_add, ← vec2_add, inner_add_left, inner_add_left]; ring
private lemma gradColon2D_smul_left (c : ℝ) {u v : Vec2 → Vec2} {x : Vec2}
    (hu : HasCoordPartialsAt2D u x) : gradColon2D (c • u) v x = c * gradColon2D u v x := by
  have hu' := (hasCoordPartialsAt2D_iff u x).mp hu
  rw [gradColon2D_eq, gradColon2D_eq]; simp_rw [grad2D_eq]
  change ⟪vec2 (partialX (fun y ↦ c * u y 0) x) (partialY (fun y ↦ c * u y 0) x),
        vec2 (partialX (fun y ↦ v y 0) x) (partialY (fun y ↦ v y 0) x)⟫_ℝ +
      ⟪vec2 (partialX (fun y ↦ c * u y 1) x) (partialY (fun y ↦ c * u y 1) x),
        vec2 (partialX (fun y ↦ v y 1) x) (partialY (fun y ↦ v y 1) x)⟫_ℝ = _
  rw [partialX_smul c hu'.1, partialY_smul c hu'.1, partialX_smul c hu'.2,
    partialY_smul c hu'.2, ← vec2_smul, ← vec2_smul, real_inner_smul_left, real_inner_smul_left]
  ring
private lemma gradColon2D_symm (u v : Vec2 → Vec2) (x : Vec2) :
    gradColon2D u v x = gradColon2D v u x := by
  rw [gradColon2D_eq, gradColon2D_eq,
    real_inner_comm (grad2D (fun y ↦ u y 0) x) (grad2D (fun y ↦ v y 0) x),
    real_inner_comm (grad2D (fun y ↦ u y 1) x) (grad2D (fun y ↦ v y 1) x)]
private lemma gradColon2D_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (φ : ι → Vec2 → Vec2) (v : Vec2 → Vec2) {x : Vec2}
    (hφ : ∀ i ∈ s, HasCoordPartialsAt2D (φ i) x) :
    gradColon2D (∑ i ∈ s, c i • φ i) v x = ∑ i ∈ s, c i * gradColon2D (φ i) v x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradColon2D_eq, grad2D_const_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, gradColon2D_add_left
      ((hφ a (Finset.mem_insert_self a t)).smul (c a))
      (hasCoordPartialsAt2D_sum t c φ fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)),
      gradColon2D_smul_left (c a) (hφ a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]
private lemma div2D_add {u₁ u₂ : Vec2 → Vec2} {x : Vec2}
    (h₁ : HasCoordPartialsAt2D u₁ x) (h₂ : HasCoordPartialsAt2D u₂ x) :
    div2D (u₁ + u₂) x = div2D u₁ x + div2D u₂ x := by
  have h1 := (hasCoordPartialsAt2D_iff u₁ x).mp h₁; have h2 := (hasCoordPartialsAt2D_iff u₂ x).mp h₂
  rw [div2D_eq, div2D_eq, div2D_eq]
  change partialX (fun y ↦ u₁ y 0 + u₂ y 0) x + partialY (fun y ↦ u₁ y 1 + u₂ y 1) x = _
  rw [partialX_add h1.1 h2.1, partialY_add h1.2 h2.2]; ring
private lemma div2D_smul (c : ℝ) {u : Vec2 → Vec2} {x : Vec2} (hu : HasCoordPartialsAt2D u x) :
    div2D (c • u) x = c * div2D u x := by
  have hu' := (hasCoordPartialsAt2D_iff u x).mp hu; rw [div2D_eq, div2D_eq]
  change partialX (fun y ↦ c * u y 0) x + partialY (fun y ↦ c * u y 1) x = _
  rw [partialX_smul c hu'.1, partialY_smul c hu'.2]; ring
private lemma div2D_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : ι → Vec2 → Vec2) {x : Vec2}
    (hφ : ∀ i ∈ s, HasCoordPartialsAt2D (φ i) x) :
    div2D (∑ i ∈ s, c i • φ i) x = ∑ i ∈ s, c i * div2D (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [div2D_eq, partialX_const, partialY_const]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, div2D_add
      ((hφ a (Finset.mem_insert_self a t)).smul (c a))
      (hasCoordPartialsAt2D_sum t c φ fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)),
      div2D_smul (c a) (hφ a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]
private lemma integrableOn_sum_mul {ι : Type*} [Fintype ι] {Ω : Set Vec2} {μ : Measure Vec2}
    (hΩ : MeasurableSet Ω) (u : ι → ℝ) {F : ι → Vec2 → ℝ} {G : Vec2 → ℝ}
    (hF : ∀ j, IntegrableOn (F j) Ω μ) (hEq : ∀ x ∈ Ω, G x = ∑ j, u j * F j x) :
    IntegrableOn G Ω μ :=
  IntegrableOn.congr_fun
    (integrable_finsetSum Finset.univ fun j _ ↦ (hF j).const_mul (u j))
    (fun x hx ↦ (hEq x hx).symm) hΩ

/-! ### 1. Continuous Stokes PDE & Weak Variational Formulations -/

section ContinuousStokes

/-- Planar scalar curl (vorticity) `(∇ × u)(x) = ∂_x u₁(x) - ∂_y u₀(x)`. -/
noncomputable def curl2D (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  partialX (fun y ↦ u y 1) x - partialY (fun y ↦ u y 0) x
theorem curl2D_def (u : Vec2 → Vec2) (x : Vec2) :
    curl2D u x = partialX (fun y ↦ u y 1) x - partialY (fun y ↦ u y 0) x := rfl

/-- Couette shear velocity `(x, y) ↦ (y, 0)` has constant vorticity `curl2D = -1`. -/
theorem curl2D_couetteVelocity2D (x : Vec2) : curl2D couetteVelocity2D x = -1 := by
  rw [curl2D_def]
  have h1 : (fun y : Vec2 ↦ couetteVelocity2D y 1) = fun _ ↦ 0 := funext couetteVelocity2D_one
  have h0 : (fun y : Vec2 ↦ couetteVelocity2D y 0) = fun y ↦ y 1 := funext couetteVelocity2D_zero
  have hd : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have hy : partialY (fun y : Vec2 ↦ y 1) x = 1 := by
    rw [partialY_eq, show (fun s : ℝ ↦ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) =
        fun s ↦ x 1 + s from funext fun s ↦ by simp, hd.deriv]
  rw [h1, h0, partialX_const, hy]; ring

/-- Strong steady incompressible 2D Stokes boundary-value problem on `Ω` with Dirichlet boundary
`Γ_D` and Neumann boundary `Γ_N`: `-Δu + ∇p = 0` and `∇ · u = 0` in `Ω`, `u = w` on `Γ_D`, and
`∂u/∂n - p n = s` on `Γ_N`. -/
def IsContinuousStokesStrong (Ω Γ_D Γ_N : Set Vec2) (w s n u : Vec2 → Vec2)
    (p : Vec2 → ℝ) : Prop :=
  (∀ x ∈ Ω, -laplacianVec2D u x + grad2D p x = 0 ∧ div2D u x = 0) ∧
    SatisfiesInflowBC Γ_D w u ∧ (∀ x ∈ Γ_N, normalDerivVec2D u n x - p x • n x = s x)
@[simp, grind =] theorem isContinuousStokesStrong_iff (Ω Γ_D Γ_N : Set Vec2)
    (w s n u : Vec2 → Vec2) (p : Vec2 → ℝ) :
    IsContinuousStokesStrong Ω Γ_D Γ_N w s n u p ↔
      (∀ x ∈ Ω, -laplacianVec2D u x + grad2D p x = 0 ∧ div2D u x = 0) ∧
        SatisfiesInflowBC Γ_D w u ∧
        (∀ x ∈ Γ_N, normalDerivVec2D u n x - p x • n x = s x) := Iff.rfl

/-- Exact Poiseuille parabolic channel solution to the strong steady 2D Stokes problem. -/
theorem poiseuilleVelocity2D_isContinuousStokesStrong (c a b : ℝ) (Ω Γ_D Γ_N : Set Vec2)
    (n : Vec2 → Vec2) :
    let u := poiseuilleVelocity2D c a b
    let p := poiseuillePressure2D 1 c
    IsContinuousStokesStrong Ω Γ_D Γ_N u (fun x ↦ normalDerivVec2D u n x - p x • n x) n u p := by
  intro u p
  refine ⟨fun x hx ↦ ⟨?_, div2D_poiseuilleVelocity2D c a b x⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hm :=
    (((solvesSteadyNavierStokes2D_iff 1 Ω u p).mp
      (poiseuilleVelocity2D_solvesSteadyNavierStokes2D c a b zero_lt_one Ω)).2.1 x hx).2.2
  have hconv : convective2D u u x = 0 := by
    have hpx : partialX (fun y : Vec2 ↦ u y 0) x = 0 := by
      rw [partialX_eq, show (fun s : ℝ ↦ u (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
          fun _ ↦ c * (b - x 1) * (x 1 - a) from funext fun s ↦ by simp [u], deriv_const']
    have h1 : (fun y : Vec2 ↦ u y 1) = fun _ ↦ 0 := funext (poiseuilleVelocity2D_one c a b)
    change vec2 (u x 0 * partialX (fun y ↦ u y 0) x + u x 1 * partialY (fun y ↦ u y 0) x)
      (u x 0 * partialX (fun y ↦ u y 1) x + u x 1 * partialY (fun y ↦ u y 1) x) = 0
    rw [hpx, h1, partialX_const, partialY_const, poiseuilleVelocity2D_one]; simp
  change -((1 : ℝ)⁻¹ • laplacianVec2D u x) + convective2D u u x + grad2D p x = 0 at hm
  rwa [inv_one, one_smul, hconv, add_zero] at hm

/-- Continuous and Galerkin weak variational formulation of the 2D Stokes problem on `(Ω, μ)` with
velocity test space `V₀`, pressure space `Q`, Dirichlet lift `u_lift`, and load functional `ℓ`:
`u - u_lift ∈ V₀`, `p ∈ Q`, `∫_Ω ∇u : ∇v dμ - ∫_Ω p (∇ · v) dμ = ℓ v` for all `v ∈ V₀`, and
`∫_Ω q (∇ · u) dμ = 0` for all `q ∈ Q`. -/
def IsContinuousStokesWeak (Ω : Set Vec2) (μ : Measure Vec2)
    (V₀ : Submodule ℝ (Vec2 → Vec2)) (Q : Submodule ℝ (Vec2 → ℝ))
    (u_lift : Vec2 → Vec2) (ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ) (u : Vec2 → Vec2) (p : Vec2 → ℝ) : Prop :=
  u - u_lift ∈ V₀ ∧ p ∈ Q ∧
    (∀ v ∈ V₀, viscousForm2D Ω μ u v - divPressureForm2D Ω μ p v = ℓ v) ∧
    (∀ q ∈ Q, divPressureForm2D Ω μ q u = 0)
@[simp, grind =] theorem isContinuousStokesWeak_iff (Ω : Set Vec2) (μ : Measure Vec2)
    (V₀ : Submodule ℝ (Vec2 → Vec2)) (Q : Submodule ℝ (Vec2 → ℝ))
    (u_lift : Vec2 → Vec2) (ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ) (u : Vec2 → Vec2) (p : Vec2 → ℝ) :
    IsContinuousStokesWeak Ω μ V₀ Q u_lift ℓ u p ↔
      u - u_lift ∈ V₀ ∧ p ∈ Q ∧
        (∀ v ∈ V₀, viscousForm2D Ω μ u v - divPressureForm2D Ω μ p v = ℓ v) ∧
        (∀ q ∈ Q, divPressureForm2D Ω μ q u = 0) := Iff.rfl

/-- `L²(S, ν)` load linear functional `v ↦ ∫_S ⟪s, v⟫ dν` restricted to a velocity test subspace
`V₀` on which `⟪s, v⟫` is integrable (capturing both domain forcing `S = Ω` and Neumann boundary
traction `S = Γ_N`). -/
noncomputable def rhsL2LinearForm (S : Set Vec2) (ν : Measure Vec2) (s : Vec2 → Vec2)
    (V₀ : Submodule ℝ (Vec2 → Vec2))
    (hs : ∀ v ∈ V₀, IntegrableOn (fun x ↦ ⟪s x, v x⟫_ℝ) S ν) : V₀ →ₗ[ℝ] ℝ where
  toFun v := velocityL2Inner2D S ν s v.1
  map_add' v w := by
    rw [velocityL2Inner2D_eq, velocityL2Inner2D_eq, velocityL2Inner2D_eq,
      ← integral_add (hs v.1 v.2) (hs w.1 w.2)]
    exact integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ by
      change ⟪s x, v.1 x + w.1 x⟫_ℝ = ⟪s x, v.1 x⟫_ℝ + ⟪s x, w.1 x⟫_ℝ; exact inner_add_right _ _ _
  map_smul' c v := by
    rw [velocityL2Inner2D_eq, velocityL2Inner2D_eq, RingHom.id_apply,
      show (fun x ↦ ⟪s x, (c • v).1 x⟫_ℝ) = fun x ↦ c • ⟪s x, v.1 x⟫_ℝ from funext fun x ↦ by
        change ⟪s x, c • v.1 x⟫_ℝ = c * ⟪s x, v.1 x⟫_ℝ; exact real_inner_smul_right _ _ _,
      integral_smul, smul_eq_mul]
@[simp, grind =] theorem rhsL2LinearForm_apply (S : Set Vec2) (ν : Measure Vec2) (s : Vec2 → Vec2)
    (V₀ : Submodule ℝ (Vec2 → Vec2))
    (hs : ∀ v ∈ V₀, IntegrableOn (fun x ↦ ⟪s x, v x⟫_ℝ) S ν) (v : V₀) :
    rhsL2LinearForm S ν s V₀ hs v = velocityL2Inner2D S ν s v.1 := rfl

/-- Integrability of `x ↦ ⟪s x, v x⟫_ℝ` on `S` propagates from a generating family `φ` to its
entire real linear span. -/
theorem integrableOn_inner_span_of_forall {ι_u : Type*} (S : Set Vec2) (ν : Measure Vec2)
    (s : Vec2 → Vec2) (φ : ι_u → Vec2 → Vec2)
    (hs : ∀ i : ι_u, IntegrableOn (fun x ↦ ⟪s x, φ i x⟫_ℝ) S ν) :
    ∀ v ∈ Submodule.span ℝ (Set.range φ), IntegrableOn (fun x ↦ ⟪s x, v x⟫_ℝ) S ν := by
  intro v hv; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩; exact hs i
  · simp [inner_zero_right]
  · intro u₁ u₂ _ _ h₁ h₂
    rw [show (fun x ↦ ⟪s x, (u₁ + u₂) x⟫_ℝ) = (fun x ↦ ⟪s x, u₁ x⟫_ℝ) + fun x ↦ ⟪s x, u₂ x⟫_ℝ
      from funext fun x ↦ inner_add_right _ _ _]; exact h₁.add h₂
  · intro c u _ hu
    rw [show (fun x ↦ ⟪s x, (c • u) x⟫_ℝ) = c • fun x ↦ ⟪s x, u x⟫_ℝ
      from funext fun x ↦ real_inner_smul_right _ _ _]; exact hu.smul c

/-- Every `L²(S, ν)` load functional integrable on `V₀` extends to a global linear functional
`ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ` agreeing with `velocityL2Inner2D S ν s` on `V₀`. -/
theorem exists_linearForm_eq_velocityL2Inner2D (S : Set Vec2) (ν : Measure Vec2)
    (s : Vec2 → Vec2) (V₀ : Submodule ℝ (Vec2 → Vec2))
    (hs : ∀ v ∈ V₀, IntegrableOn (fun x ↦ ⟪s x, v x⟫_ℝ) S ν) :
    ∃ ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ, ∀ v ∈ V₀, ℓ v = velocityL2Inner2D S ν s v := by
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V₀
  refine ⟨(rhsL2LinearForm S ν s V₀ hs).comp (V₀.projectionOnto W hVW), fun v hv ↦ ?_⟩
  rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hVW hv,
    rhsL2LinearForm_apply]

end ContinuousStokes

/-! ### 2. Discrete Weak Form & 2×2 Saddle-Point Assembly -/

section SaddlePoint2x2

/-- Discrete vector-Laplacian (viscous stiffness) matrix `A_{ij} = ∫_Ω ∇φ_j : ∇φ_i dμ`. -/
noncomputable def viscousMatrix {ι_u : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι_u → Vec2 → Vec2) : Matrix ι_u ι_u ℝ :=
  Matrix.of fun i j ↦ viscousForm2D Ω μ (φ j) (φ i)
theorem viscousMatrix_def {ι_u : Type*} (Ω : Set Vec2) (μ : Measure Vec2) (φ : ι_u → Vec2 → Vec2) :
    viscousMatrix Ω μ φ = Matrix.of fun i j ↦ viscousForm2D Ω μ (φ j) (φ i) := rfl
@[simp, grind =] theorem viscousMatrix_apply {ι_u : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι_u → Vec2 → Vec2) (i j : ι_u) :
    viscousMatrix Ω μ φ i j = viscousForm2D Ω μ (φ j) (φ i) := rfl

/-- Discrete negative divergence coupling matrix `B_{kj} = -∫_Ω ψ_k (∇ · φ_j) dμ`. -/
noncomputable def divMatrix {ι_p ι_u : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι_u → Vec2 → Vec2) : Matrix ι_p ι_u ℝ :=
  Matrix.of fun k j ↦ -divPressureForm2D Ω μ (ψ k) (φ j)
theorem divMatrix_def {ι_p ι_u : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι_u → Vec2 → Vec2) :
    divMatrix Ω μ ψ φ = Matrix.of fun k j ↦ -divPressureForm2D Ω μ (ψ k) (φ j) := rfl
@[simp, grind =] theorem divMatrix_apply {ι_p ι_u : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι_u → Vec2 → Vec2) (k : ι_p) (j : ι_u) :
    divMatrix Ω μ ψ φ k j = -divPressureForm2D Ω μ (ψ k) (φ j) := rfl

/-- Discrete velocity field `u_h = ∑ j, u_j φ_j + u_lift` incorporating a Dirichlet lift. -/
def discreteVelocityLift {ι_u : Type*} [Fintype ι_u] (u : ι_u → ℝ)
    (φ : ι_u → Vec2 → Vec2) (u_lift : Vec2 → Vec2) : Vec2 → Vec2 :=
  (∑ j, u j • φ j) + u_lift
theorem discreteVelocityLift_def {ι_u : Type*} [Fintype ι_u] (u : ι_u → ℝ)
    (φ : ι_u → Vec2 → Vec2) (u_lift : Vec2 → Vec2) :
    discreteVelocityLift u φ u_lift = (∑ j, u j • φ j) + u_lift := rfl
@[simp, grind =] theorem discreteVelocityLift_apply {ι_u : Type*} [Fintype ι_u] (u : ι_u → ℝ)
    (φ : ι_u → Vec2 → Vec2) (u_lift : Vec2 → Vec2) (x : Vec2) :
    discreteVelocityLift u φ u_lift x = (∑ j, u j • φ j x) + u_lift x := by
  simp [discreteVelocityLift_def, Finset.sum_apply]

/-- Discrete scalar pressure field `p_h = ∑ k, p_k ψ_k`. -/
def discretePressure {ι_p : Type*} [Fintype ι_p] (p : ι_p → ℝ) (ψ : ι_p → Vec2 → ℝ) :
    Vec2 → ℝ := ∑ k, p k • ψ k
theorem discretePressure_def {ι_p : Type*} [Fintype ι_p] (p : ι_p → ℝ) (ψ : ι_p → Vec2 → ℝ) :
    discretePressure p ψ = ∑ k, p k • ψ k := rfl
@[simp, grind =] theorem discretePressure_apply {ι_p : Type*} [Fintype ι_p] (p : ι_p → ℝ)
    (ψ : ι_p → Vec2 → ℝ) (x : Vec2) : discretePressure p ψ x = ∑ k, p k * ψ k x := by
  simp [discretePressure_def, Finset.sum_apply]

/-- Momentum right-hand side vector `f_i = ℓ(φ_i) - ∫_Ω ∇u_lift : ∇φ_i dμ` of the `2×2`
discrete Stokes system. -/
noncomputable def stokesMomentumRhs {ι_u : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι_u → Vec2 → Vec2) (u_lift : Vec2 → Vec2) (ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ) : ι_u → ℝ :=
  fun i ↦ ℓ (φ i) - viscousForm2D Ω μ u_lift (φ i)
@[simp, grind =] theorem stokesMomentumRhs_apply {ι_u : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι_u → Vec2 → Vec2) (u_lift : Vec2 → Vec2) (ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ) (i : ι_u) :
    stokesMomentumRhs Ω μ φ u_lift ℓ i = ℓ (φ i) - viscousForm2D Ω μ u_lift (φ i) := rfl

/-- Divergence right-hand side vector `g_k = ∫_Ω ψ_k (∇ · u_lift) dμ` of the `2×2` discrete
Stokes system. -/
noncomputable def stokesDivRhs {ι_p : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (u_lift : Vec2 → Vec2) : ι_p → ℝ :=
  fun k ↦ divPressureForm2D Ω μ (ψ k) u_lift
@[simp, grind =] theorem stokesDivRhs_apply {ι_p : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (u_lift : Vec2 → Vec2) (k : ι_p) :
    stokesDivRhs Ω μ ψ u_lift k = divPressureForm2D Ω μ (ψ k) u_lift := rfl

/-- Unstabilized `2×2` Stokes saddle-point block matrix `[[A, Bᵀ], [B, 0]]`. -/
def saddle2x2 {ι_u ι_p R : Type*} [Zero R] [Neg R]
    (A : Matrix ι_u ι_u R) (B : Matrix ι_p ι_u R) : Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) R :=
  stabilizedSaddleMatrix A B 0
theorem saddle2x2_def {ι_u ι_p R : Type*} [Zero R] [Neg R]
    (A : Matrix ι_u ι_u R) (B : Matrix ι_p ι_u R) :
    saddle2x2 A B = stabilizedSaddleMatrix A B 0 := rfl

/-- Block `fromBlocks A Bᵀ B 0` representation of `saddle2x2`. -/
theorem saddle2x2_eq_fromBlocks {ι_u ι_p R : Type*} [NegZeroClass R]
    (A : Matrix ι_u ι_u R) (B : Matrix ι_p ι_u R) : saddle2x2 A B = fromBlocks A Bᵀ B 0 := by
  rw [saddle2x2_def, Matrix.stabilizedSaddleMatrix_def,
    show -(0 : Matrix ι_p ι_p R) = 0 from by ext i j; simp]

/-- Block matrix-vector evaluation for `saddle2x2`. -/
theorem saddle2x2_mulVec_sumElim {ι_u ι_p R : Type*} [Fintype ι_u] [Fintype ι_p] [Ring R]
    (A : Matrix ι_u ι_u R) (B : Matrix ι_p ι_u R) (u : ι_u → R) (p : ι_p → R) :
    saddle2x2 A B *ᵥ Sum.elim u p = Sum.elim (A *ᵥ u + Bᵀ *ᵥ p) (B *ᵥ u) := by
  rw [saddle2x2_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim, Matrix.zero_mulVec, sub_zero]

/-- Symmetry of the continuous viscous bilinear form `viscousForm2D`. -/
theorem viscousForm2D_symm (Ω : Set Vec2) (μ : Measure Vec2) (u v : Vec2 → Vec2) :
    viscousForm2D Ω μ u v = viscousForm2D Ω μ v u := by
  rw [viscousForm2D_eq, viscousForm2D_eq]
  exact congrArg (fun f ↦ ∫ x in Ω, f x ∂μ) (funext fun x ↦ gradColon2D_symm u v x)

/-- Nonnegativity of the viscous energy `viscousForm2D Ω μ w w`. -/
theorem viscousForm2D_nonneg (Ω : Set Vec2) (μ : Measure Vec2) (w : Vec2 → Vec2) :
    0 ≤ viscousForm2D Ω μ w w := by
  rw [viscousForm2D_eq]
  exact integral_nonneg fun x ↦ by
    rw [gradColon2D_eq]; exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg

/-- Symmetry of the discrete viscous stiffness matrix `viscousMatrix Ω μ φ`. -/
theorem isSymm_viscousMatrix {ι_u : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι_u → Vec2 → Vec2) : (viscousMatrix Ω μ φ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [viscousMatrix_apply]; exact viscousForm2D_symm Ω μ _ _

private lemma viscousForm2D_linearComb_left {ι_u : Type*} [Fintype ι_u]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι_u → Vec2 → Vec2} (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    {v : Vec2 → Vec2} (h_int : ∀ j : ι_u, IntegrableOn (fun x ↦ gradColon2D (φ j) v x) Ω μ)
    (u : ι_u → ℝ) :
    viscousForm2D Ω μ (∑ j, u j • φ j) v = ∑ j, u j * viscousForm2D Ω μ (φ j) v := by
  rw [viscousForm2D_eq, setIntegral_congr_fun hΩ fun x hx ↦
      gradColon2D_sum_left Finset.univ u φ v fun j _ ↦ hφ j x hx,
    integral_finsetSum (f := fun j x ↦ u j * gradColon2D (φ j) v x) _
      fun j _ ↦ (h_int j).const_mul (u j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, viscousForm2D_eq]
private lemma viscousForm2D_linearComb_right {ι_u : Type*} [Fintype ι_u]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {w : Vec2 → Vec2} {φ : ι_u → Vec2 → Vec2}
    (hφ : ∀ i : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ i) x)
    (h_int : ∀ i : ι_u, IntegrableOn (fun x ↦ gradColon2D w (φ i) x) Ω μ) (c : ι_u → ℝ) :
    viscousForm2D Ω μ w (∑ i, c i • φ i) = ∑ i, c i * viscousForm2D Ω μ w (φ i) := by
  rw [viscousForm2D_symm, viscousForm2D_linearComb_left hΩ hφ
    (fun i ↦ (h_int i).congr_fun (fun x _ ↦ gradColon2D_symm _ _ x) hΩ) c]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [viscousForm2D_symm]
private lemma viscousForm2D_add_left_sum {ι_u : Type*} [Fintype ι_u]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι_u → Vec2 → Vec2} (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    {u_lift v : Vec2 → Vec2} (hu_lift : ∀ x ∈ Ω, HasCoordPartialsAt2D u_lift x)
    (h_int_v : ∀ j : ι_u, IntegrableOn (fun x ↦ gradColon2D (φ j) v x) Ω μ)
    (h_int_l : IntegrableOn (fun x ↦ gradColon2D u_lift v x) Ω μ) (u : ι_u → ℝ) :
    viscousForm2D Ω μ ((∑ j, u j • φ j) + u_lift) v =
      (∑ j, u j * viscousForm2D Ω μ (φ j) v) + viscousForm2D Ω μ u_lift v := by
  have hsum_int := integrableOn_sum_mul hΩ u h_int_v fun x hx ↦
    gradColon2D_sum_left Finset.univ u φ v fun j _ ↦ hφ j x hx
  rw [viscousForm2D_eq, setIntegral_congr_fun hΩ fun x hx ↦ gradColon2D_add_left
      (hasCoordPartialsAt2D_sum Finset.univ u φ fun j _ ↦ hφ j x hx) (hu_lift x hx),
    integral_add hsum_int h_int_l, ← viscousForm2D_eq, ← viscousForm2D_eq,
    viscousForm2D_linearComb_left hΩ hφ h_int_v u]
private lemma divPressureForm2D_linearComb_left {ι_p : Type*} [Fintype ι_p]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {ψ : ι_p → Vec2 → ℝ} {v : Vec2 → Vec2}
    (h_int : ∀ k : ι_p, IntegrableOn (fun x ↦ ψ k x * div2D v x) Ω μ) (p : ι_p → ℝ) :
    divPressureForm2D Ω μ (∑ k, p k • ψ k) v = ∑ k, p k * divPressureForm2D Ω μ (ψ k) v := by
  rw [divPressureForm2D_eq, setIntegral_congr_fun hΩ
      (g := fun x ↦ ∑ k, p k * (ψ k x * div2D v x)) fun x _ ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring,
    integral_finsetSum (f := fun k x ↦ p k * (ψ k x * div2D v x)) _
      fun k _ ↦ (h_int k).const_mul (p k)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, divPressureForm2D_eq]
private lemma divPressureForm2D_linearComb_right {ι_u : Type*} [Fintype ι_u]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {q : Vec2 → ℝ} {φ : ι_u → Vec2 → Vec2}
    (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    (h_int : ∀ j : ι_u, IntegrableOn (fun x ↦ q x * div2D (φ j) x) Ω μ) (c : ι_u → ℝ) :
    divPressureForm2D Ω μ q (∑ j, c j • φ j) = ∑ j, c j * divPressureForm2D Ω μ q (φ j) := by
  rw [divPressureForm2D_eq, setIntegral_congr_fun hΩ
      (g := fun x ↦ ∑ j, c j * (q x * div2D (φ j) x)) fun x hx ↦ by
        rw [div2D_sum Finset.univ c φ fun j _ ↦ hφ j x hx, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring,
    integral_finsetSum (f := fun j x ↦ c j * (q x * div2D (φ j) x)) _
      fun j _ ↦ (h_int j).const_mul (c j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, divPressureForm2D_eq]
private lemma divPressureForm2D_add_right_sum {ι_u : Type*} [Fintype ι_u]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {q : Vec2 → ℝ} {φ : ι_u → Vec2 → Vec2}
    (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    {u_lift : Vec2 → Vec2} (hu_lift : ∀ x ∈ Ω, HasCoordPartialsAt2D u_lift x)
    (h_int : ∀ j : ι_u, IntegrableOn (fun x ↦ q x * div2D (φ j) x) Ω μ)
    (h_int_l : IntegrableOn (fun x ↦ q x * div2D u_lift x) Ω μ) (u : ι_u → ℝ) :
    divPressureForm2D Ω μ q ((∑ j, u j • φ j) + u_lift) =
      (∑ j, u j * divPressureForm2D Ω μ q (φ j)) + divPressureForm2D Ω μ q u_lift := by
  have hsum_int := integrableOn_sum_mul hΩ u h_int (G := fun x ↦ q x * div2D (∑ j, u j • φ j) x)
    fun x hx ↦ by
      rw [div2D_sum Finset.univ u φ fun j _ ↦ hφ j x hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [divPressureForm2D_eq, setIntegral_congr_fun hΩ fun x hx ↦ by
      rw [div2D_add (hasCoordPartialsAt2D_sum Finset.univ u φ fun j _ ↦ hφ j x hx) (hu_lift x hx),
        mul_add],
    integral_add hsum_int h_int_l, ← divPressureForm2D_eq, ← divPressureForm2D_eq,
    divPressureForm2D_linearComb_right hΩ hφ h_int u]

/-- Quadratic-form identity for `viscousMatrix`:
`c ⬝ᵥ (viscousMatrix Ω μ φ *ᵥ c) = viscousForm2D Ω μ (∑ j, c j • φ j) (∑ i, c i • φ i)`. -/
theorem dotProduct_mulVec_viscousMatrix {ι_u : Type*} [Fintype ι_u]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι_u → Vec2 → Vec2} (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    (h_int : ∀ i j : ι_u, IntegrableOn (fun x ↦ gradColon2D (φ j) (φ i) x) Ω μ) (c : ι_u → ℝ) :
    dotProduct c (viscousMatrix Ω μ φ *ᵥ c) =
      viscousForm2D Ω μ (∑ j, c j • φ j) (∑ i, c i • φ i) := by
  have h_int_sum : ∀ i : ι_u,
      IntegrableOn (fun x ↦ gradColon2D (∑ j, c j • φ j) (φ i) x) Ω μ := fun i ↦
    integrableOn_sum_mul hΩ c (h_int i) fun x hx ↦
      gradColon2D_sum_left Finset.univ c φ (φ i) fun j _ ↦ hφ j x hx
  rw [viscousForm2D_linearComb_right hΩ hφ h_int_sum c]; simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [viscousForm2D_linearComb_left hΩ hφ (h_int i) c]
  congr 1; simp only [Matrix.mulVec, dotProduct, viscousMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Discrete weak Stokes formulation vs. `2×2` saddle-point system**: under domain measurability,
coordinate partial regularity, and integrability of the Galerkin entries, `(discreteVelocityLift u φ
u_lift, discretePressure p ψ)` solves the Galerkin weak Stokes formulation on `(span(φ), span(ψ))`
if and only if `Sum.elim u p` solves `saddle2x2 A B *ᵥ Sum.elim u p = Sum.elim f g`. -/
theorem discreteStokesWeak_iff_saddle2x2_mulVec {ι_u ι_p : Type*} [Fintype ι_u] [Fintype ι_p]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι_u → Vec2 → Vec2} {ψ : ι_p → Vec2 → ℝ} {u_lift : Vec2 → Vec2}
    (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    (hu_lift : ∀ x ∈ Ω, HasCoordPartialsAt2D u_lift x)
    (h_int_visc : ∀ i j : ι_u, IntegrableOn (fun x ↦ gradColon2D (φ j) (φ i) x) Ω μ)
    (h_int_lift : ∀ i : ι_u, IntegrableOn (fun x ↦ gradColon2D u_lift (φ i) x) Ω μ)
    (h_int_div : ∀ (k : ι_p) (j : ι_u), IntegrableOn (fun x ↦ ψ k x * div2D (φ j) x) Ω μ)
    (h_int_div_lift : ∀ k : ι_p, IntegrableOn (fun x ↦ ψ k x * div2D u_lift x) Ω μ)
    (ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ) (u : ι_u → ℝ) (p : ι_p → ℝ) :
    IsContinuousStokesWeak Ω μ (Submodule.span ℝ (Set.range φ))
        (Submodule.span ℝ (Set.range ψ)) u_lift ℓ
        (discreteVelocityLift u φ u_lift) (discretePressure p ψ) ↔
      saddle2x2 (viscousMatrix Ω μ φ) (divMatrix Ω μ ψ φ) *ᵥ Sum.elim u p =
        Sum.elim (stokesMomentumRhs Ω μ φ u_lift ℓ) (stokesDivRhs Ω μ ψ u_lift) := by
  have hm_u : ∀ i : ι_u, viscousForm2D Ω μ (discreteVelocityLift u φ u_lift) (φ i) =
      (viscousMatrix Ω μ φ *ᵥ u) i + viscousForm2D Ω μ u_lift (φ i) := fun i ↦ by
    rw [discreteVelocityLift_def, viscousForm2D_add_left_sum hΩ hφ hu_lift (h_int_visc i)
      (h_int_lift i) u]
    simp only [Matrix.mulVec, dotProduct, viscousMatrix_apply]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  have hm_p : ∀ i : ι_u, divPressureForm2D Ω μ (discretePressure p ψ) (φ i) =
      -((divMatrix Ω μ ψ φ)ᵀ *ᵥ p) i := fun i ↦ by
    rw [discretePressure_def, divPressureForm2D_linearComb_left hΩ (fun k ↦ h_int_div k i) p]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, divMatrix_apply, neg_mul,
      Finset.sum_neg_distrib, neg_neg]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hd_u : ∀ k : ι_p, divPressureForm2D Ω μ (ψ k) (discreteVelocityLift u φ u_lift) =
      -((divMatrix Ω μ ψ φ *ᵥ u) k) + stokesDivRhs Ω μ ψ u_lift k := fun k ↦ by
    rw [discreteVelocityLift_def, divPressureForm2D_add_right_sum hΩ hφ hu_lift (h_int_div k)
      (h_int_div_lift k) u]
    simp only [Matrix.mulVec, dotProduct, divMatrix_apply, neg_mul, Finset.sum_neg_distrib,
      neg_neg, stokesDivRhs_apply]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  rw [isContinuousStokesWeak_iff, saddle2x2_mulVec_sumElim]
  have hu_mem : discreteVelocityLift u φ u_lift - u_lift ∈ Submodule.span ℝ (Set.range φ) := by
    rw [discreteVelocityLift_def, add_sub_cancel_right]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hp_mem : discretePressure p ψ ∈ Submodule.span ℝ (Set.range ψ) := by
    rw [discretePressure_def]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  constructor
  · rintro ⟨_, _, hV, hQ⟩; ext (i | k)
    · have hi := hV (φ i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [hm_u i, hm_p i, sub_neg_eq_add] at hi
      simp only [Sum.elim_inl, Pi.add_apply, stokesMomentumRhs_apply]; linarith
    · have hk := hQ (ψ k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [hd_u k] at hk; simp only [Sum.elim_inr]; linarith
  · intro hmat; refine ⟨hu_mem, hp_mem, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
      have h_int_w : ∀ i : ι_u, IntegrableOn
          (fun x ↦ gradColon2D (discreteVelocityLift u φ u_lift) (φ i) x) Ω μ := fun i ↦
        ((integrableOn_sum_mul hΩ u (h_int_visc i) fun _ _ ↦ rfl).add (h_int_lift i)).congr_fun
          (fun x hx ↦ by
            dsimp only [Pi.add_apply]
            rw [discreteVelocityLift_def, gradColon2D_add_left
              (hasCoordPartialsAt2D_sum Finset.univ u φ fun j _ ↦ hφ j x hx) (hu_lift x hx),
              gradColon2D_sum_left Finset.univ u φ (φ i) fun j _ ↦ hφ j x hx]) hΩ
      have h_int_q : ∀ i : ι_u, IntegrableOn
          (fun x ↦ discretePressure p ψ x * div2D (φ i) x) Ω μ := fun i ↦
        integrableOn_sum_mul hΩ p (fun k ↦ h_int_div k i) fun x _ ↦ by
          rw [discretePressure_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [viscousForm2D_linearComb_right hΩ hφ h_int_w c,
        divPressureForm2D_linearComb_right hΩ hφ h_int_q c, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul, ← mul_sub]
      have hi_eq := congrFun hmat (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, stokesMomentumRhs_apply] at hi_eq
      rw [hm_u i, hm_p i, sub_neg_eq_add]; congr 1; linarith
    · obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hq
      have h_int_d : ∀ k : ι_p, IntegrableOn
          (fun x ↦ ψ k x * div2D (discreteVelocityLift u φ u_lift) x) Ω μ := fun k ↦
        ((integrableOn_sum_mul hΩ u (h_int_div k) fun _ _ ↦ rfl).add
          (h_int_div_lift k)).congr_fun (fun x hx ↦ by
            dsimp only [Pi.add_apply]
            rw [discreteVelocityLift_def, div2D_add
              (hasCoordPartialsAt2D_sum Finset.univ u φ fun j _ ↦ hφ j x hx) (hu_lift x hx),
              div2D_sum Finset.univ u φ fun j _ ↦ hφ j x hx, mul_add, Finset.mul_sum]
            exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by ring)) hΩ
      rw [divPressureForm2D_linearComb_left hΩ h_int_d d]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_eq := congrFun hmat (Sum.inr k); simp only [Sum.elim_inr] at hk_eq
      rw [hd_u k, show -((divMatrix Ω μ ψ φ *ᵥ u) k) + stokesDivRhs Ω μ ψ u_lift k = 0 by
        linarith, mul_zero]

/-- Explicit `L²(S, ν)` load specialization of `discreteStokesWeak_iff_saddle2x2_mulVec`,
covering both volume body forces `(S = Ω, ν = μ)` and Neumann boundary tractions
`(S = Γ_N, ν = μ_N)`. -/
theorem discreteStokesWeak_velocityL2_iff_saddle2x2_mulVec {ι_u ι_p : Type*}
    [Fintype ι_u] [Fintype ι_p] {Ω S : Set Vec2} {μ ν : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι_u → Vec2 → Vec2} {ψ : ι_p → Vec2 → ℝ} {u_lift : Vec2 → Vec2} {s : Vec2 → Vec2}
    (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    (hu_lift : ∀ x ∈ Ω, HasCoordPartialsAt2D u_lift x)
    (h_int_visc : ∀ i j : ι_u, IntegrableOn (fun x ↦ gradColon2D (φ j) (φ i) x) Ω μ)
    (h_int_lift : ∀ i : ι_u, IntegrableOn (fun x ↦ gradColon2D u_lift (φ i) x) Ω μ)
    (h_int_div : ∀ (k : ι_p) (j : ι_u), IntegrableOn (fun x ↦ ψ k x * div2D (φ j) x) Ω μ)
    (h_int_div_lift : ∀ k : ι_p, IntegrableOn (fun x ↦ ψ k x * div2D u_lift x) Ω μ)
    (h_int_rhs : ∀ i : ι_u, IntegrableOn (fun x ↦ ⟪s x, φ i x⟫_ℝ) S ν)
    (u : ι_u → ℝ) (p : ι_p → ℝ) :
    (discreteVelocityLift u φ u_lift - u_lift ∈ Submodule.span ℝ (Set.range φ) ∧
        discretePressure p ψ ∈ Submodule.span ℝ (Set.range ψ) ∧
        (∀ v ∈ Submodule.span ℝ (Set.range φ),
          viscousForm2D Ω μ (discreteVelocityLift u φ u_lift) v -
            divPressureForm2D Ω μ (discretePressure p ψ) v = velocityL2Inner2D S ν s v) ∧
        (∀ q ∈ Submodule.span ℝ (Set.range ψ),
          divPressureForm2D Ω μ q (discreteVelocityLift u φ u_lift) = 0)) ↔
      saddle2x2 (viscousMatrix Ω μ φ) (divMatrix Ω μ ψ φ) *ᵥ Sum.elim u p =
        Sum.elim (fun i ↦ velocityL2Inner2D S ν s (φ i) - viscousForm2D Ω μ u_lift (φ i))
          (stokesDivRhs Ω μ ψ u_lift) := by
  obtain ⟨ℓ, hℓ⟩ := exists_linearForm_eq_velocityL2Inner2D S ν s
    (Submodule.span ℝ (Set.range φ)) (integrableOn_inner_span_of_forall S ν s φ h_int_rhs)
  have hiff := discreteStokesWeak_iff_saddle2x2_mulVec hΩ hφ hu_lift h_int_visc h_int_lift
    h_int_div h_int_div_lift ℓ u p
  have hrhs : stokesMomentumRhs Ω μ φ u_lift ℓ =
      fun i ↦ velocityL2Inner2D S ν s (φ i) - viscousForm2D Ω μ u_lift (φ i) := by
    ext i; rw [stokesMomentumRhs_apply, hℓ (φ i) (Submodule.subset_span ⟨i, rfl⟩)]
  rw [← hrhs, ← hiff, isContinuousStokesWeak_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun v hv ↦ by rw [hℓ v hv]

/-- Positive definiteness of `viscousMatrix Ω μ φ` from linear independence of `φ` and strict
positivity of `viscousForm2D` on nonzero elements of `span(φ)`. -/
theorem posDef_viscousMatrix_of_pos {ι_u : Type*} [Finite ι_u]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι_u → Vec2 → Vec2} (hli : LinearIndependent ℝ φ)
    (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    (h_int : ∀ i j : ι_u, IntegrableOn (fun x ↦ gradColon2D (φ j) (φ i) x) Ω μ)
    (hpos : ∀ w ∈ Submodule.span ℝ (Set.range φ), w ≠ 0 → 0 < viscousForm2D Ω μ w w) :
    (viscousMatrix Ω μ φ).PosDef := by
  cases nonempty_fintype ι_u
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_viscousMatrix Ω μ φ)) fun c hc ↦ ?_
  rw [star_trivial, dotProduct_mulVec_viscousMatrix hΩ hφ h_int c]
  exact hpos _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    fun hsum ↦ hc (funext fun i ↦ Fintype.linearIndependent_iff.mp hli c hsum i)

/-- Positive definiteness of `viscousMatrix Ω μ φ` from linear independence of `φ` and `L²(Ω, μ)`
Poincaré coercivity `α * ∫_Ω ‖w‖² dμ ≤ viscousForm2D Ω μ w w` on `span(φ)`. -/
theorem posDef_viscousMatrix {ι_u : Type*} [Finite ι_u]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι_u → Vec2 → Vec2} (hli : LinearIndependent ℝ φ)
    (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    (h_int : ∀ i j : ι_u, IntegrableOn (fun x ↦ gradColon2D (φ j) (φ i) x) Ω μ)
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range φ),
      α * (∫ x in Ω, ‖w x‖ ^ 2 ∂μ) ≤ viscousForm2D Ω μ w w)
    (hl2 : ∀ w ∈ Submodule.span ℝ (Set.range φ), w ≠ 0 → 0 < ∫ x in Ω, ‖w x‖ ^ 2 ∂μ) :
    (viscousMatrix Ω μ φ).PosDef :=
  posDef_viscousMatrix_of_pos hΩ hli hφ h_int fun w hw hne ↦
    lt_of_lt_of_le (mul_pos hα (hl2 w hw hne)) (hcoer w hw)

/-- Exact invertibility criterion for `saddle2x2 A B` when `A` is symmetric positive definite:
`saddle2x2 A B` is invertible if and only if `B` has full row rank. -/
theorem isUnit_saddle2x2_iff {ι_u ι_p : Type*} [Fintype ι_u] [Fintype ι_p]
    [DecidableEq ι_u] [DecidableEq ι_p] {A : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hA : A.PosDef) : IsUnit (saddle2x2 A B) ↔ B.HasFullRowRank := by
  rw [saddle2x2_def]; exact Matrix.isUnit_stabilizedSaddleMatrix_zero_iff hA

/-- Nonsingularity of `saddle2x2 A B` when `A` is positive definite and `B` has full row rank. -/
theorem isUnit_saddle2x2 {ι_u ι_p : Type*} [Fintype ι_u] [Fintype ι_p]
    [DecidableEq ι_u] [DecidableEq ι_p] {A : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) : IsUnit (saddle2x2 A B) :=
  (isUnit_saddle2x2_iff hA).mpr hB

/-- Unique solvability of the `2×2` discrete Stokes saddle-point system when `A` is positive
definite and `B` has full row rank. -/
theorem existsUnique_saddle2x2_mulVec {ι_u ι_p : Type*} [Fintype ι_u] [Fintype ι_p]
    {A : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (f : ι_u → ℝ) (g : ι_p → ℝ) :
    ∃! x : ι_u ⊕ ι_p → ℝ, saddle2x2 A B *ᵥ x = Sum.elim f g := by
  classical
  rw [saddle2x2_def]
  exact Matrix.existsUnique_stabilizedSaddleMatrix_mulVec_of_posDef hA Matrix.PosSemidef.zero
    (fun q hBq _ ↦ hB.transpose_mulVec_eq_zero_iff.mp hBq) f g

/-- Unique solvability of the Galerkin discrete Stokes weak problem when `viscousMatrix Ω μ φ`
is positive definite and `divMatrix Ω μ ψ φ` has full row rank. -/
theorem existsUnique_discreteStokesWeak {ι_u ι_p : Type*} [Fintype ι_u] [Finite ι_p]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι_u → Vec2 → Vec2} {ψ : ι_p → Vec2 → ℝ} (u_lift : Vec2 → Vec2)
    (hφ : ∀ j : ι_u, ∀ x ∈ Ω, HasCoordPartialsAt2D (φ j) x)
    (hu_lift : ∀ x ∈ Ω, HasCoordPartialsAt2D u_lift x)
    (h_int_visc : ∀ i j : ι_u, IntegrableOn (fun x ↦ gradColon2D (φ j) (φ i) x) Ω μ)
    (h_int_lift : ∀ i : ι_u, IntegrableOn (fun x ↦ gradColon2D u_lift (φ i) x) Ω μ)
    (h_int_div : ∀ (k : ι_p) (j : ι_u), IntegrableOn (fun x ↦ ψ k x * div2D (φ j) x) Ω μ)
    (h_int_div_lift : ∀ k : ι_p, IntegrableOn (fun x ↦ ψ k x * div2D u_lift x) Ω μ)
    (hA : (viscousMatrix Ω μ φ).PosDef) (hB : (divMatrix Ω μ ψ φ).HasFullRowRank)
    (ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ) :
    ∃! up : (Vec2 → Vec2) × (Vec2 → ℝ),
      IsContinuousStokesWeak Ω μ (Submodule.span ℝ (Set.range φ))
        (Submodule.span ℝ (Set.range ψ)) u_lift ℓ up.1 up.2 := by
  cases nonempty_fintype ι_p
  obtain ⟨x, hx, hx_uniq⟩ := existsUnique_saddle2x2_mulVec hA hB
    (stokesMomentumRhs Ω μ φ u_lift ℓ) (stokesDivRhs Ω μ ψ u_lift)
  let u₀ : ι_u → ℝ := fun i ↦ x (Sum.inl i); let p₀ : ι_p → ℝ := fun k ↦ x (Sum.inr k)
  refine ⟨(discreteVelocityLift u₀ φ u_lift, discretePressure p₀ ψ), ?_, ?_⟩
  · refine (discreteStokesWeak_iff_saddle2x2_mulVec hΩ hφ hu_lift h_int_visc h_int_lift
      h_int_div h_int_div_lift ℓ u₀ p₀).mpr ?_
    rwa [show Sum.elim u₀ p₀ = x from by ext (i | k) <;> rfl]
  · rintro ⟨u_h, p_h⟩ hweak
    obtain ⟨hu_mem, hp_mem, _, _⟩ := (isContinuousStokesWeak_iff _ _ _ _ _ _ _ _).mp hweak
    obtain ⟨u', hu'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu_mem
    obtain ⟨p', hp'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp_mem
    have hu_eq : u_h = discreteVelocityLift u' φ u_lift := by
      rw [discreteVelocityLift_def, hu', sub_add_cancel]
    have hp_eq : p_h = discretePressure p' ψ := by rw [discretePressure_def, hp']
    have hvec := hx_uniq (Sum.elim u' p') ((discreteStokesWeak_iff_saddle2x2_mulVec hΩ hφ hu_lift
      h_int_visc h_int_lift h_int_div h_int_div_lift ℓ u' p').mp (hu_eq ▸ hp_eq ▸ hweak))
    exact Prod.ext
      (hu_eq.trans (congrArg (fun c ↦ discreteVelocityLift c φ u_lift)
        (by ext i; simpa [u₀] using congrFun hvec (Sum.inl i))))
      (hp_eq.trans (congrArg (fun d ↦ discretePressure d ψ)
        (by ext k; simpa [p₀] using congrFun hvec (Sum.inr k))))

end SaddlePoint2x2

/-! ### 3. Componentwise Scalar-Basis Splitting & 3×3 Saddle-Point System -/

section SaddlePoint3x3

/-- Componentwise splitting of a scalar finite element basis `{φ_j}` into a `2n`-element planar
velocity basis `{(φ_j, 0)ᵀ, (0, φ_j)ᵀ}`. -/
def velBasisSplit {ι : Type*} (φ : ι → Vec2 → ℝ) : ι ⊕ ι → Vec2 → Vec2
  | Sum.inl i => fun x ↦ vec2 (φ i x) 0
  | Sum.inr i => fun x ↦ vec2 0 (φ i x)
@[simp, grind =] theorem velBasisSplit_inl {ι : Type*} (φ : ι → Vec2 → ℝ) (i : ι) (x : Vec2) :
    velBasisSplit φ (Sum.inl i) x = vec2 (φ i x) 0 := rfl
@[simp, grind =] theorem velBasisSplit_inr {ι : Type*} (φ : ι → Vec2 → ℝ) (i : ι) (x : Vec2) :
    velBasisSplit φ (Sum.inr i) x = vec2 0 (φ i x) := rfl

/-- Componentwise splitting preserves linear independence of a scalar basis family. -/
theorem linearIndependent_velBasisSplit {ι : Type*} {φ : ι → Vec2 → ℝ}
    (hli : LinearIndependent ℝ φ) : LinearIndependent ℝ (velBasisSplit φ) := by
  classical
  rw [linearIndependent_iff'] at hli ⊢; intro s g hg k hk
  have h0 : ∑ i ∈ Finset.preimage s Sum.inl Sum.inl_injective.injOn, g (Sum.inl i) • φ i = 0 := by
    ext x; have hx := congrArg (fun u : Vec2 → Vec2 ↦ (u x) 0) hg
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, PiLp.zero_apply] at hx
    have hpre := Finset.sum_preimage Sum.inl s Sum.inl_injective.injOn
      (fun j ↦ g j * (velBasisSplit φ j x) 0)
      (fun j _ hj ↦ by rcases j with i | i <;> [exact absurd ⟨i, rfl⟩ hj; simp])
    simp only [velBasisSplit_inl, vec2_zero] at hpre
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hpre] using hx
  have h1 : ∑ i ∈ Finset.preimage s Sum.inr Sum.inr_injective.injOn, g (Sum.inr i) • φ i = 0 := by
    ext x; have hx := congrArg (fun u : Vec2 → Vec2 ↦ (u x) 1) hg
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, PiLp.zero_apply] at hx
    have hpre := Finset.sum_preimage Sum.inr s Sum.inr_injective.injOn
      (fun j ↦ g j * (velBasisSplit φ j x) 1)
      (fun j _ hj ↦ by rcases j with i | i <;> [simp; exact absurd ⟨i, rfl⟩ hj])
    simp only [velBasisSplit_inr, vec2_one] at hpre
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hpre] using hx
  rcases k with i | i <;> [exact hli _ _ h0 i (Finset.mem_preimage.mpr hk);
    exact hli _ _ h1 i (Finset.mem_preimage.mpr hk)]

/-- Coordinate-partial regularity of `velBasisSplit φ` reduces to scalar partial regularity of
`φ`. -/
theorem hasCoordPartialsAt2D_velBasisSplit {ι : Type*} {φ : ι → Vec2 → ℝ} {x : Vec2}
    (hφ : ∀ i : ι, HasScalarPartialsAt2D (φ i) x) (j : ι ⊕ ι) :
    HasCoordPartialsAt2D (velBasisSplit φ j) x := by
  rw [hasCoordPartialsAt2D_iff]; rcases j with i | i
  · exact ⟨hφ i, hasScalarPartialsAt2D_zero x⟩
  · exact ⟨hasScalarPartialsAt2D_zero x, hφ i⟩

/-- Componentwise expansion of
`discreteVelocityLift (Sum.elim u_x u_y) (velBasisSplit φ) u_lift`. -/
theorem discreteVelocityLift_velBasisSplit {ι : Type*} [Fintype ι] (u_x u_y : ι → ℝ)
    (φ : ι → Vec2 → ℝ) (u_lift : Vec2 → Vec2) (x : Vec2) :
    discreteVelocityLift (Sum.elim u_x u_y) (velBasisSplit φ) u_lift x =
      vec2 (∑ i, u_x i * φ i x) (∑ j, u_y j * φ j x) + u_lift x := by
  rw [discreteVelocityLift_apply, Fintype.sum_sum_type]
  ext k; fin_cases k <;> simp [Finset.sum_apply]

/-- Scalar Laplacian stiffness matrix `A_{ij} = ∫_Ω ∇φ_j · ∇φ_i dμ`. -/
noncomputable def scalarLaplacianMatrix {ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι → Vec2 → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ ∂μ
theorem scalarLaplacianMatrix_def {ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι → Vec2 → ℝ) : scalarLaplacianMatrix Ω μ φ =
      Matrix.of fun i j ↦ ∫ x in Ω, ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ ∂μ := rfl
@[simp, grind =] theorem scalarLaplacianMatrix_apply {ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι → Vec2 → ℝ) (i j : ι) :
    scalarLaplacianMatrix Ω μ φ i j = ∫ x in Ω, ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ ∂μ := rfl

/-- Weak `x`-derivative coupling matrix `(B_x)_{ki} = -∫_Ω ψ_k ∂_x φ_i dμ`. -/
noncomputable def scalarDivXMatrix {ι_p ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι → Vec2 → ℝ) : Matrix ι_p ι ℝ :=
  Matrix.of fun k i ↦ -∫ x in Ω, ψ k x * partialX (φ i) x ∂μ
theorem scalarDivXMatrix_def {ι_p ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι → Vec2 → ℝ) : scalarDivXMatrix Ω μ ψ φ =
      Matrix.of fun k i ↦ -∫ x in Ω, ψ k x * partialX (φ i) x ∂μ := rfl
@[simp, grind =] theorem scalarDivXMatrix_apply {ι_p ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι → Vec2 → ℝ) (k : ι_p) (i : ι) :
    scalarDivXMatrix Ω μ ψ φ k i = -∫ x in Ω, ψ k x * partialX (φ i) x ∂μ := rfl

/-- Weak `y`-derivative coupling matrix `(B_y)_{kj} = -∫_Ω ψ_k ∂_y φ_j dμ`. -/
noncomputable def scalarDivYMatrix {ι_p ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι → Vec2 → ℝ) : Matrix ι_p ι ℝ :=
  Matrix.of fun k j ↦ -∫ x in Ω, ψ k x * partialY (φ j) x ∂μ
theorem scalarDivYMatrix_def {ι_p ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι → Vec2 → ℝ) : scalarDivYMatrix Ω μ ψ φ =
      Matrix.of fun k j ↦ -∫ x in Ω, ψ k x * partialY (φ j) x ∂μ := rfl
@[simp, grind =] theorem scalarDivYMatrix_apply {ι_p ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι → Vec2 → ℝ) (k : ι_p) (j : ι) :
    scalarDivYMatrix Ω μ ψ φ k j = -∫ x in Ω, ψ k x * partialY (φ j) x ∂μ := rfl

/-- Block `3×3` discrete Stokes saddle-point matrix
`[[A, 0, B_xᵀ], [0, A, B_yᵀ], [B_x, B_y, 0]]`. -/
def saddle3x3 {ι ι_p R : Type*} [Zero R]
    (A : Matrix ι ι R) (B_x B_y : Matrix ι_p ι R) : Matrix ((ι ⊕ ι) ⊕ ι_p) ((ι ⊕ ι) ⊕ ι_p) R :=
  fromBlocks3 A 0 B_xᵀ 0 A B_yᵀ B_x B_y 0
theorem saddle3x3_def {ι ι_p R : Type*} [Zero R]
    (A : Matrix ι ι R) (B_x B_y : Matrix ι_p ι R) :
    saddle3x3 A B_x B_y = fromBlocks3 A 0 B_xᵀ 0 A B_yᵀ B_x B_y 0 := rfl

/-- Componentwise splitting turns `viscousMatrix Ω μ (velBasisSplit φ)` into the block-diagonal
matrix `fromBlocks A_s 0 0 A_s` with `A_s = scalarLaplacianMatrix Ω μ φ`. -/
theorem viscousMatrix_velBasisSplit_eq_fromBlocks {ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι → Vec2 → ℝ) :
    viscousMatrix Ω μ (velBasisSplit φ) =
      fromBlocks (scalarLaplacianMatrix Ω μ φ) 0 0 (scalarLaplacianMatrix Ω μ φ) := by
  ext (i | i) (j | j) <;>
    simp [viscousMatrix_apply, viscousForm2D_eq, gradColon2D_eq, grad2D_const_zero]

/-- Componentwise splitting turns `divMatrix Ω μ ψ (velBasisSplit φ)` into the horizontal
concatenation `fromCols (scalarDivXMatrix Ω μ ψ φ) (scalarDivYMatrix Ω μ ψ φ)`. -/
theorem divMatrix_velBasisSplit_eq_fromCols {ι_p ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (ψ : ι_p → Vec2 → ℝ) (φ : ι → Vec2 → ℝ) :
    divMatrix Ω μ ψ (velBasisSplit φ) =
      fromCols (scalarDivXMatrix Ω μ ψ φ) (scalarDivYMatrix Ω μ ψ φ) := by
  ext k (i | j) <;> simp [divMatrix_apply, divPressureForm2D_eq, div2D_eq]

/-- Block re-indexing identity relating the `2×2` and `3×3` Stokes saddle-point matrices. -/
theorem saddle2x2_fromBlocks_fromCols_eq_saddle3x3 {ι ι_p R : Type*} [NegZeroClass R]
    (A : Matrix ι ι R) (B_x B_y : Matrix ι_p ι R) :
    saddle2x2 (fromBlocks A 0 0 A) (fromCols B_x B_y) = saddle3x3 A B_x B_y := by
  rw [saddle2x2_eq_fromBlocks, saddle3x3_def, Matrix.fromBlocks3_def, Matrix.transpose_fromCols]

/-- Block matrix-vector product for `saddle3x3`. -/
theorem saddle3x3_mulVec_vec3 {ι ι_p R : Type*} [Fintype ι] [Fintype ι_p] [Ring R]
    (A : Matrix ι ι R) (B_x B_y : Matrix ι_p ι R) (u_x u_y : ι → R) (p : ι_p → R) :
    saddle3x3 A B_x B_y *ᵥ vec3 u_x u_y p =
      vec3 (A *ᵥ u_x + B_xᵀ *ᵥ p) (A *ᵥ u_y + B_yᵀ *ᵥ p) (B_x *ᵥ u_x + B_y *ᵥ u_y) := by
  simp [saddle3x3_def, Matrix.fromBlocks3_mulVec_vec3]

/-- Equivalence between `2×2` block-split and `3×3` saddle-point linear systems. -/
theorem saddle2x2_mulVec_iff_saddle3x3_mulVec {ι ι_p R : Type*} [Fintype ι] [Fintype ι_p]
    [Ring R] (A : Matrix ι ι R) (B_x B_y : Matrix ι_p ι R)
    (u_x u_y f_x f_y : ι → R) (p g : ι_p → R) :
    saddle2x2 (fromBlocks A 0 0 A) (fromCols B_x B_y) *ᵥ Sum.elim (Sum.elim u_x u_y) p =
        Sum.elim (Sum.elim f_x f_y) g ↔
      saddle3x3 A B_x B_y *ᵥ vec3 u_x u_y p = vec3 f_x f_y g := by
  simp only [saddle2x2_fromBlocks_fromCols_eq_saddle3x3, Matrix.vec3_def]

/-- End-to-end equivalence between the componentwise split discrete weak Stokes formulation and
the `3×3` block saddle-point linear system. -/
theorem discreteStokesWeak_velBasisSplit_iff_saddle3x3_mulVec {ι ι_p : Type*}
    [Fintype ι] [Fintype ι_p] {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι → Vec2 → ℝ} {ψ : ι_p → Vec2 → ℝ} {u_lift : Vec2 → Vec2}
    (hφ : ∀ i : ι, ∀ x ∈ Ω, HasScalarPartialsAt2D (φ i) x)
    (hu_lift : ∀ x ∈ Ω, HasCoordPartialsAt2D u_lift x)
    (h_int_grad : ∀ i j : ι, IntegrableOn (fun x ↦ ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ) Ω μ)
    (h_int_lift_x : ∀ i : ι,
      IntegrableOn (fun x ↦ gradColon2D u_lift (fun y ↦ vec2 (φ i y) 0) x) Ω μ)
    (h_int_lift_y : ∀ i : ι,
      IntegrableOn (fun x ↦ gradColon2D u_lift (fun y ↦ vec2 0 (φ i y)) x) Ω μ)
    (h_int_div_x : ∀ (k : ι_p) (i : ι), IntegrableOn (fun x ↦ ψ k x * partialX (φ i) x) Ω μ)
    (h_int_div_y : ∀ (k : ι_p) (j : ι), IntegrableOn (fun x ↦ ψ k x * partialY (φ j) x) Ω μ)
    (h_int_div_lift : ∀ k : ι_p, IntegrableOn (fun x ↦ ψ k x * div2D u_lift x) Ω μ)
    (ℓ : (Vec2 → Vec2) →ₗ[ℝ] ℝ) (u_x u_y : ι → ℝ) (p : ι_p → ℝ) :
    IsContinuousStokesWeak Ω μ (Submodule.span ℝ (Set.range (velBasisSplit φ)))
        (Submodule.span ℝ (Set.range ψ)) u_lift ℓ
        (discreteVelocityLift (Sum.elim u_x u_y) (velBasisSplit φ) u_lift)
        (discretePressure p ψ) ↔
      saddle3x3 (scalarLaplacianMatrix Ω μ φ) (scalarDivXMatrix Ω μ ψ φ)
          (scalarDivYMatrix Ω μ ψ φ) *ᵥ vec3 u_x u_y p =
        vec3 (fun i ↦ ℓ (velBasisSplit φ (Sum.inl i)) -
            viscousForm2D Ω μ u_lift (velBasisSplit φ (Sum.inl i)))
          (fun j ↦ ℓ (velBasisSplit φ (Sum.inr j)) -
            viscousForm2D Ω μ u_lift (velBasisSplit φ (Sum.inr j)))
          (stokesDivRhs Ω μ ψ u_lift) := by
  have hφ_vec : ∀ j : ι ⊕ ι, ∀ x ∈ Ω, HasCoordPartialsAt2D (velBasisSplit φ j) x :=
    fun j x hx ↦ hasCoordPartialsAt2D_velBasisSplit (fun i ↦ hφ i x hx) j
  have h_int_visc : ∀ i j : ι ⊕ ι,
      IntegrableOn (fun x ↦ gradColon2D (velBasisSplit φ j) (velBasisSplit φ i) x) Ω μ := by
    rintro (i | i) (j | j)
    · simpa [gradColon2D_eq, grad2D_const_zero] using h_int_grad i j
    · simp [gradColon2D_eq, grad2D_const_zero]
    · simp [gradColon2D_eq, grad2D_const_zero]
    · simpa [gradColon2D_eq, grad2D_const_zero] using h_int_grad i j
  have h_int_lift : ∀ j : ι ⊕ ι,
      IntegrableOn (fun x ↦ gradColon2D u_lift (velBasisSplit φ j) x) Ω μ :=
    fun j ↦ by rcases j with i | i <;> [exact h_int_lift_x i; exact h_int_lift_y i]
  have h_int_div : ∀ (k : ι_p) (j : ι ⊕ ι),
      IntegrableOn (fun x ↦ ψ k x * div2D (velBasisSplit φ j) x) Ω μ := fun k j ↦ by
    rcases j with i | j <;>
      simp [div2D_eq, partialX_const, partialY_const, h_int_div_x, h_int_div_y]
  have hrhs : stokesMomentumRhs Ω μ (velBasisSplit φ) u_lift ℓ =
      Sum.elim (fun i ↦ ℓ (velBasisSplit φ (Sum.inl i)) -
          viscousForm2D Ω μ u_lift (velBasisSplit φ (Sum.inl i)))
        (fun j ↦ ℓ (velBasisSplit φ (Sum.inr j)) -
          viscousForm2D Ω μ u_lift (velBasisSplit φ (Sum.inr j))) := by ext (i | j) <;> rfl
  rw [discreteStokesWeak_iff_saddle2x2_mulVec hΩ hφ_vec hu_lift h_int_visc h_int_lift
    h_int_div h_int_div_lift ℓ (Sum.elim u_x u_y) p,
    viscousMatrix_velBasisSplit_eq_fromBlocks, divMatrix_velBasisSplit_eq_fromCols, hrhs,
    saddle2x2_mulVec_iff_saddle3x3_mulVec]

/-- Symmetry of `scalarLaplacianMatrix Ω μ φ`. -/
theorem isSymm_scalarLaplacianMatrix {ι : Type*} (Ω : Set Vec2) (μ : Measure Vec2)
    (φ : ι → Vec2 → ℝ) : (scalarLaplacianMatrix Ω μ φ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [scalarLaplacianMatrix_apply]; congr 1; ext x; exact real_inner_comm _ _

/-- Quadratic-form Dirichlet energy identity for `scalarLaplacianMatrix Ω μ φ`:
`c ⬝ᵥ (scalarLaplacianMatrix Ω μ φ *ᵥ c) = ∫_Ω ‖∇ (∑ i, c i • φ i)‖² dμ`. -/
theorem dotProduct_mulVec_scalarLaplacianMatrix {ι : Type*} [Fintype ι]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι → Vec2 → ℝ} (hφ : ∀ i : ι, ∀ x ∈ Ω, HasScalarPartialsAt2D (φ i) x)
    (h_int : ∀ i j : ι, IntegrableOn (fun x ↦ ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ) Ω μ)
    (c : ι → ℝ) :
    dotProduct c (scalarLaplacianMatrix Ω μ φ *ᵥ c) =
      ∫ x in Ω, ‖grad2D (fun y ↦ ∑ i, c i * φ i y) x‖ ^ 2 ∂μ := by
  have hpt : ∀ x ∈ Ω, ‖grad2D (fun y ↦ ∑ i, c i * φ i y) x‖ ^ 2 =
      ∑ i, ∑ j, (c i * c j) * ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ := fun x hx ↦ by
    rw [← real_inner_self_eq_norm_sq, grad2D_sum Finset.univ c φ fun i _ ↦ hφ i x hx, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; simp_rw [real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [real_inner_comm]; ring
  rw [setIntegral_congr_fun hΩ hpt,
    integral_finsetSum (f := fun i x ↦ ∑ j, (c i * c j) * ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ)
      _ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ (h_int i j).const_mul (c i * c j)]
  simp only [dotProduct, Matrix.mulVec, scalarLaplacianMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum (f := fun j x ↦ (c i * c j) * ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ) _
    fun j _ ↦ (h_int i j).const_mul (c i * c j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_const_mul]; ring

/-- Positive definiteness of `scalarLaplacianMatrix Ω μ φ` from linear independence of `φ` and
strict positivity of `∫_Ω ‖∇w‖² dμ` on nonzero elements of `span(φ)`. -/
theorem posDef_scalarLaplacianMatrix_of_pos {ι : Type*} [Finite ι]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι → Vec2 → ℝ} (hli : LinearIndependent ℝ φ)
    (hφ : ∀ i : ι, ∀ x ∈ Ω, HasScalarPartialsAt2D (φ i) x)
    (h_int : ∀ i j : ι, IntegrableOn (fun x ↦ ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ) Ω μ)
    (hpos : ∀ w ∈ Submodule.span ℝ (Set.range φ), w ≠ 0 →
      0 < ∫ x in Ω, ‖grad2D w x‖ ^ 2 ∂μ) :
    (scalarLaplacianMatrix Ω μ φ).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_scalarLaplacianMatrix Ω μ φ)) fun c hc ↦ ?_
  rw [star_trivial, dotProduct_mulVec_scalarLaplacianMatrix hΩ hφ h_int c]
  have hmem : (fun y ↦ ∑ i, c i * φ i y) ∈ Submodule.span ℝ (Set.range φ) := by
    rw [show (fun y ↦ ∑ i, c i * φ i y) = ∑ i, c i • φ i from by ext y; simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact hpos _ hmem fun h0 ↦ hc <| funext fun i ↦ Fintype.linearIndependent_iff.mp hli c
    (by ext y; simpa [Finset.sum_apply] using congrFun h0 y) i

/-- Positive definiteness of `scalarLaplacianMatrix Ω μ φ` from linear independence of `φ` and
`L²(Ω, μ)` Poincaré coercivity `α * ∫_Ω w² dμ ≤ ∫_Ω ‖∇w‖² dμ` on `span(φ)`. -/
theorem posDef_scalarLaplacianMatrix {ι : Type*} [Finite ι]
    {Ω : Set Vec2} {μ : Measure Vec2} (hΩ : MeasurableSet Ω)
    {φ : ι → Vec2 → ℝ} (hli : LinearIndependent ℝ φ)
    (hφ : ∀ i : ι, ∀ x ∈ Ω, HasScalarPartialsAt2D (φ i) x)
    (h_int : ∀ i j : ι, IntegrableOn (fun x ↦ ⟪grad2D (φ j) x, grad2D (φ i) x⟫_ℝ) Ω μ)
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range φ),
      α * (∫ x in Ω, w x ^ 2 ∂μ) ≤ ∫ x in Ω, ‖grad2D w x‖ ^ 2 ∂μ)
    (hl2 : ∀ w ∈ Submodule.span ℝ (Set.range φ), w ≠ 0 → 0 < ∫ x in Ω, w x ^ 2 ∂μ) :
    (scalarLaplacianMatrix Ω μ φ).PosDef :=
  posDef_scalarLaplacianMatrix_of_pos hΩ hli hφ h_int fun w hw hne ↦
    lt_of_lt_of_le (mul_pos hα (hl2 w hw hne)) (hcoer w hw)

private lemma posDef_fromBlocks_diag_self {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : (fromBlocks A 0 0 A).PosDef := by
  cases nonempty_fintype ι
  have hsym : (fromBlocks A 0 0 A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have hx' : x = Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) := by
    ext (i | i) <;> rfl
  have hdot : Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) ⬝ᵥ
      Sum.elim (A *ᵥ fun i ↦ x (Sum.inl i)) (A *ᵥ fun i ↦ x (Sum.inr i)) =
      (fun i ↦ x (Sum.inl i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inl i)) +
      (fun i ↦ x (Sum.inr i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inr i)) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [star_trivial, hx', Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hdot]
  have h1_nn : 0 ≤ (fun i ↦ x (Sum.inl i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inl i)) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (Sum.inl i))
  have h2_nn : 0 ≤ (fun i ↦ x (Sum.inr i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inr i)) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (Sum.inr i))
  by_cases h1 : (fun i ↦ x (Sum.inl i)) = 0
  · have h2 : (fun i ↦ x (Sum.inr i)) ≠ 0 :=
      fun h2 ↦ hx <| by ext (i | i) <;> [exact congrFun h1 i; exact congrFun h2 i]
    linarith [show 0 < (fun i ↦ x (Sum.inr i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inr i)) by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos h2]
  · linarith [show 0 < (fun i ↦ x (Sum.inl i)) ⬝ᵥ (A *ᵥ fun i ↦ x (Sum.inl i)) by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos h1]

/-- Exact invertibility criterion for `saddle3x3 A B_x B_y` when `A` is positive definite:
`saddle3x3 A B_x B_y` is invertible if and only if `fromCols B_x B_y` has full row rank. -/
theorem isUnit_saddle3x3_iff {ι ι_p : Type*} [Fintype ι] [Fintype ι_p]
    [DecidableEq ι] [DecidableEq ι_p] {A : Matrix ι ι ℝ} {B_x B_y : Matrix ι_p ι ℝ}
    (hA : A.PosDef) : IsUnit (saddle3x3 A B_x B_y) ↔ (fromCols B_x B_y).HasFullRowRank := by
  rw [← saddle2x2_fromBlocks_fromCols_eq_saddle3x3]
  exact isUnit_saddle2x2_iff (posDef_fromBlocks_diag_self hA)

/-- Nonsingularity of `saddle3x3 A B_x B_y` when `A` is positive definite and `fromCols B_x B_y`
has full row rank. -/
theorem isUnit_saddle3x3 {ι ι_p : Type*} [Fintype ι] [Fintype ι_p]
    [DecidableEq ι] [DecidableEq ι_p] {A : Matrix ι ι ℝ} {B_x B_y : Matrix ι_p ι ℝ}
    (hA : A.PosDef) (hB : (fromCols B_x B_y).HasFullRowRank) : IsUnit (saddle3x3 A B_x B_y) :=
  (isUnit_saddle3x3_iff hA).mpr hB

/-- Unique solvability of the `3×3` discrete Stokes saddle-point system when `A` is positive
definite and `fromCols B_x B_y` has full row rank. -/
theorem existsUnique_saddle3x3_mulVec {ι ι_p : Type*} [Fintype ι] [Fintype ι_p]
    {A : Matrix ι ι ℝ} {B_x B_y : Matrix ι_p ι ℝ}
    (hA : A.PosDef) (hB : (fromCols B_x B_y).HasFullRowRank) (f_x f_y : ι → ℝ) (g : ι_p → ℝ) :
    ∃! x : (ι ⊕ ι) ⊕ ι_p → ℝ, saddle3x3 A B_x B_y *ᵥ x = vec3 f_x f_y g := by
  classical
  rw [← saddle2x2_fromBlocks_fromCols_eq_saddle3x3, Matrix.vec3_def]
  exact existsUnique_saddle2x2_mulVec (posDef_fromBlocks_diag_self hA) hB (Sum.elim f_x f_y) g

end SaddlePoint3x3

end Papers.arxiv_2409_02652

end
