module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Boolakee, Martin Geier, Laura De
   Lorenzis, "Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet
   boundary conditions", arXiv:2408.01081, https://arxiv.org/abs/2408.01081, DOI:
   https://doi.org/10.1016/j.cma.2024.117469. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01081.AsymptoticConsistency

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor

/-!
# Second-Order Consistent Dirichlet Boundary Formulation and End-to-End Consistency

standard Lean axioms formalization of Section 4.3 (`\label{sec:bc_dirichlet}`),
Proposition 2 (`\label{prop:consistency_dbc}`), pure anti-bounce-back and pure bounce-back
expansions (`\label{eq:abb0}`–`\label{eq:bb1}`), `O(Δt²)` boundary Taylor truncation, and
end-to-end periodic and rectangular Dirichlet consistency consequences of Proposition 1
(`\label{prop:consistency_interior}`) from Oliver Boolakee, Martin Geier, and Laura De Lorenzis,
*Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet boundary conditions*
(`arXiv:2408.01081`).

## Main declarations

- Post-collision orders (`Elastodynamics`): `fStarOrder0`, `fStarOrder0_def`, `fStarOrder0_apply`,
  `fStarOrder1`, `fStarOrder1_def`, `fStarOrder1_apply`, `fStarOrder0_eq_equilPop`,
  `fStarOrder1_eq_equilPop_add`, `elastoCollision_two_asympExpand2`.
- Boundary residual and `O(Δt²)` bound: `bcStepResidual`, `bcStepResidual_def`,
  `bcStepResidual_apply`, `bcOrder0Residual`, `bcOrder0Residual_def`, `bcOrder0Residual_apply`,
  `bcOrder1Residual`, `bcOrder1Residual_def`, `bcOrder1Residual_apply`,
  `bcStepResidual_deriv0_and_deriv1`, `exists_norm_bcStepResidual_asympExpand2_le`.
- Pure and mixed boundary consistency: `bcOrder0Residual_neg_one`, `bcOrder1Residual_neg_one`,
  `bcOrder0Residual_one`, `bcOrder1Residual_one`, `bcOrder0Residual_bcReflectMat_eq_zero_iff`,
  `bcOrder1Residual_bcReflectMat_half_eq_zero_iff`, `prop_consistency_dbc`.
- End-to-end consistency, non-vacuity, and errata: `periodic_second_order_consistency`,
  `dirichlet_box_second_order_consistency`, `exists_nonzero_boundary_consistency_witness`,
  `errata_abb1_coefficient_counterexample`, `errata_bb1_coefficient_counterexample`,
  `errata_bb0_coefficient_counterexample`.

## Source correspondence

- `main.tex`, Section `\label{sec:bc_dirichlet}`:
  `\label{eq:bc_ansatz}`–`\label{eq:bc_q}`, `\label{eq:abb0}`–`\label{eq:bb1}`,
  Proposition `\label{prop:consistency_dbc}`.
- `main.tex`, Proposition `\label{prop:consistency_interior}`:
  `periodic_second_order_consistency`, `dirichlet_box_second_order_consistency`.

## Formalization notes

- The boundary ansatz `\label{eq:bc_ansatz}` links `(x_b + q Δt c_d, t_b + Δt / 2)` and
  `(x_b + q Δt c_d, t_b - Δt / 2)` around `(x_b, t_b) = (x_b, t + Δt / 2)`. When
  `order0Residual = 0` and `order1Residual = 0` on a neighborhood of `p_b`, the `∂_t` terms cancel
  identically, leaving `(q - 1 / 2) • (c_d · ∇) (f₀^{eq}(d) - D f₀^{eq}(d.opp))`.
- In `periodic_second_order_consistency` and `dirichlet_box_second_order_consistency`, `B` is
  assumed `ContDiffOn ℝ 1 B S_dom` on the open neighborhood `S_dom` of the closed spacetime domain
  so that `asympMacro1 B f₁` is `C¹` on `S_dom` for continuum uniqueness.

### Source discrepancies

- `\label{eq:abb1}` (`main.tex`, `arXiv:2408.01081`, Section
  `\label{sec:bc_dirichlet}`): prints `(1 / 8) (q_{ij} - 1 / 2) (i ∂_x U^{(0)} + j ∂_y U^{(0)})`
  instead of `(c / 2) (q_{ij} - 1 / 2) (i ∂_x U^{(0)} + j ∂_y U^{(0)})`
  (`bcOrder1Residual_neg_one`, `errata_abb1_coefficient_counterexample`).
- `\label{eq:bb0}` (`main.tex`, `arXiv:2408.01081`, Section
  `\label{sec:bc_dirichlet}`): omits `1 / c` on `i Φ_x(U^{(0)}) + j Φ_y(U^{(0)})`
  (`bcOrder0Residual_one`, `errata_bb0_coefficient_counterexample`).
- `\label{eq:bb1}` (`main.tex`, `arXiv:2408.01081`, Section
  `\label{sec:bc_dirichlet}`): omits `1 / c` on `i Φ_x(U^{(1)}) + j Φ_y(U^{(1)})` and includes an
  extraneous `1 / 4` on `(q_{ij} - 1 / 2) (i² Φ_x(∂_x U^{(0)}) + j² Φ_y(∂_y U^{(0)}))`
  (`bcOrder1Residual_one`, `errata_bb1_coefficient_counterexample`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2408_01081.Elastodynamics
open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

local notation "Spacetime" => EuclideanSpace ℝ (Fin 2) × ℝ
local notation "StateVec" => EuclideanSpace ℝ (Fin 5)
local notation "PopField" => (EuclideanSpace ℝ (Fin 2) × ℝ) → VelDir → EuclideanSpace ℝ (Fin 5)

/-! ### 1. Post-Collision Asymptotic Orders at `ω = 2` -/

section PostCollisionOrders
section
variable (cK cMu c : ℝ) (B : Spacetime → StateVec) (f₀ f₁ : PopField) (p : Spacetime) (d : VelDir)
/-- Leading-order (`Δt⁰`) post-collision coefficient `2 f^{(0)eq} - f^{(0)}` at `ω = 2`. -/
def fStarOrder0 : StateVec := (2 : ℝ) • equilPop cK cMu c (asympMacro0 f₀ p) d - f₀ p d
/-- Unfolded definition of `fStarOrder0`. -/
theorem fStarOrder0_def : fStarOrder0 cK cMu c f₀ = fun p d ↦
    (2 : ℝ) • equilPop cK cMu c (asympMacro0 f₀ p) d - f₀ p d := rfl
@[simp, grind =] theorem fStarOrder0_apply : fStarOrder0 cK cMu c f₀ p d =
    (2 : ℝ) • equilPop cK cMu c (asympMacro0 f₀ p) d - f₀ p d := rfl
/-- First-order (`Δt¹`) post-collision coefficient `2 f^{(1)eq} - f^{(1)}` at `ω = 2`. -/
def fStarOrder1 : StateVec := (2 : ℝ) • equilPop cK cMu c (asympMacro1 B f₁ p) d - f₁ p d
/-- Unfolded definition of `fStarOrder1`. -/
theorem fStarOrder1_def : fStarOrder1 cK cMu c B f₁ = fun p d ↦
    (2 : ℝ) • equilPop cK cMu c (asympMacro1 B f₁ p) d - f₁ p d := rfl
@[simp, grind =] theorem fStarOrder1_apply : fStarOrder1 cK cMu c B f₁ p d =
    (2 : ℝ) • equilPop cK cMu c (asympMacro1 B f₁ p) d - f₁ p d := rfl
end

/-- When `order0Residual = 0` at `ω = 2`, `fStarOrder0` equals `equilPop (asympMacro0 f₀ p) d`. -/
theorem fStarOrder0_eq_equilPop (cK cMu c : ℝ) (f₀ : PopField) (p : Spacetime) (d : VelDir)
    (h0 : order0Residual cK cMu c 2 f₀ p d = 0) :
    fStarOrder0 cK cMu c f₀ p d = equilPop cK cMu c (asympMacro0 f₀ p) d := by
  rw [fStarOrder0_apply, (order0Residual_eq_zero_iff cK cMu c two_ne_zero f₀ p d).mp h0,
    two_smul, add_sub_cancel_right]

/-- When `order0Residual = 0` on an open set `S_dom ∋ p` and `order1Residual = 0` at `p` for
`ω = 2`, `fStarOrder1` equals `f₁^{eq} + (1 / 2) • (∂_t + c_d · ∇) f₀^{eq}`. -/
theorem fStarOrder1_eq_equilPop_add (cK cMu c : ℝ) (W : VelDir → ℝ) (B : Spacetime → StateVec)
    (f₀ f₁ : PopField) {S_dom : Set Spacetime} (hS : IsOpen S_dom) {p : Spacetime} (hp : p ∈ S_dom)
    (d : VelDir) (h0 : ∀ q ∈ S_dom, order0Residual cK cMu c 2 f₀ q d = 0)
    (h1 : order1Residual cK cMu c 2 W B f₀ f₁ p d = 0) :
    fStarOrder1 cK cMu c B f₁ p d = equilPop cK cMu c (asympMacro1 B f₁ p) d +
      (1 / 2 : ℝ) • convDeriv c d (fun q ↦ equilPop cK cMu c (asympMacro0 f₀ q) d) p := by
  rw [fStarOrder1_apply, (order1Residual_eq_zero_iff_two cK cMu c W B f₀ f₁ hS hp d h0).mp h1]
  ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Expansion of the `ω = 2` post-collision operator on `asympExpand2 f₀ f₁ f₂ dt p` in powers
of `dt`. -/
theorem elastoCollision_two_asympExpand2 (cK cMu c dt : ℝ) (W : VelDir → ℝ)
    (B : Spacetime → StateVec) (f₀ f₁ f₂ : PopField) (p : Spacetime) (d : VelDir) :
    elastoCollision cK cMu c 2 dt W (asympExpand2 f₀ f₁ f₂ dt p) (B p) d =
      fStarOrder0 cK cMu c f₀ p d + dt • fStarOrder1 cK cMu c B f₁ p d +
        (dt ^ 2) • ((2 : ℝ) • equilPop cK cMu c (asympMacro2 f₂ p) d - f₂ p d) := by
  rw [elastoCollision_two, equilPop_asympExpand2]
  ext k; simp only [asympExpand2_apply, fStarOrder0_apply, fStarOrder1_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
end PostCollisionOrders

/-! ### 2. Boundary Step Residual, Taylor Derivatives, and `O(Δt²)` Truncation Bound -/

section BoundaryResidual

private def velProj (d : VelDir) : (VelDir → StateVec) →L[ℝ] StateVec :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : VelDir ↦ StateVec) d
private def fluxXCLM (cK cMu : ℝ) : StateVec →L[ℝ] StateVec :=
  ((fluxMatX cK cMu).toEuclideanLin).toContinuousLinearMap
private def fluxYCLM (cK cMu : ℝ) : StateVec →L[ℝ] StateVec :=
  ((fluxMatY cK cMu).toEuclideanLin).toContinuousLinearMap
private lemma fluxX_eq_clm (cK cMu : ℝ) (U : StateVec) : fluxX cK cMu U = fluxXCLM cK cMu U := by
  rw [fluxX_eq_toEuclideanLin]; rfl
private lemma fluxY_eq_clm (cK cMu : ℝ) (U : StateVec) : fluxY cK cMu U = fluxYCLM cK cMu U := by
  rw [fluxY_eq_toEuclideanLin]; rfl
private def equilPopCLM (cK cMu c : ℝ) (d : VelDir) : StateVec →L[ℝ] StateVec := (1 / 4 : ℝ) •
  (ContinuousLinearMap.id ℝ _ + (2 / c) • ((d.ix : ℝ) • fluxXCLM cK cMu +
    (d.jy : ℝ) • fluxYCLM cK cMu))
private lemma equilPop_eq_clm (cK cMu c : ℝ) (d : VelDir) (U : StateVec) :
    equilPop cK cMu c U d = equilPopCLM cK cMu c d U := by
  rw [equilPop_def, fluxX_eq_toEuclideanLin, fluxY_eq_toEuclideanLin]; rfl
private lemma partial_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {U : Spacetime → E} {p : Spacetime}
    (hU : DifferentiableAt ℝ U p) (v : Spacetime) :
    fderiv ℝ (fun q ↦ L (U q)) p v = L (fderiv ℝ U p v) := by
  change fderiv ℝ (L ∘ U) p v = L (fderiv ℝ U p v)
  rw [(L.hasFDerivAt.comp p hU.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
private lemma clm_comp_continuousAt {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace F] [AddCommMonoid E] [AddCommMonoid F] [Module ℝ E] [Module ℝ F]
    (L : E →L[ℝ] F) {f : X → E} {x : X} (hf : ContinuousAt f x) :
    ContinuousAt (fun y ↦ L (f y)) x := L.continuous.continuousAt.comp hf
private lemma clm_comp_continuousOn {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace F] [AddCommMonoid E] [AddCommMonoid F] [Module ℝ E] [Module ℝ F]
    (L : E →L[ℝ] F) {f : X → E} {s : Set X} (hf : ContinuousOn f s) :
    ContinuousOn (fun y ↦ L (f y)) s := L.continuous.comp_continuousOn hf
private lemma sum_velDir_continuousAt {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {g : X → VelDir → E} {x : X}
    (hg : ∀ d, ContinuousAt (fun y ↦ g y d) x) : ContinuousAt (fun y ↦ ∑ d, g y d) x := by
  simp_rw [sum_velDir]
  exact (((hg .posX).fun_add (hg .posY)).fun_add (hg .negX)).fun_add (hg .negY)
private lemma sum_velDir_continuousOn {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {g : X → VelDir → E} {s : Set X}
    (hg : ∀ d, ContinuousOn (fun y ↦ g y d) s) : ContinuousOn (fun y ↦ ∑ d, g y d) s := by
  simp_rw [sum_velDir]
  exact (((hg .posX).fun_add (hg .posY)).fun_add (hg .negX)).fun_add (hg .negY)
private lemma sum_velDir_contDiffOn {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {g : X → VelDir → E} {s : Set X}
    (hg : ∀ d, ContDiffOn ℝ n (fun y ↦ g y d) s) : ContDiffOn ℝ n (fun y ↦ ∑ d, g y d) s := by
  simp_rw [sum_velDir]; exact (((hg .posX).add (hg .posY)).add (hg .negX)).add (hg .negY)

section
variable (cK cMu c : ℝ) (D : Matrix (Fin 5) (Fin 5) ℝ) (S : StateVec) (q dt : ℝ) (W : VelDir → ℝ)
  (B : Spacetime → StateVec) (f f₀ f₁ : PopField) (p_b : Spacetime) (d : VelDir)
/-- Single-step discrete boundary residual matching `f(x, t + Δt) - D f^*(x, t) - S(x_b, t_b)`
with `x = x_b + q Δt c_d` and `t_b = t + Δt / 2`. -/
def bcStepResidual : StateVec :=
  f (p_b.1 + (q * dt) • microVel c d, p_b.2 + dt / 2) d - D.toEuclideanLin (elastoCollision cK cMu
    c 2 dt W (f (p_b.1 + (q * dt) • microVel c d, p_b.2 - dt / 2))
    (B (p_b.1 + (q * dt) • microVel c d, p_b.2 - dt / 2)) d.opp) - S
/-- Unfolded definition of `bcStepResidual`. -/
theorem bcStepResidual_def : bcStepResidual cK cMu c D S q dt W B f = fun p_b d ↦
    f (p_b.1 + (q * dt) • microVel c d, p_b.2 + dt / 2) d - D.toEuclideanLin (elastoCollision
      cK cMu c 2 dt W (f (p_b.1 + (q * dt) • microVel c d, p_b.2 - dt / 2))
      (B (p_b.1 + (q * dt) • microVel c d, p_b.2 - dt / 2)) d.opp) - S := rfl
@[simp, grind =] theorem bcStepResidual_apply : bcStepResidual cK cMu c D S q dt W B f p_b d =
    f (p_b.1 + (q * dt) • microVel c d, p_b.2 + dt / 2) d - D.toEuclideanLin (elastoCollision
      cK cMu c 2 dt W (f (p_b.1 + (q * dt) • microVel c d, p_b.2 - dt / 2))
      (B (p_b.1 + (q * dt) • microVel c d, p_b.2 - dt / 2)) d.opp) - S := rfl
/-- Leading-order (`Δt⁰`) boundary residual `f₀^{eq}(d) - D f₀^{eq}(d.opp) - S`. -/
def bcOrder0Residual : StateVec :=
  equilPop cK cMu c (asympMacro0 f₀ p_b) d -
    D.toEuclideanLin (equilPop cK cMu c (asympMacro0 f₀ p_b) d.opp) - S
/-- Unfolded definition of `bcOrder0Residual`. -/
theorem bcOrder0Residual_def : bcOrder0Residual cK cMu c D S f₀ = fun p_b d ↦
    equilPop cK cMu c (asympMacro0 f₀ p_b) d -
      D.toEuclideanLin (equilPop cK cMu c (asympMacro0 f₀ p_b) d.opp) - S := rfl
@[simp, grind =] theorem bcOrder0Residual_apply : bcOrder0Residual cK cMu c D S f₀ p_b d =
    equilPop cK cMu c (asympMacro0 f₀ p_b) d -
      D.toEuclideanLin (equilPop cK cMu c (asympMacro0 f₀ p_b) d.opp) - S := rfl
/-- First-order (`Δt¹`) boundary residual `(f₁^{eq}(d) - D f₁^{eq}(d.opp)) + (q - 1 / 2) •
(c_d · ∇)(f₀^{eq}(d) - D f₀^{eq}(d.opp))` at `p_b`. -/
def bcOrder1Residual : StateVec :=
  (equilPop cK cMu c (asympMacro1 B f₁ p_b) d - D.toEuclideanLin (equilPop cK cMu c
      (asympMacro1 B f₁ p_b) d.opp)) + (q - 1 / 2 : ℝ) • ((c * (d.ix : ℝ)) • partialX
      (fun r ↦ equilPop cK cMu c (asympMacro0 f₀ r) d - D.toEuclideanLin (equilPop cK cMu c
        (asympMacro0 f₀ r) d.opp)) p_b + (c * (d.jy : ℝ)) • partialY (fun r ↦ equilPop cK cMu c
        (asympMacro0 f₀ r) d - D.toEuclideanLin (equilPop cK cMu c (asympMacro0 f₀ r) d.opp)) p_b)
/-- Unfolded definition of `bcOrder1Residual`. -/
theorem bcOrder1Residual_def : bcOrder1Residual cK cMu c D q B f₀ f₁ = fun p_b d ↦
    (equilPop cK cMu c (asympMacro1 B f₁ p_b) d - D.toEuclideanLin (equilPop cK cMu c
        (asympMacro1 B f₁ p_b) d.opp)) + (q - 1 / 2 : ℝ) • ((c * (d.ix : ℝ)) • partialX
        (fun r ↦ equilPop cK cMu c (asympMacro0 f₀ r) d - D.toEuclideanLin (equilPop cK cMu c
          (asympMacro0 f₀ r) d.opp)) p_b + (c * (d.jy : ℝ)) • partialY (fun r ↦ equilPop cK cMu c
          (asympMacro0 f₀ r) d - D.toEuclideanLin (equilPop cK cMu c (asympMacro0 f₀ r) d.opp))
          p_b) := rfl
@[simp, grind =] theorem bcOrder1Residual_apply : bcOrder1Residual cK cMu c D q B f₀ f₁ p_b d =
    (equilPop cK cMu c (asympMacro1 B f₁ p_b) d - D.toEuclideanLin (equilPop cK cMu c
        (asympMacro1 B f₁ p_b) d.opp)) + (q - 1 / 2 : ℝ) • ((c * (d.ix : ℝ)) • partialX
        (fun r ↦ equilPop cK cMu c (asympMacro0 f₀ r) d - D.toEuclideanLin (equilPop cK cMu c
          (asympMacro0 f₀ r) d.opp)) p_b + (c * (d.jy : ℝ)) • partialY (fun r ↦ equilPop cK cMu c
          (asympMacro0 f₀ r) d - D.toEuclideanLin (equilPop cK cMu c (asympMacro0 f₀ r) d.opp))
          p_b) := rfl
end

private def bcShift (p_b : Spacetime) (c q α : ℝ) (d : VelDir) (s : ℝ) : Spacetime :=
  (p_b.1 + (q * s) • microVel c d, p_b.2 + s * α)
private lemma bcShift_cont (p_b : Spacetime) (c q α : ℝ) (d : VelDir) :
    Continuous (bcShift p_b c q α d) :=
  (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)).prodMk
    (continuous_const.add (continuous_id.mul continuous_const))
private lemma bcStepResidual_asympExpand2_rw (cK cMu c : ℝ) (D : Matrix (Fin 5) (Fin 5) ℝ)
    (S : StateVec) (q dt : ℝ) (W : VelDir → ℝ) (B : Spacetime → StateVec) (f₀ f₁ f₂ : PopField)
    (p_b : Spacetime) (d : VelDir) :
    bcStepResidual cK cMu c D S q dt W B (asympExpand2 f₀ f₁ f₂ dt) p_b d =
      ((f₀ (bcShift p_b c q (1 / 2) d dt) d + dt • f₁ (bcShift p_b c q (1 / 2) d dt) d +
          (dt ^ 2) • f₂ (bcShift p_b c q (1 / 2) d dt) d) -
        D.toEuclideanLin (fStarOrder0 cK cMu c f₀ (bcShift p_b c q (-(1 / 2)) d dt) d.opp +
          dt • fStarOrder1 cK cMu c B f₁ (bcShift p_b c q (-(1 / 2)) d dt) d.opp +
          (dt ^ 2) • ((2 : ℝ) • equilPop cK cMu c (asympMacro2 f₂
            (bcShift p_b c q (-(1 / 2)) d dt)) d.opp -
            f₂ (bcShift p_b c q (-(1 / 2)) d dt) d.opp))) - S := by
  have hp : (p_b.1 + (q * dt) • microVel c d, p_b.2 + dt / 2) = bcShift p_b c q (1 / 2) d dt := by
    simp [bcShift, div_eq_mul_inv]
  have hm : (p_b.1 + (q * dt) • microVel c d, p_b.2 - dt / 2) =
      bcShift p_b c q (-(1 / 2)) d dt := by simp [bcShift, sub_eq_add_neg, div_eq_mul_inv]
  rw [bcStepResidual_apply, hp, hm, elastoCollision_two_asympExpand2, asympExpand2_apply]

private lemma B_eqOn_sum_convDeriv (cK cMu c : ℝ) (W : VelDir → ℝ) (B : Spacetime → StateVec)
    (f₀ f₁ : PopField) {S_dom : Set Spacetime}
    (h1 : ∀ r ∈ S_dom, ∀ d', order1Residual cK cMu c 2 W B f₀ f₁ r d' = 0)
    {r : Spacetime} (hr : r ∈ S_dom) : B r = ∑ d', convDeriv c d' (fun q ↦ f₀ q d') r := by
  have hsum : ∑ d', convDeriv c d' (fun q ↦ f₀ q d') r =
      ∑ d', (2 : ℝ) • (equilPop cK cMu c (asympMacro1 B f₁ r) d' - f₁ r d') :=
    Finset.sum_congr rfl fun d' _ ↦ by
      have hres := h1 r hr d'
      rwa [order1Residual_apply, sub_self, zero_mul, zero_smul, add_zero, sub_eq_zero] at hres
  rw [hsum, ← Finset.smul_sum, sum_equilPop_asympMacro1_sub]; ext k; simp
private lemma bcShift_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p_b : Spacetime) (c q α : ℝ) (d : VelDir) {h : Spacetime → E} {S_dom : Set Spacetime}
    (hS : IsOpen S_dom) {n : ℕ} (hh : ContDiffOn ℝ n h S_dom)
    {s : ℝ} (hs : bcShift p_b c q α d s ∈ S_dom) :
    ContDiffAt ℝ n (fun r ↦ h (bcShift p_b c q α d r)) s :=
  (hh.contDiffAt (hS.mem_nhds hs)).comp s ((contDiff_const.add ((contDiff_const.mul
    contDiff_id).smul contDiff_const)).prodMk (contDiff_const.add (contDiff_id.mul
    contDiff_const))).contDiffAt
private lemma bcShift_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p_b : Spacetime) (c q α : ℝ) (d : VelDir) {h : Spacetime → E} {s : ℝ}
    (hh : DifferentiableAt ℝ h (bcShift p_b c q α d s)) :
    HasDerivAt (fun r ↦ h (bcShift p_b c q α d r))
      (fderiv ℝ h (bcShift p_b c q α d s) (q • microVel c d, α)) s :=
  hh.hasFDerivAt.comp_hasDerivAt s (by
    change HasDerivAt (fun r ↦ (p_b.1 + (q * r) • microVel c d, p_b.2 + r * α)) _ s
    simpa using (((hasDerivAt_id s).const_mul q).smul_const (microVel c d) |>.const_add
      p_b.1).prodMk (((hasDerivAt_id s).mul_const α).const_add p_b.2))
private lemma bcShift_deriv_congr {p_b : Spacetime} (c q α : ℝ) (d : VelDir)
    {S_dom : Set Spacetime} (hS : IsOpen S_dom) (hp_b : p_b ∈ S_dom) {f F : Spacetime → StateVec}
    (hF : DifferentiableAt ℝ F p_b) (heq : ∀ r ∈ S_dom, f r = F r) :
    HasDerivAt (fun dt ↦ f (bcShift p_b c q α d dt)) (fderiv ℝ F p_b (q • microVel c d, α)) 0 := by
  have hp0 : bcShift p_b c q α d 0 = p_b := by simp [bcShift]
  have hb := bcShift_hasDerivAt p_b c q α d (s := 0) (hp0 ▸ hF); rw [hp0] at hb
  exact hb.congr_of_eventuallyEq (Filter.eventually_of_mem
    ((bcShift_cont p_b c q α d).continuousAt.preimage_mem_nhds
      (by simpa [hp0] using hS.mem_nhds hp_b)) fun dt hdt ↦ heq _ hdt)
private lemma fderiv_rayVel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c q α : ℝ) (d : VelDir) (h : Spacetime → E) (p : Spacetime) :
    fderiv ℝ h p (q • microVel c d, α) = α • partialT h p +
      (q * c * (d.ix : ℝ)) • partialX h p + (q * c * (d.jy : ℝ)) • partialY h p := by
  have hv : (q • microVel c d, α) =
      α • dirT + (q * c * (d.ix : ℝ)) • dirX + (q * c * (d.jy : ℝ)) • dirY := by
    ext i; · (fin_cases i <;> simp [microVel_apply, dirT_fst, dirX_fst, dirY_fst] <;> ring)
    · simp [dirT_snd, dirX_snd, dirY_snd]
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, partialT_apply, partialX_apply,
    partialY_apply]
private lemma hasDerivAt_zero_smul_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContinuousAt g 0) : HasDerivAt (fun dt : ℝ ↦ dt • g dt) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine hg.continuousWithinAt.tendsto.congr' (EventuallyEq.symm ?_)
  filter_upwards [self_mem_nhdsWithin] with dt hdt
  rw [slope_def_module, sub_zero, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hdt, one_smul]
private lemma bcShift_taylor_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p_b : Spacetime) (c q α : ℝ) (d : VelDir) {h : Spacetime → E} {S_dom : Set Spacetime}
    (hS : IsOpen S_dom) {dt₀ : ℝ} (hdt₀ : 0 < dt₀)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) dt₀, bcShift p_b c q α d s ∈ S_dom) :
    (ContDiffOn ℝ 1 h S_dom → ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) dt₀,
      ‖h (bcShift p_b c q α d dt) - h p_b‖ ≤ C * dt) ∧
    (ContDiffOn ℝ 2 h S_dom → ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) dt₀, ‖h (bcShift p_b c q α d dt) -
        (h p_b + dt • fderiv ℝ h p_b (q • microVel c d, α))‖ ≤ C * dt ^ 2) := by
  have hp0 := hseg 0 ⟨le_rfl, hdt₀.le⟩; have hpb0 : bcShift p_b c q α d 0 = p_b := by simp [bcShift]
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 0)
      (fun s hs ↦ (bcShift_contDiffAt p_b c q α d hS hh (hseg s hs)).contDiffWithinAt)
    exact ⟨max C 0, le_max_right C 0, fun dt hdt ↦ by
      have h1 := hC dt hdt; rw [taylor_within_zero_eval, sub_zero, zero_add, pow_one, hpb0] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hdt.1)⟩
  · have hid1 : iteratedDerivWithin 1 (fun s ↦ h (bcShift p_b c q α d s)) (Set.Icc 0 dt₀) 0 =
        fderiv ℝ h p_b (q • microVel c d, α) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hdt₀)
        ((bcShift_contDiffAt p_b c q α d hS hh hp0).of_le (by norm_num)) ⟨le_rfl, hdt₀.le⟩,
        iteratedDeriv_one]
      have hd0 := (hh.contDiffAt (hS.mem_nhds (hpb0 ▸ hp0))).differentiableAt (by norm_num)
      rw [← hpb0] at hd0; simpa [hpb0] using (bcShift_hasDerivAt p_b c q α d (s := 0) hd0).deriv
    obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1)
      (fun s hs ↦ (bcShift_contDiffAt p_b c q α d hS hh (hseg s hs)).contDiffWithinAt)
    exact ⟨max C 0, le_max_right C 0, fun dt hdt ↦ by
      have h1 := hC dt hdt; rw [taylorWithinEval_succ, taylor_within_zero_eval, hid1, hpb0] at h1
      simp only [sub_zero, Nat.factorial_zero, Nat.cast_zero, zero_add, Nat.cast_one, mul_one,
        inv_one, pow_one, one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg dt))⟩

private lemma bcOrder1Residual_eq_comb (cK cMu c : ℝ) (D : Matrix (Fin 5) (Fin 5) ℝ) (q : ℝ)
    (W : VelDir → ℝ) (B : Spacetime → StateVec) (f₀ f₁ : PopField) {S_dom : Set Spacetime}
    (hS : IsOpen S_dom) {p_b : Spacetime} (hp_b : p_b ∈ S_dom) (d : VelDir)
    (hf₀ : ContDiffOn ℝ 1 f₀ S_dom)
    (h0 : ∀ r ∈ S_dom, ∀ d', order0Residual cK cMu c 2 f₀ r d' = 0)
    (h1 : ∀ r ∈ S_dom, ∀ d', order1Residual cK cMu c 2 W B f₀ f₁ r d' = 0) :
    let F₀ := fun r d' ↦ equilPop cK cMu c (asympMacro0 f₀ r) d'
    (fderiv ℝ (fun r ↦ F₀ r d) p_b (q • microVel c d, 1 / 2) + f₁ p_b d) -
      D.toEuclideanLin (fderiv ℝ (fun r ↦ F₀ r d.opp) p_b (q • microVel c d, -(1 / 2)) +
        fStarOrder1 cK cMu c B f₁ p_b d.opp) = bcOrder1Residual cK cMu c D q B f₀ f₁ p_b d := by
  intro F₀
  have hU₀ : DifferentiableAt ℝ (asympMacro0 f₀) p_b := DifferentiableAt.fun_sum fun d' _ ↦
    (velProj d').differentiableAt.comp p_b ((hf₀.contDiffAt (hS.mem_nhds hp_b)).differentiableAt
      one_ne_zero)
  have hF₀ : ∀ d', DifferentiableAt ℝ (fun r ↦ F₀ r d') p_b := fun d' ↦ by
    simp_rw [F₀, equilPop_eq_clm]; exact (equilPopCLM cK cMu c d').differentiableAt.comp p_b hU₀
  let L := D.toEuclideanLin.toContinuousLinearMap
  have hL : DifferentiableAt ℝ (fun r ↦ L (F₀ r d.opp)) p_b := by
    simpa only [Function.comp_def] using L.differentiableAt.comp p_b (hF₀ d.opp)
  have hpx : partialX (fun r ↦ F₀ r d - D.toEuclideanLin (F₀ r d.opp)) p_b =
      partialX (fun r ↦ F₀ r d) p_b - D.toEuclideanLin (partialX (fun r ↦ F₀ r d.opp) p_b) := by
    change partialX (fun r ↦ F₀ r d - L (F₀ r d.opp)) p_b = _
    rw [partialX_apply, fderiv_fun_sub (hF₀ d) hL, sub_apply, ← partialX_apply,
      partial_comp_clm L (hF₀ d.opp) dirX]; rfl
  have hpy : partialY (fun r ↦ F₀ r d - D.toEuclideanLin (F₀ r d.opp)) p_b =
      partialY (fun r ↦ F₀ r d) p_b - D.toEuclideanLin (partialY (fun r ↦ F₀ r d.opp) p_b) := by
    change partialY (fun r ↦ F₀ r d - L (F₀ r d.opp)) p_b = _
    rw [partialY_apply, fderiv_fun_sub (hF₀ d) hL, sub_apply, ← partialY_apply,
      partial_comp_clm L (hF₀ d.opp) dirY]; rfl
  rw [fderiv_rayVel c q (1 / 2) d, fderiv_rayVel c q (-(1 / 2)) d,
    (order1Residual_eq_zero_iff_two cK cMu c W B f₀ f₁ hS hp_b d
      (fun r hr ↦ h0 r hr d)).mp (h1 p_b hp_b d),
    fStarOrder1_eq_equilPop_add cK cMu c W B f₀ f₁ hS hp_b d.opp
      (fun r hr ↦ h0 r hr d.opp) (h1 p_b hp_b d.opp), bcOrder1Residual_apply]
  change _ = (equilPop cK cMu c (asympMacro1 B f₁ p_b) d - D.toEuclideanLin (equilPop cK cMu c
      (asympMacro1 B f₁ p_b) d.opp)) + (q - 1 / 2 : ℝ) • ((c * (d.ix : ℝ)) • partialX
        (fun r ↦ F₀ r d - D.toEuclideanLin (F₀ r d.opp)) p_b + (c * (d.jy : ℝ)) • partialY
        (fun r ↦ F₀ r d - D.toEuclideanLin (F₀ r d.opp)) p_b)
  rw [hpx, hpy]
  simp only [convDeriv_apply, VelDir.ix_opp, VelDir.jy_opp, Int.cast_neg, mul_neg, neg_smul,
    map_add, map_smul, map_neg]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Value and `dt`-derivative at `dt = 0` of `bcStepResidual` on `asympExpand2`: when
`order0Residual = 0` and `order1Residual = 0` on an open neighborhood of `p_b`, the value at
`dt = 0` is `bcOrder0Residual` and the derivative at `dt = 0` is `bcOrder1Residual`. -/
theorem bcStepResidual_deriv0_and_deriv1 (cK cMu c : ℝ) (D : Matrix (Fin 5) (Fin 5) ℝ)
    (S : StateVec) (q : ℝ) (W : VelDir → ℝ) (B : Spacetime → StateVec) (f₀ f₁ f₂ : PopField)
    {S_dom : Set Spacetime} (hS : IsOpen S_dom) {p_b : Spacetime} (hp_b : p_b ∈ S_dom) (d : VelDir)
    (hf₀ : ContDiffOn ℝ 1 f₀ S_dom) (hf₁ : ContinuousAt f₁ p_b) (hf₂ : ContinuousAt f₂ p_b)
    (h0 : ∀ r ∈ S_dom, ∀ d', order0Residual cK cMu c 2 f₀ r d' = 0)
    (h1 : ∀ r ∈ S_dom, ∀ d', order1Residual cK cMu c 2 W B f₀ f₁ r d' = 0) :
    bcStepResidual cK cMu c D S q 0 W B (asympExpand2 f₀ f₁ f₂ 0) p_b d =
        bcOrder0Residual cK cMu c D S f₀ p_b d ∧
      HasDerivAt (fun dt ↦ bcStepResidual cK cMu c D S q dt W B (asympExpand2 f₀ f₁ f₂ dt) p_b d)
        (bcOrder1Residual cK cMu c D q B f₀ f₁ p_b d) 0 ∧
      deriv (fun dt ↦ bcStepResidual cK cMu c D S q dt W B (asympExpand2 f₀ f₁ f₂ dt) p_b d) 0 =
        bcOrder1Residual cK cMu c D q B f₀ f₁ p_b d := by
  let F₀ := fun r d' ↦ equilPop cK cMu c (asympMacro0 f₀ r) d'
  let gp := bcShift p_b c q (1 / 2) d; let gm := bcShift p_b c q (-(1 / 2)) d
  have hgp0 : gp 0 = p_b := by simp [gp, bcShift]
  have hgm0 : gm 0 = p_b := by simp [gm, bcShift]
  have h0_val : bcStepResidual cK cMu c D S q 0 W B (asympExpand2 f₀ f₁ f₂ 0) p_b d =
      bcOrder0Residual cK cMu c D S f₀ p_b d := by
    rw [bcStepResidual_asympExpand2_rw, bcOrder0Residual_apply]
    change (f₀ (gp 0) d + (0 : ℝ) • _ + _) - D.toEuclideanLin (fStarOrder0 cK cMu c f₀ (gm 0)
      d.opp + (0 : ℝ) • _ + _) - S = _
    rw [hgp0, hgm0, zero_smul, zero_smul, zero_pow two_ne_zero, zero_smul, zero_smul, add_zero,
      add_zero, add_zero, add_zero, fStarOrder0_eq_equilPop cK cMu c f₀ p_b d.opp
        (h0 p_b hp_b d.opp),
      (order0Residual_eq_zero_iff cK cMu c two_ne_zero f₀ p_b d).mp (h0 p_b hp_b d)]
  have hU₀ : DifferentiableAt ℝ (asympMacro0 f₀) p_b := DifferentiableAt.fun_sum fun d' _ ↦
    (velProj d').differentiableAt.comp p_b ((hf₀.contDiffAt (hS.mem_nhds hp_b)).differentiableAt
      one_ne_zero)
  have hF₀ : ∀ d', DifferentiableAt ℝ (fun r ↦ F₀ r d') p_b := fun d' ↦ by
    simp_rw [F₀, equilPop_eq_clm]; exact (equilPopCLM cK cMu c d').differentiableAt.comp p_b hU₀
  have hB_cont : ContinuousAt B p_b := (sum_velDir_continuousAt fun d' ↦ ContinuousOn.continuousAt
    ((ContDiffOn.convDeriv c d' ((velProj d').contDiff.comp_contDiffOn hf₀) hS (m := 0)
      (by norm_num)).continuousOn) (hS.mem_nhds hp_b)).congr (Filter.eventually_of_mem
        (hS.mem_nhds hp_b) fun r hr ↦ (B_eqOn_sum_convDeriv cK cMu c W B f₀ f₁ h1 hr).symm)
  have hproj : ∀ {g : PopField}, ContinuousAt g p_b → ∀ d', ContinuousAt (fun r ↦ g r d') p_b :=
    fun hg d' ↦ clm_comp_continuousAt (velProj d') hg
  have hgp_cont : ContinuousAt gp 0 := (bcShift_cont p_b c q (1 / 2) d).continuousAt
  have hgm_cont : ContinuousAt gm 0 := (bcShift_cont p_b c q (-(1 / 2)) d).continuousAt
  have hf₁_d : ContinuousAt (fun dt ↦ f₁ (gp dt) d) 0 := by
    change ContinuousAt (fun dt ↦ velProj d (f₁ (gp dt))) 0
    exact clm_comp_continuousAt (velProj d) ((hgp0 ▸ hf₁).comp hgp_cont)
  have hf₂_d : ContinuousAt (fun dt ↦ f₂ (gp dt) d) 0 := by
    change ContinuousAt (fun dt ↦ velProj d (f₂ (gp dt))) 0
    exact clm_comp_continuousAt (velProj d) ((hgp0 ▸ hf₂).comp hgp_cont)
  have hfStar1_cont : ContinuousAt (fun dt ↦ fStarOrder1 cK cMu c B f₁ (gm dt) d.opp) 0 := by
    have hM1 : ContinuousAt (asympMacro1 B f₁) p_b := by
      simp_rw [asympMacro1_def]
      exact (sum_velDir_continuousAt (hproj hf₁)).fun_add (continuousAt_const.fun_smul hB_cont)
    have hfs : ContinuousAt (fun r ↦ fStarOrder1 cK cMu c B f₁ r d.opp) p_b := by
      simp_rw [fStarOrder1_def, equilPop_eq_clm]
      exact (continuousAt_const.fun_smul (clm_comp_continuousAt (equilPopCLM cK cMu c d.opp) hM1))
        |>.fun_sub (hproj hf₁ d.opp)
    exact (hgm0 ▸ hfs).comp hgm_cont
  have hrem2_cont : ContinuousAt (fun dt ↦
      (2 : ℝ) • equilPop cK cMu c (asympMacro2 f₂ (gm dt)) d.opp - f₂ (gm dt) d.opp) 0 := by
    have hM2 : ContinuousAt (asympMacro2 f₂) p_b := by
      simp_rw [asympMacro2_def]; exact sum_velDir_continuousAt (hproj hf₂)
    have hfs : ContinuousAt (fun r ↦
        (2 : ℝ) • equilPop cK cMu c (asympMacro2 f₂ r) d.opp - f₂ r d.opp) p_b := by
      simp_rw [equilPop_eq_clm]
      exact (continuousAt_const.fun_smul (clm_comp_continuousAt (equilPopCLM cK cMu c d.opp) hM2))
        |>.fun_sub (hproj hf₂ d.opp)
    exact (hgm0 ▸ hfs).comp hgm_cont
  have hd_f₀ := bcShift_deriv_congr c q (1 / 2) d hS hp_b (hF₀ d) fun r hr ↦
    (order0Residual_eq_zero_iff cK cMu c two_ne_zero f₀ r d).mp (h0 r hr d)
  have hd_fStar0 := bcShift_deriv_congr c q (-(1 / 2)) d hS hp_b (hF₀ d.opp) fun r hr ↦
    fStarOrder0_eq_equilPop cK cMu c f₀ r d.opp (h0 r hr d.opp)
  have hd_sq : ∀ {g : ℝ → StateVec}, ContinuousAt g 0 →
      HasDerivAt (fun dt : ℝ ↦ (dt ^ 2) • g dt) 0 0 := fun hg ↦ by
    simpa [sq, mul_smul] using hasDerivAt_zero_smul_cont (continuousAt_id.smul hg)
  have hd_simp : HasDerivAt (fun dt ↦ bcStepResidual cK cMu c D S q dt W B
      (asympExpand2 f₀ f₁ f₂ dt) p_b d) (((fderiv ℝ (fun r ↦ F₀ r d) p_b (q • microVel c d, 1 / 2)
        + f₁ p_b d) - D.toEuclideanLin (fderiv ℝ (fun r ↦ F₀ r d.opp) p_b
          (q • microVel c d, -(1 / 2)) + fStarOrder1 cK cMu c B f₁ p_b d.opp))) 0 := by
    simp only [bcStepResidual_asympExpand2_rw]
    simpa only [Pi.add_apply, Pi.sub_apply, Function.comp_def,
      LinearMap.coe_toContinuousLinearMap', add_zero, sub_zero, hgp0, hgm0] using
      (((hd_f₀.add (hasDerivAt_zero_smul_cont hf₁_d)).add (hd_sq hf₂_d)).sub
        (D.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
          ((hd_fStar0.add (hasDerivAt_zero_smul_cont hfStar1_cont)).add (hd_sq hrem2_cont))))
        |>.sub_const S
  have hd := hd_simp.congr_deriv (bcOrder1Residual_eq_comb cK cMu c D q W B f₀ f₁ hS hp_b d
    hf₀ h0 h1)
  exact ⟨h0_val, hd, hd.deriv⟩

/-- **Second-order boundary truncation error bound**: if `order0Residual = 0`, `order1Residual = 0`
on an open spacetime set `S_dom` containing `(p_b.1 + q s c_d, p_b.2 ± s / 2)` for
`s ∈ [0, dt₀]`, `f₀, f₁, f₂` are `C², C¹, C⁰` on `S_dom`, and `bcOrder0Residual = 0`,
`bcOrder1Residual = 0` at `(p_b, d)`, then `bcStepResidual` on `asympExpand2 f₀ f₁ f₂ dt` is
`O(Δt²)` on `[0, dt₀]`. -/
theorem exists_norm_bcStepResidual_asympExpand2_le (cK cMu c : ℝ) (D : Matrix (Fin 5) (Fin 5) ℝ)
    (S : StateVec) (q dt₀ : ℝ) (W : VelDir → ℝ) (B : Spacetime → StateVec) (f₀ f₁ f₂ : PopField)
    {S_dom : Set Spacetime} (hS : IsOpen S_dom) (p_b : Spacetime) (d : VelDir) (hdt₀ : 0 < dt₀)
    (hseg_plus : ∀ s ∈ Set.Icc (0 : ℝ) dt₀, (p_b.1 + (q * s) • microVel c d, p_b.2 + s / 2) ∈ S_dom)
    (hseg_minus : ∀ s ∈ Set.Icc (0 : ℝ) dt₀,
      (p_b.1 + (q * s) • microVel c d, p_b.2 - s / 2) ∈ S_dom)
    (hf₀ : ContDiffOn ℝ 2 f₀ S_dom) (hf₁ : ContDiffOn ℝ 1 f₁ S_dom) (hf₂ : ContinuousOn f₂ S_dom)
    (h0 : ∀ r ∈ S_dom, ∀ d', order0Residual cK cMu c 2 f₀ r d' = 0)
    (h1 : ∀ r ∈ S_dom, ∀ d', order1Residual cK cMu c 2 W B f₀ f₁ r d' = 0)
    (hbc0 : bcOrder0Residual cK cMu c D S f₀ p_b d = 0)
    (hbc1 : bcOrder1Residual cK cMu c D q B f₀ f₁ p_b d = 0) :
    ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) dt₀,
      ‖bcStepResidual cK cMu c D S q dt W B (asympExpand2 f₀ f₁ f₂ dt) p_b d‖ ≤ C * dt ^ 2 := by
  let gp := bcShift p_b c q (1 / 2) d; let gm := bcShift p_b c q (-(1 / 2)) d
  let F₀ := fun r d' ↦ equilPop cK cMu c (asympMacro0 f₀ r) d'
  let L := D.toEuclideanLin.toContinuousLinearMap
  have hseg_p : ∀ s ∈ Set.Icc (0 : ℝ) dt₀, gp s ∈ S_dom := fun s hs ↦ by
    simpa [gp, bcShift, div_eq_mul_inv] using hseg_plus s hs
  have hseg_m : ∀ s ∈ Set.Icc (0 : ℝ) dt₀, gm s ∈ S_dom := fun s hs ↦ by
    simpa [gm, bcShift, sub_eq_add_neg, div_eq_mul_inv] using hseg_minus s hs
  have hp_b : p_b ∈ S_dom := by simpa [gp, bcShift] using hseg_p 0 ⟨le_rfl, hdt₀.le⟩
  have hU₀_cd : ContDiffOn ℝ 2 (asympMacro0 f₀) S_dom := by
    simp_rw [asympMacro0_def]; exact sum_velDir_contDiffOn fun d' ↦
      (velProj d').contDiff.comp_contDiffOn hf₀
  have hF₀_cd : ∀ d', ContDiffOn ℝ 2 (fun r ↦ F₀ r d') S_dom := fun d' ↦ by
    simp_rw [F₀, equilPop_eq_clm]; exact (equilPopCLM cK cMu c d').contDiff.comp_contDiffOn hU₀_cd
  let g₁ : Spacetime → StateVec := fun r ↦ (2 : ℝ) • equilPop cK cMu c ((∑ d', f₁ r d') +
    (1 / 2 : ℝ) • ∑ d', convDeriv c d' (fun s ↦ f₀ s d') r) d.opp - f₁ r d.opp
  have hg₁_cd : ContDiffOn ℝ 1 g₁ S_dom := by
    have hM₁_cd := (sum_velDir_contDiffOn fun d' ↦ (velProj d').contDiff.comp_contDiffOn hf₁).add
      ((sum_velDir_contDiffOn fun d' ↦ ContDiffOn.convDeriv c d'
        ((velProj d').contDiff.comp_contDiffOn hf₀) hS (m := 1) (by norm_num)).const_smul
        (1 / 2 : ℝ))
    simp_rw [g₁, equilPop_eq_clm]
    exact (((equilPopCLM cK cMu c d.opp).contDiff.comp_contDiffOn hM₁_cd).const_smul 2).sub
      ((velProj d.opp).contDiff.comp_contDiffOn hf₁)
  have hg₁_eq : ∀ r ∈ S_dom, g₁ r = fStarOrder1 cK cMu c B f₁ r d.opp := fun r hr ↦ by
    simp only [g₁, fStarOrder1_apply, asympMacro1_apply,
      B_eqOn_sum_convDeriv cK cMu c W B f₀ f₁ h1 hr]
  obtain ⟨C₀p, _, hC₀p⟩ := (bcShift_taylor_bounds p_b c q (1 / 2) d hS hdt₀ hseg_p).2 (hF₀_cd d)
  obtain ⟨C₀m, _, hC₀m⟩ := (bcShift_taylor_bounds p_b c q (-(1 / 2)) d hS hdt₀ hseg_m).2
    (hF₀_cd d.opp)
  obtain ⟨C₁p, _, hC₁p⟩ := (bcShift_taylor_bounds p_b c q (1 / 2) d hS hdt₀ hseg_p).1
    ((velProj d).contDiff.comp_contDiffOn hf₁)
  obtain ⟨C₁m, _, hC₁m⟩ := (bcShift_taylor_bounds p_b c q (-(1 / 2)) d hS hdt₀ hseg_m).1 hg₁_cd
  let rem₂ : ℝ → StateVec := fun s ↦
    f₂ (gp s) d - L ((2 : ℝ) • equilPop cK cMu c (asympMacro2 f₂ (gm s)) d.opp - f₂ (gm s) d.opp)
  have hrem₂_cont : ContinuousOn rem₂ (Set.Icc 0 dt₀) := by
    have hf₂_p : ContinuousOn (fun s ↦ f₂ (gp s) d) (Set.Icc 0 dt₀) := by
      change ContinuousOn (fun y ↦ velProj d (f₂ (bcShift p_b c q (1 / 2) d y))) (Set.Icc 0 dt₀)
      exact clm_comp_continuousOn (velProj d)
        (hf₂.comp (bcShift_cont p_b c q (1 / 2) d).continuousOn hseg_p)
    have hf₂_m := hf₂.comp (bcShift_cont p_b c q (-(1 / 2)) d).continuousOn hseg_m
    have hM₂ : ContinuousOn (fun s ↦ asympMacro2 f₂ (gm s)) (Set.Icc 0 dt₀) := by
      simp_rw [asympMacro2_def]; exact sum_velDir_continuousOn fun d' ↦
        clm_comp_continuousOn (velProj d') hf₂_m
    have hL_m : ContinuousOn (fun s ↦ L ((2 : ℝ) • equilPopCLM cK cMu c d.opp
        (asympMacro2 f₂ (gm s)) - f₂ (gm s) d.opp)) (Set.Icc 0 dt₀) := by
      change ContinuousOn (fun s ↦ L ((2 : ℝ) • equilPopCLM cK cMu c d.opp
          (asympMacro2 f₂ (gm s)) - velProj d.opp (f₂ (gm s)))) (Set.Icc 0 dt₀)
      exact clm_comp_continuousOn L (((continuousOn_const (c := (2 : ℝ))).fun_smul
        (clm_comp_continuousOn (equilPopCLM cK cMu c d.opp) hM₂)).fun_sub
        (clm_comp_continuousOn (velProj d.opp) hf₂_m))
    simpa only [rem₂, equilPop_eq_clm] using hf₂_p.fun_sub hL_m
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hrem₂_cont
  refine ⟨C₀p + ‖L‖ * C₀m + C₁p + ‖L‖ * C₁m + max C₂ 0, by positivity, fun dt hdt ↦ ?_⟩
  let dfp := fderiv ℝ (fun r ↦ F₀ r d) p_b (q • microVel c d, 1 / 2)
  let dfm := fderiv ℝ (fun r ↦ F₀ r d.opp) p_b (q • microVel c d, -(1 / 2))
  have hcomb : (dfp + f₁ p_b d) - L (dfm + fStarOrder1 cK cMu c B f₁ p_b d.opp) = 0 := by
    simpa [L, F₀, dfp, dfm] using (bcOrder1Residual_eq_comb cK cMu c D q W B f₀ f₁ hS hp_b d
      (hf₀.of_le (by norm_num)) h0 h1).trans hbc1
  have hbc0' : (F₀ p_b d - L (F₀ p_b d.opp)) - S = 0 := by
    simpa [L, F₀, bcOrder0Residual_apply] using hbc0
  have hdecomp : bcStepResidual cK cMu c D S q dt W B (asympExpand2 f₀ f₁ f₂ dt) p_b d =
      (F₀ (gp dt) d - (F₀ p_b d + dt • dfp)) - L (F₀ (gm dt) d.opp - (F₀ p_b d.opp + dt • dfm)) +
        dt • (f₁ (gp dt) d - f₁ p_b d) - dt • L (fStarOrder1 cK cMu c B f₁ (gm dt) d.opp -
          fStarOrder1 cK cMu c B f₁ p_b d.opp) + (dt ^ 2) • rem₂ dt := by
    rw [bcStepResidual_asympExpand2_rw,
      (order0Residual_eq_zero_iff cK cMu c two_ne_zero f₀ (gp dt) d).mp (h0 (gp dt)
        (hseg_p dt hdt) d),
      fStarOrder0_eq_equilPop cK cMu c f₀ (gm dt) d.opp (h0 (gm dt) (hseg_m dt hdt) d.opp)]
    calc _ = ((F₀ (gp dt) d - (F₀ p_b d + dt • dfp)) -
            L (F₀ (gm dt) d.opp - (F₀ p_b d.opp + dt • dfm)) + dt • (f₁ (gp dt) d - f₁ p_b d) -
            dt • L (fStarOrder1 cK cMu c B f₁ (gm dt) d.opp -
              fStarOrder1 cK cMu c B f₁ p_b d.opp) + (dt ^ 2) • rem₂ dt) +
          (((F₀ p_b d - L (F₀ p_b d.opp)) - S) + dt • ((dfp + f₁ p_b d) -
            L (dfm + fStarOrder1 cK cMu c B f₁ p_b d.opp))) := by
          ext k; dsimp only [F₀, L, rem₂]
          simp only [map_add, map_sub, map_smul, LinearMap.coe_toContinuousLinearMap',
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      _ = _ := by rw [hbc0', hcomb, smul_zero, add_zero, add_zero]
  rw [hdecomp]
  have hn2 : ‖L (F₀ (gm dt) d.opp - (F₀ p_b d.opp + dt • dfm))‖ ≤ ‖L‖ * (C₀m * dt ^ 2) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC₀m dt hdt) (norm_nonneg L))
  have hn3 : ‖dt • (f₁ (gp dt) d - f₁ p_b d)‖ ≤ dt * (C₁p * dt) := by
    rw [norm_smul, Real.norm_of_nonneg hdt.1]; exact mul_le_mul_of_nonneg_left (hC₁p dt hdt) hdt.1
  have hn4 : ‖dt • L (fStarOrder1 cK cMu c B f₁ (gm dt) d.opp -
      fStarOrder1 cK cMu c B f₁ p_b d.opp)‖ ≤ dt * (‖L‖ * (C₁m * dt)) := by
    rw [norm_smul, Real.norm_of_nonneg hdt.1]
    refine mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
      (norm_nonneg L))) hdt.1
    rw [← hg₁_eq (gm dt) (hseg_m dt hdt), ← hg₁_eq p_b hp_b]; exact hC₁m dt hdt
  have hn5 : ‖(dt ^ 2) • rem₂ dt‖ ≤ max C₂ 0 * dt ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg dt), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC₂ dt hdt).trans (le_max_left C₂ 0)) (sq_nonneg dt)
  calc ‖_‖ ≤ (((‖F₀ (gp dt) d - (F₀ p_b d + dt • dfp)‖ +
            ‖L (F₀ (gm dt) d.opp - (F₀ p_b d.opp + dt • dfm))‖) +
            ‖dt • (f₁ (gp dt) d - f₁ p_b d)‖) +
          ‖dt • L (fStarOrder1 cK cMu c B f₁ (gm dt) d.opp -
            fStarOrder1 cK cMu c B f₁ p_b d.opp)‖) + ‖(dt ^ 2) • rem₂ dt‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ C₀p * dt ^ 2 + ‖L‖ * (C₀m * dt ^ 2) + dt * (C₁p * dt) +
          dt * (‖L‖ * (C₁m * dt)) + max C₂ 0 * dt ^ 2 := by
          linarith [hC₀p dt hdt, hn2, hn3, hn4, hn5]
    _ = (C₀p + ‖L‖ * C₀m + C₁p + ‖L‖ * C₁m + max C₂ 0) * dt ^ 2 := by ring
end BoundaryResidual

/-! ### 3. Pure Anti-Bounce-Back, Pure Bounce-Back, and Proposition 2 -/

section BoundaryFormulations

private lemma equilPop_add_opp (cK cMu c : ℝ) (U : StateVec) (d : VelDir) :
    equilPop cK cMu c U d - (-1 : Matrix (Fin 5) (Fin 5) ℝ).toEuclideanLin
        (equilPop cK cMu c U d.opp) = (1 / 2 : ℝ) • U := by
  ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.one_apply, neg_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib,
    sub_neg_eq_add, equilPop_apply, VelDir.ix_opp, VelDir.jy_opp, Int.cast_neg]; ring

private lemma equilPop_sub_opp (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0) (U : StateVec) (d : VelDir) :
    equilPop cK cMu c U d - (1 : Matrix (Fin 5) (Fin 5) ℝ).toEuclideanLin
        (equilPop cK cMu c U d.opp) =
      (1 / c) • ((d.ix : ℝ) • fluxX cK cMu U + (d.jy : ℝ) • fluxY cK cMu U) := by
  ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, equilPop_apply, VelDir.ix_opp, VelDir.jy_opp,
    Int.cast_neg]; field_simp; ring

/-- Zeroth-order pure anti-bounce-back (`D = -I₅`) boundary residual (`\label{eq:abb0}`):
`bcOrder0Residual = (1 / 2) • U^{(0)} - S`. -/
theorem bcOrder0Residual_neg_one (cK cMu c : ℝ) (S : StateVec) (f₀ : PopField)
    (p_b : Spacetime) (d : VelDir) :
    bcOrder0Residual cK cMu c (-1) S f₀ p_b d = (1 / 2 : ℝ) • asympMacro0 f₀ p_b - S := by
  rw [bcOrder0Residual_apply, equilPop_add_opp]

/-- First-order pure anti-bounce-back (`D = -I₅`) boundary residual (repaired `\label{eq:abb1}`):
`(1 / 2) • U^{(1)} + (c / 2 * (q - 1 / 2)) • (i ∂_x U^{(0)} + j ∂_y U^{(0)})`. -/
theorem bcOrder1Residual_neg_one (cK cMu c q : ℝ) (B : Spacetime → StateVec) (f₀ f₁ : PopField)
    (p_b : Spacetime) (d : VelDir) (hU₀ : DifferentiableAt ℝ (asympMacro0 f₀) p_b) :
    bcOrder1Residual cK cMu c (-1) q B f₀ f₁ p_b d =
      (1 / 2 : ℝ) • asympMacro1 B f₁ p_b + (c / 2 * (q - 1 / 2 : ℝ)) •
        ((d.ix : ℝ) • partialX (asympMacro0 f₀) p_b +
          (d.jy : ℝ) • partialY (asympMacro0 f₀) p_b) := by
  rw [bcOrder1Residual_apply, equilPop_add_opp]
  have heq : (fun r ↦ equilPop cK cMu c (asympMacro0 f₀ r) d -
      (-1 : Matrix (Fin 5) (Fin 5) ℝ).toEuclideanLin (equilPop cK cMu c (asympMacro0 f₀ r) d.opp)) =
      fun r ↦ (1 / 2 : ℝ) • asympMacro0 f₀ r := funext fun r ↦ equilPop_add_opp cK cMu c _ d
  rw [heq, partialX_const_smul (1 / 2 : ℝ) hU₀, partialY_const_smul (1 / 2 : ℝ) hU₀]
  ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Zeroth-order pure bounce-back (`D = I₅`) boundary residual (repaired `\label{eq:bb0}`):
`(1 / c) • (i Φ_x(U^{(0)}) + j Φ_y(U^{(0)})) - S`. -/
theorem bcOrder0Residual_one (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0) (S : StateVec) (f₀ : PopField)
    (p_b : Spacetime) (d : VelDir) :
    bcOrder0Residual cK cMu c 1 S f₀ p_b d = (1 / c) • ((d.ix : ℝ) • fluxX cK cMu
      (asympMacro0 f₀ p_b) + (d.jy : ℝ) • fluxY cK cMu (asympMacro0 f₀ p_b)) - S := by
  rw [bcOrder0Residual_apply, equilPop_sub_opp cK cMu hc]

/-- First-order pure bounce-back (`D = I₅`) boundary residual (repaired `\label{eq:bb1}`):
`(1 / c) • (i Φ_x(U^{(1)}) + j Φ_y(U^{(1)})) + (q - 1 / 2) • (i² Φ_x(∂_x U^{(0)}) +
j² Φ_y(∂_y U^{(0)}))`. -/
theorem bcOrder1Residual_one (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0) (q : ℝ) (B : Spacetime → StateVec)
    (f₀ f₁ : PopField) (p_b : Spacetime) (d : VelDir)
    (hU₀ : DifferentiableAt ℝ (asympMacro0 f₀) p_b) :
    bcOrder1Residual cK cMu c 1 q B f₀ f₁ p_b d =
      (1 / c) • ((d.ix : ℝ) • fluxX cK cMu (asympMacro1 B f₁ p_b) +
          (d.jy : ℝ) • fluxY cK cMu (asympMacro1 B f₁ p_b)) +
        (q - 1 / 2 : ℝ) • (((d.ix : ℝ) ^ 2) • fluxX cK cMu (partialX (asympMacro0 f₀) p_b) +
          ((d.jy : ℝ) ^ 2) • fluxY cK cMu (partialY (asympMacro0 f₀) p_b)) := by
  rw [bcOrder1Residual_apply, equilPop_sub_opp cK cMu hc]
  let L_d := (1 / c) • ((d.ix : ℝ) • fluxXCLM cK cMu + (d.jy : ℝ) • fluxYCLM cK cMu)
  have heq : (fun r ↦ equilPop cK cMu c (asympMacro0 f₀ r) d -
      (1 : Matrix (Fin 5) (Fin 5) ℝ).toEuclideanLin (equilPop cK cMu c (asympMacro0 f₀ r) d.opp)) =
      fun r ↦ L_d (asympMacro0 f₀ r) := funext fun r ↦ by
    rw [equilPop_sub_opp cK cMu hc]
    simp only [L_d, smul_apply, add_apply, fluxXCLM, fluxYCLM,
      LinearMap.coe_toContinuousLinearMap', fluxX_eq_toEuclideanLin, fluxY_eq_toEuclideanLin]
  rw [heq, partialX_apply, partial_comp_clm L_d hU₀ dirX, ← partialX_apply,
    partialY_apply, partial_comp_clm L_d hU₀ dirY, ← partialY_apply]
  congr 1; ext k
  simp only [L_d, smul_apply, add_apply, fluxXCLM, fluxYCLM, LinearMap.coe_toContinuousLinearMap',
    ← fluxX_eq_toEuclideanLin, ← fluxY_eq_toEuclideanLin, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  cases d <;> simp only [VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY,
    VelDir.jy_posX, VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY, Int.cast_one, Int.cast_zero,
    Int.cast_neg] <;> field_simp <;> ring

/-- Leading-order mixed Dirichlet consistency: for `c ≠ 0`, `bcOrder0Residual = 0` with
`bcReflectMat` and `bcSourceVec` iff `bcOperator (-d.ix, -d.jy) U^{(0)} = bcSourceMat *ᵥ duD`. -/
theorem bcOrder0Residual_bcReflectMat_eq_zero_iff (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0)
    (duD : EuclideanSpace ℝ (Fin 2)) (f₀ : PopField) (p_b : Spacetime) (d : VelDir) :
    bcOrder0Residual cK cMu c bcReflectMat (bcSourceVec cK cMu c d duD) f₀ p_b d = 0 ↔
      bcOperator cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ)) (asympMacro0 f₀ p_b) =
        (bcSourceMat cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ))).toEuclideanLin duD := by
  rw [bcOrder0Residual_apply, sub_eq_zero]
  exact equilPop_sub_bcReflectMat_eq_bcSourceVec_iff cK cMu hc d (asympMacro0 f₀ p_b) duD

/-- First-order mixed Dirichlet consistency at `q = 1 / 2`: for `c ≠ 0`, `bcOrder1Residual = 0`
with `bcReflectMat` and `q = 1 / 2` iff `bcOperator (-d.ix, -d.jy) U^{(1)} = 0`. -/
theorem bcOrder1Residual_bcReflectMat_half_eq_zero_iff (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0)
    (B : Spacetime → StateVec) (f₀ f₁ : PopField) (p_b : Spacetime) (d : VelDir) :
    bcOrder1Residual cK cMu c bcReflectMat (1 / 2) B f₀ f₁ p_b d = 0 ↔
      bcOperator cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ)) (asympMacro1 B f₁ p_b) = 0 := by
  have hS0 : bcSourceVec cK cMu c d 0 = 0 := by ext k; fin_cases k <;> simp
  have hM0 : (bcSourceMat cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ))).toEuclideanLin 0 = 0 := map_zero _
  rw [bcOrder1Residual_apply, sub_self, zero_smul, add_zero]
  have h := equilPop_sub_bcReflectMat_eq_bcSourceVec_iff cK cMu hc d (asympMacro1 B f₁ p_b) 0
  rwa [hS0, hM0] at h

/-- **Proposition 2 (Second-order consistent Dirichlet boundary formulation)**:
at `(p_b, d)` with `q = 1 / 2`, `D = bcReflectMat`, and `S = bcSourceVec cK cMu c d duD`,
vanishing of `bcOrder0Residual` and `bcOrder1Residual` is equivalent to `bcOperator (-i, -j) U^{(0)}
= S_{bc} duD` and `bcOperator (-i, -j) U^{(1)} = 0`, and implies `O(Δt²)` truncation error for
`bcStepResidual`. -/
theorem prop_consistency_dbc (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0) (dt₀ : ℝ) (W : VelDir → ℝ)
    (duD : EuclideanSpace ℝ (Fin 2)) (B : Spacetime → StateVec) (f₀ f₁ f₂ : PopField)
    {S_dom : Set Spacetime} (hS : IsOpen S_dom) (p_b : Spacetime) (d : VelDir) (hdt₀ : 0 < dt₀)
    (hseg_plus : ∀ s ∈ Set.Icc (0 : ℝ) dt₀,
      (p_b.1 + ((1 / 2 : ℝ) * s) • microVel c d, p_b.2 + s / 2) ∈ S_dom)
    (hseg_minus : ∀ s ∈ Set.Icc (0 : ℝ) dt₀,
      (p_b.1 + ((1 / 2 : ℝ) * s) • microVel c d, p_b.2 - s / 2) ∈ S_dom)
    (hf₀ : ContDiffOn ℝ 2 f₀ S_dom) (hf₁ : ContDiffOn ℝ 1 f₁ S_dom) (hf₂ : ContinuousOn f₂ S_dom)
    (h0 : ∀ r ∈ S_dom, ∀ d', order0Residual cK cMu c 2 f₀ r d' = 0)
    (h1 : ∀ r ∈ S_dom, ∀ d', order1Residual cK cMu c 2 W B f₀ f₁ r d' = 0) :
    ((bcOrder0Residual cK cMu c bcReflectMat (bcSourceVec cK cMu c d duD) f₀ p_b d = 0 ∧
        bcOrder1Residual cK cMu c bcReflectMat (1 / 2) B f₀ f₁ p_b d = 0) ↔
      (bcOperator cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ)) (asympMacro0 f₀ p_b) =
          (bcSourceMat cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ))).toEuclideanLin duD ∧
        bcOperator cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ)) (asympMacro1 B f₁ p_b) = 0)) ∧
    ((bcOperator cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ)) (asympMacro0 f₀ p_b) =
          (bcSourceMat cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ))).toEuclideanLin duD ∧
        bcOperator cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ)) (asympMacro1 B f₁ p_b) = 0) →
      ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) dt₀,
        ‖bcStepResidual cK cMu c bcReflectMat (bcSourceVec cK cMu c d duD) (1 / 2) dt W B
          (asympExpand2 f₀ f₁ f₂ dt) p_b d‖ ≤ C * dt ^ 2) := by
  have hequiv := and_congr (bcOrder0Residual_bcReflectMat_eq_zero_iff cK cMu hc duD f₀ p_b d)
    (bcOrder1Residual_bcReflectMat_half_eq_zero_iff cK cMu hc B f₀ f₁ p_b d)
  refine ⟨hequiv, fun hcont ↦ ?_⟩
  obtain ⟨hbc0, hbc1⟩ := hequiv.mpr hcont
  exact exists_norm_bcStepResidual_asympExpand2_le cK cMu c bcReflectMat
    (bcSourceVec cK cMu c d duD) (1 / 2) dt₀ W B f₀ f₁ f₂ hS p_b d hdt₀ hseg_plus hseg_minus
    hf₀ hf₁ hf₂ h0 h1 hbc0 hbc1
end BoundaryFormulations

/-! ### 4. End-to-End Consistency, Non-Vacuity, and Errata Counterexamples -/

section EndToEndAndErrata

private lemma isOpen_rectOpen (ax bx ay by_ : ℝ) : IsOpen (rectOpen ax bx ay by_) := by
  rw [rectOpen_def]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
private lemma rectOpen_subset_rectClosed (ax bx ay by_ : ℝ) :
    rectOpen ax bx ay by_ ⊆ rectClosed ax bx ay by_ := fun _ hx ↦ by
  rw [mem_rectOpen_iff] at hx; rw [mem_rectClosed_iff]
  exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
private lemma contDiffOn_asympMacro1 {S_dom : Set Spacetime} {B : Spacetime → StateVec}
    {f₁ : PopField} (hf₁ : ContDiffOn ℝ 1 f₁ S_dom) (hB : ContDiffOn ℝ 1 B S_dom) :
    ContDiffOn ℝ 1 (asympMacro1 B f₁) S_dom := by
  simp_rw [asympMacro1_def]
  exact (sum_velDir_contDiffOn fun d ↦ (velProj d).contDiff.comp_contDiffOn hf₁).add
    (hB.const_smul (1 / 2 : ℝ))
private lemma sample_cfl : 2 * Real.sqrt ((11 / 10 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2) < 5 / 2 := by
  have hsq : (2 * Real.sqrt ((11 / 10 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2)) ^ 2 < (5 / 2 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  nlinarith [Real.sqrt_nonneg ((11 / 10 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2)]

/-- **End-to-end periodic second-order consistency**: under the `ω = 2` interior asymptotic
hierarchy on `ℝ² × (0, t_f)`, regularity on open `S_dom ⊇ ℝ² × [0, t_f]`, axis periodicity of
`U^{(1)}`, and consistent initialization `U^{(1)}(·, 0) = 0`, `U^{(0)}` solves the hyperbolic
system, `U^{(1)} = 0` on `ℝ² × [0, t_f]`, and `numState` of `asympExpand2` agrees with
`U^{(0)} + Δt² U^{(2)}`. -/
theorem periodic_second_order_consistency (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0) (W : VelDir → ℝ)
    {Lx Ly tf : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (htf : 0 < tf) {S_dom : Set Spacetime}
    (hS_open : IsOpen S_dom) (hS_sub : Set.univ ×ˢ Set.Icc (0 : ℝ) tf ⊆ S_dom)
    (B : Spacetime → StateVec) (f₀ f₁ f₂ : PopField)
    (hf₀ : ContDiffOn ℝ 2 f₀ S_dom) (hf₁ : ContDiffOn ℝ 1 f₁ S_dom) (hB : ContDiffOn ℝ 1 B S_dom)
    (h0 : ∀ p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d, order0Residual cK cMu c 2 f₀ p d = 0)
    (h1 : ∀ p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d, order1Residual cK cMu c 2 W B f₀ f₁ p d = 0)
    (h2 : ∀ p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d, order2Residual cK cMu c 2 f₀ f₁ f₂ p d = 0)
    (hper : IsAxisPeriodic Lx Ly tf (asympMacro1 B f₁))
    (hic : ∀ x : EuclideanSpace ℝ (Fin 2), asympMacro1 B f₁ (x, 0) = 0) :
    IsFirstOrderSol cK cMu Set.univ tf B (asympMacro0 f₀) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) tf, asympMacro1 B f₁ (x, t) = 0) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) tf, ∀ dt : ℝ,
        numState dt (B (x, t)) (asympExpand2 f₀ f₁ f₂ dt (x, t)) =
          asympMacro0 f₀ (x, t) + (dt ^ 2) • asympMacro2 f₂ (x, t)) := by
  have hsub_oo := (Set.prod_mono subset_rfl Set.Ioo_subset_Icc_self).trans hS_sub
  have hU₁_zero : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) tf, asympMacro1 B f₁ (x, t) = 0 := fun x t ht ↦
    eq_zero_of_isFirstOrderSol_periodic hLx hLy htf hS_open hS_sub
      (contDiffOn_asympMacro1 hf₁ hB) (isFirstOrderSol_asympMacro1_of_order012 cK cMu hc W
        isOpen_univ B f₀ f₁ f₂ (hf₀.mono hsub_oo) (hf₁.mono hsub_oo) h1 h2) hper hic ht
  refine ⟨isFirstOrderSol_asympMacro0_of_order01 cK cMu hc W isOpen_univ B f₀ f₁
    ((hf₀.of_le (by norm_num)).mono hsub_oo) h0 h1, hU₁_zero, fun x t ht dt ↦ ?_⟩
  rw [numState_asympExpand2, hU₁_zero x t ht, smul_zero, add_zero]

/-- **End-to-end rectangular Dirichlet second-order consistency**: on `(ax, bx) × (ay, by_)` with
`ω = 2` interior hierarchy, regularity on open `S_dom ⊇ rectClosed × [0, t_f]`, consistent
initialization `U^{(1)}(·, 0) = 0`, and `q = 1 / 2` boundary consistency on all four faces,
`U^{(0)}` solves the forced hyperbolic system and Dirichlet boundary conditions, `U^{(1)} = 0` on
`rectClosed × [0, t_f]`, and `numState` of `asympExpand2` agrees with `U^{(0)} + Δt² U^{(2)}`. -/
theorem dirichlet_box_second_order_consistency (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0) (W : VelDir → ℝ)
    {ax bx ay by_ tf : ℝ} (hx : ax < bx) (hy : ay < by_) (htf : 0 < tf) {S_dom : Set Spacetime}
    (hS_open : IsOpen S_dom) (hS_sub : rectClosed ax bx ay by_ ×ˢ Set.Icc (0 : ℝ) tf ⊆ S_dom)
    (B : Spacetime → StateVec) (duD : Spacetime → EuclideanSpace ℝ (Fin 2)) (f₀ f₁ f₂ : PopField)
    (hf₀ : ContDiffOn ℝ 2 f₀ S_dom) (hf₁ : ContDiffOn ℝ 1 f₁ S_dom) (hB : ContDiffOn ℝ 1 B S_dom)
    (h0 : ∀ p ∈ rectOpen ax bx ay by_ ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d,
      order0Residual cK cMu c 2 f₀ p d = 0)
    (h1 : ∀ p ∈ rectOpen ax bx ay by_ ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d,
      order1Residual cK cMu c 2 W B f₀ f₁ p d = 0)
    (h2 : ∀ p ∈ rectOpen ax bx ay by_ ×ˢ Set.Ioo (0 : ℝ) tf, ∀ d,
      order2Residual cK cMu c 2 f₀ f₁ f₂ p d = 0)
    (hic : ∀ x ∈ rectClosed ax bx ay by_, asympMacro1 B f₁ (x, 0) = 0)
    (hbc0_left : ∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf, bcOrder0Residual cK cMu c
      bcReflectMat (bcSourceVec cK cMu c .posX (duD (planeVec (ax, y), s))) f₀
      (planeVec (ax, y), s) .posX = 0)
    (hbc0_right : ∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf, bcOrder0Residual cK cMu c
      bcReflectMat (bcSourceVec cK cMu c .negX (duD (planeVec (bx, y), s))) f₀
      (planeVec (bx, y), s) .negX = 0)
    (hbc0_bot : ∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf, bcOrder0Residual cK cMu c
      bcReflectMat (bcSourceVec cK cMu c .posY (duD (planeVec (x, ay), s))) f₀
      (planeVec (x, ay), s) .posY = 0)
    (hbc0_top : ∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf, bcOrder0Residual cK cMu c
      bcReflectMat (bcSourceVec cK cMu c .negY (duD (planeVec (x, by_), s))) f₀
      (planeVec (x, by_), s) .negY = 0)
    (hbc1_left : ∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      bcOrder1Residual cK cMu c bcReflectMat (1 / 2) B f₀ f₁ (planeVec (ax, y), s) .posX = 0)
    (hbc1_right : ∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      bcOrder1Residual cK cMu c bcReflectMat (1 / 2) B f₀ f₁ (planeVec (bx, y), s) .negX = 0)
    (hbc1_bot : ∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      bcOrder1Residual cK cMu c bcReflectMat (1 / 2) B f₀ f₁ (planeVec (x, ay), s) .posY = 0)
    (hbc1_top : ∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf,
      bcOrder1Residual cK cMu c bcReflectMat (1 / 2) B f₀ f₁ (planeVec (x, by_), s) .negY = 0) :
    IsFirstOrderSol cK cMu (rectOpen ax bx ay by_) tf B (asympMacro0 f₀) ∧
      (∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf, bcOperator cK cMu (-1) 0
        (asympMacro0 f₀ (planeVec (ax, y), s)) =
          (bcSourceMat cK cMu (-1) 0).toEuclideanLin (duD (planeVec (ax, y), s))) ∧
      (∀ y ∈ Set.Icc ay by_, ∀ s ∈ Set.Ioo (0 : ℝ) tf, bcOperator cK cMu 1 0
        (asympMacro0 f₀ (planeVec (bx, y), s)) =
          (bcSourceMat cK cMu 1 0).toEuclideanLin (duD (planeVec (bx, y), s))) ∧
      (∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf, bcOperator cK cMu 0 (-1)
        (asympMacro0 f₀ (planeVec (x, ay), s)) =
          (bcSourceMat cK cMu 0 (-1)).toEuclideanLin (duD (planeVec (x, ay), s))) ∧
      (∀ x ∈ Set.Icc ax bx, ∀ s ∈ Set.Ioo (0 : ℝ) tf, bcOperator cK cMu 0 1
        (asympMacro0 f₀ (planeVec (x, by_), s)) =
          (bcSourceMat cK cMu 0 1).toEuclideanLin (duD (planeVec (x, by_), s))) ∧
      (∀ x ∈ rectClosed ax bx ay by_, ∀ t ∈ Set.Icc (0 : ℝ) tf, asympMacro1 B f₁ (x, t) = 0) ∧
      (∀ x ∈ rectClosed ax bx ay by_, ∀ t ∈ Set.Icc (0 : ℝ) tf, ∀ dt : ℝ,
        numState dt (B (x, t)) (asympExpand2 f₀ f₁ f₂ dt (x, t)) =
          asympMacro0 f₀ (x, t) + (dt ^ 2) • asympMacro2 f₂ (x, t)) := by
  have hsub_oo :=
    (Set.prod_mono (rectOpen_subset_rectClosed ax bx ay by_) Set.Ioo_subset_Icc_self).trans hS_sub
  have hbc0 := fun p d ↦ (bcOrder0Residual_bcReflectMat_eq_zero_iff cK cMu hc (duD p) f₀ p d).mp
  have hbc1 := fun p d ↦ (bcOrder1Residual_bcReflectMat_half_eq_zero_iff cK cMu hc B f₀ f₁ p d).mp
  have hU₁_zero : ∀ x ∈ rectClosed ax bx ay by_, ∀ t ∈ Set.Icc (0 : ℝ) tf,
      asympMacro1 B f₁ (x, t) = 0 := fun x hxm t ht ↦
    eq_zero_of_isFirstOrderSol_dirichlet_box_faces hx hy htf hS_open hS_sub
      (contDiffOn_asympMacro1 hf₁ hB) (isFirstOrderSol_asympMacro1_of_order012 cK cMu hc W
        (isOpen_rectOpen ax bx ay by_) B f₀ f₁ f₂ (hf₀.mono hsub_oo) (hf₁.mono hsub_oo) h1 h2) hic
      (fun y hm s hs ↦ by simpa using hbc1 (planeVec (ax, y), s) .posX (hbc1_left y hm s hs))
      (fun y hm s hs ↦ by simpa using hbc1 (planeVec (bx, y), s) .negX (hbc1_right y hm s hs))
      (fun x1 hm s hs ↦ by simpa using hbc1 (planeVec (x1, ay), s) .posY (hbc1_bot x1 hm s hs))
      (fun x1 hm s hs ↦ by simpa using hbc1 (planeVec (x1, by_), s) .negY (hbc1_top x1 hm s hs))
      hxm ht
  refine ⟨isFirstOrderSol_asympMacro0_of_order01 cK cMu hc W (isOpen_rectOpen ax bx ay by_) B
      f₀ f₁ ((hf₀.of_le (by norm_num)).mono hsub_oo) h0 h1,
    fun y hy s hs ↦ by simpa using hbc0 (planeVec (ax, y), s) .posX (hbc0_left y hy s hs),
    fun y hy s hs ↦ by simpa using hbc0 (planeVec (bx, y), s) .negX (hbc0_right y hy s hs),
    fun x hx' s hs ↦ by simpa using hbc0 (planeVec (x, ay), s) .posY (hbc0_bot x hx' s hs),
    fun x hx' s hs ↦ by simpa using hbc0 (planeVec (x, by_), s) .negY (hbc0_top x hx' s hs),
    hU₁_zero, fun x hxm t ht dt ↦ ?_⟩
  rw [numState_asympExpand2, hU₁_zero x hxm t ht, smul_zero, add_zero]

private def linU (v₁ v₂ : StateVec) (p : Spacetime) : StateVec := (p.1 0) • v₁ + p.2 • v₂
private def linB (kSpd muSpd : ℝ) (v₁ v₂ : StateVec) : Spacetime → StateVec :=
  fun _ ↦ v₂ + fluxX kSpd muSpd v₁
private def linF₀ (kSpd muSpd cSpd : ℝ) (v₁ v₂ : StateVec) : PopField :=
  fun p d ↦ equilPop kSpd muSpd cSpd (linU v₁ v₂ p) d
private def linF₁ (kSpd muSpd cSpd : ℝ) (v₁ v₂ : StateVec) : PopField :=
  fun p d ↦ -(1 / 2 : ℝ) • convDeriv cSpd d (fun q ↦ linF₀ kSpd muSpd cSpd v₁ v₂ q d) p

private lemma lin_ansatz_props (kSpd muSpd : ℝ) {cSpd : ℝ} (hc : cSpd ≠ 0) (v₁ v₂ : StateVec) :
    ContDiff ℝ 2 (linF₀ kSpd muSpd cSpd v₁ v₂) ∧ ContDiff ℝ 1 (linF₁ kSpd muSpd cSpd v₁ v₂) ∧
      ContDiff ℝ 1 (linB kSpd muSpd v₁ v₂) ∧
      (∀ p d', order0Residual kSpd muSpd cSpd 2 (linF₀ kSpd muSpd cSpd v₁ v₂) p d' = 0) ∧
      (∀ p d', order1Residual kSpd muSpd cSpd 2 (fun _ ↦ 0) (linB kSpd muSpd v₁ v₂)
        (linF₀ kSpd muSpd cSpd v₁ v₂) (linF₁ kSpd muSpd cSpd v₁ v₂) p d' = 0) ∧
      (∀ p d', order2Residual kSpd muSpd cSpd 2 (linF₀ kSpd muSpd cSpd v₁ v₂)
        (linF₁ kSpd muSpd cSpd v₁ v₂) 0 p d' = 0) ∧
      (∀ p, asympMacro0 (linF₀ kSpd muSpd cSpd v₁ v₂) p = linU v₁ v₂ p) ∧
      (∀ p, asympMacro1 (linB kSpd muSpd v₁ v₂) (linF₁ kSpd muSpd cSpd v₁ v₂) p = 0) ∧
      (∀ p, partialX (asympMacro0 (linF₀ kSpd muSpd cSpd v₁ v₂)) p = v₁) ∧
      (∀ p, partialY (asympMacro0 (linF₀ kSpd muSpd cSpd v₁ v₂)) p = 0) ∧
      DifferentiableAt ℝ (asympMacro0 (linF₀ kSpd muSpd cSpd v₁ v₂)) (0, 0) := by
  let U := linU v₁ v₂; let B := linB kSpd muSpd v₁ v₂
  let f₀ := linF₀ kSpd muSpd cSpd v₁ v₂; let f₁ := linF₁ kSpd muSpd cSpd v₁ v₂
  have hU_cd : ContDiff ℝ 3 U := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
    contDiff_fst).smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have hf₀_cd : ContDiff ℝ 3 f₀ := contDiff_pi.mpr fun d ↦ by
    have hc0 : ContDiff ℝ 3 (fun p ↦ equilPopCLM kSpd muSpd cSpd d (U p)) :=
      (equilPopCLM kSpd muSpd cSpd d).contDiff.comp hU_cd
    simpa [f₀, linF₀, U, equilPop_eq_clm] using hc0
  have hf₁_cd : ContDiff ℝ 2 f₁ := contDiff_pi.mpr fun d ↦ (contDiff_const (c := -(1 / 2 : ℝ)))
    |>.smul (contDiff_iff_contDiffAt.mpr fun p ↦ ContDiffAt.convDeriv cSpd d
      (contDiff_pi.mp hf₀_cd d).contDiffAt (m := 2) (by norm_num))
  have hm0 : ∀ p, asympMacro0 f₀ p = U p := fun p ↦ sum_equilPop kSpd muSpd cSpd (U p)
  have hfd : ∀ p, HasFDerivAt U (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ∘L
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight v₁) +
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight v₂)) p := fun p ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp p hasFDerivAt_fst).smul_const
      v₁).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).smul_const v₂)
  have hpx : ∀ p, partialX (asympMacro0 f₀) p = v₁ := fun p ↦ by
    rw [funext hm0, partialX_apply, (hfd p).fderiv]; simp [dirX_fst, dirX_snd, dirSpaceX_apply]
  have hpy : ∀ p, partialY (asympMacro0 f₀) p = 0 := fun p ↦ by
    rw [funext hm0, partialY_apply, (hfd p).fderiv]; simp [dirY_fst, dirY_snd, dirSpaceY_apply]
  have hpde : ∀ p, partialT U p + partialX (fun q ↦ fluxX kSpd muSpd (U q)) p +
      partialY (fun q ↦ fluxY kSpd muSpd (U q)) p = B p := fun p ↦ by
    have hUd := hU_cd.differentiable (by norm_num) p
    have hx : partialX (fun q ↦ fluxX kSpd muSpd (U q)) p = fluxX kSpd muSpd (partialX U p) := by
      simp_rw [fluxX_eq_clm]; rw [partialX_apply, partial_comp_clm (fluxXCLM kSpd muSpd) hUd dirX]
      rfl
    have hy : partialY (fun q ↦ fluxY kSpd muSpd (U q)) p = fluxY kSpd muSpd (partialY U p) := by
      simp_rw [fluxY_eq_clm]; rw [partialY_apply, partial_comp_clm (fluxYCLM kSpd muSpd) hUd dirY]
      rfl
    have hpt : partialT U p = v₂ := by
      rw [partialT_apply, (hfd p).fderiv]; simp [dirT_fst, dirT_snd]
    have hpxU : partialX U p = v₁ := by simpa [funext hm0] using hpx p
    have hpyU : partialY U p = 0 := by simpa [funext hm0] using hpy p
    have hf0 : fluxY kSpd muSpd 0 = 0 := by ext k; fin_cases k <;> simp
    rw [hpt, hx, hy, hpxU, hpyU, hf0, add_zero]; rfl
  have hm1 : ∀ p, asympMacro1 B f₁ p = 0 := fun p ↦ by
    rw [asympMacro1_apply, show ∑ d : VelDir, f₁ p d = -(1 / 2 : ℝ) • B p by
      simp only [f₁, linF₁, ← Finset.smul_sum]
      change -(1 / 2 : ℝ) • ∑ d : VelDir, convDeriv cSpd d
        (fun q ↦ equilPop kSpd muSpd cSpd (U q) d) p = _
      rw [sum_convDeriv_equilPop kSpd muSpd hc (hU_cd.differentiable (by norm_num) p), hpde p]]
    ext k; simp
  have h0 : ∀ p d', order0Residual kSpd muSpd cSpd 2 f₀ p d' = 0 := fun p d' ↦ by
    rw [order0Residual_apply, hm0]; simp [f₀, linF₀, U]
  have h1 : ∀ p d', order1Residual kSpd muSpd cSpd 2 (fun _ ↦ 0) B f₀ f₁ p d' = 0 := fun p d' ↦ by
    simp only [order1Residual_apply, hm1 p, equilPop_eq_clm, map_zero, zero_sub, sub_self,
      zero_mul, zero_smul, add_zero]; ext k; simp [f₁, linF₁]; ring
  have h2 : ∀ p d', order2Residual kSpd muSpd cSpd 2 f₀ f₁ 0 p d' = 0 := fun p d' ↦ by
    rw [order2Residual_eq_zero_iff_two kSpd muSpd cSpd (fun _ ↦ 0) B f₀ f₁ 0 isOpen_univ
      (Set.mem_univ p) d' (hf₀_cd.of_le (by norm_num)).contDiffOn
      (hf₁_cd.differentiable (by norm_num) p) (fun q _ d'' ↦ h1 q d''), funext hm1]
    simp [asympMacro2_apply, equilPop_eq_clm, convDeriv_apply, partialT_apply,
      partialX_apply, partialY_apply]
  exact ⟨hf₀_cd.of_le (by norm_num), hf₁_cd.of_le (by norm_num), contDiff_const, h0, h1, h2, hm0,
    hm1, hpx, hpy, (funext hm0 : asympMacro0 f₀ = U) ▸ hU_cd.differentiable (by norm_num) (0, 0)⟩

/-- Joint intended-domain non-vacuity witness: explicit CFL-satisfying smooth polynomial state
`U₀(x, t) = x₀ e₂ + t e₀` and nonzero boundary velocity `duD = (t, 0)` satisfying all hypotheses
of `prop_consistency_dbc` and `dirichlet_box_second_order_consistency`. -/
theorem exists_nonzero_boundary_consistency_witness :
    ∃ (cK cMu c : ℝ) (W : VelDir → ℝ) (B : Spacetime → StateVec)
      (duD : Spacetime → EuclideanSpace ℝ (Fin 2)) (f₀ f₁ f₂ : PopField),
      0 < cK ∧ 0 < cMu ∧ 0 < c ∧ 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c ∧
      ContDiff ℝ 2 f₀ ∧ ContDiff ℝ 1 f₁ ∧ ContDiff ℝ 1 B ∧
      (∀ p d, order0Residual cK cMu c 2 f₀ p d = 0) ∧
      (∀ p d, order1Residual cK cMu c 2 W B f₀ f₁ p d = 0) ∧
      (∀ p d, order2Residual cK cMu c 2 f₀ f₁ f₂ p d = 0) ∧
      (∀ p d, bcOrder0Residual cK cMu c bcReflectMat (bcSourceVec cK cMu c d (duD p)) f₀ p d = 0) ∧
      (∀ p d, bcOrder1Residual cK cMu c bcReflectMat (1 / 2) B f₀ f₁ p d = 0) ∧
      (∀ x, asympMacro1 B f₁ (x, 0) = 0) ∧
      asympMacro0 f₀ (dirSpaceX, (1 / 2 : ℝ)) ≠ 0 ∧ duD (dirSpaceX, (1 / 2 : ℝ)) ≠ 0 ∧
      (∀ p d, ∃ C ≥ 0, ∀ dt ∈ Set.Icc (0 : ℝ) 1,
        ‖bcStepResidual cK cMu c bcReflectMat (bcSourceVec cK cMu c d (duD p)) (1 / 2) dt W B
          (asympExpand2 f₀ f₁ f₂ dt) p d‖ ≤ C * dt ^ 2) := by
  let v₁ : StateVec := EuclideanSpace.single 2 1; let v₂ : StateVec := EuclideanSpace.single 0 1
  obtain ⟨hf₀, hf₁, hB, h0, h1, h2, hm0, hm1, _⟩ :=
    lin_ansatz_props (11 / 10) (2 / 5) (by norm_num : (5 / 2 : ℝ) ≠ 0) v₁ v₂
  let duD : Spacetime → EuclideanSpace ℝ (Fin 2) := fun p ↦ dispVel (linU v₁ v₂ p)
  have hbc0 : ∀ p d, bcOrder0Residual (11 / 10) (2 / 5) (5 / 2) bcReflectMat
      (bcSourceVec (11 / 10) (2 / 5) (5 / 2) d (duD p)) (linF₀ (11 / 10) (2 / 5) (5 / 2) v₁ v₂)
      p d = 0 := fun p d ↦ (bcOrder0Residual_bcReflectMat_eq_zero_iff (11 / 10) (2 / 5)
    (by norm_num) (duD p) _ p d).mpr ((bcOperator_eq_bcSourceMat_iff (11 / 10) (2 / 5) (-(d.ix : ℝ))
    (-(d.jy : ℝ)) _ (duD p)).mpr (by rw [hm0]; exact ⟨rfl, rfl⟩))
  have hbc1 : ∀ p d, bcOrder1Residual (11 / 10) (2 / 5) (5 / 2) bcReflectMat (1 / 2)
      (linB (11 / 10) (2 / 5) v₁ v₂) (linF₀ (11 / 10) (2 / 5) (5 / 2) v₁ v₂)
      (linF₁ (11 / 10) (2 / 5) (5 / 2) v₁ v₂) p d = 0 := fun p d ↦
    (bcOrder1Residual_bcReflectMat_half_eq_zero_iff (11 / 10) (2 / 5) (by norm_num) _ _ _ p d).mpr
      (by rw [hm1]; ext k; fin_cases k <;> simp [bcOperator_apply])
  refine ⟨11 / 10, 2 / 5, 5 / 2, (fun _ ↦ 0), linB (11 / 10) (2 / 5) v₁ v₂, duD,
    linF₀ (11 / 10) (2 / 5) (5 / 2) v₁ v₂, linF₁ (11 / 10) (2 / 5) (5 / 2) v₁ v₂, 0,
    by norm_num, by norm_num, by norm_num, sample_cfl, hf₀, hf₁, hB, h0, h1, h2, hbc0, hbc1,
    fun x ↦ hm1 (x, 0), ?_, ?_, fun p d ↦ exists_norm_bcStepResidual_asympExpand2_le (11 / 10)
      (2 / 5) (5 / 2) bcReflectMat _ (1 / 2) 1 (fun _ ↦ 0) _ _ _ 0 isOpen_univ p d one_pos
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) hf₀.contDiffOn hf₁.contDiffOn
      continuousOn_const (fun q _ d' ↦ h0 q d') (fun q _ d' ↦ h1 q d') (hbc0 p d) (hbc1 p d)⟩
  · intro hc0; have hk := congrArg (fun v : StateVec ↦ v 0) hc0
    rw [hm0] at hk; simp [linU, v₁, v₂] at hk
  · intro hc0; have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc0
    simp [duD, linU, v₁, v₂] at hk

private def ceF₀ := linF₀ (11 / 10) (2 / 5) (5 / 2) (EuclideanSpace.single 0 1)
  (-fluxX (11 / 10) (2 / 5) (EuclideanSpace.single 0 1))
private def ceF₁ := linF₁ (11 / 10) (2 / 5) (5 / 2) (EuclideanSpace.single 0 1)
  (-fluxX (11 / 10) (2 / 5) (EuclideanSpace.single 0 1))
private lemma ce_props : ContDiff ℝ 2 ceF₀ ∧ ContDiff ℝ 1 ceF₁ ∧
    (∀ p d', order0Residual (11 / 10) (2 / 5) (5 / 2) 2 ceF₀ p d' = 0) ∧
    (∀ p d', order1Residual (11 / 10) (2 / 5) (5 / 2) 2 (fun _ ↦ 0) 0 ceF₀ ceF₁ p d' = 0) ∧
    (∀ p, asympMacro0 ceF₀ p = linU (EuclideanSpace.single 0 1)
      (-fluxX (11 / 10) (2 / 5) (EuclideanSpace.single 0 1)) p) ∧
    (∀ p, asympMacro1 0 ceF₁ p = 0) ∧
    (∀ p, partialX (asympMacro0 ceF₀) p = EuclideanSpace.single 0 1) ∧
    (∀ p, partialY (asympMacro0 ceF₀) p = 0) ∧ DifferentiableAt ℝ (asympMacro0 ceF₀) (0, 0) := by
  have hB0 : linB (11 / 10) (2 / 5) (EuclideanSpace.single 0 1)
      (-fluxX (11 / 10) (2 / 5) (EuclideanSpace.single 0 1)) = 0 := funext fun _ ↦ neg_add_cancel _
  obtain ⟨hf₀, hf₁, _, h0, h1, _, hm0, hm1, hpx, hpy, hd⟩ := lin_ansatz_props (11 / 10) (2 / 5)
    (by norm_num : (5 / 2 : ℝ) ≠ 0) (EuclideanSpace.single 0 1)
    (-fluxX (11 / 10) (2 / 5) (EuclideanSpace.single 0 1))
  rw [hB0] at h1 hm1; exact ⟨hf₀, hf₁, h0, h1, hm0, hm1, hpx, hpy, hd⟩

/-- Counterexample for `\label{eq:abb1}` (`main.tex`,
`arXiv:2408.01081`): under the CFL-satisfying witness `cK = 11 / 10`, `cMu = 2 / 5`, `c = 5 / 2`,
`q = 1`, `d = .posX`, `U₀(x, y, t) = x₀ • e₀ - t • Φ_x(e₀)`, `B = 0`, `f₀ = f₀^{eq}`, and
`f₁ = -(1 / 2) • convDeriv f₀`, `bcOrder1Residual` at `D = -1` equals `(5 / 8) • e₀`, whereas
the printed expression `(1 / 2) • U₁ + (1 / 8 * (q - 1 / 2)) • (i ∂_x U₀ + j ∂_y U₀)` equals
`(1 / 16) • e₀ ≠ (5 / 8) • e₀`. -/
theorem errata_abb1_coefficient_counterexample :
    ∃ (cK cMu c q : ℝ) (W : VelDir → ℝ) (B : Spacetime → StateVec) (S : StateVec)
      (f₀ f₁ : PopField) (p_b : Spacetime) (d : VelDir),
      0 < cK ∧ 0 < cMu ∧ 0 < c ∧ 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c ∧
      ContDiff ℝ 2 f₀ ∧ ContDiff ℝ 1 f₁ ∧
      (∀ p d', order0Residual cK cMu c 2 f₀ p d' = 0) ∧
      (∀ p d', order1Residual cK cMu c 2 W B f₀ f₁ p d' = 0) ∧
      deriv (fun dt ↦ bcStepResidual cK cMu c (-1) S q dt W B
        (asympExpand2 f₀ f₁ 0 dt) p_b d) 0 = bcOrder1Residual cK cMu c (-1) q B f₀ f₁ p_b d ∧
      bcOrder1Residual cK cMu c (-1) q B f₀ f₁ p_b d =
        (5 / 8 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) ∧
      ((1 / 2 : ℝ) • asympMacro1 B f₁ p_b + (1 / 8 * (q - 1 / 2 : ℝ)) •
        ((d.ix : ℝ) • partialX (asympMacro0 f₀) p_b +
          (d.jy : ℝ) • partialY (asympMacro0 f₀) p_b)) =
        (1 / 16 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) ∧
      bcOrder1Residual cK cMu c (-1) q B f₀ f₁ p_b d ≠
        ((1 / 2 : ℝ) • asympMacro1 B f₁ p_b + (1 / 8 * (q - 1 / 2 : ℝ)) •
          ((d.ix : ℝ) • partialX (asympMacro0 f₀) p_b +
            (d.jy : ℝ) • partialY (asympMacro0 f₀) p_b)) := by
  obtain ⟨hf₀, hf₁, h0, h1, _, hm1, hpx, hpy, hU₀_diff⟩ := ce_props
  have hbc : bcOrder1Residual (11 / 10) (2 / 5) (5 / 2) (-1) 1 0 ceF₀ ceF₁ (0, 0) .posX =
      (5 / 8 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [bcOrder1Residual_neg_one (11 / 10) (2 / 5) (5 / 2) 1 0 ceF₀ ceF₁ (0, 0) .posX hU₀_diff,
      hm1, hpx, hpy]; ext k; fin_cases k <;> simp; norm_num
  have hpr : (1 / 2 : ℝ) • asympMacro1 0 ceF₁ (0, 0) + (1 / 8 * ((1 : ℝ) - 1 / 2 : ℝ)) •
      ((VelDir.posX.ix : ℝ) • partialX (asympMacro0 ceF₀) (0, 0) +
        (VelDir.posX.jy : ℝ) • partialY (asympMacro0 ceF₀) (0, 0)) =
      (1 / 16 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [hm1, hpx, hpy]; ext k; fin_cases k <;> simp; norm_num
  refine ⟨11 / 10, 2 / 5, 5 / 2, 1, (fun _ ↦ 0), 0, 0, ceF₀, ceF₁, (0, 0), .posX,
    by norm_num, by norm_num, by norm_num, sample_cfl, hf₀, hf₁, h0, h1,
    (bcStepResidual_deriv0_and_deriv1 (11 / 10) (2 / 5) (5 / 2) (-1) 0 1 (fun _ ↦ 0) 0 ceF₀ ceF₁ 0
      isOpen_univ (Set.mem_univ (0, 0)) .posX (hf₀.contDiffOn.of_le (by norm_num))
      hf₁.continuous.continuousAt continuousAt_const (fun r _ d' ↦ h0 r d')
      (fun r _ d' ↦ h1 r d')).2.2, hbc, hpr, ?_⟩
  rw [hbc, hpr]; intro heq
  have hk := congrArg (fun v : StateVec ↦ v 0) heq; simp at hk; norm_num at hk

/-- Counterexample for `\label{eq:bb1}` (`main.tex`,
`arXiv:2408.01081`): under the same CFL-satisfying witness with `D = 1`, `bcOrder1Residual`
equals `(1 / 2) • Φ_x(e₀)`, whereas the printed expression `(i Φ_x(U₁) + j Φ_y(U₁)) +
(1 / 4 * (q - 1 / 2)) • (i² Φ_x(∂_x U₀) + j² Φ_y(∂_y U₀))` equals `(1 / 8) • Φ_x(e₀) ≠
(1 / 2) • Φ_x(e₀)`. -/
theorem errata_bb1_coefficient_counterexample :
    ∃ (cK cMu c q : ℝ) (W : VelDir → ℝ) (B : Spacetime → StateVec) (S : StateVec)
      (f₀ f₁ : PopField) (p_b : Spacetime) (d : VelDir),
      0 < cK ∧ 0 < cMu ∧ 0 < c ∧ 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c ∧
      ContDiff ℝ 2 f₀ ∧ ContDiff ℝ 1 f₁ ∧
      (∀ p d', order0Residual cK cMu c 2 f₀ p d' = 0) ∧
      (∀ p d', order1Residual cK cMu c 2 W B f₀ f₁ p d' = 0) ∧
      deriv (fun dt ↦ bcStepResidual cK cMu c 1 S q dt W B
        (asympExpand2 f₀ f₁ 0 dt) p_b d) 0 = bcOrder1Residual cK cMu c 1 q B f₀ f₁ p_b d ∧
      bcOrder1Residual cK cMu c 1 q B f₀ f₁ p_b d =
        (1 / 2 : ℝ) • fluxX cK cMu (EuclideanSpace.single 0 (1 : ℝ)) ∧
      (((d.ix : ℝ) • fluxX cK cMu (asympMacro1 B f₁ p_b) +
          (d.jy : ℝ) • fluxY cK cMu (asympMacro1 B f₁ p_b)) +
        (1 / 4 * (q - 1 / 2 : ℝ)) •
          (((d.ix : ℝ) ^ 2) • fluxX cK cMu (partialX (asympMacro0 f₀) p_b) +
            ((d.jy : ℝ) ^ 2) • fluxY cK cMu (partialY (asympMacro0 f₀) p_b))) =
        (1 / 8 : ℝ) • fluxX cK cMu (EuclideanSpace.single 0 (1 : ℝ)) ∧
      bcOrder1Residual cK cMu c 1 q B f₀ f₁ p_b d ≠
        (((d.ix : ℝ) • fluxX cK cMu (asympMacro1 B f₁ p_b) +
            (d.jy : ℝ) • fluxY cK cMu (asympMacro1 B f₁ p_b)) +
          (1 / 4 * (q - 1 / 2 : ℝ)) •
            (((d.ix : ℝ) ^ 2) • fluxX cK cMu (partialX (asympMacro0 f₀) p_b) +
              ((d.jy : ℝ) ^ 2) • fluxY cK cMu (partialY (asympMacro0 f₀) p_b))) := by
  obtain ⟨hf₀, hf₁, h0, h1, _, hm1, hpx, hpy, hU₀_diff⟩ := ce_props
  have hbc : bcOrder1Residual (11 / 10) (2 / 5) (5 / 2) 1 1 0 ceF₀ ceF₁ (0, 0) .posX =
      (1 / 2 : ℝ) • fluxX (11 / 10) (2 / 5) (EuclideanSpace.single 0 1) := by
    rw [bcOrder1Residual_one (11 / 10) (2 / 5) (by norm_num) 1 0 ceF₀ ceF₁ (0, 0) .posX hU₀_diff,
      hm1, hpx, hpy]; ext k; (fin_cases k <;> simp); all_goals norm_num
  have hpr : (((VelDir.posX.ix : ℝ) • fluxX (11 / 10) (2 / 5) (asympMacro1 0 ceF₁ (0, 0)) +
        (VelDir.posX.jy : ℝ) • fluxY (11 / 10) (2 / 5) (asympMacro1 0 ceF₁ (0, 0))) +
      (1 / 4 * ((1 : ℝ) - 1 / 2 : ℝ)) • (((VelDir.posX.ix : ℝ) ^ 2) • fluxX (11 / 10) (2 / 5)
        (partialX (asympMacro0 ceF₀) (0, 0)) + ((VelDir.posX.jy : ℝ) ^ 2) • fluxY (11 / 10)
          (2 / 5) (partialY (asympMacro0 ceF₀) (0, 0)))) =
      (1 / 8 : ℝ) • fluxX (11 / 10) (2 / 5) (EuclideanSpace.single 0 1) := by
    rw [hm1, hpx, hpy]; ext k; (fin_cases k <;> simp); all_goals norm_num
  refine ⟨11 / 10, 2 / 5, 5 / 2, 1, (fun _ ↦ 0), 0, 0, ceF₀, ceF₁, (0, 0), .posX,
    by norm_num, by norm_num, by norm_num, sample_cfl, hf₀, hf₁, h0, h1,
    (bcStepResidual_deriv0_and_deriv1 (11 / 10) (2 / 5) (5 / 2) 1 0 1 (fun _ ↦ 0) 0 ceF₀ ceF₁ 0
      isOpen_univ (Set.mem_univ (0, 0)) .posX (hf₀.contDiffOn.of_le (by norm_num))
      hf₁.continuous.continuousAt continuousAt_const (fun r _ d' ↦ h0 r d')
      (fun r _ d' ↦ h1 r d')).2.2, hbc, hpr, ?_⟩
  rw [hbc, hpr]; intro heq
  have hk := congrArg (fun v : StateVec ↦ v 2) heq; simp at hk

/-- Counterexample for `\label{eq:bb0}` (`main.tex`,
`arXiv:2408.01081`): under the CFL-satisfying witness with `c = 5 / 2`, `bcOrder0Residual` at
`D = 1` differs from the printed expression `i Φ_x(U₀) + j Φ_y(U₀) - S` which omits `1 / c`. -/
theorem errata_bb0_coefficient_counterexample :
    ∃ (cK cMu c : ℝ) (S : StateVec) (f₀ : PopField) (p_b : Spacetime) (d : VelDir),
      0 < cK ∧ 0 < cMu ∧ 0 < c ∧ 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c ∧
      (∀ p d', order0Residual cK cMu c 2 f₀ p d' = 0) ∧
      bcOrder0Residual cK cMu c 1 S f₀ p_b d ≠
        ((d.ix : ℝ) • fluxX cK cMu (asympMacro0 f₀ p_b) +
          (d.jy : ℝ) • fluxY cK cMu (asympMacro0 f₀ p_b)) - S := by
  obtain ⟨_, _, h0, _, hm0, _⟩ := ce_props
  refine ⟨11 / 10, 2 / 5, 5 / 2, 0, ceF₀, (dirSpaceX, 0), .posX,
    by norm_num, by norm_num, by norm_num, sample_cfl, h0, ?_⟩
  rw [bcOrder0Residual_one (11 / 10) (2 / 5) (by norm_num), hm0]; intro heq
  have hk := congrArg (fun v : StateVec ↦ v 2) heq
  simp [linU] at hk; norm_num at hk

end EndToEndAndErrata
end Papers.arxiv_2408_01081.Elastodynamics
end
