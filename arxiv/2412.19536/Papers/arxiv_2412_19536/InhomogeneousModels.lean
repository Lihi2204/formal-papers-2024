module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Bryukhov, "Potential Vector Fields
   in $\mathbb R^3$ and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb R)$",
   arXiv:2412.19536v2, https://arxiv.org/abs/2412.19536. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19536.PreliminariesGradient

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytic Models of Potential Velocity Fields in Some Special Layered Media

This module formalizes Section 3 (parts 1, 3, and 4; Section 3.2 on separation of variables is in
`InhomogeneousModes`) of Dmitry Bryukhov, *"Potential Vector Fields in $\mathbb{R}^3$ and
$\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb{R})$"* (`arXiv:2412.19536v2`,
`Bryukhov-arXiv-15Sep26-3D.tex` lines 786–860 and 966–1061), under standard Lean axioms.

## Main declarations

* `biplanarDensity`, `IsBiplanarCRTripleOn`, `IsBiplanarExpandedContinuityOn`,
  `biplanarPowerDensity`, `IsBihyperbolicPotentialOn`, `IsBihyperbolicCRTripleOn`,
  `IsBihyperbolicHarmonicPotential`, `bihyperbolicQuarterSpace`: biplanarly layered mass density
  $\phi(x_1, x_2) = \phi_1(x_1)\,\phi_2(x_2)$, power-law specialization
  $x_1^{-\alpha_1} x_2^{-\alpha_2}$, $(\alpha_1, \alpha_2)$-bihyperbolic harmonic potentials, and
  the canonical simply connected quarter-space $\{x \in \mathbb{R}^3 \mid x_1 > 0, x_2 > 0\}$.
* `not_biplanar_continuity_without_cross_factors`,
  `not_biplanar_unscaled_equations_always_hold`: counterexample and universal negation showing
  that the paper's unscaled biplanar equations (missing the cross factors $\phi_2(x_2)$ and
  $\phi_1(x_1)$) fail in general even under all standing domain, positivity, and smoothness
  hypotheses.
* `IsWeinsteinPotentialOn`, `IsHyperbolicHarmonicPotential`, `IsModifiedHarmonicFunction`,
  `exists_isHyperbolicHarmonicPotential`, `exists_isModifiedHarmonicFunction`:
  the three-dimensional Weinstein equation, $\alpha_2$-hyperbolic harmonic potentials, and
  $(-\alpha_2)$-modified harmonic functions with non-vacuity witnesses.
* `bihyperbolic_isAxialHyperbolic_iff_meridional`, `cylToVec3`,
  `cylindrical_axial_and_bihyperbolic_pde_eq`,
  `bihyperbolic_isAxialHyperbolic_iff_angular_deriv_zero`: Propositions 2 and 3 (First and Second
  Criteria) characterizing when an $(\alpha_1, \alpha_2)$-bihyperbolic harmonic potential on
  $\Lambda \subset \{x_1 > 0, x_2 > 0\}$ is an $(\alpha_1 + \alpha_2)$-axial-hyperbolic harmonic
  potential.

## Source correspondence

* Section 3 (`sec3`, lines 786–1061):
  - Biplanar media & power-law bihyperbolic systems (lines 793–859):
    `biplanarDensity`, `isWeightedPotentialFieldOn_biplanarDensity_iff`,
    `isContinuityPotentialOn_biplanarDensity_iff`, `biplanarPowerDensity`,
    `isBihyperbolicPotentialOn_iff_continuity`, `IsBihyperbolicHarmonicPotential`.
  - Weinstein & modified harmonic potentials (lines 966–987):
    `IsWeinsteinPotentialOn`, `IsHyperbolicHarmonicPotential`, `IsModifiedHarmonicFunction`,
    `exists_isHyperbolicHarmonicPotential`, `exists_isModifiedHarmonicFunction`.
  - First and Second Criteria (Propositions 2–3, lines 989–1061):
    `bihyperbolic_isAxialHyperbolic_iff_meridional`, `cylToVec3`,
    `cylindrical_axial_and_bihyperbolic_pde_eq`,
    `bihyperbolic_isAxialHyperbolic_iff_angular_deriv_zero`.

## Formalization notes

* Biplanar equations (`Bryukhov-arXiv-15Sep26-3D.tex` lines 804–823): equations
  `Bryukhov-3-hyperbolic-3` (lines 804–815) and `alpha_1,2-biplanar` (lines 818–823) omit the
  cross factors $\phi_2(x_2)$ on $\phi_1'(x_1)$ and $\phi_1(x_1)$ on $\phi_2'(x_2)$
  (`not_biplanar_continuity_without_cross_factors`,
  `not_biplanar_unscaled_equations_always_hold`).
-/

public section
noncomputable section

open Laplacian Set Filter
open scoped Gradient Topology

namespace Papers.arxiv_2412_19536

private def coordCLM3 (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ### 1. Biplanarly Layered Media and $(\alpha_1, \alpha_2)$-Bihyperbolic Potentials -/

/-- Mass density $\phi(x_0, x_1, x_2) = \phi_1(x_1)\,\phi_2(x_2)$ of a biplanarly layered
medium. -/
def biplanarDensity (ϕ₁ ϕ₂ : ℝ → ℝ) (x : Vec3) : ℝ := ϕ₁ (x 1) * ϕ₂ (x 2)

/-- Unfolding lemma for `biplanarDensity`. -/
@[simp, grind =]
theorem biplanarDensity_def (ϕ₁ ϕ₂ : ℝ → ℝ) (x : Vec3) :
    biplanarDensity ϕ₁ ϕ₂ x = ϕ₁ (x 1) * ϕ₂ (x 2) := by rfl

/-- Biplanar Cauchy–Riemann-type system for $u = (V_0, -V_1, -V_2)$ with mass density
$\phi(x_1, x_2) = \phi_1(x_1)\,\phi_2(x_2)$ (with exact cross factors $\phi_2(x_2)\phi_1'(x_1)$
and $\phi_1(x_1)\phi_2'(x_2)$). -/
def IsBiplanarCRTripleOn (ϕ₁ ϕ₂ : ℝ → ℝ) (u : Vec3 → Vec3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω,
    ϕ₁ (x 1) * ϕ₂ (x 2) * (partialDeriv 0 (fun y ↦ u y 0) x -
      partialDeriv 1 (fun y ↦ u y 1) x - partialDeriv 2 (fun y ↦ u y 2) x) -
      (ϕ₂ (x 2) * deriv ϕ₁ (x 1) * u x 1 + ϕ₁ (x 1) * deriv ϕ₂ (x 2) * u x 2) = 0 ∧
    partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
    partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
    partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x

/-- Unfolding lemma for `IsBiplanarCRTripleOn`. -/
theorem isBiplanarCRTripleOn_def (ϕ₁ ϕ₂ : ℝ → ℝ) (u : Vec3 → Vec3) (Ω : Set Vec3) :
    IsBiplanarCRTripleOn ϕ₁ ϕ₂ u Ω ↔
      ∀ x ∈ Ω,
        ϕ₁ (x 1) * ϕ₂ (x 2) * (partialDeriv 0 (fun y ↦ u y 0) x -
          partialDeriv 1 (fun y ↦ u y 1) x - partialDeriv 2 (fun y ↦ u y 2) x) -
          (ϕ₂ (x 2) * deriv ϕ₁ (x 1) * u x 1 + ϕ₁ (x 1) * deriv ϕ₂ (x 2) * u x 2) = 0 ∧
        partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
        partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
        partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x :=
  by exact Iff.rfl

/-- Expanded continuity PDE for a biplanar density $\phi(x_1, x_2) = \phi_1(x_1)\,\phi_2(x_2)$
with exact cross factors $\phi_2(x_2)\phi_1'(x_1)\partial_1 h +
\phi_1(x_1)\phi_2'(x_2)\partial_2 h$. -/
def IsBiplanarExpandedContinuityOn (ϕ₁ ϕ₂ : ℝ → ℝ) (h : Vec3 → ℝ) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω,
    ϕ₁ (x 1) * ϕ₂ (x 2) * (Δ h) x +
      ϕ₂ (x 2) * deriv ϕ₁ (x 1) * partialDeriv 1 h x +
      ϕ₁ (x 1) * deriv ϕ₂ (x 2) * partialDeriv 2 h x = 0

/-- Unfolding lemma for `IsBiplanarExpandedContinuityOn`. -/
theorem isBiplanarExpandedContinuityOn_def (ϕ₁ ϕ₂ : ℝ → ℝ) (h : Vec3 → ℝ) (Ω : Set Vec3) :
    IsBiplanarExpandedContinuityOn ϕ₁ ϕ₂ h Ω ↔
      ∀ x ∈ Ω,
        ϕ₁ (x 1) * ϕ₂ (x 2) * (Δ h) x +
          ϕ₂ (x 2) * deriv ϕ₁ (x 1) * partialDeriv 1 h x +
          ϕ₁ (x 1) * deriv ϕ₂ (x 2) * partialDeriv 2 h x = 0 :=
  by exact Iff.rfl

private lemma contDiffAt_biplanarDensity {ϕ₁ ϕ₂ : ℝ → ℝ} {x : Vec3}
    (hϕ₁ : ContDiffAt ℝ 1 ϕ₁ (x 1)) (hϕ₂ : ContDiffAt ℝ 1 ϕ₂ (x 2)) :
    ContDiffAt ℝ 1 (biplanarDensity ϕ₁ ϕ₂) x := by
  have h1 : ContDiffAt ℝ 1 (fun y : Vec3 ↦ ϕ₁ (coordCLM3 1 y)) x :=
    hϕ₁.comp x (coordCLM3 1).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun y : Vec3 ↦ ϕ₂ (coordCLM3 2 y)) x :=
    hϕ₂.comp x (coordCLM3 2).contDiff.contDiffAt
  exact h1.mul h2

private lemma partialDeriv_biplanarDensity {ϕ₁ ϕ₂ : ℝ → ℝ} {x : Vec3}
    (hϕ₁ : DifferentiableAt ℝ ϕ₁ (x 1)) (hϕ₂ : DifferentiableAt ℝ ϕ₂ (x 2)) :
    partialDeriv 0 (biplanarDensity ϕ₁ ϕ₂) x = 0 ∧
      partialDeriv 1 (biplanarDensity ϕ₁ ϕ₂) x = ϕ₂ (x 2) * deriv ϕ₁ (x 1) ∧
      partialDeriv 2 (biplanarDensity ϕ₁ ϕ₂) x = ϕ₁ (x 1) * deriv ϕ₂ (x 2) := by
  have hc1 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1) x := (coordCLM3 1).differentiableAt
  have hc2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2) x := (coordCLM3 2).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : Vec3 ↦ ϕ₁ (y 1)) x := hϕ₁.comp x hc1
  have h2 : DifferentiableAt ℝ (fun y : Vec3 ↦ ϕ₂ (y 2)) x := hϕ₂.comp x hc2
  have hp10 : partialDeriv 0 (fun y : Vec3 ↦ ϕ₁ (y 1)) x = 0 := by
    rw [partialDeriv_comp_real 0 hϕ₁ hc1, partialDeriv_coord_ne (by decide), mul_zero]
  have hp11 : partialDeriv 1 (fun y : Vec3 ↦ ϕ₁ (y 1)) x = deriv ϕ₁ (x 1) := by
    rw [partialDeriv_comp_real 1 hϕ₁ hc1, partialDeriv_coord_same, mul_one]
  have hp12 : partialDeriv 2 (fun y : Vec3 ↦ ϕ₁ (y 1)) x = 0 := by
    rw [partialDeriv_comp_real 2 hϕ₁ hc1, partialDeriv_coord_ne (by decide), mul_zero]
  have hp20 : partialDeriv 0 (fun y : Vec3 ↦ ϕ₂ (y 2)) x = 0 := by
    rw [partialDeriv_comp_real 0 hϕ₂ hc2, partialDeriv_coord_ne (by decide), mul_zero]
  have hp21 : partialDeriv 1 (fun y : Vec3 ↦ ϕ₂ (y 2)) x = 0 := by
    rw [partialDeriv_comp_real 1 hϕ₂ hc2, partialDeriv_coord_ne (by decide), mul_zero]
  have hp22 : partialDeriv 2 (fun y : Vec3 ↦ ϕ₂ (y 2)) x = deriv ϕ₂ (x 2) := by
    rw [partialDeriv_comp_real 2 hϕ₂ hc2, partialDeriv_coord_same, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · change partialDeriv 0 (fun y : Vec3 ↦ ϕ₁ (y 1) * ϕ₂ (y 2)) x = 0
    rw [partialDeriv_mul 0 h1 h2, hp10, hp20]; ring
  · change partialDeriv 1 (fun y : Vec3 ↦ ϕ₁ (y 1) * ϕ₂ (y 2)) x = ϕ₂ (x 2) * deriv ϕ₁ (x 1)
    rw [partialDeriv_mul 1 h1 h2, hp11, hp21]; ring
  · change partialDeriv 2 (fun y : Vec3 ↦ ϕ₁ (y 1) * ϕ₂ (y 2)) x = ϕ₁ (x 1) * deriv ϕ₂ (x 2)
    rw [partialDeriv_mul 2 h1 h2, hp12, hp22]; ring

/-- Equivalence between the weighted potential system with biplanar density $\phi_1(x_1)\phi_2(x_2)$
and the biplanar Cauchy–Riemann-type system for `conjField3 V`. -/
theorem isWeightedPotentialFieldOn_biplanarDensity_iff {ϕ₁ ϕ₂ : ℝ → ℝ} {V : Vec3 → Vec3}
    {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (hϕ₁ : ∀ x ∈ Ω, ContDiffAt ℝ 1 ϕ₁ (x 1))
    (hϕ₂ : ∀ x ∈ Ω, ContDiffAt ℝ 1 ϕ₂ (x 2))
    (hV : ContDiffOn ℝ 1 V Ω) :
    IsWeightedPotentialFieldOn (biplanarDensity ϕ₁ ϕ₂) V Ω ↔
      IsBiplanarCRTripleOn ϕ₁ ϕ₂ (conjField3 V) Ω := by
  have hϕ : ContDiffOn ℝ 1 (biplanarDensity ϕ₁ ϕ₂) Ω := fun x hx ↦
    (contDiffAt_biplanarDensity (hϕ₁ x hx) (hϕ₂ x hx)).contDiffWithinAt
  rw [isWeightedPotentialFieldOn_iff_isWeightedCRTripleOn_conjField3 hΩ hϕ hV]
  refine forall₂_congr fun x hx ↦ ?_
  obtain ⟨hp0, hp1, hp2⟩ := partialDeriv_biplanarDensity
    ((hϕ₁ x hx).differentiableAt one_ne_zero) ((hϕ₂ x hx).differentiableAt one_ne_zero)
  simp only [biplanarDensity_def, hp0, hp1, hp2]
  constructor <;> (rintro ⟨h0, h1, h2, h3⟩; exact ⟨by linarith, h1, h2, h3⟩)

/-- Equivalence between the biplanar continuity PDE $\mathrm{div}(\phi_1 \phi_2 \nabla h) = 0$ and
its expanded form `IsBiplanarExpandedContinuityOn ϕ₁ ϕ₂ h Ω`. -/
theorem isContinuityPotentialOn_biplanarDensity_iff {ϕ₁ ϕ₂ : ℝ → ℝ} {h : Vec3 → ℝ}
    {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (hϕ₁ : ∀ x ∈ Ω, ContDiffAt ℝ 1 ϕ₁ (x 1))
    (hϕ₂ : ∀ x ∈ Ω, ContDiffAt ℝ 1 ϕ₂ (x 2))
    (hh : ContDiffOn ℝ 2 h Ω) :
    IsContinuityPotentialOn (biplanarDensity ϕ₁ ϕ₂) h Ω ↔
      IsBiplanarExpandedContinuityOn ϕ₁ ϕ₂ h Ω := by
  have hϕ : ContDiffOn ℝ 1 (biplanarDensity ϕ₁ ϕ₂) Ω := fun x hx ↦
    (contDiffAt_biplanarDensity (hϕ₁ x hx) (hϕ₂ x hx)).contDiffWithinAt
  rw [isContinuityPotentialOn_iff_expanded hΩ hϕ hh]
  refine forall₂_congr fun x hx ↦ ?_
  obtain ⟨hp0, hp1, hp2⟩ := partialDeriv_biplanarDensity
    ((hϕ₁ x hx).differentiableAt one_ne_zero) ((hϕ₂ x hx).differentiableAt one_ne_zero)
  simp only [biplanarDensity_def, hp0, hp1, hp2]
  constructor <;> (intro h0; linarith)

/-- Concrete counterexample showing that the paper's unscaled biplanar CR-type system
(`Bryukhov-3-hyperbolic-3`, `Bryukhov-arXiv-15Sep26-3D.tex:804-815`) and unscaled continuity PDE
(`alpha_1,2-biplanar`, `Bryukhov-arXiv-15Sep26-3D.tex:818-823`), which omit the cross factors
$\phi_2(x_2)$ on $\phi_1'(x_1)$ and $\phi_1(x_1)$ on $\phi_2'(x_2)$, fail even for smooth
positive densities $\phi_1, \phi_2$ on a simply connected open domain: for
$\phi_1(t) = t^{-1}$, $\phi_2(t) = 2$, and $h(x_0, x_1, x_2) = x_1^2 / 2$ on
$\Omega = \{x \in \mathbb{R}^3 \mid 0 < x_1 \wedge 0 < x_2\}$, `gradient h` is $C^1$ and solves
`IsWeightedPotentialFieldOn (biplanarDensity ϕ₁ ϕ₂) (gradient h) Ω` and `h` is $C^2$ and solves
`IsContinuityPotentialOn (biplanarDensity ϕ₁ ϕ₂) h Ω` (as well as the exact cross-factored
systems `IsBiplanarCRTripleOn` and `IsBiplanarExpandedContinuityOn`), whereas at $(0, 1, 1) \in
\Omega$ both unscaled left-hand sides evaluate to $1 \ne 0$. -/
theorem not_biplanar_continuity_without_cross_factors :
    ∃ (ϕ₁ ϕ₂ : ℝ → ℝ) (h : Vec3 → ℝ) (Ω : Set Vec3),
      IsOpen Ω ∧ IsSimplyConnected Ω ∧
      (∀ x ∈ Ω, 0 < ϕ₁ (x 1) ∧ 0 < ϕ₂ (x 2)) ∧
      (∀ x ∈ Ω, ContDiffAt ℝ 1 ϕ₁ (x 1) ∧ ContDiffAt ℝ 1 ϕ₂ (x 2)) ∧
      ContDiffOn ℝ 2 h Ω ∧ ContDiffOn ℝ 1 (gradient h) Ω ∧
      IsWeightedPotentialFieldOn (biplanarDensity ϕ₁ ϕ₂) (gradient h) Ω ∧
      IsContinuityPotentialOn (biplanarDensity ϕ₁ ϕ₂) h Ω ∧
      IsBiplanarCRTripleOn ϕ₁ ϕ₂ (conjField3 (gradient h)) Ω ∧
      IsBiplanarExpandedContinuityOn ϕ₁ ϕ₂ h Ω ∧
      vec3 0 1 1 ∈ Ω ∧
      (ϕ₁ (vec3 0 1 1 1) * ϕ₂ (vec3 0 1 1 2) *
          (partialDeriv 0 (fun y ↦ conjField3 (gradient h) y 0) (vec3 0 1 1) -
            partialDeriv 1 (fun y ↦ conjField3 (gradient h) y 1) (vec3 0 1 1) -
            partialDeriv 2 (fun y ↦ conjField3 (gradient h) y 2) (vec3 0 1 1)) -
        (deriv ϕ₁ (vec3 0 1 1 1) * conjField3 (gradient h) (vec3 0 1 1) 1 +
          deriv ϕ₂ (vec3 0 1 1 2) * conjField3 (gradient h) (vec3 0 1 1) 2) = 1) ∧
      (ϕ₁ (vec3 0 1 1 1) * ϕ₂ (vec3 0 1 1 2) * (Δ h) (vec3 0 1 1) +
        deriv ϕ₁ (vec3 0 1 1 1) * partialDeriv 1 h (vec3 0 1 1) +
        deriv ϕ₂ (vec3 0 1 1 2) * partialDeriv 2 h (vec3 0 1 1) = 1) ∧
      ¬ (∀ x ∈ Ω, ϕ₁ (x 1) * ϕ₂ (x 2) *
            (partialDeriv 0 (fun y ↦ conjField3 (gradient h) y 0) x -
              partialDeriv 1 (fun y ↦ conjField3 (gradient h) y 1) x -
              partialDeriv 2 (fun y ↦ conjField3 (gradient h) y 2) x) -
          (deriv ϕ₁ (x 1) * conjField3 (gradient h) x 1 +
            deriv ϕ₂ (x 2) * conjField3 (gradient h) x 2) = 0) ∧
      ¬ (∀ x ∈ Ω, ϕ₁ (x 1) * ϕ₂ (x 2) * (Δ h) x +
          deriv ϕ₁ (x 1) * partialDeriv 1 h x +
          deriv ϕ₂ (x 2) * partialDeriv 2 h x = 0) := by
  let ϕ₁ : ℝ → ℝ := fun t ↦ t ^ (-1 : ℝ)
  let ϕ₂ : ℝ → ℝ := fun _ ↦ 2
  let h : Vec3 → ℝ := fun x ↦ x 1 ^ 2 / 2
  let u : Vec3 → Vec3 := conjField3 (gradient h)
  let Ω : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (coordCLM3 1).continuous).inter
      (isOpen_lt continuous_const (coordCLM3 2).continuous)
  have hΩ_conv : Convex ℝ Ω := fun x hx y hy a b ha hb hab ↦ by
    have hpos : ∀ s t : ℝ, 0 < s → 0 < t → 0 < a * s + b * t := fun s t hs ht ↦ by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using ht
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hs) (mul_nonneg hb ht.le)
    exact ⟨hpos (x 1) (y 1) hx.1 hy.1, hpos (x 2) (y 2) hx.2 hy.2⟩
  have hΩ_ne : Ω.Nonempty := ⟨vec3 0 1 1, by simp [Ω]⟩
  have hΩ_sc : IsSimplyConnected Ω := by
    let : ContractibleSpace Ω := hΩ_conv.contractibleSpace hΩ_ne
    exact SimplyConnectedSpace.ofContractible Ω
  have hh_cd : ContDiff ℝ 2 h := ((coordCLM3 1).contDiff.pow 2).div_const 2
  have hgrad_cd : ContDiffOn ℝ 1 (gradient h) Ω := fun x _ ↦
    (hh_cd.contDiffAt.gradient_right (by norm_num)).contDiffWithinAt
  have hϕ₁_cd : ∀ x ∈ Ω, ContDiffAt ℝ 1 ϕ₁ (x 1) := fun x hx ↦
    Real.contDiffAt_rpow_const_of_ne hx.1.ne'
  have hϕ₂_cd : ∀ x ∈ Ω, ContDiffAt ℝ 1 ϕ₂ (x 2) := fun _ _ ↦ contDiffAt_const
  have hp_fderiv : ∀ y : Vec3, HasFDerivAt h (y 1 • coordCLM3 1) y := fun y ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (y 1) (y 1) := by
      simpa using ((hasDerivAt_pow 2 (y 1)).div_const 2).congr_deriv (by ring)
    exact hpow.comp_hasFDerivAt y (coordCLM3 1).hasFDerivAt
  have hp_h : ∀ x : Vec3, partialDeriv 0 h x = 0 ∧ partialDeriv 1 h x = x 1 ∧
      partialDeriv 2 h x = 0 ∧ (Δ h) x = 1 := by
    intro x
    have h0 : partialDeriv 0 h = fun _ ↦ 0 := funext fun y ↦ by
      rw [partialDeriv_def, (hp_fderiv y).fderiv]; simp [coordCLM3, EuclideanSpace.proj]
    have h1 : partialDeriv 1 h = fun y : Vec3 ↦ y 1 := funext fun y ↦ by
      rw [partialDeriv_def, (hp_fderiv y).fderiv]; simp [coordCLM3, EuclideanSpace.proj]
    have h2 : partialDeriv 2 h = fun _ ↦ 0 := funext fun y ↦ by
      rw [partialDeriv_def, (hp_fderiv y).fderiv]; simp [coordCLM3, EuclideanSpace.proj]
    have hlap : (Δ h) x = 1 := by
      rw [laplacian_vec3_eq_add_second_partialDeriv hh_cd.contDiffAt, h0, h1, h2]
      simp [partialDeriv_coord_same]
    exact ⟨congrFun h0 x, congrFun h1 x, congrFun h2 x, hlap⟩
  have hdϕ₁ : ∀ t : ℝ, t ≠ 0 → deriv ϕ₁ t = -(t ^ (-2 : ℝ)) := fun t ht ↦ by
    have hd := Real.hasDerivAt_rpow_const (p := (-1 : ℝ)) (Or.inl ht)
    change deriv (fun s : ℝ ↦ s ^ (-1 : ℝ)) t = _
    rw [hd.deriv]; norm_num
  have hexp : IsBiplanarExpandedContinuityOn ϕ₁ ϕ₂ h Ω := by
    intro x hx
    obtain ⟨_, hp1, hp2, hlap⟩ := hp_h x
    have hx1 : x 1 ≠ 0 := hx.1.ne'
    have hderiv1 := hdϕ₁ (x 1) hx1
    have hderiv2 : deriv ϕ₂ (x 2) = 0 := deriv_const _ _
    rw [hp1, hp2, hlap, hderiv1, hderiv2]
    have hpow : x 1 ^ (-1 : ℝ) + (-(x 1 ^ (-2 : ℝ))) * x 1 = 0 := by
      rw [Real.rpow_neg_one, show (-2 : ℝ) = -1 - 1 by norm_num, Real.rpow_sub hx.1,
        Real.rpow_neg_one, Real.rpow_one]
      field_simp [hx1]; ring
    change ϕ₁ (x 1) * 2 * 1 + 2 * (-(x 1 ^ (-2 : ℝ))) * x 1 + ϕ₁ (x 1) * 0 * 0 = 0
    linear_combination 2 * hpow
  have hcont : IsContinuityPotentialOn (biplanarDensity ϕ₁ ϕ₂) h Ω :=
    (isContinuityPotentialOn_biplanarDensity_iff hΩ_open hϕ₁_cd hϕ₂_cd hh_cd.contDiffOn).mpr hexp
  have hwt : IsWeightedPotentialFieldOn (biplanarDensity ϕ₁ ϕ₂) (gradient h) Ω :=
    (isWeightedPotentialFieldOn_gradient_iff hΩ_open hh_cd.contDiffOn).mpr hcont
  have hcr_ok : IsBiplanarCRTripleOn ϕ₁ ϕ₂ u Ω :=
    (isWeightedPotentialFieldOn_biplanarDensity_iff hΩ_open hϕ₁_cd hϕ₂_cd hgrad_cd).mp hwt
  let p : Vec3 := vec3 0 1 1
  have hp_mem : p ∈ Ω := ⟨by simp [p], by simp [p]⟩
  have hdp1 : deriv ϕ₁ (p 1) = -(1 ^ (-2 : ℝ)) := by simpa [p] using hdϕ₁ 1 one_ne_zero
  have hdp2 : deriv ϕ₂ (p 2) = 0 := deriv_const _ _
  have hu0 : (fun y ↦ u y 0) = fun _ ↦ 0 := funext fun y ↦ by
    simp [u, gradient_apply_eq_partialDeriv, (hp_h y).1]
  have hu1 : (fun y ↦ u y 1) = fun y ↦ -y 1 := funext fun y ↦ by
    simp [u, gradient_apply_eq_partialDeriv, (hp_h y).2.1]
  have hu2 : (fun y ↦ u y 2) = fun _ ↦ 0 := funext fun y ↦ by
    simp [u, gradient_apply_eq_partialDeriv, (hp_h y).2.2.1]
  have hpu0 : partialDeriv 0 (fun y ↦ u y 0) p = 0 := by rw [hu0, partialDeriv_const]
  have hpu1 : partialDeriv 1 (fun y ↦ u y 1) p = -1 := by
    rw [hu1, partialDeriv_neg, partialDeriv_coord_same]
  have hpu2 : partialDeriv 2 (fun y ↦ u y 2) p = 0 := by rw [hu2, partialDeriv_const]
  have hu1p : u p 1 = -1 := by rw [congrFun hu1 p]; simp [p]
  have hu2p : u p 2 = 0 := congrFun hu2 p
  have hval_cr : ϕ₁ (p 1) * ϕ₂ (p 2) * (partialDeriv 0 (fun y ↦ u y 0) p -
        partialDeriv 1 (fun y ↦ u y 1) p - partialDeriv 2 (fun y ↦ u y 2) p) -
      (deriv ϕ₁ (p 1) * u p 1 + deriv ϕ₂ (p 2) * u p 2) = 1 := by
    rw [hpu0, hpu1, hpu2, hu1p, hu2p, hdp1, hdp2]
    simp [ϕ₁, ϕ₂, p]; norm_num
  have hval_pde : ϕ₁ (p 1) * ϕ₂ (p 2) * (Δ h) p +
      deriv ϕ₁ (p 1) * partialDeriv 1 h p + deriv ϕ₂ (p 2) * partialDeriv 2 h p = 1 := by
    obtain ⟨_, hp1, hp2, hlap⟩ := hp_h p
    rw [hp1, hp2, hlap, hdp1, hdp2]
    simp [ϕ₁, ϕ₂, p]; norm_num
  refine ⟨ϕ₁, ϕ₂, h, Ω, hΩ_open, hΩ_sc,
    fun x hx ↦ ⟨Real.rpow_pos_of_pos hx.1 (-1), by norm_num⟩,
    fun x hx ↦ ⟨hϕ₁_cd x hx, hϕ₂_cd x hx⟩, hh_cd.contDiffOn, hgrad_cd,
    hwt, hcont, hcr_ok, hexp, hp_mem, hval_cr, hval_pde,
    fun hcr ↦ by have h0 := hcr p hp_mem; rw [hval_cr] at h0; norm_num at h0,
    fun hbad ↦ by have h0 := hbad p hp_mem; rw [hval_pde] at h0; norm_num at h0⟩

/-- Universal negation of the paper's unscaled biplanar CR-type system (`Bryukhov-3-hyperbolic-3`,
`Bryukhov-arXiv-15Sep26-3D.tex:804-815`) and unscaled continuity PDE (`alpha_1,2-biplanar`,
`Bryukhov-arXiv-15Sep26-3D.tex:818-823`): even under all standing domain, positivity, and smoothness
hypotheses, neither unscaled equation holds in general for solutions of
`IsWeightedPotentialFieldOn (biplanarDensity ϕ₁ ϕ₂) V Ω` or
`IsContinuityPotentialOn (biplanarDensity ϕ₁ ϕ₂) h Ω`. -/
theorem not_biplanar_unscaled_equations_always_hold :
    (¬ ∀ (ϕ₁ ϕ₂ : ℝ → ℝ) (V : Vec3 → Vec3) (Ω : Set Vec3),
        IsOpen Ω → IsSimplyConnected Ω →
        (∀ x ∈ Ω, 0 < ϕ₁ (x 1) ∧ 0 < ϕ₂ (x 2)) →
        (∀ x ∈ Ω, ContDiffAt ℝ 1 ϕ₁ (x 1) ∧ ContDiffAt ℝ 1 ϕ₂ (x 2)) →
        ContDiffOn ℝ 1 V Ω →
        IsWeightedPotentialFieldOn (biplanarDensity ϕ₁ ϕ₂) V Ω →
        ∀ x ∈ Ω, ϕ₁ (x 1) * ϕ₂ (x 2) * (partialDeriv 0 (fun y ↦ conjField3 V y 0) x -
            partialDeriv 1 (fun y ↦ conjField3 V y 1) x -
            partialDeriv 2 (fun y ↦ conjField3 V y 2) x) -
          (deriv ϕ₁ (x 1) * conjField3 V x 1 + deriv ϕ₂ (x 2) * conjField3 V x 2) = 0) ∧
    (¬ ∀ (ϕ₁ ϕ₂ : ℝ → ℝ) (h : Vec3 → ℝ) (Ω : Set Vec3),
        IsOpen Ω → IsSimplyConnected Ω →
        (∀ x ∈ Ω, 0 < ϕ₁ (x 1) ∧ 0 < ϕ₂ (x 2)) →
        (∀ x ∈ Ω, ContDiffAt ℝ 1 ϕ₁ (x 1) ∧ ContDiffAt ℝ 1 ϕ₂ (x 2)) →
        ContDiffOn ℝ 2 h Ω →
        IsContinuityPotentialOn (biplanarDensity ϕ₁ ϕ₂) h Ω →
        ∀ x ∈ Ω, ϕ₁ (x 1) * ϕ₂ (x 2) * (Δ h) x +
          deriv ϕ₁ (x 1) * partialDeriv 1 h x +
          deriv ϕ₂ (x 2) * partialDeriv 2 h x = 0) := by
  obtain ⟨ϕ₁, ϕ₂, h, Ω, hΩ_open, hΩ_sc, hpos, hϕ_cd, hh_cd, hgrad_cd,
    hwt, hcont, _, _, _, _, _, hnot_cr, hnot_pde⟩ :=
    not_biplanar_continuity_without_cross_factors
  exact ⟨fun H ↦ hnot_cr (H ϕ₁ ϕ₂ (gradient h) Ω hΩ_open hΩ_sc hpos hϕ_cd hgrad_cd hwt),
    fun H ↦ hnot_pde (H ϕ₁ ϕ₂ h Ω hΩ_open hΩ_sc hpos hϕ_cd hh_cd hcont)⟩

/-- Power-law biplanar density $\phi(x_1, x_2) = x_1^{-\alpha_1}\,x_2^{-\alpha_2}$. -/
def biplanarPowerDensity (α₁ α₂ : ℝ) (x : Vec3) : ℝ := x 1 ^ (-α₁) * x 2 ^ (-α₂)

/-- Unfolding lemma for `biplanarPowerDensity`. -/
theorem biplanarPowerDensity_def (α₁ α₂ : ℝ) (x : Vec3) :
    biplanarPowerDensity α₁ α₂ x = x 1 ^ (-α₁) * x 2 ^ (-α₂) := by rfl

/-- Elliptic PDE with two singular coefficients:
$\Delta h - \frac{\alpha_1}{x_1}\partial_1 h - \frac{\alpha_2}{x_2}\partial_2 h = 0$. -/
@[expose] def IsBihyperbolicPotentialOn (α₁ α₂ : ℝ) (h : Vec3 → ℝ) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, (Δ h) x - (α₁ / x 1) * partialDeriv 1 h x - (α₂ / x 2) * partialDeriv 2 h x = 0

/-- Simplified Cauchy–Riemann-type system for power-law biplanar media. -/
def IsBihyperbolicCRTripleOn (α₁ α₂ : ℝ) (u : Vec3 → Vec3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω,
    partialDeriv 0 (fun y ↦ u y 0) x - partialDeriv 1 (fun y ↦ u y 1) x -
        partialDeriv 2 (fun y ↦ u y 2) x +
      (α₁ / x 1) * u x 1 + (α₂ / x 2) * u x 2 = 0 ∧
    partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
    partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
    partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x

/-- Unfolding lemma for `IsBihyperbolicCRTripleOn`. -/
theorem isBihyperbolicCRTripleOn_def (α₁ α₂ : ℝ) (u : Vec3 → Vec3) (Ω : Set Vec3) :
    IsBihyperbolicCRTripleOn α₁ α₂ u Ω ↔
      ∀ x ∈ Ω,
        partialDeriv 0 (fun y ↦ u y 0) x - partialDeriv 1 (fun y ↦ u y 1) x -
            partialDeriv 2 (fun y ↦ u y 2) x +
          (α₁ / x 1) * u x 1 + (α₂ / x 2) * u x 2 = 0 ∧
        partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
        partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
        partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x := by
  exact Iff.rfl

/-- Equivalence of the weighted potential system with `biplanarPowerDensity α₁ α₂` and the
simplified bihyperbolic Cauchy–Riemann system on $\{x_1 > 0, x_2 > 0\}$. -/
theorem isWeightedPotentialFieldOn_biplanarPowerDensity_iff (α₁ α₂ : ℝ) {V : Vec3 → Vec3}
    {Ω : Set Vec3} (hΩ : IsOpen Ω) (hpos : ∀ x ∈ Ω, 0 < x 1 ∧ 0 < x 2)
    (hV : ContDiffOn ℝ 1 V Ω) :
    IsWeightedPotentialFieldOn (biplanarPowerDensity α₁ α₂) V Ω ↔
      IsBihyperbolicCRTripleOn α₁ α₂ (conjField3 V) Ω := by
  have hdens : biplanarPowerDensity α₁ α₂ =
      biplanarDensity (fun t ↦ t ^ (-α₁)) (fun t ↦ t ^ (-α₂)) := by rfl
  rw [hdens, isWeightedPotentialFieldOn_biplanarDensity_iff hΩ
    (fun x hx ↦ Real.contDiffAt_rpow_const_of_ne (hpos x hx).1.ne')
    (fun x hx ↦ Real.contDiffAt_rpow_const_of_ne (hpos x hx).2.ne') hV]
  refine forall₂_congr fun x hx ↦ ?_
  have hx1 : 0 < x 1 := (hpos x hx).1
  have hx2 : 0 < x 2 := (hpos x hx).2
  have hp1 : 0 < x 1 ^ (-α₁) := Real.rpow_pos_of_pos hx1 (-α₁)
  have hp2 : 0 < x 2 ^ (-α₂) := Real.rpow_pos_of_pos hx2 (-α₂)
  have hd1 : deriv (fun t : ℝ ↦ t ^ (-α₁)) (x 1) = -α₁ * x 1 ^ (-α₁ - 1) :=
    (Real.hasDerivAt_rpow_const (p := -α₁) (Or.inl hx1.ne')).deriv
  have hd2 : deriv (fun t : ℝ ↦ t ^ (-α₂)) (x 2) = -α₂ * x 2 ^ (-α₂ - 1) :=
    (Real.hasDerivAt_rpow_const (p := -α₂) (Or.inl hx2.ne')).deriv
  rw [hd1, hd2, Real.rpow_sub hx1, Real.rpow_sub hx2, Real.rpow_one]
  refine and_congr_left fun _ ↦ ?_
  rw [Real.rpow_one]
  have hfac : x 1 ^ (-α₁) * x 2 ^ (-α₂) * (partialDeriv 0 (fun y ↦ conjField3 V y 0) x -
        partialDeriv 1 (fun y ↦ conjField3 V y 1) x -
        partialDeriv 2 (fun y ↦ conjField3 V y 2) x) -
      (x 2 ^ (-α₂) * (-α₁ * (x 1 ^ (-α₁) / x 1)) * conjField3 V x 1 +
        x 1 ^ (-α₁) * (-α₂ * (x 2 ^ (-α₂) / x 2)) * conjField3 V x 2) =
      (x 1 ^ (-α₁) * x 2 ^ (-α₂)) * (partialDeriv 0 (fun y ↦ conjField3 V y 0) x -
        partialDeriv 1 (fun y ↦ conjField3 V y 1) x -
        partialDeriv 2 (fun y ↦ conjField3 V y 2) x +
        α₁ / x 1 * conjField3 V x 1 + α₂ / x 2 * conjField3 V x 2) := by ring
  change x 1 ^ (-α₁) * x 2 ^ (-α₂) * _ - _ = 0 ↔ _
  rw [hfac, mul_eq_zero, or_iff_right (mul_pos hp1 hp2).ne']

/-- Equivalence of `IsContinuityPotentialOn (biplanarPowerDensity α₁ α₂) h Ω` and
`IsBihyperbolicPotentialOn α₁ α₂ h Ω` on $\{x_1 > 0, x_2 > 0\}$. -/
theorem isBihyperbolicPotentialOn_iff_continuity (α₁ α₂ : ℝ) {h : Vec3 → ℝ} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) (hpos : ∀ x ∈ Ω, 0 < x 1 ∧ 0 < x 2) (hh : ContDiffOn ℝ 2 h Ω) :
    IsContinuityPotentialOn (biplanarPowerDensity α₁ α₂) h Ω ↔
      IsBihyperbolicPotentialOn α₁ α₂ h Ω := by
  have hdens : biplanarPowerDensity α₁ α₂ =
      biplanarDensity (fun t ↦ t ^ (-α₁)) (fun t ↦ t ^ (-α₂)) := by rfl
  rw [hdens, isContinuityPotentialOn_biplanarDensity_iff hΩ
    (fun x hx ↦ Real.contDiffAt_rpow_const_of_ne (hpos x hx).1.ne')
    (fun x hx ↦ Real.contDiffAt_rpow_const_of_ne (hpos x hx).2.ne') hh]
  refine forall₂_congr fun x hx ↦ ?_
  have hx1 : 0 < x 1 := (hpos x hx).1
  have hx2 : 0 < x 2 := (hpos x hx).2
  have hp1 : 0 < x 1 ^ (-α₁) := Real.rpow_pos_of_pos hx1 (-α₁)
  have hp2 : 0 < x 2 ^ (-α₂) := Real.rpow_pos_of_pos hx2 (-α₂)
  have hd1 : deriv (fun t : ℝ ↦ t ^ (-α₁)) (x 1) = -α₁ * x 1 ^ (-α₁ - 1) :=
    (Real.hasDerivAt_rpow_const (p := -α₁) (Or.inl hx1.ne')).deriv
  have hd2 : deriv (fun t : ℝ ↦ t ^ (-α₂)) (x 2) = -α₂ * x 2 ^ (-α₂ - 1) :=
    (Real.hasDerivAt_rpow_const (p := -α₂) (Or.inl hx2.ne')).deriv
  rw [hd1, hd2, Real.rpow_sub hx1, Real.rpow_sub hx2, Real.rpow_one, Real.rpow_one]
  have hfac : x 1 ^ (-α₁) * x 2 ^ (-α₂) * (Δ h) x +
      x 2 ^ (-α₂) * (-α₁ * (x 1 ^ (-α₁) / x 1)) * partialDeriv 1 h x +
      x 1 ^ (-α₁) * (-α₂ * (x 2 ^ (-α₂) / x 2)) * partialDeriv 2 h x =
      (x 1 ^ (-α₁) * x 2 ^ (-α₂)) *
        ((Δ h) x - α₁ / x 1 * partialDeriv 1 h x - α₂ / x 2 * partialDeriv 2 h x) := by ring
  dsimp only
  rw [hfac, mul_eq_zero, or_iff_right (mul_pos hp1 hp2).ne']

/-- An $(\alpha_1, \alpha_2)$-bihyperbolic harmonic potential in $\Lambda \subset \{x_1 > 0,
x_2 > 0\}$: an exact $C^2$ solution of `IsBihyperbolicPotentialOn α₁ α₂ h Λ` with $\alpha_1,
\alpha_2 > 0$ on a simply connected open domain $\Lambda \subset \{x_1 > 0, x_2 > 0\}$. -/
@[expose] def IsBihyperbolicHarmonicPotential (α₁ α₂ : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < x 1 ∧ 0 < x 2) ∧
    ContDiffOn ℝ 2 h Λ ∧ IsBihyperbolicPotentialOn α₁ α₂ h Λ

/-- The quarter-space $\{x \in \mathbb{R}^3 \mid 0 < x_1 \wedge 0 < x_2\}$. -/
def bihyperbolicQuarterSpace : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}

/-- Unfolding lemma for `bihyperbolicQuarterSpace`. -/
theorem bihyperbolicQuarterSpace_def :
    bihyperbolicQuarterSpace = {x : Vec3 | 0 < x 1 ∧ 0 < x 2} := by rfl

/-- The quarter-space `bihyperbolicQuarterSpace` is open, convex, nonempty, and simply
connected. -/
theorem bihyperbolicQuarterSpace_props :
    IsOpen bihyperbolicQuarterSpace ∧ Convex ℝ bihyperbolicQuarterSpace ∧
      bihyperbolicQuarterSpace.Nonempty ∧ IsSimplyConnected bihyperbolicQuarterSpace := by
  have hopen : IsOpen bihyperbolicQuarterSpace :=
    (isOpen_lt continuous_const (coordCLM3 1).continuous).inter
      (isOpen_lt continuous_const (coordCLM3 2).continuous)
  have hconv : Convex ℝ bihyperbolicQuarterSpace := by
    intro x hx y hy a b ha hb hab
    have hpos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < a * u + b * v := fun u v hu hv ↦ by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hv
      · have hau : 0 < a * u := mul_pos ha' hu
        have hbv : 0 ≤ b * v := mul_nonneg hb hv.le
        linarith
    exact ⟨hpos (x 1) (y 1) hx.1 hy.1, hpos (x 2) (y 2) hx.2 hy.2⟩
  have hne : bihyperbolicQuarterSpace.Nonempty := ⟨vec3 0 1 1, by simp [bihyperbolicQuarterSpace]⟩
  let : ContractibleSpace bihyperbolicQuarterSpace := hconv.contractibleSpace hne
  exact ⟨hopen, hconv, hne, SimplyConnectedSpace.ofContractible bihyperbolicQuarterSpace⟩

/-! ### 3. Weinstein Equation and $\alpha_2$-Hyperbolic Potentials -/

/-- Three-dimensional Weinstein equation $x_2 \Delta h - \alpha_2 \partial_2 h = 0$. -/
@[expose] def IsWeinsteinPotentialOn (α₂ : ℝ) (h : Vec3 → ℝ) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, x 2 * (Δ h) x - α₂ * partialDeriv 2 h x = 0

/-- Exact equivalence between the Weinstein equation and `IsBihyperbolicPotentialOn 0 α₂ h Ω`
when $x_2 \ne 0$. -/
theorem isWeinsteinPotentialOn_iff_bihyperbolic_zero (α₂ : ℝ) (h : Vec3 → ℝ) (Ω : Set Vec3)
    (hx₂ : ∀ x ∈ Ω, x 2 ≠ 0) :
    IsWeinsteinPotentialOn α₂ h Ω ↔ IsBihyperbolicPotentialOn 0 α₂ h Ω := by
  refine forall₂_congr fun x hx ↦ ?_
  have hne : x 2 ≠ 0 := hx₂ x hx
  simp only [zero_div, zero_mul, sub_zero]
  have hfac : x 2 * (Δ h) x - α₂ * partialDeriv 2 h x =
      x 2 * ((Δ h) x - (α₂ / x 2) * partialDeriv 2 h x) := by field_simp [hne]
  rw [hfac, mul_eq_zero, or_iff_right hne]

/-- An $\alpha_2$-hyperbolic harmonic potential in $\Lambda \subset \{x_2 > 0\}$: an exact $C^2$
solution of the Weinstein equation with $\alpha_2 > 0$ on a simply connected open domain
$\Lambda \subset \{x \in \mathbb{R}^3 \mid x_2 > 0\}$. -/
@[expose] def IsHyperbolicHarmonicPotential (α₂ : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3) : Prop :=
  0 < α₂ ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < x 2) ∧
    ContDiffOn ℝ 2 h Λ ∧ IsWeinsteinPotentialOn α₂ h Λ

/-- A $\beta$-modified harmonic function in $\Lambda \subset \{x_2 > 0\}$: an exact $C^2$ solution
of the Weinstein equation with parameter $\alpha_2 = -\beta < 0$ (i.e. $x_2 \Delta h +
\beta \partial_2 h = 0$ with $\beta > 0$). -/
@[expose] def IsModifiedHarmonicFunction (β : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3) : Prop :=
  0 < β ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < x 2) ∧
    ContDiffOn ℝ 2 h Λ ∧ IsWeinsteinPotentialOn (-β) h Λ

private lemma upperHalf2_props :
    let Λ : Set Vec3 := {x : Vec3 | 0 < x 2}
    IsOpen Λ ∧ IsSimplyConnected Λ ∧ ∀ x ∈ Λ, 0 < x 2 := by
  intro Λ
  have hopen : IsOpen Λ := isOpen_lt continuous_const (coordCLM3 2).continuous
  have hconv : Convex ℝ Λ := fun x hx y hy a b ha hb hab ↦ by
    change 0 < (a • x + b • y) 2
    change 0 < x 2 at hx
    change 0 < y 2 at hy
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  have hne : Λ.Nonempty := ⟨vec3 0 0 1, by simp [Λ]⟩
  have hsc : IsSimplyConnected Λ := by
    let : ContractibleSpace Λ := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible Λ
  exact ⟨hopen, hsc, fun _ hx ↦ hx⟩

private lemma weinstein_quad_props (c d α : ℝ) (hbal : c + d - α * d = 0) :
    let h : Vec3 → ℝ := fun x ↦ c * x 0 ^ 2 + d * x 2 ^ 2
    let Λ : Set Vec3 := {x : Vec3 | 0 < x 2}
    ContDiffOn ℝ 2 h Λ ∧ IsWeinsteinPotentialOn α h Λ := by
  intro h Λ
  have hcd : ContDiff ℝ 2 h :=
    (contDiff_const.mul ((coordCLM3 0).contDiff.pow 2)).add
      (contDiff_const.mul ((coordCLM3 2).contDiff.pow 2))
  have hfd : ∀ y : Vec3,
      HasFDerivAt h ((2 * c * y 0) • coordCLM3 0 + (2 * d * y 2) • coordCLM3 2) y := fun y ↦ by
    have d0 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * y 0) (y 0) :=
      ((hasDerivAt_pow 2 (y 0)).const_mul c).congr_deriv (by ring)
    have d2 : HasDerivAt (fun t : ℝ ↦ d * t ^ 2) (2 * d * y 2) (y 2) :=
      ((hasDerivAt_pow 2 (y 2)).const_mul d).congr_deriv (by ring)
    exact (d0.comp_hasFDerivAt y (coordCLM3 0).hasFDerivAt).add
      (d2.comp_hasFDerivAt y (coordCLM3 2).hasFDerivAt)
  have hp0 : partialDeriv 0 h = fun y : Vec3 ↦ 2 * c * y 0 := funext fun y ↦ by
    rw [partialDeriv_def, (hfd y).fderiv]; simp [coordCLM3, EuclideanSpace.proj]
  have hp1 : partialDeriv 1 h = fun _ : Vec3 ↦ 0 := funext fun y ↦ by
    rw [partialDeriv_def, (hfd y).fderiv]; simp [coordCLM3, EuclideanSpace.proj]
  have hp2 : partialDeriv 2 h = fun y : Vec3 ↦ 2 * d * y 2 := funext fun y ↦ by
    rw [partialDeriv_def, (hfd y).fderiv]; simp [coordCLM3, EuclideanSpace.proj]
  refine ⟨hcd.contDiffOn, fun x _ ↦ ?_⟩
  have d0 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 0) x := (coordCLM3 0).differentiableAt
  have d2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2) x := (coordCLM3 2).differentiableAt
  rw [laplacian_vec3_eq_add_second_partialDeriv hcd.contDiffAt, hp0, hp1, hp2,
    partialDeriv_const_mul 0 (2 * c) d0, partialDeriv_coord_same, partialDeriv_const,
    partialDeriv_const_mul 2 (2 * d) d2, partialDeriv_coord_same]
  linear_combination 2 * x 2 * hbal

/-- Non-vacuity witness for `IsHyperbolicHarmonicPotential`
(`Bryukhov-arXiv-15Sep26-3D.tex:976-979`): on `{x : Vec3 | 0 < x 2}` with `α₂ = 2 > 0`, the
non-constant $C^2$ potential `h(x) = x₀² + x₂²` satisfies `IsHyperbolicHarmonicPotential 2 h Λ`. -/
theorem exists_isHyperbolicHarmonicPotential :
    ∃ (α₂ : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3),
      IsHyperbolicHarmonicPotential α₂ h Λ ∧ ∃ x ∈ Λ, ∃ y ∈ Λ, h x ≠ h y := by
  obtain ⟨hopen, hsc, hpos⟩ := upperHalf2_props
  obtain ⟨hcd, hwe⟩ := weinstein_quad_props 1 1 2 (by norm_num)
  refine ⟨2, fun x ↦ 1 * x 0 ^ 2 + 1 * x 2 ^ 2, {x : Vec3 | 0 < x 2},
    ⟨by norm_num, hopen, hsc, hpos, hcd, hwe⟩,
    vec3 1 0 1, by simp, vec3 0 0 1, by simp, by norm_num⟩

/-- Non-vacuity witness for `IsModifiedHarmonicFunction`
(`Bryukhov-arXiv-15Sep26-3D.tex:986-987`): on `{x : Vec3 | 0 < x 2}` with `β = 2 > 0`, the
non-constant $C^2$ potential `h(x) = 3 x₀² - x₂²` satisfies
`IsModifiedHarmonicFunction 2 h Λ`. -/
theorem exists_isModifiedHarmonicFunction :
    ∃ (β : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3),
      IsModifiedHarmonicFunction β h Λ ∧ ∃ x ∈ Λ, ∃ y ∈ Λ, h x ≠ h y := by
  obtain ⟨hopen, hsc, hpos⟩ := upperHalf2_props
  obtain ⟨hcd, hwe⟩ := weinstein_quad_props 3 (-1) (-2) (by norm_num)
  refine ⟨2, fun x ↦ 3 * x 0 ^ 2 + (-1) * x 2 ^ 2, {x : Vec3 | 0 < x 2},
    ⟨by norm_num, hopen, hsc, hpos, hcd, hwe⟩,
    vec3 1 0 1, by simp, vec3 0 0 1, by simp, by norm_num⟩

/-! ### 4. First and Second Criteria Relating Bihyperbolic and Axial-Hyperbolic Potentials -/

/-- First criterion: any $(\alpha_1, \alpha_2)$-bihyperbolic harmonic potential $h$ in
$\Lambda \subset \{x_1 > 0, x_2 > 0\}$ is an $(\alpha_1 + \alpha_2)$-axial-hyperbolic harmonic
potential in $\Lambda$ if and only if $x_2 \partial_1 h = x_1 \partial_2 h$ throughout
$\Lambda$. -/
theorem bihyperbolic_isAxialHyperbolic_iff_meridional {α₁ α₂ : ℝ} {h : Vec3 → ℝ} {Λ : Set Vec3}
    (hh : IsBihyperbolicHarmonicPotential α₁ α₂ h Λ) :
    IsAxialHyperbolicHarmonicPotential (α₁ + α₂) h Λ ↔ IsMeridionalPotentialOn h Λ := by
  rcases hh with ⟨hα₁, hα₂, hΛ_open, hΛ_sc, hΛ_pos, hh_cd, hh_pde⟩
  have hρ_pos : ∀ x ∈ Λ, 0 < cylRho x := fun x hx ↦
    (cylRho_pos_iff x).mpr (Or.inl (hΛ_pos x hx).1.ne')
  have hdiff_ax : ∀ x ∈ Λ,
      ((x 1 ^ 2 + x 2 ^ 2) * (Δ h) x -
        (α₁ + α₂) * (x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x)) *
          (x 1 * x 2) =
      (α₁ * x 2 ^ 2 - α₂ * x 1 ^ 2) *
        (x 2 * partialDeriv 1 h x - x 1 * partialDeriv 2 h x) := by
    intro x hx
    have hx1 : x 1 ≠ 0 := (hΛ_pos x hx).1.ne'
    have hx2 : x 2 ≠ 0 := (hΛ_pos x hx).2.ne'
    have hpde := hh_pde x hx
    have hlap : (Δ h) x = (α₁ / x 1) * partialDeriv 1 h x + (α₂ / x 2) * partialDeriv 2 h x := by
      linarith
    rw [hlap]; field_simp [hx1, hx2]; ring
  refine ⟨fun hax x hx ↦ ?_, fun hmer ↦ ⟨add_pos hα₁ hα₂, hΛ_open, hΛ_sc, hρ_pos, hh_cd, ?_⟩⟩
  · have hvanish : ∀ y ∈ Λ, (α₁ * y 2 ^ 2 - α₂ * y 1 ^ 2) *
        (y 2 * partialDeriv 1 h y - y 1 * partialDeriv 2 h y) = 0 := fun y hy ↦ by
      rw [← hdiff_ax y hy, hax.2.2.2.2.2 y hy, zero_mul]
    let g : Vec3 → ℝ := fun y ↦ y 2 * partialDeriv 1 h y - y 1 * partialDeriv 2 h y
    have hg_cont : ContinuousOn g Λ := by
      have hfd : ContinuousOn (fderiv ℝ h) Λ :=
        hh_cd.continuousOn_fderiv_of_isOpen hΛ_open (by norm_num)
      have hp1 : ContinuousOn (partialDeriv 1 h) Λ :=
        (hfd.clm_apply continuousOn_const).congr fun _ _ ↦ rfl
      have hp2 : ContinuousOn (partialDeriv 2 h) Λ :=
        (hfd.clm_apply continuousOn_const).congr fun _ _ ↦ rfl
      exact ((coordCLM3 2).continuous.continuousOn.mul hp1).sub
        ((coordCLM3 1).continuous.continuousOn.mul hp2)
    let γ : ℝ → Vec3 := fun t ↦ x + t • EuclideanSpace.single 1 1
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_at_zero : γ 0 = x := by simp [γ]
    have hmem_t : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Λ :=
      hγ_cont.continuousAt.preimage_mem_nhds (by simpa [γ] using hΛ_open.mem_nhds hx)
    have h_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (γ t) = 0 := by
      have hquad_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), α₁ * (γ t 2) ^ 2 - α₂ * (γ t 1) ^ 2 ≠ 0 := by
        by_cases hsign : 0 < α₁ * x 2 ^ 2 - α₂ * x 1 ^ 2
        · have hq_cont : Continuous (fun t : ℝ ↦ α₁ * (γ t 2) ^ 2 - α₂ * (γ t 1) ^ 2) := by
            have hc1 : Continuous (fun t : ℝ ↦ γ t 1) := (coordCLM3 1).continuous.comp hγ_cont
            have hc2 : Continuous (fun t : ℝ ↦ γ t 2) := (coordCLM3 2).continuous.comp hγ_cont
            exact (continuous_const.mul (hc2.pow 2)).sub (continuous_const.mul (hc1.pow 2))
          have hmem_gt : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < α₁ * (γ t 2) ^ 2 - α₂ * (γ t 1) ^ 2 :=
            hq_cont.continuousAt.preimage_mem_nhds
              (isOpen_Ioi.mem_nhds (by simpa [hγ_at_zero] using hsign))
          filter_upwards [nhdsWithin_le_nhds hmem_gt] with t ht_gt using ht_gt.ne'
        · push Not at hsign
          filter_upwards [self_mem_nhdsWithin] with t (ht_pos : 0 < t)
          have h1 : γ t 1 = x 1 + t := by simp [γ, EuclideanSpace.single, PiLp.add_apply]
          have h2 : γ t 2 = x 2 := by simp [γ, EuclideanSpace.single, PiLp.add_apply]
          have hx1 : 0 < x 1 := (hΛ_pos x hx).1
          rw [h1, h2]
          have hneg_expr : α₁ * x 2 ^ 2 - α₂ * (x 1 + t) ^ 2 < 0 := by
            have : α₁ * x 2 ^ 2 - α₂ * (x 1 + t) ^ 2 =
                (α₁ * x 2 ^ 2 - α₂ * x 1 ^ 2) - α₂ * (2 * x 1 * t + t ^ 2) := by ring
            rw [this]
            have hterm : 0 < α₂ * (2 * x 1 * t + t ^ 2) :=
              mul_pos hα₂ (add_pos (mul_pos (mul_pos two_pos hx1) ht_pos) (sq_pos_of_pos ht_pos))
            linarith
          exact hneg_expr.ne
      filter_upwards [nhdsWithin_le_nhds hmem_t, hquad_ev] with t ht_mem hq_ne
      exact (mul_eq_zero.mp (hvanish (γ t) ht_mem)).resolve_left hq_ne
    have htend : Tendsto (g ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
      have hmaps : Tendsto γ (𝓝[>] 0) (𝓝[Λ] x) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hγ_cont.continuousAt.continuousWithinAt.mono_right (by rw [hγ_at_zero]),
            nhdsWithin_le_nhds hmem_t⟩
      exact (hg_cont.continuousWithinAt hx).tendsto.comp hmaps
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (h_gt.mono fun _ h ↦ h.symm))
  · intro x hx
    have hmul : ((x 1 ^ 2 + x 2 ^ 2) * (Δ h) x -
          (α₁ + α₂) * (x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x)) * (x 1 * x 2) = 0 := by
      rw [hdiff_ax x hx, hmer x hx, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_right (mul_pos (hΛ_pos x hx).1 (hΛ_pos x hx).2).ne'

/-- Cylindrical coordinate parametrization $(x_0, \rho, \theta) \mapsto
(x_0, \rho \cos \theta, \rho \sin \theta)$ on $\mathbb{R}^3$. -/
def cylToVec3 (x₀ ρ θ : ℝ) : Vec3 := vec3 x₀ (ρ * Real.cos θ) (ρ * Real.sin θ)

/-- Unfolding lemma for `cylToVec3`. -/
@[simp, grind =]
theorem cylToVec3_apply (x₀ ρ θ : ℝ) :
    cylToVec3 x₀ ρ θ = vec3 x₀ (ρ * Real.cos θ) (ρ * Real.sin θ) := by rfl

private lemma vec3_hasDerivAt {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (hf₀ : HasDerivAt f₀ d₀ t) (hf₁ : HasDerivAt f₁ d₁ t) (hf₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun τ ↦ vec3 (f₀ τ) (f₁ τ) (f₂ τ)) (vec3 d₀ d₁ d₂) t := by
  have h0 := hf₀.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := hf₁.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have h2 := hf₂.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine ((h0.add h1).add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
    |>.congr_deriv ?_ <;>
  · apply ext_vec3 <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]

/-- Angular derivative identity $\frac{\partial h}{\partial \theta}(x_0, \rho, \theta) =
-x_2 \partial_1 h + x_1 \partial_2 h$. -/
theorem deriv_theta_cylToVec3 {h : Vec3 → ℝ} {x₀ ρ θ : ℝ}
    (hh : DifferentiableAt ℝ h (cylToVec3 x₀ ρ θ)) :
    deriv (fun τ ↦ h (cylToVec3 x₀ ρ τ)) θ =
      -(cylToVec3 x₀ ρ θ 2) * partialDeriv 1 h (cylToVec3 x₀ ρ θ) +
        cylToVec3 x₀ ρ θ 1 * partialDeriv 2 h (cylToVec3 x₀ ρ θ) := by
  have hcurve : HasDerivAt (fun τ ↦ cylToVec3 x₀ ρ τ)
      (vec3 0 (-ρ * Real.sin θ) (ρ * Real.cos θ)) θ :=
    vec3_hasDerivAt (hasDerivAt_const θ x₀)
      (((Real.hasDerivAt_cos θ).const_mul ρ).congr_deriv (by ring))
      (((Real.hasDerivAt_sin θ).const_mul ρ).congr_deriv (by ring))
  have hd := hasDerivAt_comp_integralCurve (W := fun _ ↦ vec3 0 (-ρ * Real.sin θ) (ρ * Real.cos θ))
    hh hcurve
  change deriv (h ∘ cylToVec3 x₀ ρ) θ = _
  rw [hd.deriv, inner_vec3]
  simp only [gradient_apply_eq_partialDeriv, cylToVec3, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two]
  ring

private lemma cylindrical_deriv_formulas {h : Vec3 → ℝ} {x₀ ρ θ : ℝ}
    (hh : ContDiffAt ℝ 2 h (cylToVec3 x₀ ρ θ)) :
    let x := cylToVec3 x₀ ρ θ
    deriv (fun s ↦ h (cylToVec3 s ρ θ)) x₀ = partialDeriv 0 h x ∧
      deriv (fun s ↦ deriv (fun u ↦ h (cylToVec3 u ρ θ)) s) x₀ =
        partialDeriv 0 (partialDeriv 0 h) x ∧
      deriv (fun r ↦ h (cylToVec3 x₀ r θ)) ρ =
        Real.cos θ * partialDeriv 1 h x + Real.sin θ * partialDeriv 2 h x ∧
      deriv (fun r ↦ deriv (fun s ↦ h (cylToVec3 x₀ s θ)) r) ρ =
        Real.cos θ ^ 2 * partialDeriv 1 (partialDeriv 1 h) x +
          2 * Real.cos θ * Real.sin θ * partialDeriv 1 (partialDeriv 2 h) x +
          Real.sin θ ^ 2 * partialDeriv 2 (partialDeriv 2 h) x ∧
      deriv (fun τ ↦ deriv (fun σ ↦ h (cylToVec3 x₀ ρ σ)) τ) θ =
        -ρ * Real.cos θ * partialDeriv 1 h x - ρ * Real.sin θ * partialDeriv 2 h x +
          ρ ^ 2 * (Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 h) x -
            2 * Real.cos θ * Real.sin θ * partialDeriv 1 (partialDeriv 2 h) x +
            Real.cos θ ^ 2 * partialDeriv 2 (partialDeriv 2 h) x) := by
  intro x
  have hh_open : ∃ U : Set Vec3, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 h U := by
    obtain ⟨U, hU_mem, hU_cd⟩ := hh.contDiffOn (le_refl _) (by simp)
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hU_mem
    exact ⟨V, hV_open, hxV, hU_cd.mono hV_sub⟩
  obtain ⟨U, hU_open, hxU, hU_cd⟩ := hh_open
  have hp_diff : ∀ i : Fin 3, ∀ y ∈ U, DifferentiableAt ℝ (partialDeriv i h) y := fun i y hy ↦
    (((hU_cd.contDiffAt (hU_open.mem_nhds hy)).fderiv_right (by norm_num)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hcurve_x0 : ∀ s : ℝ, HasDerivAt (fun u ↦ cylToVec3 u ρ θ) (vec3 1 0 0) s := fun s ↦
    vec3_hasDerivAt (hasDerivAt_id' s) (hasDerivAt_const s _) (hasDerivAt_const s _)
  have hcurve_rho : ∀ r : ℝ, HasDerivAt (fun s ↦ cylToVec3 x₀ s θ)
      (vec3 0 (Real.cos θ) (Real.sin θ)) r := fun r ↦
    vec3_hasDerivAt (hasDerivAt_const r _)
      (by simpa using (hasDerivAt_id' r).mul_const (Real.cos θ))
      (by simpa using (hasDerivAt_id' r).mul_const (Real.sin θ))
  have hcurve_theta : ∀ τ : ℝ, HasDerivAt (fun σ ↦ cylToVec3 x₀ ρ σ)
      (vec3 0 (-ρ * Real.sin τ) (ρ * Real.cos τ)) τ := fun τ ↦
    vec3_hasDerivAt (hasDerivAt_const τ _)
      (((Real.hasDerivAt_cos τ).const_mul ρ).congr_deriv (by ring))
      (((Real.hasDerivAt_sin τ).const_mul ρ).congr_deriv (by ring))
  have hmem_x0 : ∀ᶠ s in 𝓝 x₀, cylToVec3 s ρ θ ∈ U :=
    (hcurve_x0 x₀).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hxU)
  have hmem_rho : ∀ᶠ r in 𝓝 ρ, cylToVec3 x₀ r θ ∈ U :=
    (hcurve_rho ρ).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hxU)
  have hmem_theta : ∀ᶠ τ in 𝓝 θ, cylToVec3 x₀ ρ τ ∈ U :=
    (hcurve_theta θ).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hxU)
  have hx0_1 : ∀ s, cylToVec3 s ρ θ ∈ U →
      HasDerivAt (fun u ↦ h (cylToVec3 u ρ θ)) (partialDeriv 0 h (cylToVec3 s ρ θ)) s :=
    fun s hs ↦ by
      have hd := (((hU_cd.contDiffAt (hU_open.mem_nhds hs)).differentiableAt
        two_ne_zero).hasFDerivAt.comp_hasDerivAt s (hcurve_x0 s))
      rw [← inner_gradient_left] at hd; refine hd.congr_deriv ?_; rw [inner_vec3]; simp
  have hrho_1 : ∀ r, cylToVec3 x₀ r θ ∈ U →
      HasDerivAt (fun s ↦ h (cylToVec3 x₀ s θ))
        (Real.cos θ * partialDeriv 1 h (cylToVec3 x₀ r θ) +
          Real.sin θ * partialDeriv 2 h (cylToVec3 x₀ r θ)) r := fun r hr ↦ by
    have hd := (((hU_cd.contDiffAt (hU_open.mem_nhds hr)).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt r (hcurve_rho r))
    rw [← inner_gradient_left] at hd; refine hd.congr_deriv ?_; rw [inner_vec3]; simp; ring
  have htheta_1 : ∀ τ, cylToVec3 x₀ ρ τ ∈ U →
      HasDerivAt (fun σ ↦ h (cylToVec3 x₀ ρ σ))
        (-ρ * Real.sin τ * partialDeriv 1 h (cylToVec3 x₀ ρ τ) +
          ρ * Real.cos τ * partialDeriv 2 h (cylToVec3 x₀ ρ τ)) τ := fun τ hτ ↦ by
    have hd := (((hU_cd.contDiffAt (hU_open.mem_nhds hτ)).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt τ (hcurve_theta τ))
    rw [← inner_gradient_left] at hd; refine hd.congr_deriv ?_; rw [inner_vec3]; simp; ring
  have hx0_2 : deriv (fun s ↦ deriv (fun u ↦ h (cylToVec3 u ρ θ)) s) x₀ =
      partialDeriv 0 (partialDeriv 0 h) x := by
    have hev : deriv (fun u ↦ h (cylToVec3 u ρ θ)) =ᶠ[𝓝 x₀]
        fun s ↦ partialDeriv 0 h (cylToVec3 s ρ θ) := by
      filter_upwards [hmem_x0] with s hs using (hx0_1 s hs).deriv
    have hd_comp : HasDerivAt (fun s ↦ partialDeriv 0 h (cylToVec3 s ρ θ))
        (inner ℝ (∇ (partialDeriv 0 h) x) (vec3 1 0 0)) x₀ := by
      have hd := (hp_diff 0 x hxU).hasFDerivAt.comp_hasDerivAt x₀ (hcurve_x0 x₀)
      rw [← inner_gradient_left] at hd; exact hd
    have hd : HasDerivAt (deriv fun u ↦ h (cylToVec3 u ρ θ))
        (inner ℝ (∇ (partialDeriv 0 h) x) (vec3 1 0 0)) x₀ :=
      hd_comp.congr_of_eventuallyEq hev
    rw [hd.deriv, inner_vec3]; simp
  have hrho_2 : deriv (fun r ↦ deriv (fun s ↦ h (cylToVec3 x₀ s θ)) r) ρ =
      Real.cos θ ^ 2 * partialDeriv 1 (partialDeriv 1 h) x +
        2 * Real.cos θ * Real.sin θ * partialDeriv 1 (partialDeriv 2 h) x +
        Real.sin θ ^ 2 * partialDeriv 2 (partialDeriv 2 h) x := by
    have hev : deriv (fun s ↦ h (cylToVec3 x₀ s θ)) =ᶠ[𝓝 ρ]
        fun r ↦ Real.cos θ * partialDeriv 1 h (cylToVec3 x₀ r θ) +
          Real.sin θ * partialDeriv 2 h (cylToVec3 x₀ r θ) := by
      filter_upwards [hmem_rho] with r hr using (hrho_1 r hr).deriv
    have hd1 : HasDerivAt (fun r ↦ partialDeriv 1 h (cylToVec3 x₀ r θ))
        (inner ℝ (∇ (partialDeriv 1 h) x) (vec3 0 (Real.cos θ) (Real.sin θ))) ρ := by
      have hd := (hp_diff 1 x hxU).hasFDerivAt.comp_hasDerivAt ρ (hcurve_rho ρ)
      rw [← inner_gradient_left] at hd; exact hd
    have hd2 : HasDerivAt (fun r ↦ partialDeriv 2 h (cylToVec3 x₀ r θ))
        (inner ℝ (∇ (partialDeriv 2 h) x) (vec3 0 (Real.cos θ) (Real.sin θ))) ρ := by
      have hd := (hp_diff 2 x hxU).hasFDerivAt.comp_hasDerivAt ρ (hcurve_rho ρ)
      rw [← inner_gradient_left] at hd; exact hd
    have hcomb := (hd1.const_mul (Real.cos θ)).add (hd2.const_mul (Real.sin θ))
    have hcomb' : HasDerivAt (deriv fun s ↦ h (cylToVec3 x₀ s θ))
        (Real.cos θ * inner ℝ (∇ (partialDeriv 1 h) x) (vec3 0 (Real.cos θ) (Real.sin θ)) +
          Real.sin θ * inner ℝ (∇ (partialDeriv 2 h) x) (vec3 0 (Real.cos θ) (Real.sin θ))) ρ :=
      hcomb.congr_of_eventuallyEq hev
    rw [hcomb'.deriv, inner_vec3, inner_vec3]
    simp only [gradient_apply_eq_partialDeriv, vec3_apply_zero, mul_zero, vec3_apply_one,
      zero_add, vec3_apply_two]
    rw [partialDeriv_comm hh 2 1]; ring
  have htheta_2 : deriv (fun τ ↦ deriv (fun σ ↦ h (cylToVec3 x₀ ρ σ)) τ) θ =
      -ρ * Real.cos θ * partialDeriv 1 h x - ρ * Real.sin θ * partialDeriv 2 h x +
        ρ ^ 2 * (Real.sin θ ^ 2 * partialDeriv 1 (partialDeriv 1 h) x -
          2 * Real.cos θ * Real.sin θ * partialDeriv 1 (partialDeriv 2 h) x +
          Real.cos θ ^ 2 * partialDeriv 2 (partialDeriv 2 h) x) := by
    have hev : deriv (fun σ ↦ h (cylToVec3 x₀ ρ σ)) =ᶠ[𝓝 θ]
        fun τ ↦ -ρ * Real.sin τ * partialDeriv 1 h (cylToVec3 x₀ ρ τ) +
          ρ * Real.cos τ * partialDeriv 2 h (cylToVec3 x₀ ρ τ) := by
      filter_upwards [hmem_theta] with τ hτ using (htheta_1 τ hτ).deriv
    have hd1 : HasDerivAt (fun τ ↦ partialDeriv 1 h (cylToVec3 x₀ ρ τ))
        (inner ℝ (∇ (partialDeriv 1 h) x) (vec3 0 (-ρ * Real.sin θ) (ρ * Real.cos θ))) θ := by
      have hd := (hp_diff 1 x hxU).hasFDerivAt.comp_hasDerivAt θ (hcurve_theta θ)
      rw [← inner_gradient_left] at hd; exact hd
    have hd2 : HasDerivAt (fun τ ↦ partialDeriv 2 h (cylToVec3 x₀ ρ τ))
        (inner ℝ (∇ (partialDeriv 2 h) x) (vec3 0 (-ρ * Real.sin θ) (ρ * Real.cos θ))) θ := by
      have hd := (hp_diff 2 x hxU).hasFDerivAt.comp_hasDerivAt θ (hcurve_theta θ)
      rw [← inner_gradient_left] at hd; exact hd
    have hs1 : HasDerivAt (fun τ ↦ -ρ * Real.sin τ) (-ρ * Real.cos θ) θ :=
      ((Real.hasDerivAt_sin θ).const_mul (-ρ)).congr_deriv (by ring)
    have hc1 : HasDerivAt (fun τ ↦ ρ * Real.cos τ) (-ρ * Real.sin θ) θ :=
      ((Real.hasDerivAt_cos θ).const_mul ρ).congr_deriv (by ring)
    have hcomb := (hs1.mul hd1).add (hc1.mul hd2)
    have hcomb' : HasDerivAt (deriv fun σ ↦ h (cylToVec3 x₀ ρ σ))
        ((-ρ * Real.cos θ * partialDeriv 1 h x +
            (-ρ * Real.sin θ) *
              inner ℝ (∇ (partialDeriv 1 h) x) (vec3 0 (-ρ * Real.sin θ) (ρ * Real.cos θ))) +
          (-ρ * Real.sin θ * partialDeriv 2 h x +
            ρ * Real.cos θ *
              inner ℝ (∇ (partialDeriv 2 h) x) (vec3 0 (-ρ * Real.sin θ) (ρ * Real.cos θ)))) θ :=
      hcomb.congr_of_eventuallyEq hev
    rw [hcomb'.deriv, inner_vec3, inner_vec3]
    simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two, gradient_apply_eq_partialDeriv,
      mul_zero, zero_add]
    rw [partialDeriv_comm hh 2 1]; ring
  exact ⟨(hx0_1 x₀ hxU).deriv, hx0_2, (hrho_1 ρ hxU).deriv, hrho_2, htheta_2⟩

/-- Cylindrical-coordinate expressions for the $\alpha$-axial-hyperbolic operator and the
$(\alpha_1, \alpha_2)$-bihyperbolic operator for any $C^2$ function $h$ near
`x = cylToVec3 x₀ ρ θ` with $\rho > 0$ and $x_1 > 0, x_2 > 0$. -/
theorem cylindrical_axial_and_bihyperbolic_pde_eq {h : Vec3 → ℝ} {x₀ ρ θ : ℝ} (hρ : 0 < ρ)
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) (hh : ContDiffAt ℝ 2 h (cylToVec3 x₀ ρ θ))
    (α₁ α₂ : ℝ) :
    let x := cylToVec3 x₀ ρ θ
    let hxx := deriv (fun s ↦ deriv (fun u ↦ h (cylToVec3 u ρ θ)) s) x₀
    let hr := deriv (fun r ↦ h (cylToVec3 x₀ r θ)) ρ
    let hrr := deriv (fun r ↦ deriv (fun s ↦ h (cylToVec3 x₀ s θ)) r) ρ
    let ht := deriv (fun τ ↦ h (cylToVec3 x₀ ρ τ)) θ
    let htt := deriv (fun τ ↦ deriv (fun σ ↦ h (cylToVec3 x₀ ρ σ)) τ) θ
    (x 1 ^ 2 + x 2 ^ 2) * (Δ h) x -
        (α₁ + α₂) * (x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x) =
      ρ ^ 2 * (hxx + hrr) - (α₁ + α₂ - 1) * ρ * hr + htt ∧
    ρ ^ 2 * ((Δ h) x - (α₁ / x 1) * partialDeriv 1 h x - (α₂ / x 2) * partialDeriv 2 h x) =
      ρ ^ 2 * (hxx + hrr) - (α₁ + α₂ - 1) * ρ * hr + htt +
        (α₁ * Real.tan θ - α₂ * Real.cot θ) * ht := by
  intro x hxx hr hrr ht htt
  obtain ⟨_, hhxx, hhr, hhrr, hhtt⟩ := cylindrical_deriv_formulas hh
  have hht : ht = -x 2 * partialDeriv 1 h x + x 1 * partialDeriv 2 h x :=
    deriv_theta_cylToVec3 (hh.differentiableAt two_ne_zero)
  have hx1 : x 1 = ρ * Real.cos θ := rfl
  have hx2 : x 2 = ρ * Real.sin θ := rfl
  have hsq : x 1 ^ 2 + x 2 ^ 2 = ρ ^ 2 := by
    rw [hx1, hx2]; linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  have hlap_cyl : ρ ^ 2 * (Δ h) x = ρ ^ 2 * (hxx + hrr) + ρ * hr + htt := by
    change _ = ρ ^ 2 * (deriv (fun s ↦ deriv (fun u ↦ h (cylToVec3 u ρ θ)) s) x₀ +
        deriv (fun r ↦ deriv (fun s ↦ h (cylToVec3 x₀ s θ)) r) ρ) +
      ρ * deriv (fun r ↦ h (cylToVec3 x₀ r θ)) ρ +
      deriv (fun τ ↦ deriv (fun σ ↦ h (cylToVec3 x₀ ρ σ)) τ) θ
    rw [laplacian_vec3_eq_add_second_partialDeriv hh, hhxx, hhr, hhrr, hhtt]
    linear_combination -ρ ^ 2 *
      (partialDeriv 1 (partialDeriv 1 h) (cylToVec3 x₀ ρ θ) +
        partialDeriv 2 (partialDeriv 2 h) (cylToVec3 x₀ ρ θ)) * Real.cos_sq_add_sin_sq θ
  have hradial : x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x = ρ * hr := by
    change _ = ρ * deriv (fun r ↦ h (cylToVec3 x₀ r θ)) ρ; rw [hx1, hx2, hhr]; ring
  refine ⟨by rw [hsq, hlap_cyl, hradial]; ring, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
  have hlap_sub : ρ ^ 2 * ((Δ h) x - (α₁ / x 1) * partialDeriv 1 h x -
      (α₂ / x 2) * partialDeriv 2 h x) = ρ ^ 2 * (Δ h) x -
        ρ ^ 2 * ((α₁ / x 1) * partialDeriv 1 h x + (α₂ / x 2) * partialDeriv 2 h x) := by ring
  rw [hlap_sub, hlap_cyl, hht]
  change ρ ^ 2 * (hxx + hrr) + ρ * deriv (fun r ↦ h (cylToVec3 x₀ r θ)) ρ + htt -
      ρ ^ 2 * (α₁ / x 1 * partialDeriv 1 h x + α₂ / x 2 * partialDeriv 2 h x) =
    ρ ^ 2 * (hxx + hrr) - (α₁ + α₂ - 1) * ρ * deriv (fun r ↦ h (cylToVec3 x₀ r θ)) ρ + htt +
      (α₁ * (Real.sin θ / Real.cos θ) - α₂ * (Real.cos θ / Real.sin θ)) *
        (-x 2 * partialDeriv 1 h x + x 1 * partialDeriv 2 h x)
  rw [hhr, hx1, hx2]
  have hx1_ne : ρ * Real.cos θ ≠ 0 := mul_ne_zero hρ.ne' hcos
  have hx2_ne : ρ * Real.sin θ ≠ 0 := mul_ne_zero hρ.ne' hsin
  field_simp [hρ.ne', hcos, hsin, hx1_ne, hx2_ne]
  linear_combination (α₂ * partialDeriv 2 h (cylToVec3 x₀ ρ θ) * Real.cos θ +
    α₁ * partialDeriv 1 h (cylToVec3 x₀ ρ θ) * Real.sin θ) * ρ * Real.cos_sq_add_sin_sq θ

/-- Second criterion: any $(\alpha_1, \alpha_2)$-bihyperbolic harmonic potential $h$ in
$\Lambda \subset \{x_1 > 0, x_2 > 0\}$ is an $(\alpha_1 + \alpha_2)$-axial-hyperbolic harmonic
potential in $\Lambda$ if and only if $\frac{\partial h}{\partial \theta} = 0$ at every
cylindrical coordinate point in $\Lambda$. -/
theorem bihyperbolic_isAxialHyperbolic_iff_angular_deriv_zero {α₁ α₂ : ℝ} {h : Vec3 → ℝ}
    {Λ : Set Vec3} (hh : IsBihyperbolicHarmonicPotential α₁ α₂ h Λ) :
    IsAxialHyperbolicHarmonicPotential (α₁ + α₂) h Λ ↔
      ∀ x₀ ρ θ : ℝ, cylToVec3 x₀ ρ θ ∈ Λ → deriv (fun τ ↦ h (cylToVec3 x₀ ρ τ)) θ = 0 := by
  rw [bihyperbolic_isAxialHyperbolic_iff_meridional hh]
  rcases hh with ⟨_, _, hΛ_open, _, hΛ_pos, hh_cd, _⟩
  refine ⟨fun hmer x₀ ρ θ hmem ↦ ?_, fun hθ x hx ↦ ?_⟩
  · have hdiff := (hh_cd.contDiffAt (hΛ_open.mem_nhds hmem)).differentiableAt two_ne_zero
    rw [deriv_theta_cylToVec3 hdiff]; have hm := hmer (cylToVec3 x₀ ρ θ) hmem; linarith
  · have hρ_pos : 0 < cylRho x := (cylRho_pos_iff x).mpr (Or.inl (hΛ_pos x hx).1.ne')
    obtain ⟨θ, _, hx1, hx2, _⟩ := exists_cylAngle_reducedQuat hρ_pos
    have hcyl : cylToVec3 (x 0) (cylRho x) θ = x := by
      apply ext_vec3 <;> [rfl; exact hx1.symm; exact hx2.symm]
    have hmem : cylToVec3 (x 0) (cylRho x) θ ∈ Λ := by rwa [hcyl]
    have hdiff := (hh_cd.contDiffAt (hΛ_open.mem_nhds hx)).differentiableAt two_ne_zero
    have hd := hθ (x 0) (cylRho x) θ hmem
    rw [deriv_theta_cylToVec3 (hcyl.symm ▸ hdiff), hcyl] at hd
    linarith

end Papers.arxiv_2412_19536
