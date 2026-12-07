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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2412_19536.PreliminariesGradient

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Four-Dimensional Extensions, Monogenic Systems, and Quaternionic Projections (Section 6)

This module formalizes Section 6 of Dmitry Bryukhov, *"Potential Vector Fields in $\mathbb{R}^3$
and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb{R})$"*
(`arXiv:2412.19536v2`, `Bryukhov-arXiv-15Sep26-3D.tex` lines 2112–2238), under standard Lean
axioms.

## Main declarations

* `IsGradient4PathlineOn`, `isGradient4PathlineOn_iff_coord`,
  `isGradient4PathlineOn_univ_iff_isIntegralCurve`, `zeroSet_eq_criticalSet_of_eq_gradient`:
  unparameterized four-dimensional gradient ODE systems $\dot{x} = \vec{V}(x) = \nabla h(x)$
  (`traject-4`), coordinate equivalence, `IsIntegralCurve` correspondence, and coincidence of zero
  sets of $\vec{V}$ with critical sets of $h$.
* `div4`, `div4_def`, `div4_smul`, `div4_gradient_eq_laplacian`,
  `IsCylLayeredPotentialField4On`, `IsAxialHyperbolicPotential4On`, `IsAxialCRQuadrupleOn`,
  `conjField4`, `isCylLayeredPotentialField4On_iff_isAxialCRQuadrupleOn`,
  `gradient_isCylLayeredPotentialField4On_iff`, `isCylLayeredPotentialField4On_exists_potential`,
  `isCylLayeredPotentialField4On_exists_potential_of_starConvex`:
  canonical 4D divergence via `divN`,
  4D $\alpha$-axial-hyperbolic potential vector field systems (`alpha-axial-isotropic-system-4`),
  4D axially symmetric generalized Cauchy–Riemann systems (`eq:A_4^alpha-system`), reduction to
  the 4D $\alpha$-axial-hyperbolic PDE (`alpha-axial-hyperbolic-4`), and Poincaré scalar potential
  existence on simply connected and star-convex open domains.
* `IsWeightedPotentialField4On`, `IsContinuityPotential4On`, `IsExpandedContinuityPotential4On`,
  `cylDensity4`, `partialDeriv_cylDensity4`, `isJacobiMultiplierOn_vec4_iff`,
  `isJacobiMultiplierOn_neg_gradient4_iff`, `isJacobiMultiplierOn_cylDensity4_iff`,
  `isWeightedPotentialField4On_cylDensity4_iff`,
  `isJacobiMultiplierOn_cylDensity4_neg_gradient_iff`: 4D Jacobi multipliers and $\phi$-invariant
  densities for negative-gradient fields $\vec{V} = -\nabla \hslash$ and $\rho^{-\alpha}$ media.
* `IsRieszField4On`, `IsMonogenicQuadrupleOn`,
  `isRieszField4On_iff_isMonogenicQuadrupleOn_conjField4`,
  `isRieszField4On_iff_isCylLayeredPotentialField4On_zero`, `isRieszField4On_gradient_iff`,
  `isRieszField4On_exists_harmonic_potential`,
  `laplacian_coord_eq_zero_of_isMonogenicQuadrupleOn`, `laplacian_coord_eq_zero_of_isRieszField4On`:
  the 4D Riesz system, the 4D quaternion-valued monogenic system $(R)$, equivalence via
  `conjField4`, harmonic potential existence, and component harmonicity $\Delta u_l = 0$
  ($l = 0, 1, 2, 3$).
* `IsAxialHyperbolicHarmonicPotential4`, `isAxialHyperbolicHarmonicPotential4_def`,
  `isAxialHyperbolicHarmonicPotential4_iff_gradient`, `isAxialHyperbolicHarmonicPotential4_witness`:
  4D $\alpha$-axial-hyperbolic harmonic potentials ($\alpha > 0, \rho > 0$) and gradient
  correspondence.
* `quat_re_eq_projection`, `quat_imI_eq_projection`, `quat_imJ_eq_projection`,
  `quat_imK_eq_projection`, `quat_coord_inverse_projections`,
  `fourDim_monogenic_nonvacuity_witness`:
  full quaternion coordinate projection formulas and non-vacuity witness on the convex open octant
  $\{x \in \mathbb{R}^4 \mid x_1, x_2, x_3 > 0\}$.
-/

public section
noncomputable section

open Laplacian Matrix Set
open scoped Gradient Quaternion RealInnerProductSpace Topology

namespace Papers.arxiv_2412_19536

private def coordCLM4 (i : Fin 4) : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj i

private def vec4BasisCLM : (Fin 4 → ℝ) →L[ℝ] Vec4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ vec4 (c 0) (c 1) (c 2) (c 3)
      map_add' := fun _ _ ↦ by apply ext_vec4 <;> simp
      map_smul' := fun _ _ ↦ by apply ext_vec4 <;> simp }

/-! ### 1. Four-Dimensional Gradient Pathline Systems and Critical Sets -/

/-- Four-dimensional smooth gradient ODE system $\dot{x} = \vec V(x) = \nabla h(x)$
(`traject-4`, `Bryukhov-arXiv-15Sep26-3D.tex` lines 2115–2123) along a curve
$\gamma : I \to \mathbb{R}^4$. -/
def IsGradient4PathlineOn (h : Vec4 → ℝ) (γ : ℝ → Vec4) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt γ (gradient h (γ t)) t

/-- Coordinate form of the 4D gradient pathline system (`traject-4`):
$\dot{\gamma}_l(t) = \partial_l h(\gamma(t))$ for all $t \in I$ and $l \in \{0, 1, 2, 3\}$. -/
theorem isGradient4PathlineOn_iff_coord (h : Vec4 → ℝ) (γ : ℝ → Vec4) (I : Set ℝ) :
    IsGradient4PathlineOn h γ I ↔
      ∀ t ∈ I, ∀ l : Fin 4, HasDerivAt (fun τ ↦ γ τ l) (partialDeriv l h (γ t)) t := by
  refine forall₂_congr fun t _ ↦ ⟨fun hγ l ↦ ?_, fun hcoord ↦ ?_⟩
  · have hc : HasDerivAt (fun τ ↦ γ τ l) (gradient h (γ t) l) t :=
      (coordCLM4 l).hasFDerivAt.comp_hasDerivAt t hγ
    rwa [gradient_apply_eq_partialDeriv] at hc
  · have hcomp : HasDerivAt (fun τ (l : Fin 4) ↦ γ τ l)
        (fun l : Fin 4 ↦ partialDeriv l h (γ t)) t :=
      hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_pi.2 fun l ↦ (hcoord l).hasFDerivAt)
    have hsum := vec4BasisCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    have hfn : (vec4BasisCLM ∘ fun τ l ↦ γ τ l) = γ := by
      funext τ; apply ext_vec4 <;> rfl
    have hval : vec4BasisCLM (fun l : Fin 4 ↦ partialDeriv l h (γ t)) = gradient h (γ t) := by
      apply ext_vec4 <;> simp [vec4BasisCLM]
    rwa [hfn, hval] at hsum

/-- On `I = univ`, `IsGradient4PathlineOn h γ univ` coincides with `IsIntegralCurve` for the
autonomous gradient vector field `fun _ x ↦ gradient h x`. -/
theorem isGradient4PathlineOn_univ_iff_isIntegralCurve (h : Vec4 → ℝ) (γ : ℝ → Vec4) :
    IsGradient4PathlineOn h γ univ ↔ IsIntegralCurve γ (fun _ x ↦ gradient h x) :=
  ⟨fun hγ t ↦ hγ t (mem_univ t), fun hγ t _ ↦ hγ t⟩

/-- On any domain $\Lambda \subset \mathbb{R}^4$ where $h$ is differentiable and
$\vec{V} = \nabla h$, the set of zeros of $\vec{V}$ in $\Lambda$ coincides with the critical set
$\{x \in \Lambda \mid \mathrm{DifferentiableAt}\,\mathbb{R}\,h\,x \land Dh(x) = 0\}$. -/
theorem zeroSet_eq_criticalSet_of_eq_gradient {V : Vec4 → Vec4} {h : Vec4 → ℝ} {Λ : Set Vec4}
    (hh : ∀ x ∈ Λ, DifferentiableAt ℝ h x) (hV : ∀ x ∈ Λ, V x = gradient h x) :
    {x ∈ Λ | V x = 0} = {x ∈ Λ | DifferentiableAt ℝ h x ∧ fderiv ℝ h x = 0} := by
  ext x
  refine and_congr_right fun hx ↦ ?_
  rw [hV x hx, TauCeti.gradient_eq_zero_iff]
  exact ⟨fun hf ↦ ⟨hh x hx, hf⟩, fun ⟨_, hf⟩ ↦ hf⟩

/-- On any domain $\Lambda \subset \mathbb{R}^4$ where $h$ is differentiable and
$\vec{V} = \nabla h$, the zeros of $\vec{V}$ in $\Lambda$ coincide with `criticalSetOn h Λ`. -/
theorem zeroSet_eq_criticalSetOn_of_eq_gradient {V : Vec4 → Vec4} {h : Vec4 → ℝ} {Λ : Set Vec4}
    (hh : ∀ x ∈ Λ, DifferentiableAt ℝ h x) (hV : ∀ x ∈ Λ, V x = gradient h x) :
    {x ∈ Λ | V x = 0} = criticalSetOn h Λ := by
  ext x
  refine and_congr_right fun hx ↦ ?_
  rw [hV x hx]
  exact ⟨fun hg ↦ ⟨hh x hx, hg⟩, fun ⟨_, hg⟩ ↦ hg⟩

/-! ### 2. 4D Axial-Hyperbolic Systems, $(A_4^\alpha)$ System, and Poincaré Potential -/

/-- Four-dimensional Euclidean divergence $\mathrm{div}\,\vec V = \sum_{l=0}^3 \partial_l V_l$. -/
abbrev div4 (V : Vec4 → Vec4) (x : Vec4) : ℝ := divN V x

/-- Unfolding lemma for `div4`. -/
theorem div4_def (V : Vec4 → Vec4) (x : Vec4) :
    div4 V x = partialDeriv 0 (fun y ↦ V y 0) x + partialDeriv 1 (fun y ↦ V y 1) x +
      partialDeriv 2 (fun y ↦ V y 2) x + partialDeriv 3 (fun y ↦ V y 3) x := by
  rw [div4, divN_def, Fin.sum_univ_four]

/-- Product rule $\mathrm{div}(\phi \vec V) = \phi\,\mathrm{div}\,\vec V +
\sum_{l=0}^3 (\partial_l \phi) V_l$ on `Vec4`. -/
theorem div4_smul {ϕ : Vec4 → ℝ} {V : Vec4 → Vec4} {x : Vec4}
    (hϕ : DifferentiableAt ℝ ϕ x) (hV : DifferentiableAt ℝ V x) :
    div4 (fun y ↦ ϕ y • V y) x =
      ϕ x * div4 V x + partialDeriv 0 ϕ x * V x 0 + partialDeriv 1 ϕ x * V x 1 +
        partialDeriv 2 ϕ x * V x 2 + partialDeriv 3 ϕ x * V x 3 := by
  rw [div4, divN_smul hϕ hV, Fin.sum_univ_four]; ring

/-- For a $C^2$ scalar potential $h$ on `Vec4`, $\mathrm{div}(\nabla h) = \Delta h$. -/
theorem div4_gradient_eq_laplacian {h : Vec4 → ℝ} {x : Vec4} (hh : ContDiffAt ℝ 2 h x) :
    div4 (gradient h) x = (Δ h) x := by
  rw [div4_def, laplacian_eq_sum_second_partialDeriv hh, Fin.sum_univ_four]
  simp only [gradient_apply_eq_partialDeriv]

/-- Four-dimensional $\alpha$-axial-hyperbolic potential vector field system
(`alpha-axial-isotropic-system-4`): $(x_1^2+x_2^2+x_3^2)\,\mathrm{div}\,\vec V -
\alpha (x_1 V_1 + x_2 V_2 + x_3 V_3) = 0$ together with zero 4D curl ($\partial_l V_m =
\partial_m V_l$). -/
def IsCylLayeredPotentialField4On (α : ℝ) (V : Vec4 → Vec4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω,
    (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * div4 V x -
      α * (x 1 * V x 1 + x 2 * V x 2 + x 3 * V x 3) = 0 ∧
    partialDeriv 1 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 1) x ∧
    partialDeriv 2 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 2) x ∧
    partialDeriv 3 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 3) x ∧
    partialDeriv 2 (fun y ↦ V y 1) x = partialDeriv 1 (fun y ↦ V y 2) x ∧
    partialDeriv 3 (fun y ↦ V y 1) x = partialDeriv 1 (fun y ↦ V y 3) x ∧
    partialDeriv 3 (fun y ↦ V y 2) x = partialDeriv 2 (fun y ↦ V y 3) x

/-- Four-dimensional $\alpha$-axial-hyperbolic PDE (`alpha-axial-hyperbolic-4`):
$(x_1^2 + x_2^2 + x_3^2) \Delta h - \alpha (x_1 \partial_1 h + x_2 \partial_2 h +
x_3 \partial_3 h) = 0$. -/
def IsAxialHyperbolicPotential4On (α : ℝ) (h : Vec4 → ℝ) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω,
    (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (Δ h) x -
      α * (x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x + x 3 * partialDeriv 3 h x) = 0

/-- Unfolding lemma for `IsAxialHyperbolicPotential4On`. -/
theorem isAxialHyperbolicPotential4On_def (α : ℝ) (h : Vec4 → ℝ) (Ω : Set Vec4) :
    IsAxialHyperbolicPotential4On α h Ω ↔
      ∀ x ∈ Ω,
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (Δ h) x -
          α * (x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x +
            x 3 * partialDeriv 3 h x) = 0 :=
  by exact Iff.rfl

/-- Four-dimensional axially symmetric generalized Cauchy–Riemann system (`eq:A_4^alpha-system`)
for $u = (V_0, -V_1, -V_2, -V_3)$. -/
def IsAxialCRQuadrupleOn (α : ℝ) (u : Vec4 → Vec4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω,
    (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (partialDeriv 0 (fun y ↦ u y 0) x -
        partialDeriv 1 (fun y ↦ u y 1) x - partialDeriv 2 (fun y ↦ u y 2) x -
        partialDeriv 3 (fun y ↦ u y 3) x) +
      α * (x 1 * u x 1 + x 2 * u x 2 + x 3 * u x 3) = 0 ∧
    partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
    partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
    partialDeriv 3 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 3) x ∧
    partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x ∧
    partialDeriv 3 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 3) x ∧
    partialDeriv 3 (fun y ↦ u y 2) x = partialDeriv 2 (fun y ↦ u y 3) x

/-- Unfolding lemma for `IsAxialCRQuadrupleOn`. -/
theorem isAxialCRQuadrupleOn_def (α : ℝ) (u : Vec4 → Vec4) (Ω : Set Vec4) :
    IsAxialCRQuadrupleOn α u Ω ↔
      ∀ x ∈ Ω,
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (partialDeriv 0 (fun y ↦ u y 0) x -
            partialDeriv 1 (fun y ↦ u y 1) x - partialDeriv 2 (fun y ↦ u y 2) x -
            partialDeriv 3 (fun y ↦ u y 3) x) +
          α * (x 1 * u x 1 + x 2 * u x 2 + x 3 * u x 3) = 0 ∧
        partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
        partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
        partialDeriv 3 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 3) x ∧
        partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x ∧
        partialDeriv 3 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 3) x ∧
        partialDeriv 3 (fun y ↦ u y 2) x = partialDeriv 2 (fun y ↦ u y 3) x :=
  by exact Iff.rfl

/-- Conjugate 4D vector field $\overline{u} = (u_0, -u_1, -u_2, -u_3)$. -/
def conjField4 (V : Vec4 → Vec4) (x : Vec4) : Vec4 := vec4 (V x 0) (-V x 1) (-V x 2) (-V x 3)

/-- Zeroth component of `conjField4`. -/
@[simp, grind =] theorem conjField4_apply_zero (V : Vec4 → Vec4) (x : Vec4) :
    conjField4 V x 0 = V x 0 := by rfl
/-- First component of `conjField4`. -/
@[simp, grind =] theorem conjField4_apply_one (V : Vec4 → Vec4) (x : Vec4) :
    conjField4 V x 1 = -V x 1 := by rfl
/-- Second component of `conjField4`. -/
@[simp, grind =] theorem conjField4_apply_two (V : Vec4 → Vec4) (x : Vec4) :
    conjField4 V x 2 = -V x 2 := by rfl
/-- Third component of `conjField4`. -/
@[simp, grind =] theorem conjField4_apply_three (V : Vec4 → Vec4) (x : Vec4) :
    conjField4 V x 3 = -V x 3 := by rfl
/-- Involution property `conjField4 (conjField4 V) = V`. -/
@[simp, grind =] theorem conjField4_conjField4 (V : Vec4 → Vec4) :
    conjField4 (conjField4 V) = V := by funext x; ext <;> simp
/-- Quaternion conjugate of `quatOfVec4 (V x)` equals `quatOfVec4 (conjField4 V x)`. -/
@[simp, grind =] theorem quatOfVec4_conjField4 (V : Vec4 → Vec4) (x : Vec4) :
    quatOfVec4 (conjField4 V x) = star (quatOfVec4 (V x)) := by ext <;> simp [quatOfVec4_def]

/-- Equivalence between `IsCylLayeredPotentialField4On α V Ω` and `IsAxialCRQuadrupleOn α
(conjField4 V) Ω`. -/
theorem isCylLayeredPotentialField4On_iff_isAxialCRQuadrupleOn (α : ℝ) (V : Vec4 → Vec4)
    (Ω : Set Vec4) :
    IsCylLayeredPotentialField4On α V Ω ↔ IsAxialCRQuadrupleOn α (conjField4 V) Ω := by
  refine forall₂_congr fun x _ ↦ ?_
  have hp1 : ∀ i : Fin 4,
      partialDeriv i (fun y ↦ conjField4 V y 1) x = -partialDeriv i (fun y ↦ V y 1) x :=
    fun i ↦ partialDeriv_neg i (f := fun y : Vec4 ↦ V y 1) (x := x)
  have hp2 : ∀ i : Fin 4,
      partialDeriv i (fun y ↦ conjField4 V y 2) x = -partialDeriv i (fun y ↦ V y 2) x :=
    fun i ↦ partialDeriv_neg i (f := fun y : Vec4 ↦ V y 2) (x := x)
  have hp3 : ∀ i : Fin 4,
      partialDeriv i (fun y ↦ conjField4 V y 3) x = -partialDeriv i (fun y ↦ V y 3) x :=
    fun i ↦ partialDeriv_neg i (f := fun y : Vec4 ↦ V y 3) (x := x)
  rw [div4_def]
  change _ ↔
    ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (partialDeriv 0 (fun y ↦ conjField4 V y 0) x -
        partialDeriv 1 (fun y ↦ conjField4 V y 1) x -
        partialDeriv 2 (fun y ↦ conjField4 V y 2) x -
        partialDeriv 3 (fun y ↦ conjField4 V y 3) x) +
      α * (x 1 * conjField4 V x 1 + x 2 * conjField4 V x 2 + x 3 * conjField4 V x 3) = 0 ∧
    partialDeriv 1 (fun y ↦ conjField4 V y 0) x =
      -partialDeriv 0 (fun y ↦ conjField4 V y 1) x ∧
    partialDeriv 2 (fun y ↦ conjField4 V y 0) x =
      -partialDeriv 0 (fun y ↦ conjField4 V y 2) x ∧
    partialDeriv 3 (fun y ↦ conjField4 V y 0) x =
      -partialDeriv 0 (fun y ↦ conjField4 V y 3) x ∧
    partialDeriv 2 (fun y ↦ conjField4 V y 1) x = partialDeriv 1 (fun y ↦ conjField4 V y 2) x ∧
    partialDeriv 3 (fun y ↦ conjField4 V y 1) x = partialDeriv 1 (fun y ↦ conjField4 V y 3) x ∧
    partialDeriv 3 (fun y ↦ conjField4 V y 2) x = partialDeriv 2 (fun y ↦ conjField4 V y 3) x)
  rw [hp1 0, hp1 1, hp1 2, hp1 3, hp2 0, hp2 1, hp2 2, hp2 3, hp3 0, hp3 1, hp3 2, hp3 3]
  simp only [conjField4_apply_zero, conjField4_apply_one, conjField4_apply_two,
    conjField4_apply_three]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩

/-- Gradient potentials solving `IsAxialHyperbolicPotential4On α h Λ` produce solutions of
`IsCylLayeredPotentialField4On α (gradient h) Λ`. -/
theorem gradient_isCylLayeredPotentialField4On_iff {α : ℝ} {h : Vec4 → ℝ} {Λ : Set Vec4}
    (hΛ : IsOpen Λ) (hh : ContDiffOn ℝ 2 h Λ) :
    IsCylLayeredPotentialField4On α (gradient h) Λ ↔ IsAxialHyperbolicPotential4On α h Λ := by
  refine forall₂_congr fun x hx ↦ ?_
  have hcx := hh.contDiffAt (hΛ.mem_nhds hx)
  have hdiv : div4 (gradient h) x = (Δ h) x := div4_gradient_eq_laplacian hcx
  have hsymm : ∀ i j : Fin 4,
      partialDeriv i (fun y : Vec4 ↦ gradient h y j) x =
        partialDeriv j (fun y : Vec4 ↦ gradient h y i) x := fun i j ↦ by
    simp only [gradient_apply_eq_partialDeriv]
    exact partialDeriv_comm hcx i j
  constructor
  · intro ⟨h1, _⟩
    simpa only [hdiv, gradient_apply_eq_partialDeriv] using h1
  · intro hpde
    refine ⟨by simpa only [hdiv, gradient_apply_eq_partialDeriv] using hpde,
      hsymm 1 0, hsymm 2 0, hsymm 3 0, hsymm 2 1, hsymm 3 1, hsymm 3 2⟩

/-- Four-dimensional Poincaré scalar potential theorem: on any simply connected open domain
$\Lambda \subset \mathbb{R}^4$, every $C^1$ vector field $\vec{V}$ solving
`IsCylLayeredPotentialField4On α V Λ` is the gradient $\vec{V} = \nabla h$ of a $C^2$ scalar
potential $h$ solving the 4D $\alpha$-axial-hyperbolic PDE `IsAxialHyperbolicPotential4On α h Λ`.
-/
theorem isCylLayeredPotentialField4On_exists_potential {α : ℝ} {V : Vec4 → Vec4}
    {Λ : Set Vec4} (hsc : IsSimplyConnected Λ) (hΛ : IsOpen Λ) (hV : ContDiffOn ℝ 1 V Λ)
    (hCyl : IsCylLayeredPotentialField4On α V Λ) :
    ∃ h : Vec4 → ℝ, ContDiffOn ℝ 2 h Λ ∧ (∀ x ∈ Λ, gradient h x = V x) ∧
      IsAxialHyperbolicPotential4On α h Λ := by
  have hsymm : ∀ x ∈ Λ, ∀ i j : Fin 4,
      partialDeriv i (fun y ↦ V y j) x = partialDeriv j (fun y ↦ V y i) x := by
    intro x hx i j
    obtain ⟨_, h10, h20, h30, h21, h31, h32⟩ := hCyl x hx
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact h10 | exact h20 | exact h30 | exact h21 | exact h31 | exact h32 |
        exact h10.symm | exact h20.symm | exact h30.symm | exact h21.symm | exact h31.symm |
        exact h32.symm
  obtain ⟨h, hh_cd2, hgrad⟩ := exists_potential_of_symm_jacobian (n := 4) hΛ hsc hV hsymm
  have hpde : IsAxialHyperbolicPotential4On α h Λ := by
    rw [← gradient_isCylLayeredPotentialField4On_iff hΛ hh_cd2]
    intro x hx
    have hp_eq : ∀ i j : Fin 4,
        partialDeriv i (fun y ↦ gradient h y j) x = partialDeriv i (fun y ↦ V y j) x :=
      fun i j ↦ partialDeriv_congr_nhds i (by
        filter_upwards [hΛ.mem_nhds hx] with y hy
        rw [hgrad y hy])
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hCyl x hx
    rw [div4_def] at h1 ⊢
    simp only [hp_eq, hgrad x hx]
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h, hh_cd2, hgrad, hpde⟩

/-- Corollary of `isCylLayeredPotentialField4On_exists_potential` on star-convex open domains in
$\mathbb{R}^4$. -/
theorem isCylLayeredPotentialField4On_exists_potential_of_starConvex {α : ℝ} {V : Vec4 → Vec4}
    {Λ : Set Vec4} {x₀ : Vec4} (hStar : StarConvex ℝ x₀ Λ) (hΛ : IsOpen Λ)
    (hV : ContDiffOn ℝ 1 V Λ) (hCyl : IsCylLayeredPotentialField4On α V Λ) :
    ∃ h : Vec4 → ℝ, ContDiffOn ℝ 2 h Λ ∧ (∀ x ∈ Λ, gradient h x = V x) ∧
      IsAxialHyperbolicPotential4On α h Λ := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
  · exact isCylLayeredPotentialField4On_exists_potential
      (hStar.isSimplyConnected hne) hΛ hV hCyl

/-! ### 3. 4D Jacobi Multipliers and $\phi$-Invariant Densities -/

/-- Four-dimensional weighted potential vector field system $\mathrm{div}(\phi \vec V) = 0$
with vanishing 4D curl ($\partial_l V_m = \partial_m V_l$) on $\Omega \subset \mathbb{R}^4$. -/
def IsWeightedPotentialField4On (ϕ : Vec4 → ℝ) (V : Vec4 → Vec4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω,
    div4 (fun y ↦ ϕ y • V y) x = 0 ∧
    partialDeriv 1 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 1) x ∧
    partialDeriv 2 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 2) x ∧
    partialDeriv 3 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 3) x ∧
    partialDeriv 2 (fun y ↦ V y 1) x = partialDeriv 1 (fun y ↦ V y 2) x ∧
    partialDeriv 3 (fun y ↦ V y 1) x = partialDeriv 1 (fun y ↦ V y 3) x ∧
    partialDeriv 3 (fun y ↦ V y 2) x = partialDeriv 2 (fun y ↦ V y 3) x

/-- Unfolding lemma for `IsWeightedPotentialField4On`. -/
theorem isWeightedPotentialField4On_def (ϕ : Vec4 → ℝ) (V : Vec4 → Vec4) (Ω : Set Vec4) :
    IsWeightedPotentialField4On ϕ V Ω ↔
      ∀ x ∈ Ω,
        div4 (fun y ↦ ϕ y • V y) x = 0 ∧
        partialDeriv 1 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 1) x ∧
        partialDeriv 2 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 2) x ∧
        partialDeriv 3 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 3) x ∧
        partialDeriv 2 (fun y ↦ V y 1) x = partialDeriv 1 (fun y ↦ V y 2) x ∧
        partialDeriv 3 (fun y ↦ V y 1) x = partialDeriv 1 (fun y ↦ V y 3) x ∧
        partialDeriv 3 (fun y ↦ V y 2) x = partialDeriv 2 (fun y ↦ V y 3) x :=
  by exact Iff.rfl

/-- Four-dimensional continuity equation $\mathrm{div}(\phi \nabla h) = 0$ on $\Omega$. -/
def IsContinuityPotential4On (ϕ h : Vec4 → ℝ) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, div4 (fun y ↦ ϕ y • gradient h y) x = 0

/-- Unfolding lemma for `IsContinuityPotential4On`. -/
theorem isContinuityPotential4On_def (ϕ h : Vec4 → ℝ) (Ω : Set Vec4) :
    IsContinuityPotential4On ϕ h Ω ↔ ∀ x ∈ Ω, div4 (fun y ↦ ϕ y • gradient h y) x = 0 :=
  by exact Iff.rfl

/-- Expanded 4D continuity equation $\phi \Delta h + \nabla \phi \cdot \nabla h = 0$ on $\Omega$.
-/
def IsExpandedContinuityPotential4On (ϕ h : Vec4 → ℝ) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, ϕ x * (Δ h) x + partialDeriv 0 ϕ x * partialDeriv 0 h x +
    partialDeriv 1 ϕ x * partialDeriv 1 h x + partialDeriv 2 ϕ x * partialDeriv 2 h x +
    partialDeriv 3 ϕ x * partialDeriv 3 h x = 0

/-- Unfolding lemma for `IsExpandedContinuityPotential4On`. -/
theorem isExpandedContinuityPotential4On_def (ϕ h : Vec4 → ℝ) (Ω : Set Vec4) :
    IsExpandedContinuityPotential4On ϕ h Ω ↔
      ∀ x ∈ Ω, ϕ x * (Δ h) x + partialDeriv 0 ϕ x * partialDeriv 0 h x +
        partialDeriv 1 ϕ x * partialDeriv 1 h x + partialDeriv 2 ϕ x * partialDeriv 2 h x +
        partialDeriv 3 ϕ x * partialDeriv 3 h x = 0 :=
  by exact Iff.rfl

/-- Four-dimensional specialization of `IsJacobiMultiplierOn` in terms of `div4`. -/
theorem isJacobiMultiplierOn_vec4_iff (ϕ : Vec4 → ℝ) (V : Vec4 → Vec4) (Ω : Set Vec4) :
    IsJacobiMultiplierOn ϕ V Ω ↔
      ContDiffOn ℝ 1 ϕ Ω ∧ (∀ x ∈ Ω, 0 < ϕ x) ∧ ∀ x ∈ Ω, div4 (fun y ↦ ϕ y • V y) x = 0 :=
  by exact Iff.rfl

/-- Four-dimensional $\phi$-invariant density equivalence for negative-gradient systems
$\vec V = -\nabla \hslash$ (`Bryukhov-arXiv-15Sep26-3D.tex` lines 2152–2157): for a positive $C^1$
density $\phi$ and $C^2$ potential $\hslash$ on open $\Omega$, $\phi$ is a Jacobi multiplier for
$-\nabla \hslash$ iff it is a Jacobi multiplier for $\nabla \hslash$, iff $\hslash$ solves the
weighted continuity equation $\mathrm{div}(\phi \nabla \hslash) = 0$, iff $\hslash$ solves the
expanded continuity equation $\phi \Delta \hslash + \nabla \phi \cdot \nabla \hslash = 0$. -/
theorem isJacobiMultiplierOn_neg_gradient4_iff {ϕ ℏ : Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (hϕ : ContDiffOn ℝ 1 ϕ Ω) (hϕ_pos : ∀ x ∈ Ω, 0 < ϕ x)
    (hℏ : ContDiffOn ℝ 2 ℏ Ω) :
    (IsJacobiMultiplierOn ϕ (-gradient ℏ) Ω ↔ IsJacobiMultiplierOn ϕ (gradient ℏ) Ω) ∧
      (IsJacobiMultiplierOn ϕ (-gradient ℏ) Ω ↔ IsContinuityPotential4On ϕ ℏ Ω) ∧
      (IsJacobiMultiplierOn ϕ (-gradient ℏ) Ω ↔ IsExpandedContinuityPotential4On ϕ ℏ Ω) := by
  have hgrad_diff : ∀ x ∈ Ω, DifferentiableAt ℝ (gradient ℏ) x := fun x hx ↦
    ((hℏ.contDiffAt (hΩ.mem_nhds hx)).gradient_right (by norm_num)).differentiableAt one_ne_zero
  have hneg_eq : ∀ x ∈ Ω,
      div4 (fun y ↦ ϕ y • (-gradient ℏ) y) x = -div4 (fun y ↦ ϕ y • gradient ℏ y) x := by
    intro x hx
    have hϕx := (hϕ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    have hg := hgrad_diff x hx
    rw [div4_smul hϕx hg.neg, div4_smul hϕx hg]
    have hdiv_neg : div4 (-gradient ℏ) x = -div4 (gradient ℏ) x := by
      rw [div4_def, div4_def]
      change partialDeriv 0 (fun y ↦ -gradient ℏ y 0) x +
          partialDeriv 1 (fun y ↦ -gradient ℏ y 1) x +
          partialDeriv 2 (fun y ↦ -gradient ℏ y 2) x +
          partialDeriv 3 (fun y ↦ -gradient ℏ y 3) x = _
      simp only [partialDeriv_neg]; ring
    rw [hdiv_neg]; simp only [Pi.neg_apply, PiLp.neg_apply]; ring
  have h1 : IsJacobiMultiplierOn ϕ (-gradient ℏ) Ω ↔ IsJacobiMultiplierOn ϕ (gradient ℏ) Ω := by
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
    change div4 (fun y ↦ ϕ y • (-gradient ℏ) y) x = 0 ↔ div4 (fun y ↦ ϕ y • gradient ℏ y) x = 0
    rw [hneg_eq x hx, neg_eq_zero]
  have h2 : IsJacobiMultiplierOn ϕ (-gradient ℏ) Ω ↔ IsContinuityPotential4On ϕ ℏ Ω := by
    rw [h1, isJacobiMultiplierOn_vec4_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hϕ, hϕ_pos, h⟩⟩
  have h3 : IsContinuityPotential4On ϕ ℏ Ω ↔ IsExpandedContinuityPotential4On ϕ ℏ Ω := by
    refine forall₂_congr fun x hx ↦ ?_
    have hϕx := (hϕ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    have hℏx := hℏ.contDiffAt (hΩ.mem_nhds hx)
    rw [div4_smul hϕx (hgrad_diff x hx), div4_gradient_eq_laplacian hℏx]
    simp
  exact ⟨h1, h2, h2.trans h3⟩

/-- Four-dimensional cylindrical mass density $\phi(\rho) = \rho^{-\alpha}$ with
$\rho = \sqrt{x_1^2 + x_2^2 + x_3^2}$. -/
def cylDensity4 (α : ℝ) (x : Vec4) : ℝ := cylRho4 x ^ (-α)

/-- Unfolding lemma for `cylDensity4`. -/
theorem cylDensity4_def (α : ℝ) (x : Vec4) : cylDensity4 α x = cylRho4 x ^ (-α) := by rfl

private lemma contDiffAt_cylRho4_of_pos {x : Vec4} (hx : 0 < cylRho4 x) :
    ContDiffAt ℝ 2 cylRho4 x := by
  have hsq_ne : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by
    rw [← cylRho4_sq]; exact (sq_pos_of_pos hx).ne'
  have hc : ContDiffAt ℝ 2
      (fun y : Vec4 ↦ coordCLM4 1 y ^ 2 + coordCLM4 2 y ^ 2 + coordCLM4 3 y ^ 2) x :=
    (((coordCLM4 1).contDiff.pow 2).add ((coordCLM4 2).contDiff.pow 2)).add
      ((coordCLM4 3).contDiff.pow 2) |>.contDiffAt
  exact (Real.contDiffAt_sqrt hsq_ne).comp x
    (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))

/-- Positivity, $C^1$ smoothness, and partial derivatives of `cylDensity4 α` off the
$x_0$-axis (`0 < cylRho4 x`). -/
theorem partialDeriv_cylDensity4 (α : ℝ) {x : Vec4} (hx : 0 < cylRho4 x) :
    0 < cylDensity4 α x ∧ ContDiffAt ℝ 1 (cylDensity4 α) x ∧
      partialDeriv 0 (cylDensity4 α) x = 0 ∧
      partialDeriv 1 (cylDensity4 α) x = -α * (x 1 / cylRho4 x ^ 2) * cylDensity4 α x ∧
      partialDeriv 2 (cylDensity4 α) x = -α * (x 2 / cylRho4 x ^ 2) * cylDensity4 α x ∧
      partialDeriv 3 (cylDensity4 α) x = -α * (x 3 / cylRho4 x ^ 2) * cylDensity4 α x := by
  have hpos : 0 < cylDensity4 α x := Real.rpow_pos_of_pos hx (-α)
  have hcd : ContDiffAt ℝ 1 (cylDensity4 α) x :=
    (Real.contDiffAt_rpow_const_of_ne hx.ne').comp x
      ((contDiffAt_cylRho4_of_pos hx).of_le (by norm_num))
  have hsq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← cylRho4_sq]; exact sq_pos_of_pos hx
  have hpoly_fd : HasFDerivAt (fun y : Vec4 ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
      (((coordCLM4 1 x • coordCLM4 1 + coordCLM4 1 x • coordCLM4 1) +
        (coordCLM4 2 x • coordCLM4 2 + coordCLM4 2 x • coordCLM4 2)) +
        (coordCLM4 3 x • coordCLM4 3 + coordCLM4 3 x • coordCLM4 3)) x := by
    simp only [sq]
    exact (((coordCLM4 1).hasFDerivAt.mul (coordCLM4 1).hasFDerivAt).add
      ((coordCLM4 2).hasFDerivAt.mul (coordCLM4 2).hasFDerivAt)).add
      ((coordCLM4 3).hasFDerivAt.mul (coordCLM4 3).hasFDerivAt)
  have hrho_diff := (contDiffAt_cylRho4_of_pos hx).differentiableAt two_ne_zero
  have hrpow_deriv := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.ne')
  have hsqrt_deriv := Real.hasDerivAt_sqrt hsq_pos.ne'
  have hp_rho : ∀ i : Fin 4, partialDeriv i cylRho4 x =
      partialDeriv i (fun y : Vec4 ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) x / (2 * cylRho4 x) := fun i ↦ by
    change partialDeriv i (fun y : Vec4 ↦ Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) x = _
    rw [partialDeriv_comp_real i hsqrt_deriv.differentiableAt hpoly_fd.differentiableAt,
      hsqrt_deriv.deriv]
    change 1 / (2 * cylRho4 x) *
        partialDeriv i (fun y : Vec4 ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) x =
      partialDeriv i (fun y : Vec4 ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) x / (2 * cylRho4 x)
    ring
  have hp0 : partialDeriv 0 (fun y : Vec4 ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) x = 0 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM4, EuclideanSpace.proj]
  have hp1 : partialDeriv 1 (fun y : Vec4 ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) x = 2 * x 1 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM4, EuclideanSpace.proj]; ring
  have hp2 : partialDeriv 2 (fun y : Vec4 ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) x = 2 * x 2 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM4, EuclideanSpace.proj]; ring
  have hp3 : partialDeriv 3 (fun y : Vec4 ↦ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) x = 2 * x 3 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM4, EuclideanSpace.proj]; ring
  refine ⟨hpos, hcd, ?_, ?_, ?_, ?_⟩
  · change partialDeriv 0 (fun y ↦ cylRho4 y ^ (-α)) x = 0
    rw [partialDeriv_comp_real 0 hrpow_deriv.differentiableAt hrho_diff,
      hrpow_deriv.deriv, hp_rho 0, hp0]; ring
  · change partialDeriv 1 (fun y ↦ cylRho4 y ^ (-α)) x = _
    rw [partialDeriv_comp_real 1 hrpow_deriv.differentiableAt hrho_diff,
      hrpow_deriv.deriv, hp_rho 1, hp1, Real.rpow_sub hx, Real.rpow_one, ← cylDensity4]
    field_simp [hx.ne']
  · change partialDeriv 2 (fun y ↦ cylRho4 y ^ (-α)) x = _
    rw [partialDeriv_comp_real 2 hrpow_deriv.differentiableAt hrho_diff,
      hrpow_deriv.deriv, hp_rho 2, hp2, Real.rpow_sub hx, Real.rpow_one, ← cylDensity4]
    field_simp [hx.ne']
  · change partialDeriv 3 (fun y ↦ cylRho4 y ^ (-α)) x = _
    rw [partialDeriv_comp_real 3 hrpow_deriv.differentiableAt hrho_diff,
      hrpow_deriv.deriv, hp_rho 3, hp3, Real.rpow_sub hx, Real.rpow_one, ← cylDensity4]
    field_simp [hx.ne']

/-- Off the $x_0$-axis, `cylDensity4 α` is a Jacobi multiplier for a $C^1$ field $\vec V$ iff
the first equation of `alpha-axial-isotropic-system-4` holds on $\Omega$. -/
theorem isJacobiMultiplierOn_cylDensity4_iff (α : ℝ) {V : Vec4 → Vec4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (hρ : ∀ x ∈ Ω, 0 < cylRho4 x) (hV : ContDiffOn ℝ 1 V Ω) :
    IsJacobiMultiplierOn (cylDensity4 α) V Ω ↔
      ∀ x ∈ Ω, (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * div4 V x -
        α * (x 1 * V x 1 + x 2 * V x 2 + x 3 * V x 3) = 0 := by
  have hϕ : ContDiffOn ℝ 1 (cylDensity4 α) Ω := fun x hx ↦
    (partialDeriv_cylDensity4 α (hρ x hx)).2.1.contDiffWithinAt
  have hpos : ∀ x ∈ Ω, 0 < cylDensity4 α x := fun x hx ↦
    (partialDeriv_cylDensity4 α (hρ x hx)).1
  rw [isJacobiMultiplierOn_vec4_iff]
  refine ⟨fun ⟨_, _, hdiv⟩ x hx ↦ ?_, fun hdiv ↦ ⟨hϕ, hpos, fun x hx ↦ ?_⟩⟩
  · have hρx := hρ x hx
    obtain ⟨hpx, hcd, hp0, hp1, hp2, hp3⟩ := partialDeriv_cylDensity4 α hρx
    have hdx := hdiv x hx
    rw [div4_smul (hcd.differentiableAt one_ne_zero)
      ((hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero),
      hp0, hp1, hp2, hp3] at hdx
    have hfac : cylDensity4 α x * div4 V x + 0 * V x 0 +
          -α * (x 1 / cylRho4 x ^ 2) * cylDensity4 α x * V x 1 +
          -α * (x 2 / cylRho4 x ^ 2) * cylDensity4 α x * V x 2 +
          -α * (x 3 / cylRho4 x ^ 2) * cylDensity4 α x * V x 3 =
        (cylDensity4 α x / cylRho4 x ^ 2) *
          ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * div4 V x -
            α * (x 1 * V x 1 + x 2 * V x 2 + x 3 * V x 3)) := by
      rw [← cylRho4_sq]; field_simp [hρx.ne']; ring
    rw [hfac, mul_eq_zero] at hdx
    exact hdx.resolve_left (div_ne_zero hpx.ne' (pow_ne_zero 2 hρx.ne'))
  · have hρx := hρ x hx
    obtain ⟨hpx, hcd, hp0, hp1, hp2, hp3⟩ := partialDeriv_cylDensity4 α hρx
    rw [div4_smul (hcd.differentiableAt one_ne_zero)
      ((hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero),
      hp0, hp1, hp2, hp3]
    have hfac : cylDensity4 α x * div4 V x + 0 * V x 0 +
          -α * (x 1 / cylRho4 x ^ 2) * cylDensity4 α x * V x 1 +
          -α * (x 2 / cylRho4 x ^ 2) * cylDensity4 α x * V x 2 +
          -α * (x 3 / cylRho4 x ^ 2) * cylDensity4 α x * V x 3 =
        (cylDensity4 α x / cylRho4 x ^ 2) *
          ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * div4 V x -
            α * (x 1 * V x 1 + x 2 * V x 2 + x 3 * V x 3)) := by
      rw [← cylRho4_sq]; field_simp [hρx.ne']; ring
    rw [hfac, hdiv x hx, mul_zero]

/-- Off the $x_0$-axis, `IsWeightedPotentialField4On (cylDensity4 α) V Ω` is equivalent to
`IsCylLayeredPotentialField4On α V Ω` for $C^1$ fields $\vec V$. -/
theorem isWeightedPotentialField4On_cylDensity4_iff (α : ℝ) {V : Vec4 → Vec4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (hρ : ∀ x ∈ Ω, 0 < cylRho4 x) (hV : ContDiffOn ℝ 1 V Ω) :
    IsWeightedPotentialField4On (cylDensity4 α) V Ω ↔ IsCylLayeredPotentialField4On α V Ω := by
  have hjm := isJacobiMultiplierOn_cylDensity4_iff α hΩ hρ hV
  rw [isJacobiMultiplierOn_vec4_iff] at hjm
  have hϕ : ContDiffOn ℝ 1 (cylDensity4 α) Ω := fun x hx ↦
    (partialDeriv_cylDensity4 α (hρ x hx)).2.1.contDiffWithinAt
  have hpos : ∀ x ∈ Ω, 0 < cylDensity4 α x := fun x hx ↦
    (partialDeriv_cylDensity4 α (hρ x hx)).1
  constructor
  · intro hW x hx
    have hdiv : (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * div4 V x -
        α * (x 1 * V x 1 + x 2 * V x 2 + x 3 * V x 3) = 0 :=
      (hjm.mp ⟨hϕ, hpos, fun y hy ↦ (hW y hy).1⟩) x hx
    exact ⟨hdiv, (hW x hx).2⟩
  · intro hCyl x hx
    have hdiv : div4 (fun y ↦ cylDensity4 α y • V y) x = 0 :=
      ((hjm.mpr fun y hy ↦ (hCyl y hy).1).2.2) x hx
    exact ⟨hdiv, (hCyl x hx).2⟩

/-- Off the $x_0$-axis, $\phi = \rho^{-\alpha}$ is a Jacobi multiplier for $-\nabla \hslash$ iff
$\hslash$ solves `IsAxialHyperbolicPotential4On α ℏ Ω` (and iff $\mathrm{div}(\phi \nabla \hslash)
= 0$). -/
theorem isJacobiMultiplierOn_cylDensity4_neg_gradient_iff (α : ℝ) {ℏ : Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (hρ : ∀ x ∈ Ω, 0 < cylRho4 x) (hℏ : ContDiffOn ℝ 2 ℏ Ω) :
    (IsJacobiMultiplierOn (cylDensity4 α) (-gradient ℏ) Ω ↔
        IsAxialHyperbolicPotential4On α ℏ Ω) ∧
      (IsAxialHyperbolicPotential4On α ℏ Ω ↔ IsContinuityPotential4On (cylDensity4 α) ℏ Ω) := by
  have hϕ : ContDiffOn ℝ 1 (cylDensity4 α) Ω := fun x hx ↦
    (partialDeriv_cylDensity4 α (hρ x hx)).2.1.contDiffWithinAt
  have hpos : ∀ x ∈ Ω, 0 < cylDensity4 α x := fun x hx ↦
    (partialDeriv_cylDensity4 α (hρ x hx)).1
  have hgrad_cd : ContDiffOn ℝ 1 (gradient ℏ) Ω := fun x hx ↦
    ((hℏ.contDiffAt (hΩ.mem_nhds hx)).gradient_right (by norm_num)).contDiffWithinAt
  have hneg := isJacobiMultiplierOn_neg_gradient4_iff hΩ hϕ hpos hℏ
  have hcyl := isJacobiMultiplierOn_cylDensity4_iff α hΩ hρ hgrad_cd
  have hgrad_eq : IsAxialHyperbolicPotential4On α ℏ Ω ↔
      IsCylLayeredPotentialField4On α (gradient ℏ) Ω :=
    (gradient_isCylLayeredPotentialField4On_iff hΩ hℏ).symm
  have hjac_ax : IsJacobiMultiplierOn (cylDensity4 α) (gradient ℏ) Ω ↔
      IsAxialHyperbolicPotential4On α ℏ Ω := by
    rw [hcyl]
    refine forall₂_congr fun x hx ↦ ?_
    rw [div4_gradient_eq_laplacian (hℏ.contDiffAt (hΩ.mem_nhds hx))]
    simp only [gradient_apply_eq_partialDeriv]
  exact ⟨hneg.1.trans hjac_ax, hjac_ax.symm.trans (hneg.1.symm.trans hneg.2.1)⟩

/-! ### 4. 4D Riesz System, Monogenic System $(R)$, Component Harmonicity, and Potentials -/

/-- Four-dimensional Riesz system in $\mathbb{R}^4$ (`Bryukhov-arXiv-15Sep26-3D.tex` lines
2181–2192): $\mathrm{div}\,\vec V = 0$ and $\partial_l V_m = \partial_m V_l$. -/
def IsRieszField4On (V : Vec4 → Vec4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω,
    div4 V x = 0 ∧
    partialDeriv 1 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 1) x ∧
    partialDeriv 2 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 2) x ∧
    partialDeriv 3 (fun y ↦ V y 0) x = partialDeriv 0 (fun y ↦ V y 3) x ∧
    partialDeriv 2 (fun y ↦ V y 1) x = partialDeriv 1 (fun y ↦ V y 2) x ∧
    partialDeriv 3 (fun y ↦ V y 1) x = partialDeriv 1 (fun y ↦ V y 3) x ∧
    partialDeriv 3 (fun y ↦ V y 2) x = partialDeriv 2 (fun y ↦ V y 3) x

/-- Four-dimensional quaternion-valued monogenic system $(R)$ (`Bryukhov-arXiv-15Sep26-3D.tex`
lines 2198–2209) for $u = u_0 + i u_1 + j u_2 + k u_3$. -/
def IsMonogenicQuadrupleOn (u : Vec4 → Vec4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω,
    partialDeriv 0 (fun y ↦ u y 0) x - partialDeriv 1 (fun y ↦ u y 1) x -
        partialDeriv 2 (fun y ↦ u y 2) x - partialDeriv 3 (fun y ↦ u y 3) x = 0 ∧
    partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
    partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
    partialDeriv 3 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 3) x ∧
    partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x ∧
    partialDeriv 3 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 3) x ∧
    partialDeriv 3 (fun y ↦ u y 2) x = partialDeriv 2 (fun y ↦ u y 3) x

/-- Unfolding lemma for `IsMonogenicQuadrupleOn`. -/
theorem isMonogenicQuadrupleOn_def (u : Vec4 → Vec4) (Ω : Set Vec4) :
    IsMonogenicQuadrupleOn u Ω ↔
      ∀ x ∈ Ω,
        partialDeriv 0 (fun y ↦ u y 0) x - partialDeriv 1 (fun y ↦ u y 1) x -
            partialDeriv 2 (fun y ↦ u y 2) x - partialDeriv 3 (fun y ↦ u y 3) x = 0 ∧
        partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
        partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
        partialDeriv 3 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 3) x ∧
        partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x ∧
        partialDeriv 3 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 3) x ∧
        partialDeriv 3 (fun y ↦ u y 2) x = partialDeriv 2 (fun y ↦ u y 3) x := by
  exact Iff.rfl

/-- Equivalence between the 4D Riesz system `IsRieszField4On V Ω` and the 4D monogenic system
`(R)` `IsMonogenicQuadrupleOn (conjField4 V) Ω`. -/
theorem isRieszField4On_iff_isMonogenicQuadrupleOn_conjField4 (V : Vec4 → Vec4)
    (Ω : Set Vec4) :
    IsRieszField4On V Ω ↔ IsMonogenicQuadrupleOn (conjField4 V) Ω := by
  refine forall₂_congr fun x _ ↦ ?_
  have hp1 : ∀ i : Fin 4,
      partialDeriv i (fun y ↦ conjField4 V y 1) x = -partialDeriv i (fun y ↦ V y 1) x :=
    fun i ↦ partialDeriv_neg i (f := fun y : Vec4 ↦ V y 1) (x := x)
  have hp2 : ∀ i : Fin 4,
      partialDeriv i (fun y ↦ conjField4 V y 2) x = -partialDeriv i (fun y ↦ V y 2) x :=
    fun i ↦ partialDeriv_neg i (f := fun y : Vec4 ↦ V y 2) (x := x)
  have hp3 : ∀ i : Fin 4,
      partialDeriv i (fun y ↦ conjField4 V y 3) x = -partialDeriv i (fun y ↦ V y 3) x :=
    fun i ↦ partialDeriv_neg i (f := fun y : Vec4 ↦ V y 3) (x := x)
  rw [div4_def]
  change _ ↔
    (partialDeriv 0 (fun y ↦ conjField4 V y 0) x -
        partialDeriv 1 (fun y ↦ conjField4 V y 1) x -
        partialDeriv 2 (fun y ↦ conjField4 V y 2) x -
        partialDeriv 3 (fun y ↦ conjField4 V y 3) x = 0 ∧
      partialDeriv 1 (fun y ↦ conjField4 V y 0) x =
        -partialDeriv 0 (fun y ↦ conjField4 V y 1) x ∧
      partialDeriv 2 (fun y ↦ conjField4 V y 0) x =
        -partialDeriv 0 (fun y ↦ conjField4 V y 2) x ∧
      partialDeriv 3 (fun y ↦ conjField4 V y 0) x =
        -partialDeriv 0 (fun y ↦ conjField4 V y 3) x ∧
      partialDeriv 2 (fun y ↦ conjField4 V y 1) x = partialDeriv 1 (fun y ↦ conjField4 V y 2) x ∧
      partialDeriv 3 (fun y ↦ conjField4 V y 1) x = partialDeriv 1 (fun y ↦ conjField4 V y 3) x ∧
      partialDeriv 3 (fun y ↦ conjField4 V y 2) x = partialDeriv 2 (fun y ↦ conjField4 V y 3) x)
  rw [hp1 0, hp1 1, hp1 2, hp1 3, hp2 0, hp2 1, hp2 2, hp2 3, hp3 0, hp3 1, hp3 2, hp3 3]
  simp only [conjField4_apply_zero]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩

/-- Off the $x_0$-axis (`0 < cylRho4 x`), `IsRieszField4On V Ω` coincides with
`IsCylLayeredPotentialField4On 0 V Ω`. -/
theorem isRieszField4On_iff_isCylLayeredPotentialField4On_zero {V : Vec4 → Vec4} {Ω : Set Vec4}
    (hρ : ∀ x ∈ Ω, 0 < cylRho4 x) :
    IsRieszField4On V Ω ↔ IsCylLayeredPotentialField4On 0 V Ω := by
  refine forall₂_congr fun x hx ↦ ?_
  have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by
    rw [← cylRho4_sq]; exact (sq_pos_of_pos (hρ x hx)).ne'
  simp only [zero_mul, sub_zero, mul_eq_zero, or_iff_right hsq]

/-- For a $C^2$ potential $h$ on open $\Omega \subset \mathbb{R}^4$, $\nabla h$ satisfies the
4D Riesz system iff $h$ is harmonic ($\Delta h = 0$) on $\Omega$. -/
theorem isRieszField4On_gradient_iff {h : Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (hh : ContDiffOn ℝ 2 h Ω) :
    IsRieszField4On (gradient h) Ω ↔ ∀ x ∈ Ω, (Δ h) x = 0 := by
  refine ⟨fun hR x hx ↦ ?_, fun hlap x hx ↦ ?_⟩
  · have hcx := hh.contDiffAt (hΩ.mem_nhds hx)
    rw [← div4_gradient_eq_laplacian hcx]
    exact (hR x hx).1
  · have hcx := hh.contDiffAt (hΩ.mem_nhds hx)
    have hsymm : ∀ i j : Fin 4,
        partialDeriv i (fun y : Vec4 ↦ gradient h y j) x =
          partialDeriv j (fun y : Vec4 ↦ gradient h y i) x := fun i j ↦ by
      simp only [gradient_apply_eq_partialDeriv]
      exact partialDeriv_comm hcx i j
    refine ⟨(div4_gradient_eq_laplacian hcx).trans (hlap x hx),
      hsymm 1 0, hsymm 2 0, hsymm 3 0, hsymm 2 1, hsymm 3 1, hsymm 3 2⟩

/-- On any simply connected open domain $\Lambda \subset \mathbb{R}^4$, every $C^1$ solution
$\vec V$ of the 4D Riesz system `IsRieszField4On V Λ` admits a $C^2$ harmonic scalar potential
$h$ satisfying $\nabla h = \vec V$ and $\Delta h = 0$ on $\Lambda$. -/
theorem isRieszField4On_exists_harmonic_potential {V : Vec4 → Vec4} {Λ : Set Vec4}
    (hsc : IsSimplyConnected Λ) (hΛ : IsOpen Λ) (hV : ContDiffOn ℝ 1 V Λ)
    (hR : IsRieszField4On V Λ) :
    ∃ h : Vec4 → ℝ, ContDiffOn ℝ 2 h Λ ∧ (∀ x ∈ Λ, gradient h x = V x) ∧
      ∀ x ∈ Λ, (Δ h) x = 0 := by
  have hsymm : ∀ x ∈ Λ, ∀ i j : Fin 4,
      partialDeriv i (fun y ↦ V y j) x = partialDeriv j (fun y ↦ V y i) x := by
    intro x hx i j
    obtain ⟨_, h10, h20, h30, h21, h31, h32⟩ := hR x hx
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact h10 | exact h20 | exact h30 | exact h21 | exact h31 | exact h32 |
        exact h10.symm | exact h20.symm | exact h30.symm | exact h21.symm | exact h31.symm |
        exact h32.symm
  obtain ⟨h, hh_cd2, hgrad⟩ := exists_potential_of_symm_jacobian (n := 4) hΛ hsc hV hsymm
  have hlap : ∀ x ∈ Λ, (Δ h) x = 0 := fun x hx ↦ by
    have hcx := hh_cd2.contDiffAt (hΛ.mem_nhds hx)
    rw [← div4_gradient_eq_laplacian hcx, div4_def]
    have hp_eq : ∀ i : Fin 4,
        partialDeriv i (fun y ↦ gradient h y i) x = partialDeriv i (fun y ↦ V y i) x :=
      fun i ↦ partialDeriv_congr_nhds i (by
        filter_upwards [hΛ.mem_nhds hx] with y hy
        rw [hgrad y hy])
    rw [hp_eq 0, hp_eq 1, hp_eq 2, hp_eq 3, ← div4_def]
    exact (hR x hx).1
  exact ⟨h, hh_cd2, hgrad, hlap⟩

/-- Component harmonicity (`Bryukhov-arXiv-15Sep26-3D.tex` line 2211): every component $u_l$
($l = 0, 1, 2, 3$) of a $C^2$ quaternion-valued monogenic function solving $(R)$ on open
$\Omega \subset \mathbb{R}^4$ is harmonic ($\Delta u_l = 0$). -/
theorem laplacian_coord_eq_zero_of_isMonogenicQuadrupleOn {u : Vec4 → Vec4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hR : IsMonogenicQuadrupleOn u Ω)
    (l : Fin 4) {x : Vec4} (hx : x ∈ Ω) : (Δ (fun y ↦ u y l)) x = 0 := by
  have hnhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have hul : ∀ k : Fin 4, ContDiffAt ℝ 2 (fun y ↦ u y k) x := fun k ↦
    ((coordCLM4 k).contDiff.contDiffAt.comp x (hu.contDiffAt hnhds)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd : ∀ (i k : Fin 4), DifferentiableAt ℝ (partialDeriv i (fun z ↦ u z k)) x := fun i k ↦
    (((hul k).fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hd23 : DifferentiableAt ℝ
      (fun y ↦ partialDeriv 2 (fun z ↦ u z 2) y + partialDeriv 3 (fun z ↦ u z 3) y) x :=
    (hd 2 2).add (hd 3 3)
  have hdiv_eq : partialDeriv 0 (fun z ↦ u z 0) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv 1 (fun z ↦ u z 1) y +
        (partialDeriv 2 (fun z ↦ u z 2) y + partialDeriv 3 (fun z ↦ u z 3) y) := by
    filter_upwards [hnhds] with y hy; linarith [(hR y hy).1]
  have h10_eq : partialDeriv 1 (fun z ↦ u z 0) =ᶠ[𝓝 x]
      fun y ↦ -partialDeriv 0 (fun z ↦ u z 1) y := by
    filter_upwards [hnhds] with y hy using (hR y hy).2.1
  have h20_eq : partialDeriv 2 (fun z ↦ u z 0) =ᶠ[𝓝 x]
      fun y ↦ -partialDeriv 0 (fun z ↦ u z 2) y := by
    filter_upwards [hnhds] with y hy using (hR y hy).2.2.1
  have h30_eq : partialDeriv 3 (fun z ↦ u z 0) =ᶠ[𝓝 x]
      fun y ↦ -partialDeriv 0 (fun z ↦ u z 3) y := by
    filter_upwards [hnhds] with y hy using (hR y hy).2.2.2.1
  have h21_eq : partialDeriv 2 (fun z ↦ u z 1) =ᶠ[𝓝 x] partialDeriv 1 (fun z ↦ u z 2) := by
    filter_upwards [hnhds] with y hy using (hR y hy).2.2.2.2.1
  have h31_eq : partialDeriv 3 (fun z ↦ u z 1) =ᶠ[𝓝 x] partialDeriv 1 (fun z ↦ u z 3) := by
    filter_upwards [hnhds] with y hy using (hR y hy).2.2.2.2.2.1
  have h32_eq : partialDeriv 3 (fun z ↦ u z 2) =ᶠ[𝓝 x] partialDeriv 2 (fun z ↦ u z 3) := by
    filter_upwards [hnhds] with y hy using (hR y hy).2.2.2.2.2.2
  fin_cases l
  · change (Δ (fun y ↦ u y 0)) x = 0
    rw [laplacian_eq_sum_second_partialDeriv (hul 0), Fin.sum_univ_four]
    have p0 := partialDeriv_congr_nhds 0 hdiv_eq
    rw [partialDeriv_add 0 (hd 1 1) hd23,
      partialDeriv_add 0 (hd 2 2) (hd 3 3), partialDeriv_comm (hul 1) 0 1,
      partialDeriv_comm (hul 2) 0 2, partialDeriv_comm (hul 3) 0 3] at p0
    linarith [(partialDeriv_congr_nhds 1 h10_eq).trans (partialDeriv_neg 1 _ x),
      (partialDeriv_congr_nhds 2 h20_eq).trans (partialDeriv_neg 2 _ x),
      (partialDeriv_congr_nhds 3 h30_eq).trans (partialDeriv_neg 3 _ x)]
  · change (Δ (fun y ↦ u y 1)) x = 0
    rw [laplacian_eq_sum_second_partialDeriv (hul 1), Fin.sum_univ_four]
    have h01_eq : partialDeriv 0 (fun z ↦ u z 1) =ᶠ[𝓝 x]
        fun y ↦ -partialDeriv 1 (fun z ↦ u z 0) y := by
      filter_upwards [hnhds] with y hy; linarith [(hR y hy).2.1]
    have p0 := (partialDeriv_congr_nhds 0 h01_eq).trans (partialDeriv_neg 0 _ x)
    rw [partialDeriv_comm (hul 0) 0 1, partialDeriv_congr_nhds 1 hdiv_eq,
      partialDeriv_add 1 (hd 1 1) hd23,
      partialDeriv_add 1 (hd 2 2) (hd 3 3)] at p0
    linarith [(partialDeriv_congr_nhds 2 h21_eq).trans (partialDeriv_comm (hul 2) 2 1),
      (partialDeriv_congr_nhds 3 h31_eq).trans (partialDeriv_comm (hul 3) 3 1)]
  · change (Δ (fun y ↦ u y 2)) x = 0
    rw [laplacian_eq_sum_second_partialDeriv (hul 2), Fin.sum_univ_four]
    have h02_eq : partialDeriv 0 (fun z ↦ u z 2) =ᶠ[𝓝 x]
        fun y ↦ -partialDeriv 2 (fun z ↦ u z 0) y := by
      filter_upwards [hnhds] with y hy; linarith [(hR y hy).2.2.1]
    have p0 := (partialDeriv_congr_nhds 0 h02_eq).trans (partialDeriv_neg 0 _ x)
    rw [partialDeriv_comm (hul 0) 0 2, partialDeriv_congr_nhds 2 hdiv_eq,
      partialDeriv_add 2 (hd 1 1) hd23,
      partialDeriv_add 2 (hd 2 2) (hd 3 3), partialDeriv_comm (hul 1) 2 1] at p0
    linarith [partialDeriv_congr_nhds 1 h21_eq.symm,
      (partialDeriv_congr_nhds 3 h32_eq).trans (partialDeriv_comm (hul 3) 3 2)]
  · change (Δ (fun y ↦ u y 3)) x = 0
    rw [laplacian_eq_sum_second_partialDeriv (hul 3), Fin.sum_univ_four]
    have h03_eq : partialDeriv 0 (fun z ↦ u z 3) =ᶠ[𝓝 x]
        fun y ↦ -partialDeriv 3 (fun z ↦ u z 0) y := by
      filter_upwards [hnhds] with y hy; linarith [(hR y hy).2.2.2.1]
    have p0 := (partialDeriv_congr_nhds 0 h03_eq).trans (partialDeriv_neg 0 _ x)
    rw [partialDeriv_comm (hul 0) 0 3, partialDeriv_congr_nhds 3 hdiv_eq,
      partialDeriv_add 3 (hd 1 1) hd23,
      partialDeriv_add 3 (hd 2 2) (hd 3 3), partialDeriv_comm (hul 1) 3 1,
      partialDeriv_comm (hul 2) 3 2] at p0
    linarith [partialDeriv_congr_nhds 1 h31_eq.symm, partialDeriv_congr_nhds 2 h32_eq.symm]

/-- Component harmonicity for $C^2$ solutions $\vec V$ of the 4D Riesz system on open
$\Omega \subset \mathbb{R}^4$: $\Delta V_l = 0$ for $l = 0, 1, 2, 3$. -/
theorem laplacian_coord_eq_zero_of_isRieszField4On {V : Vec4 → Vec4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ 2 V Ω) (hR : IsRieszField4On V Ω)
    (l : Fin 4) {x : Vec4} (hx : x ∈ Ω) : (Δ (fun y ↦ V y l)) x = 0 := by
  let conjCLM : Vec4 →L[ℝ] Vec4 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ vec4 (v 0) (-v 1) (-v 2) (-v 3)
        map_add' := fun _ _ ↦ by apply ext_vec4 <;> simp [add_comm]
        map_smul' := fun _ _ ↦ by apply ext_vec4 <;> simp }
  have hcV : ContDiffOn ℝ 2 (conjField4 V) Ω :=
    (conjCLM.contDiff.comp_contDiffOn hV).congr fun _ _ ↦ rfl
  have hM := (isRieszField4On_iff_isMonogenicQuadrupleOn_conjField4 V Ω).mp hR
  have hhl := laplacian_coord_eq_zero_of_isMonogenicQuadrupleOn hΩ hcV hM l hx
  fin_cases l
  · simpa [conjField4] using hhl
  · change Δ (fun y ↦ conjField4 V y 1) x = 0 at hhl
    change Δ (fun y ↦ V y 1) x = 0
    have heq : (fun y ↦ conjField4 V y 1) = -(fun y ↦ V y 1) := rfl
    have hcx : ContDiffAt ℝ 2 (fun y ↦ V y 1) x :=
      ((coordCLM4 1).contDiff.contDiffAt.comp x
        (hV.contDiffAt (hΩ.mem_nhds hx))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [heq] at hhl
    change Δ (fun y ↦ -V y 1) x = 0 at hhl
    rw [laplacian_eq_sum_second_partialDeriv hcx.neg] at hhl
    change (∑ i : Fin 4, partialDeriv i (partialDeriv i (-(fun y ↦ V y 1))) x) = 0 at hhl
    rw [laplacian_eq_sum_second_partialDeriv hcx]
    have hp : ∀ i : Fin 4,
        partialDeriv i (partialDeriv i (-(fun y ↦ V y 1))) x =
          -partialDeriv i (partialDeriv i (fun y ↦ V y 1)) x := fun i ↦ by
      have hf : partialDeriv i (-(fun y ↦ V y 1)) = -(partialDeriv i (fun y ↦ V y 1)) :=
        funext fun y ↦ partialDeriv_neg i _ y
      rw [hf]; exact partialDeriv_neg i _ x
    simp only [hp, Finset.sum_neg_distrib, neg_eq_zero] at hhl
    exact hhl
  · change Δ (fun y ↦ conjField4 V y 2) x = 0 at hhl
    change Δ (fun y ↦ V y 2) x = 0
    have heq : (fun y ↦ conjField4 V y 2) = -(fun y ↦ V y 2) := rfl
    have hcx : ContDiffAt ℝ 2 (fun y ↦ V y 2) x :=
      ((coordCLM4 2).contDiff.contDiffAt.comp x
        (hV.contDiffAt (hΩ.mem_nhds hx))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [heq] at hhl
    change Δ (fun y ↦ -V y 2) x = 0 at hhl
    rw [laplacian_eq_sum_second_partialDeriv hcx.neg] at hhl
    change (∑ i : Fin 4, partialDeriv i (partialDeriv i (-(fun y ↦ V y 2))) x) = 0 at hhl
    rw [laplacian_eq_sum_second_partialDeriv hcx]
    have hp : ∀ i : Fin 4,
        partialDeriv i (partialDeriv i (-(fun y ↦ V y 2))) x =
          -partialDeriv i (partialDeriv i (fun y ↦ V y 2)) x := fun i ↦ by
      have hf : partialDeriv i (-(fun y ↦ V y 2)) = -(partialDeriv i (fun y ↦ V y 2)) :=
        funext fun y ↦ partialDeriv_neg i _ y
      rw [hf]; exact partialDeriv_neg i _ x
    simp only [hp, Finset.sum_neg_distrib, neg_eq_zero] at hhl
    exact hhl
  · change Δ (fun y ↦ conjField4 V y 3) x = 0 at hhl
    change Δ (fun y ↦ V y 3) x = 0
    have heq : (fun y ↦ conjField4 V y 3) = -(fun y ↦ V y 3) := rfl
    have hcx : ContDiffAt ℝ 2 (fun y ↦ V y 3) x :=
      ((coordCLM4 3).contDiff.contDiffAt.comp x
        (hV.contDiffAt (hΩ.mem_nhds hx))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [heq] at hhl
    change Δ (fun y ↦ -V y 3) x = 0 at hhl
    rw [laplacian_eq_sum_second_partialDeriv hcx.neg] at hhl
    change (∑ i : Fin 4, partialDeriv i (partialDeriv i (-(fun y ↦ V y 3))) x) = 0 at hhl
    rw [laplacian_eq_sum_second_partialDeriv hcx]
    have hp : ∀ i : Fin 4,
        partialDeriv i (partialDeriv i (-(fun y ↦ V y 3))) x =
          -partialDeriv i (partialDeriv i (fun y ↦ V y 3)) x := fun i ↦ by
      have hf : partialDeriv i (-(fun y ↦ V y 3)) = -(partialDeriv i (fun y ↦ V y 3)) :=
        funext fun y ↦ partialDeriv_neg i _ y
      rw [hf]; exact partialDeriv_neg i _ x
    simp only [hp, Finset.sum_neg_distrib, neg_eq_zero] at hhl
    exact hhl

/-- Four-dimensional $\alpha$-axial-hyperbolic harmonic potential in $\Lambda \subset \mathbb{R}^4$
($\alpha > 0$, $\rho_4(x) > 0$, Definition at `Bryukhov-arXiv-15Sep26-3D.tex` lines 2221–2225). -/
def IsAxialHyperbolicHarmonicPotential4 (α : ℝ) (h : Vec4 → ℝ) (Λ : Set Vec4) : Prop :=
  0 < α ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < cylRho4 x) ∧
    ContDiffOn ℝ 2 h Λ ∧ IsAxialHyperbolicPotential4On α h Λ

/-- Unfolding lemma for `IsAxialHyperbolicHarmonicPotential4`. -/
theorem isAxialHyperbolicHarmonicPotential4_def (α : ℝ) (h : Vec4 → ℝ) (Λ : Set Vec4) :
    IsAxialHyperbolicHarmonicPotential4 α h Λ ↔
      0 < α ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < cylRho4 x) ∧
        ContDiffOn ℝ 2 h Λ ∧ IsAxialHyperbolicPotential4On α h Λ := by exact Iff.rfl

/-- On a simply connected open domain $\Lambda \subset \{\rho_4 > 0\}$ with $\alpha > 0$ and
$h \in C^2(\Lambda)$, `IsAxialHyperbolicHarmonicPotential4 α h Λ` is equivalent to
`IsCylLayeredPotentialField4On α (gradient h) Λ`. -/
theorem isAxialHyperbolicHarmonicPotential4_iff_gradient {α : ℝ} {h : Vec4 → ℝ}
    {Λ : Set Vec4} (hα : 0 < α) (hopen : IsOpen Λ) (hsc : IsSimplyConnected Λ)
    (hρ : ∀ x ∈ Λ, 0 < cylRho4 x) (hh : ContDiffOn ℝ 2 h Λ) :
    IsAxialHyperbolicHarmonicPotential4 α h Λ ↔ IsCylLayeredPotentialField4On α (gradient h) Λ :=
  ⟨fun hh' ↦ (gradient_isCylLayeredPotentialField4On_iff hopen hh).mpr hh'.2.2.2.2.2,
   fun hcyl ↦
     ⟨hα, hopen, hsc, hρ, hh, (gradient_isCylLayeredPotentialField4On_iff hopen hh).mp hcyl⟩⟩

/-! ### 5. Full Quaternion Coordinate Projection Formulas -/

/-- Full quaternion coordinate projection formula for $x_0$:
$x_0 = \frac{1}{4}(x - i x i - j x j - k x k)$. -/
theorem quat_re_eq_projection (x : Quaternion ℝ) :
    let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    (x.re : Quaternion ℝ) =
      (1 / 4 : ℝ) • (x - qi * x * qi - qj * x * qj - qk * x * qk) := by
  ext <;> simp [sub_eq_add_neg]; ring

/-- Full quaternion coordinate projection formula for $x_1$:
$i x_1 = \frac{1}{4}(x - i x i + j x j + k x k)$. -/
theorem quat_imI_eq_projection (x : Quaternion ℝ) :
    let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    qi * (x.imI : Quaternion ℝ) =
      (1 / 4 : ℝ) • (x - qi * x * qi + qj * x * qj + qk * x * qk) := by
  ext <;> simp [sub_eq_add_neg]; ring

/-- Full quaternion coordinate projection formula for $x_2$:
$j x_2 = \frac{1}{4}(x + i x i - j x j + k x k)$. -/
theorem quat_imJ_eq_projection (x : Quaternion ℝ) :
    let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    qj * (x.imJ : Quaternion ℝ) =
      (1 / 4 : ℝ) • (x + qi * x * qi - qj * x * qj + qk * x * qk) := by
  ext <;> simp [sub_eq_add_neg]; ring

/-- Full quaternion coordinate projection formula for $x_3$:
$k x_3 = \frac{1}{4}(x + i x i + j x j - k x k)$. -/
theorem quat_imK_eq_projection (x : Quaternion ℝ) :
    let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    qk * (x.imK : Quaternion ℝ) =
      (1 / 4 : ℝ) • (x + qi * x * qi + qj * x * qj - qk * x * qk) := by
  ext <;> simp [sub_eq_add_neg]; ring

/-- Literal inverse forms of the full quaternion coordinate projection formulas (Section 6,
`Bryukhov-arXiv-15Sep26-3D.tex` lines 2230–2237):
$x_1 = \frac{1}{4i}(x - ixi + jxj + kxk)$, $x_2 = \frac{1}{4j}(x + ixi - jxj + kxk)$, and
$x_3 = \frac{1}{4k}(x + ixi + jxj - kxk)$. -/
theorem quat_coord_inverse_projections (x : Quaternion ℝ) :
    let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    (x.imI : Quaternion ℝ) =
        ((4 : Quaternion ℝ) * qi)⁻¹ * (x - qi * x * qi + qj * x * qj + qk * x * qk) ∧
      (x.imJ : Quaternion ℝ) =
        ((4 : Quaternion ℝ) * qj)⁻¹ * (x + qi * x * qi - qj * x * qj + qk * x * qk) ∧
      (x.imK : Quaternion ℝ) =
        ((4 : Quaternion ℝ) * qk)⁻¹ * (x + qi * x * qi + qj * x * qj - qk * x * qk) := by
  intro qi qj qk
  have h4 : (4 : Quaternion ℝ) = ((4 : ℝ) : Quaternion ℝ) := by norm_cast
  have hi : ((4 : Quaternion ℝ) * qi)⁻¹ = ⟨0, -(1 / 4), 0, 0⟩ :=
    inv_eq_of_mul_eq_one_left (by rw [h4]; ext <;> simp [qi])
  have hj : ((4 : Quaternion ℝ) * qj)⁻¹ = ⟨0, 0, -(1 / 4), 0⟩ :=
    inv_eq_of_mul_eq_one_left (by rw [h4]; ext <;> simp [qj])
  have hk : ((4 : Quaternion ℝ) * qk)⁻¹ = ⟨0, 0, 0, -(1 / 4)⟩ :=
    inv_eq_of_mul_eq_one_left (by rw [h4]; ext <;> simp [qk])
  refine ⟨?_, ?_, ?_⟩
  · rw [hi]; ext <;> simp [qi, qj, qk, sub_eq_add_neg]; ring
  · rw [hj]; ext <;> simp [qi, qj, qk, sub_eq_add_neg]; ring
  · rw [hk]; ext <;> simp [qi, qj, qk, sub_eq_add_neg]; ring

/-! ### 6. Non-Vacuity Witnesses for Section 6 Predicates -/

private lemma quad4_partials (c₀ c₁ c₂ c₃ : ℝ) (i : Fin 4) (y : Vec4) :
    partialDeriv i (fun x : Vec4 ↦ c₀ * x 0 ^ 2 + c₁ * x 1 ^ 2 + c₂ * x 2 ^ 2 + c₃ * x 3 ^ 2) y =
      ![2 * c₀ * y 0, 2 * c₁ * y 1, 2 * c₂ * y 2, 2 * c₃ * y 3] i := by
  have hdc : ∀ (j : Fin 4) (z : Vec4), DifferentiableAt ℝ (fun w : Vec4 ↦ w j) z :=
    fun j z ↦ (coordCLM4 j).differentiableAt
  have hsq : ∀ (c : ℝ) (j : Fin 4) (z : Vec4),
      DifferentiableAt ℝ (fun w : Vec4 ↦ c * w j ^ 2) z := fun c j z ↦
    (contDiff_const.mul ((coordCLM4 j).contDiff.pow 2)).differentiable one_ne_zero z
  have hpsq : ∀ (c : ℝ) (j : Fin 4),
      partialDeriv i (fun w : Vec4 ↦ c * w j ^ 2) y =
        if j = i then 2 * c * y j else 0 := fun c j ↦ by
    have hsqj : DifferentiableAt ℝ (fun w : Vec4 ↦ w j ^ 2) y := (hdc j y).pow 2
    rw [partialDeriv_const_mul i c hsqj,
      show (fun w : Vec4 ↦ w j ^ 2) = fun w ↦ w j * w j from funext fun w ↦ sq _,
      partialDeriv_mul i (hdc j y) (hdc j y)]
    split_ifs with hij
    · subst hij; rw [partialDeriv_coord_same]; ring
    · rw [partialDeriv_coord_ne hij]; ring
  have h01 : DifferentiableAt ℝ (fun w : Vec4 ↦ c₀ * w 0 ^ 2 + c₁ * w 1 ^ 2) y :=
    (hsq c₀ 0 y).add (hsq c₁ 1 y)
  have h012 : DifferentiableAt ℝ
      (fun w : Vec4 ↦ c₀ * w 0 ^ 2 + c₁ * w 1 ^ 2 + c₂ * w 2 ^ 2) y :=
    h01.add (hsq c₂ 2 y)
  rw [partialDeriv_add i h012 (hsq c₃ 3 y), partialDeriv_add i h01 (hsq c₂ 2 y),
    partialDeriv_add i (hsq c₀ 0 y) (hsq c₁ 1 y),
    hpsq c₀ 0, hpsq c₁ 1, hpsq c₂ 2, hpsq c₃ 3]
  fin_cases i <;> simp

/-- Standalone non-vacuity witness for `IsAxialHyperbolicHarmonicPotential4`: for $\alpha = 2$ and
$h(x) = -x_0^2 + x_1^2 + x_2^2 + x_3^2$ ($\Delta h = 4$) on the convex open octant
$\Lambda = \{x \in \mathbb{R}^4 \mid x_1, x_2, x_3 > 0\}$, `h` is a 4D $2$-axial-hyperbolic
harmonic potential. -/
theorem isAxialHyperbolicHarmonicPotential4_witness :
    IsAxialHyperbolicHarmonicPotential4 2
      (fun x : Vec4 ↦ -(x 0 ^ 2) + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
      {x : Vec4 | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3} := by
  let Λ : Set Vec4 := {x : Vec4 | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}
  let h : Vec4 → ℝ := fun x ↦ -(x 0 ^ 2) + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  have hopen : IsOpen Λ := (isOpen_lt continuous_const (coordCLM4 1).continuous).inter
    ((isOpen_lt continuous_const (coordCLM4 2).continuous).inter
      (isOpen_lt continuous_const (coordCLM4 3).continuous))
  have hconv : Convex ℝ Λ := fun x hx y hy a b ha hb _ ↦ by
    have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := fun hu hv ↦ by
      rcases ha.eq_or_lt with rfl | _ <;> nlinarith
    exact ⟨hpos hx.1 hy.1, hpos hx.2.1 hy.2.1, hpos hx.2.2 hy.2.2⟩
  have hsc : IsSimplyConnected Λ :=
    hconv.isSimplyConnected ⟨vec4 1 1 1 1, by simp [Λ]⟩
  have hρ4 : ∀ x ∈ Λ, 0 < cylRho4 x := fun x hx ↦ (cylRho4_pos_iff x).mpr (Or.inl hx.1.ne')
  have hcd : ContDiff ℝ 3 h :=
    ((((coordCLM4 0).contDiff.pow 2).neg.add ((coordCLM4 1).contDiff.pow 2)).add
      ((coordCLM4 2).contDiff.pow 2)).add ((coordCLM4 3).contDiff.pow 2)
  have hcd2 : ContDiffOn ℝ 2 h Λ := (hcd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn
  have hdc : ∀ (j : Fin 4) (y : Vec4), DifferentiableAt ℝ (fun z : Vec4 ↦ z j) y :=
    fun j y ↦ (coordCLM4 j).differentiableAt
  have h_eq : h = fun x : Vec4 ↦ (-1) * x 0 ^ 2 + 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 1 * x 3 ^ 2 := by
    funext x; ring
  have hlap : ∀ y : Vec4, (Δ h) y = 4 := fun y ↦ by
    have hcy : ContDiffAt ℝ 2 h y := (hcd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
    rw [laplacian_eq_sum_second_partialDeriv hcy, Fin.sum_univ_four, h_eq,
      show partialDeriv 0 (fun x ↦ (-1) * x 0 ^ 2 + 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 1 * x 3 ^ 2) =
        fun z ↦ -2 * z 0 from funext fun z ↦ by
          rw [quad4_partials (-1) 1 1 1 0 z]; simp,
      show partialDeriv 1 (fun x ↦ (-1) * x 0 ^ 2 + 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 1 * x 3 ^ 2) =
        fun z ↦ 2 * z 1 from funext fun z ↦ by
          rw [quad4_partials (-1) 1 1 1 1 z]; simp,
      show partialDeriv 2 (fun x ↦ (-1) * x 0 ^ 2 + 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 1 * x 3 ^ 2) =
        fun z ↦ 2 * z 2 from funext fun z ↦ by
          rw [quad4_partials (-1) 1 1 1 2 z]; simp,
      show partialDeriv 3 (fun x ↦ (-1) * x 0 ^ 2 + 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 1 * x 3 ^ 2) =
        fun z ↦ 2 * z 3 from funext fun z ↦ by
          rw [quad4_partials (-1) 1 1 1 3 z]; simp,
      partialDeriv_const_mul 0 (-2) (hdc 0 y), partialDeriv_coord_same,
      partialDeriv_const_mul 1 2 (hdc 1 y), partialDeriv_coord_same,
      partialDeriv_const_mul 2 2 (hdc 2 y), partialDeriv_coord_same,
      partialDeriv_const_mul 3 2 (hdc 3 y), partialDeriv_coord_same]
    ring
  have hpde : IsAxialHyperbolicPotential4On 2 h Λ := fun x _ ↦ by
    rw [hlap x, h_eq, quad4_partials (-1) 1 1 1 1 x, quad4_partials (-1) 1 1 1 2 x,
      quad4_partials (-1) 1 1 1 3 x]
    simp; ring
  exact ⟨by norm_num, hopen, hsc, hρ4, hcd2, hpde⟩

/-- Non-vacuity witness for Section 6 4D predicates on the convex open octant
$\Lambda = \{x \in \mathbb{R}^4 \mid x_1, x_2, x_3 > 0\}$:
1. For the harmonic potential $h_R(x) = -3 x_0^2 + x_1^2 + x_2^2 + x_3^2$ ($\Delta h_R = 0$),
   $\nabla h_R$ is nontrivial and solves `IsRieszField4On`, its conjugate solves the 4D monogenic
   system `IsMonogenicQuadrupleOn`, and all four components are harmonic ($\Delta u_l = 0$).
2. For $\alpha = 2$ and $h(x) = -x_0^2 + x_1^2 + x_2^2 + x_3^2$, `h` satisfies
   `IsAxialHyperbolicHarmonicPotential4 2 h Λ`, `gradient h` solves
   `IsCylLayeredPotentialField4On 2`, `conjField4 (gradient h)` solves `IsAxialCRQuadrupleOn 2`,
   `cylDensity4 2` is a Jacobi multiplier for `-gradient h`, and the integral curve
   $t \mapsto (e^{-2t}, e^{2t}, e^{2t}, e^{2t})$ stays in $\Lambda$ and solves
   `IsGradient4PathlineOn`.
-/
theorem fourDim_monogenic_nonvacuity_witness :
    let Λ : Set Vec4 := {x : Vec4 | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}
    let hR : Vec4 → ℝ := fun x ↦ -3 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
    let h : Vec4 → ℝ := fun x ↦ -(x 0 ^ 2) + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
    let γ : ℝ → Vec4 := fun t ↦
      vec4 (Real.exp (-2 * t)) (Real.exp (2 * t)) (Real.exp (2 * t)) (Real.exp (2 * t))
    gradient hR (vec4 1 1 1 1) ≠ 0 ∧
      IsRieszField4On (gradient hR) Λ ∧
      IsMonogenicQuadrupleOn (conjField4 (gradient hR)) Λ ∧
      (∀ l : Fin 4, ∀ x ∈ Λ, (Δ (fun y ↦ conjField4 (gradient hR) y l)) x = 0) ∧
      IsAxialHyperbolicHarmonicPotential4 2 h Λ ∧
      IsCylLayeredPotentialField4On 2 (gradient h) Λ ∧
      IsAxialCRQuadrupleOn 2 (conjField4 (gradient h)) Λ ∧
      IsJacobiMultiplierOn (cylDensity4 2) (-gradient h) Λ ∧
      IsGradient4PathlineOn h γ univ ∧ (∀ t, γ t ∈ Λ) := by
  intro Λ hR h γ
  have hpot : IsAxialHyperbolicHarmonicPotential4 2 h Λ :=
    isAxialHyperbolicHarmonicPotential4_witness
  have hopen : IsOpen Λ := hpot.2.1
  have hρ4 : ∀ x ∈ Λ, 0 < cylRho4 x := hpot.2.2.2.1
  have hh_cd : ContDiffOn ℝ 2 h Λ := hpot.2.2.2.2.1
  have hcyl : IsCylLayeredPotentialField4On 2 (gradient h) Λ :=
    (gradient_isCylLayeredPotentialField4On_iff hopen hh_cd).mpr hpot.2.2.2.2.2
  have hcr := (isCylLayeredPotentialField4On_iff_isAxialCRQuadrupleOn 2 (gradient h) Λ).mp hcyl
  have hjac := (isJacobiMultiplierOn_cylDensity4_neg_gradient_iff 2 hopen hρ4 hh_cd).1.mpr
    hpot.2.2.2.2.2
  have hR_cd : ContDiff ℝ 3 hR :=
    (((contDiff_const.mul ((coordCLM4 0).contDiff.pow 2)).add
      ((coordCLM4 1).contDiff.pow 2)).add ((coordCLM4 2).contDiff.pow 2)).add
      ((coordCLM4 3).contDiff.pow 2)
  have hR_cd2 : ContDiffOn ℝ 2 hR Λ :=
    (hR_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn
  have hR_eq : hR = fun x : Vec4 ↦ (-3) * x 0 ^ 2 + 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 1 * x 3 ^ 2 := by
    funext x; ring
  have hdc : ∀ (j : Fin 4) (y : Vec4), DifferentiableAt ℝ (fun z : Vec4 ↦ z j) y :=
    fun j y ↦ (coordCLM4 j).differentiableAt
  have hR_lap : ∀ x ∈ Λ, (Δ hR) x = 0 := fun x _ ↦ by
    have hcx : ContDiffAt ℝ 2 hR x := (hR_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
    rw [laplacian_eq_sum_second_partialDeriv hcx, Fin.sum_univ_four, hR_eq,
      show partialDeriv 0 (fun y ↦ (-3) * y 0 ^ 2 + 1 * y 1 ^ 2 + 1 * y 2 ^ 2 + 1 * y 3 ^ 2) =
        fun z ↦ -6 * z 0 from funext fun z ↦ by
          rw [quad4_partials (-3) 1 1 1 0 z]; simp only [Matrix.cons_val_zero]; ring,
      show partialDeriv 1 (fun y ↦ (-3) * y 0 ^ 2 + 1 * y 1 ^ 2 + 1 * y 2 ^ 2 + 1 * y 3 ^ 2) =
        fun z ↦ 2 * z 1 from funext fun z ↦ by
          rw [quad4_partials (-3) 1 1 1 1 z]; simp,
      show partialDeriv 2 (fun y ↦ (-3) * y 0 ^ 2 + 1 * y 1 ^ 2 + 1 * y 2 ^ 2 + 1 * y 3 ^ 2) =
        fun z ↦ 2 * z 2 from funext fun z ↦ by
          rw [quad4_partials (-3) 1 1 1 2 z]; simp,
      show partialDeriv 3 (fun y ↦ (-3) * y 0 ^ 2 + 1 * y 1 ^ 2 + 1 * y 2 ^ 2 + 1 * y 3 ^ 2) =
        fun z ↦ 2 * z 3 from funext fun z ↦ by
          rw [quad4_partials (-3) 1 1 1 3 z]; simp,
      partialDeriv_const_mul 0 (-6) (hdc 0 x), partialDeriv_coord_same,
      partialDeriv_const_mul 1 2 (hdc 1 x), partialDeriv_coord_same,
      partialDeriv_const_mul 2 2 (hdc 2 x), partialDeriv_coord_same,
      partialDeriv_const_mul 3 2 (hdc 3 x), partialDeriv_coord_same]
    ring
  have hriesz : IsRieszField4On (gradient hR) Λ :=
    (isRieszField4On_gradient_iff hopen hR_cd2).mpr hR_lap
  have hmono : IsMonogenicQuadrupleOn (conjField4 (gradient hR)) Λ :=
    (isRieszField4On_iff_isMonogenicQuadrupleOn_conjField4 (gradient hR) Λ).mp hriesz
  have hR_ne0 : gradient hR (vec4 1 1 1 1) ≠ 0 := fun h0 ↦ by
    have hc : partialDeriv 0 hR (vec4 1 1 1 1) = 0 := by
      rw [← gradient_apply_eq_partialDeriv]; exact congr_arg (· 0) h0
    rw [hR_eq, quad4_partials (-3) 1 1 1 0] at hc; norm_num at hc
  have hconj_cd2 : ContDiffOn ℝ 2 (conjField4 (gradient hR)) Λ := by
    let conjCLM : Vec4 →L[ℝ] Vec4 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ vec4 (v 0) (-v 1) (-v 2) (-v 3)
          map_add' := fun _ _ ↦ by apply ext_vec4 <;> simp [add_comm]
          map_smul' := fun _ _ ↦ by apply ext_vec4 <;> simp }
    have hgr_cd2 : ContDiffOn ℝ 2 (gradient hR) Λ := fun x _ ↦
      ((hR_cd.contDiffAt).gradient_right (by norm_num)).contDiffWithinAt
    exact (conjCLM.contDiff.comp_contDiffOn hgr_cd2).congr fun _ _ ↦ rfl
  have hcomp_harm : ∀ l : Fin 4, ∀ x ∈ Λ,
      (Δ (fun y ↦ conjField4 (gradient hR) y l)) x = 0 := fun l x hx ↦
    laplacian_coord_eq_zero_of_isMonogenicQuadrupleOn hopen hconj_cd2 hmono l hx
  have h_eq : h = fun x : Vec4 ↦ (-1) * x 0 ^ 2 + 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 1 * x 3 ^ 2 := by
    funext x; ring
  have hpath : IsGradient4PathlineOn h γ univ :=
    (isGradient4PathlineOn_iff_coord h γ univ).mpr fun t _ i ↦ by
      have hd_n2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
        (((hasDerivAt_id' t).const_mul (-2)).exp).congr_deriv (by ring)
      have hd_p2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t :=
        (((hasDerivAt_id' t).const_mul 2).exp).congr_deriv (by ring)
      fin_cases i
      · change HasDerivAt (fun τ ↦ Real.exp (-2 * τ)) (partialDeriv 0 h (γ t)) t
        rw [h_eq, quad4_partials (-1) 1 1 1 0]; simpa [γ] using hd_n2
      · change HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (partialDeriv 1 h (γ t)) t
        rw [h_eq, quad4_partials (-1) 1 1 1 1]; simpa [γ] using hd_p2
      · change HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (partialDeriv 2 h (γ t)) t
        rw [h_eq, quad4_partials (-1) 1 1 1 2]; simpa [γ] using hd_p2
      · change HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (partialDeriv 3 h (γ t)) t
        rw [h_eq, quad4_partials (-1) 1 1 1 3]; simpa [γ] using hd_p2
  exact ⟨hR_ne0, hriesz, hmono, hcomp_harm, hpot, hcyl, hcr, hjac, hpath,
    fun t ↦ ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩⟩

end Papers.arxiv_2412_19536
