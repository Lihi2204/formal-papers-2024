module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Montaldo, Andrea Ratto,
   "Triharmonic curves in the 3-dimensional Sol space", arXiv:2404.01963,
   https://arxiv.org/abs/2404.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01963.SolConnection

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Frenet–Serret Apparatus, Geodesic Curvature, and Torsion on Sol

This module develops the intrinsic Frenet–Serret moving frame $\{T, N, B\}$, the Frenet–Serret
differential equations, and the explicit coordinate formulas for the geodesic curvature $\kappa$
and torsion $\tau$ of unit-speed Frenet curves in $\mathrm{Sol}$ for `arXiv:2404.01963` (v1).

## Main declarations

* **Frenet apparatus and Frenet curve predicate**: `solUnitTangent`, `solCovAccel`,
  `solGeodesicCurvature`, `IsSolFrenetCurveOn`, `IsSolFrenetCurve`, `solPrincipalNormal`,
  `solBinormal`, `solTorsion`.
* **Orthonormality and Frenet–Serret equations**: `orthonormal_solFrenetFrame`,
  `alongCurveWithin_solUnitTangent`, `alongCurveWithin_solPrincipalNormal`,
  `alongCurveWithin_solBinormal`.
* **Explicit coordinate formulas**: `solGeodesicCurvature_sq_eq`, `solTorsionNum`,
  `solTorsionDenom`, `solTorsionDenom_eq`, `solTorsionDenom_pos`, and `solTorsion_eq_div`.

## Source correspondence

* `\label{sec-preliminaries}` (`main.tex`, Section 2):
  - `\label{T}`: `solUnitTangent`, `frameCoord1_solUnitTangent`, `frameCoord2_solUnitTangent`,
    `frameCoord3_solUnitTangent`.
  - `\label{Frenet-field}`: `IsSolFrenetCurveOn`, `orthonormal_solFrenetFrame`,
    `alongCurveWithin_solUnitTangent`, `alongCurveWithin_solPrincipalNormal`,
    `alongCurveWithin_solBinormal`.
  - `\label{geodesiccurvaturegeneral}`: `solGeodesicCurvature_sq_eq`.
  - `\label{torsionegeneral}`: `solTorsionNum`, `solTorsionDenom`, `solTorsion_eq_div`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Real Set TauCeti TauCeti.Sol
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01963

/-! ### 1. Unit tangent, covariant acceleration, Frenet frame, curvature, and torsion -/

/-- Unit tangent vector field $T(s) = \gamma'(s)$ of $\gamma : \mathbb{R} \to \mathrm{Sol}$
within a parameter set $U \subseteq \mathbb{R}$. -/
def solUnitTangent (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    TangentSpace solModelWithCorners (γ s) :=
  TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s

theorem solUnitTangent_def (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    solUnitTangent γ U s = TauCeti.Manifold.curveVelocityWithin solModelWithCorners γ U s := (rfl)

/-- The covariant acceleration $\nabla_T T(s)$ of a curve $\gamma : \mathbb{R} \to \mathrm{Sol}$
within $U \subseteq \mathbb{R}$. -/
def solCovAccel (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    TangentSpace solModelWithCorners (γ s) :=
  alongCurveWithin solLeviCivita γ (solUnitTangent γ U) U s

theorem solCovAccel_def (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    solCovAccel γ U s = alongCurveWithin solLeviCivita γ (solUnitTangent γ U) U s := (rfl)

/-- The geodesic curvature $\kappa(s) = \|\nabla_T T(s)\|$ of a unit-speed curve in `Sol`. -/
def solGeodesicCurvature (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) : ℝ :=
  ‖solCovAccel γ U s‖

theorem solGeodesicCurvature_def (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    solGeodesicCurvature γ U s = ‖solCovAccel γ U s‖ := (rfl)

theorem solGeodesicCurvature_nonneg (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    0 ≤ solGeodesicCurvature γ U s := norm_nonneg _

/-- A **Frenet curve** on an open parameter set $U \subseteq \mathbb{R}$ in `Sol`: a smooth
arc-length parametrized curve with strictly positive geodesic curvature $\kappa(s) > 0$ on $U$. -/
structure IsSolFrenetCurveOn (γ : ℝ → Sol) (U : Set ℝ) : Prop where
  /-- The parameter domain is open in `ℝ`. -/
  isOpen : IsOpen U
  /-- The curve is $C^\infty$ on $U$. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U
  /-- The curve is parametrized by arc length ($\|T(s)\| = 1$ for all $s \in U$). -/
  unitSpeed : ∀ s ∈ U, ‖solUnitTangent γ U s‖ = 1
  /-- The geodesic curvature $\kappa(s) = \|\nabla_T T(s)\|$ is strictly positive on $U$. -/
  curvature_pos : ∀ s ∈ U, 0 < solGeodesicCurvature γ U s

/-- An all-time Frenet curve in `Sol` ($U = \mathbb{R}$). -/
def IsSolFrenetCurve (γ : ℝ → Sol) : Prop := IsSolFrenetCurveOn γ Set.univ

theorem isSolFrenetCurveOn_iff (γ : ℝ → Sol) (U : Set ℝ) :
    IsSolFrenetCurveOn γ U ↔
      IsOpen U ∧ ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U ∧
        (∀ s ∈ U, ‖solUnitTangent γ U s‖ = 1) ∧
        (∀ s ∈ U, 0 < solGeodesicCurvature γ U s) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The principal normal vector field $N(s) = \kappa(s)^{-1}\nabla_T T(s)$ along a curve in
`Sol`. -/
def solPrincipalNormal (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    TangentSpace solModelWithCorners (γ s) :=
  (solGeodesicCurvature γ U s)⁻¹ • solCovAccel γ U s

theorem solPrincipalNormal_def (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    solPrincipalNormal γ U s = (solGeodesicCurvature γ U s)⁻¹ • solCovAccel γ U s := (rfl)

/-- The oriented binormal vector field $B(s) = T(s) \times N(s)$ along a curve in `Sol`. -/
def solBinormal (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    TangentSpace solModelWithCorners (γ s) :=
  TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation (γ s)
    (solUnitTangent γ U s) (solPrincipalNormal γ U s)

theorem solBinormal_def (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    solBinormal γ U s =
      TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation (γ s)
        (solUnitTangent γ U s) (solPrincipalNormal γ U s) := (rfl)

/-- The torsion $\tau(s) = -\langle \nabla_T B(s), N(s) \rangle$ along a Frenet curve in `Sol`. -/
def solTorsion (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) : ℝ :=
  -⟪alongCurveWithin solLeviCivita γ (solBinormal γ U) U s, solPrincipalNormal γ U s⟫

theorem solTorsion_def (γ : ℝ → Sol) (U : Set ℝ) (s : ℝ) :
    solTorsion γ U s =
      -⟪alongCurveWithin solLeviCivita γ (solBinormal γ U) U s, solPrincipalNormal γ U s⟫ := (rfl)

/-! ### 2. Open-interval derivatives, smoothness, and curvature formula -/

/-- On an open set $U$, `solUnitTangent γ U s` agrees with the unrestricted velocity at
$s \in U$. -/
theorem solUnitTangent_eq_curveVelocity {γ : ℝ → Sol} {U : Set ℝ} (hU : IsOpen U) {s : ℝ}
    (hs : s ∈ U) :
    solUnitTangent γ U s = TauCeti.Manifold.curveVelocity solModelWithCorners γ s :=
  TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (hU.mem_nhds hs)

/-- On an open set $U$, `solCovAccel γ U s` agrees with the unrestricted covariant acceleration at
$s \in U$. -/
theorem solCovAccel_eq_alongCurve {γ : ℝ → Sol} {U : Set ℝ} (hU : IsOpen U) {s : ℝ}
    (hs : s ∈ U) :
    solCovAccel γ U s =
      alongCurve solLeviCivita γ (TauCeti.Manifold.curveVelocity solModelWithCorners γ) s := by
  have hint : interior U ∈ 𝓝 s := interior_mem_nhds.mpr (hU.mem_nhds hs)
  have hev : ∀ᶠ r in 𝓝[U] s,
      solUnitTangent γ U r = TauCeti.Manifold.curveVelocity solModelWithCorners γ r :=
    Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hint) fun r hr ↦
      TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr)
  rw [solCovAccel_def,
    alongCurveWithin_congr solLeviCivita γ _ hev (solUnitTangent_eq_curveVelocity hU hs),
    alongCurveWithin_of_mem_nhds solLeviCivita γ _ (hU.mem_nhds hs)]

private lemma mdifferentiableAt_of_contMDiffOn_open {γ : ℝ → Sol} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U) {s : ℝ} (hs : s ∈ U) :
    MDifferentiableAt 𝓘(ℝ, ℝ) solModelWithCorners γ s :=
  ((hγ.mdifferentiableOn (by simp)) s hs).mdifferentiableAt (hU.mem_nhds hs)

/-- Coordinate functions of a $C^\infty$ curve on an open set $U$ are $C^\infty$ on $U$. -/
theorem IsSolFrenetCurveOn.contDiffOn_coords {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) :
    ContDiffOn ℝ ∞ (fun s ↦ (γ s).x) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ (γ s).y) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ (γ s).z) U := by
  have hprod : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ (toProd ∘ γ) U := by
    simpa only [coe_toProdDiffeomorph] using
      (toProdDiffeomorph.contMDiff (n := ∞)).comp_contMDiffOn hγ.contMDiffOn
  have hcd : ContDiffOn ℝ ∞ (fun s ↦ ((γ s).x, (γ s).y, (γ s).z)) U := by
    have h1 := contMDiffOn_iff_contDiffOn.mp hprod
    refine h1.congr fun s _ ↦ ?_
    ext <;> simp
  exact ⟨hcd.fst, hcd.snd.fst, hcd.snd.snd⟩

/-- First frame coordinate of $T(s)$ on an open set $U$: $T_1(s) = x'(s) e^{z(s)}$. -/
theorem frameCoord1_solUnitTangent {γ : ℝ → Sol} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U) {s : ℝ} (hs : s ∈ U) :
    frameCoord1 (γ s) (solUnitTangent γ U s) =
      deriv (fun r ↦ (γ r).x) s * exp (γ s).z := by
  rw [solUnitTangent_eq_curveVelocity hU hs,
    curveVelocity_sol_eq (mdifferentiableAt_of_contMDiffOn_open hU hγ hs)]
  simp

/-- Second frame coordinate of $T(s)$ on an open set $U$: $T_2(s) = y'(s) e^{-z(s)}$. -/
theorem frameCoord2_solUnitTangent {γ : ℝ → Sol} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U) {s : ℝ} (hs : s ∈ U) :
    frameCoord2 (γ s) (solUnitTangent γ U s) =
      deriv (fun r ↦ (γ r).y) s * exp (-(γ s).z) := by
  rw [solUnitTangent_eq_curveVelocity hU hs,
    curveVelocity_sol_eq (mdifferentiableAt_of_contMDiffOn_open hU hγ hs)]
  simp

/-- Third frame coordinate of $T(s)$ on an open set $U$: $T_3(s) = z'(s)$. -/
theorem frameCoord3_solUnitTangent {γ : ℝ → Sol} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ U) {s : ℝ} (hs : s ∈ U) :
    frameCoord3 (γ s) (solUnitTangent γ U s) = deriv (fun r ↦ (γ r).z) s := by
  rw [solUnitTangent_eq_curveVelocity hU hs,
    curveVelocity_sol_eq (mdifferentiableAt_of_contMDiffOn_open hU hγ hs)]
  simp

/-- Unit-speed coordinate identity $e^{2 z(s)} x'(s)^2 + e^{-2 z(s)} y'(s)^2 + z'(s)^2 = 1$. -/
theorem IsSolFrenetCurveOn.unitSpeed_coords {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    exp (2 * (γ s).z) * deriv (fun r ↦ (γ r).x) s ^ 2 +
      exp (-2 * (γ s).z) * deriv (fun r ↦ (γ r).y) s ^ 2 +
      deriv (fun r ↦ (γ r).z) s ^ 2 = 1 := by
  have h1 : ‖solUnitTangent γ U s‖ ^ 2 = 1 := by rw [hγ.unitSpeed s hs, one_pow]
  rw [norm_sq_eq_frameCoord_sq, frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hs] at h1
  have he1 : exp (γ s).z ^ 2 = exp (2 * (γ s).z) := by rw [sq, ← exp_add]; ring_nf
  have he2 : exp (-(γ s).z) ^ 2 = exp (-2 * (γ s).z) := by rw [sq, ← exp_add]; ring_nf
  rw [mul_pow, mul_pow, he1, he2] at h1
  linear_combination h1

private lemma contDiffOn_iteratedDeriv_on_open {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (ih.derivWithin hU.uniqueDiffOn (m := ∞) (by simp)).congr
      fun s hs ↦ (derivWithin_of_mem_nhds (hU.mem_nhds hs)).symm

private lemma differentiableAt_of_contDiffOn_open {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {s : ℝ} (hs : s ∈ U) : DifferentiableAt ℝ f s :=
  (hf.differentiableOn (by simp) s hs).differentiableAt (hU.mem_nhds hs)

/-- Coordinate frame expansion of the covariant acceleration $\nabla_T T(s)$ along a Frenet curve
in `Sol`. -/
theorem IsSolFrenetCurveOn.solCovAccel_eq_frame {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    let x' := deriv (fun r ↦ (γ r).x) s
    let y' := deriv (fun r ↦ (γ r).y) s
    let z' := deriv (fun r ↦ (γ r).z) s
    let x'' := deriv (deriv (fun r ↦ (γ r).x)) s
    let y'' := deriv (deriv (fun r ↦ (γ r).y)) s
    let z'' := deriv (deriv (fun r ↦ (γ r).z)) s
    solCovAccel γ U s =
      (exp (γ s).z * (x'' + 2 * x' * z')) • e1 (γ s) +
        (exp (-(γ s).z) * (y'' - 2 * y' * z')) • e2 (γ s) +
        (z'' - exp (2 * (γ s).z) * x' ^ 2 + exp (-2 * (γ s).z) * y' ^ 2) • e3 (γ s) := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := hγ.contDiffOn_coords
  have hx1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hx 1
  have hy1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hy 1
  have hz1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hz 1
  simp only [iteratedDeriv_one] at hx1 hy1 hz1
  have hT1_eq : EqOn (fun r ↦ frameCoord1 (γ r)
      (TauCeti.Manifold.curveVelocity solModelWithCorners γ r))
      (fun r ↦ deriv (fun q ↦ (γ q).x) r * exp (γ r).z) U := fun r hr ↦ by
    change frameCoord1 (γ r) (TauCeti.Manifold.curveVelocity solModelWithCorners γ r) = _
    rw [← solUnitTangent_eq_curveVelocity hγ.isOpen hr]
    exact frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hr
  have hT2_eq : EqOn (fun r ↦ frameCoord2 (γ r)
      (TauCeti.Manifold.curveVelocity solModelWithCorners γ r))
      (fun r ↦ deriv (fun q ↦ (γ q).y) r * exp (-(γ r).z)) U := fun r hr ↦ by
    change frameCoord2 (γ r) (TauCeti.Manifold.curveVelocity solModelWithCorners γ r) = _
    rw [← solUnitTangent_eq_curveVelocity hγ.isOpen hr]
    exact frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hr
  have hT3_eq : EqOn (fun r ↦ frameCoord3 (γ r)
      (TauCeti.Manifold.curveVelocity solModelWithCorners γ r))
      (fun r ↦ deriv (fun q ↦ (γ q).z) r) U := fun r hr ↦ by
    change frameCoord3 (γ r) (TauCeti.Manifold.curveVelocity solModelWithCorners γ r) = _
    rw [← solUnitTangent_eq_curveVelocity hγ.isOpen hr]
    exact frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hr
  have hd1 : HasDerivAt (fun r ↦ deriv (fun q ↦ (γ q).x) r * exp (γ r).z)
      (deriv (deriv (fun r ↦ (γ r).x)) s * exp (γ s).z +
        deriv (fun r ↦ (γ r).x) s * (exp (γ s).z * deriv (fun r ↦ (γ r).z) s)) s :=
    (differentiableAt_of_contDiffOn_open hγ.isOpen hx1 hs).hasDerivAt.mul
      (differentiableAt_of_contDiffOn_open hγ.isOpen hz hs).hasDerivAt.exp
  have hd2 : HasDerivAt (fun r ↦ deriv (fun q ↦ (γ q).y) r * exp (-(γ r).z))
      (deriv (deriv (fun r ↦ (γ r).y)) s * exp (-(γ s).z) +
        deriv (fun r ↦ (γ r).y) s * (exp (-(γ s).z) * (-deriv (fun r ↦ (γ r).z) s))) s :=
    (differentiableAt_of_contDiffOn_open hγ.isOpen hy1 hs).hasDerivAt.mul
      (differentiableAt_of_contDiffOn_open hγ.isOpen hz hs).hasDerivAt.neg.exp
  have hd3 : HasDerivAt (fun r ↦ deriv (fun q ↦ (γ q).z) r)
      (deriv (deriv (fun r ↦ (γ r).z)) s) s :=
    (differentiableAt_of_contDiffOn_open hγ.isOpen hz1 hs).hasDerivAt
  have hev := hγ.isOpen.mem_nhds hs
  have hf1 : HasDerivAt (fun r ↦ frameCoord1 (γ r)
      (TauCeti.Manifold.curveVelocity solModelWithCorners γ r)) _ s :=
    hd1.congr_of_eventuallyEq (Filter.eventually_of_mem hev hT1_eq)
  have hf2 : HasDerivAt (fun r ↦ frameCoord2 (γ r)
      (TauCeti.Manifold.curveVelocity solModelWithCorners γ r)) _ s :=
    hd2.congr_of_eventuallyEq (Filter.eventually_of_mem hev hT2_eq)
  have hf3 : HasDerivAt (fun r ↦ frameCoord3 (γ r)
      (TauCeti.Manifold.curveVelocity solModelWithCorners γ r)) _ s :=
    hd3.congr_of_eventuallyEq (Filter.eventually_of_mem hev hT3_eq)
  rw [solCovAccel_eq_alongCurve hγ.isOpen hs,
    alongCurve_sol_eq (mdifferentiableAt_of_contMDiffOn_open hγ.isOpen hγ.contMDiffOn hs)
      hf1.differentiableAt hf2.differentiableAt hf3.differentiableAt]
  dsimp only
  rw [hf1.deriv, hf2.deriv, hf3.deriv,
    show frameCoord1 (γ s) (TauCeti.Manifold.curveVelocity solModelWithCorners γ s) = _ from
      hT1_eq hs,
    show frameCoord2 (γ s) (TauCeti.Manifold.curveVelocity solModelWithCorners γ s) = _ from
      hT2_eq hs,
    show frameCoord3 (γ s) (TauCeti.Manifold.curveVelocity solModelWithCorners γ s) = _ from
      hT3_eq hs]
  have he1 : exp (γ s).z * exp (γ s).z = exp (2 * (γ s).z) := by rw [← exp_add]; ring_nf
  have he2 : exp (-(γ s).z) * exp (-(γ s).z) = exp (-2 * (γ s).z) := by rw [← exp_add]; ring_nf
  apply ext_frameCoord <;> simp
  · ring
  · ring
  · simp only [neg_mul] at he2
    linear_combination -deriv (fun r ↦ (γ r).x) s ^ 2 * he1 +
      deriv (fun r ↦ (γ r).y) s ^ 2 * he2

/-- **Explicit geodesic curvature formula** (`\label{geodesiccurvaturegeneral}`):
$$\kappa^2(s) = e^{2z}(x'' + 2x'z')^2 + e^{-2z}(y'' - 2y'z')^2
  + (z'' - e^{2z}x'^2 + e^{-2z}y'^2)^2.$$ -/
theorem IsSolFrenetCurveOn.solGeodesicCurvature_sq_eq {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    let x' := deriv (fun r ↦ (γ r).x) s
    let y' := deriv (fun r ↦ (γ r).y) s
    let z' := deriv (fun r ↦ (γ r).z) s
    let x'' := deriv (deriv (fun r ↦ (γ r).x)) s
    let y'' := deriv (deriv (fun r ↦ (γ r).y)) s
    let z'' := deriv (deriv (fun r ↦ (γ r).z)) s
    solGeodesicCurvature γ U s ^ 2 =
      exp (2 * (γ s).z) * (x'' + 2 * x' * z') ^ 2 +
        exp (-2 * (γ s).z) * (y'' - 2 * y' * z') ^ 2 +
        (z'' - exp (2 * (γ s).z) * x' ^ 2 + exp (-2 * (γ s).z) * y' ^ 2) ^ 2 := by
  dsimp only
  rw [solGeodesicCurvature_def, norm_sq_eq_frameCoord_sq, hγ.solCovAccel_eq_frame hs]
  simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
    frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
    frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
    frameCoord3_e3, mul_one, mul_zero, add_zero, zero_add]
  have he1 : exp (γ s).z ^ 2 = exp (2 * (γ s).z) := by rw [sq, ← exp_add]; ring_nf
  have he2 : exp (-(γ s).z) ^ 2 = exp (-2 * (γ s).z) := by rw [sq, ← exp_add]; ring_nf
  linear_combination
    (deriv (deriv (fun r ↦ (γ r).x)) s + 2 * deriv (fun r ↦ (γ r).x) s *
      deriv (fun r ↦ (γ r).z) s) ^ 2 * he1 +
    (deriv (deriv (fun r ↦ (γ r).y)) s - 2 * deriv (fun r ↦ (γ r).y) s *
      deriv (fun r ↦ (γ r).z) s) ^ 2 * he2

/-! ### 3. Orthonormality and Frenet–Serret equations (`\label{Frenet-field}`) -/

/-- Along a Frenet curve in `Sol`, the covariant acceleration $\nabla_T T(s)$ is orthogonal to the
unit tangent $T(s)$ at every $s \in U$. -/
theorem IsSolFrenetCurveOn.inner_solUnitTangent_solCovAccel {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    ⟪solUnitTangent γ U s, solCovAccel γ U s⟫ = 0 := by
  rw [inner_eq_frameCoord, frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hs, hγ.solCovAccel_eq_frame hs]
  simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
    frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
    frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
    frameCoord3_e3, mul_one, mul_zero, add_zero, zero_add]
  obtain ⟨hx, hy, hz⟩ := hγ.contDiffOn_coords
  have hx1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hx 1
  have hy1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hy 1
  have hz1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hz 1
  simp only [iteratedDeriv_one] at hx1 hy1 hz1
  let f : ℝ → ℝ := fun r ↦
    exp (2 * (γ r).z) * deriv (fun q ↦ (γ q).x) r ^ 2 +
      exp (-2 * (γ r).z) * deriv (fun q ↦ (γ q).y) r ^ 2 +
      deriv (fun q ↦ (γ q).z) r ^ 2
  have hf_const : EqOn f (fun _ ↦ (1 : ℝ)) U := fun r hr ↦ hγ.unitSpeed_coords hr
  have hdx := (differentiableAt_of_contDiffOn_open hγ.isOpen hx1 hs).hasDerivAt
  have hdy := (differentiableAt_of_contDiffOn_open hγ.isOpen hy1 hs).hasDerivAt
  have hdz := (differentiableAt_of_contDiffOn_open hγ.isOpen hz1 hs).hasDerivAt
  have hze := (differentiableAt_of_contDiffOn_open hγ.isOpen hz hs).hasDerivAt
  have hd_f : HasDerivAt f
      ((exp (2 * (γ s).z) * (2 * deriv (fun r ↦ (γ r).z) s)) *
          (deriv (fun r ↦ (γ r).x) s * deriv (fun r ↦ (γ r).x) s) +
        exp (2 * (γ s).z) * (deriv (deriv (fun r ↦ (γ r).x)) s * deriv (fun r ↦ (γ r).x) s +
          deriv (fun r ↦ (γ r).x) s * deriv (deriv (fun r ↦ (γ r).x)) s) +
        ((exp (-2 * (γ s).z) * (-2 * deriv (fun r ↦ (γ r).z) s)) *
          (deriv (fun r ↦ (γ r).y) s * deriv (fun r ↦ (γ r).y) s) +
          exp (-2 * (γ s).z) * (deriv (deriv (fun r ↦ (γ r).y)) s * deriv (fun r ↦ (γ r).y) s +
            deriv (fun r ↦ (γ r).y) s * deriv (deriv (fun r ↦ (γ r).y)) s)) +
        (deriv (deriv (fun r ↦ (γ r).z)) s * deriv (fun r ↦ (γ r).z) s +
          deriv (fun r ↦ (γ r).z) s * deriv (deriv (fun r ↦ (γ r).z)) s)) s :=
    ((((hze.const_mul 2).exp.mul (hdx.pow 2)).add
      (((hze.const_mul (-2)).exp).mul (hdy.pow 2))).add (hdz.pow 2)).congr_deriv
      (by simp only [Pi.pow_apply, Nat.cast_ofNat]; ring)
  have h0 : deriv f s = 0 :=
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hγ.isOpen.mem_nhds hs) fun r hr ↦ hf_const hr)).deriv
  rw [hd_f.deriv] at h0
  have he1 : exp (γ s).z * exp (γ s).z = exp (2 * (γ s).z) := by rw [← exp_add]; ring_nf
  have he2 : exp (-(γ s).z) * exp (-(γ s).z) = exp (-2 * (γ s).z) := by rw [← exp_add]; ring_nf
  set x' := deriv (fun r ↦ (γ r).x) s
  set y' := deriv (fun r ↦ (γ r).y) s
  set z' := deriv (fun r ↦ (γ r).z) s
  set x'' := deriv (deriv (fun r ↦ (γ r).x)) s
  set y'' := deriv (deriv (fun r ↦ (γ r).y)) s
  linear_combination
    (1 / 2 : ℝ) * h0 + (x' * x'' + 2 * x' ^ 2 * z') * he1 +
      (y' * y'' - 2 * y' ^ 2 * z') * he2

/-- The principal normal $N(s)$ has unit norm at every $s \in U$ along a Frenet curve. -/
theorem IsSolFrenetCurveOn.norm_solPrincipalNormal {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    ‖solPrincipalNormal γ U s‖ = 1 := by
  rw [solPrincipalNormal_def, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (hγ.curvature_pos s hs), ← solGeodesicCurvature_def]
  exact inv_mul_cancel₀ (hγ.curvature_pos s hs).ne'

/-- The unit tangent $T(s)$ and principal normal $N(s)$ are orthogonal at every $s \in U$. -/
theorem IsSolFrenetCurveOn.inner_solUnitTangent_solPrincipalNormal {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    ⟪solUnitTangent γ U s, solPrincipalNormal γ U s⟫ = 0 := by
  rw [solPrincipalNormal_def, inner_smul_right, hγ.inner_solUnitTangent_solCovAccel hs, mul_zero]

/-- The Frenet–Serret frame `{T(s), N(s), B(s)}` is orthonormal at every $s \in U$. -/
theorem IsSolFrenetCurveOn.orthonormal_solFrenetFrame {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    Orthonormal ℝ ![solUnitTangent γ U s, solPrincipalNormal γ U s, solBinormal γ U s] := by
  have hT : ‖solUnitTangent γ U s‖ = 1 := hγ.unitSpeed s hs
  have hN : ‖solPrincipalNormal γ U s‖ = 1 := hγ.norm_solPrincipalNormal hs
  have hTN : ⟪solUnitTangent γ U s, solPrincipalNormal γ U s⟫ = 0 :=
    hγ.inner_solUnitTangent_solPrincipalNormal hs
  have hBT : ⟪solBinormal γ U s, solUnitTangent γ U s⟫ = 0 :=
    TauCeti.Manifold.inner_riemannianCross_left _ _ _ _
  have hBN : ⟪solBinormal γ U s, solPrincipalNormal γ U s⟫ = 0 :=
    TauCeti.Manifold.inner_riemannianCross_right _ _ _ _
  have hBsq : ‖solBinormal γ U s‖ ^ 2 = 1 := by
    have hT1 : ‖solUnitTangent γ U s‖ ^ 2 = 1 := by rw [hT, one_pow]
    have hN1 : ‖solPrincipalNormal γ U s‖ ^ 2 = 1 := by rw [hN, one_pow]
    rw [norm_sq_eq_frameCoord_sq] at hT1 hN1
    rw [inner_eq_frameCoord] at hTN
    rw [solBinormal_def, norm_sq_eq_frameCoord_sq, riemannianCross_sol_eq]
    simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
      frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
      frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
      frameCoord3_e3, mul_one, mul_zero, add_zero, zero_add]
    set t1 := frameCoord1 (γ s) (solUnitTangent γ U s)
    set t2 := frameCoord2 (γ s) (solUnitTangent γ U s)
    set t3 := frameCoord3 (γ s) (solUnitTangent γ U s)
    set n1 := frameCoord1 (γ s) (solPrincipalNormal γ U s)
    set n2 := frameCoord2 (γ s) (solPrincipalNormal γ U s)
    set n3 := frameCoord3 (γ s) (solPrincipalNormal γ U s)
    linear_combination (n1 ^ 2 + n2 ^ 2 + n3 ^ 2) * hT1 + hN1 -
      (t1 * n1 + t2 * n2 + t3 * n3) * hTN
  have hB : ‖solBinormal γ U s‖ = 1 := by nlinarith [norm_nonneg (solBinormal γ U s)]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [hT]
  · simp [hTN]
  · rw [real_inner_comm]; simp [hBT]
  · rw [real_inner_comm]; simp [hTN]
  · simp [hN]
  · rw [real_inner_comm]; simp [hBN]
  · simp [hBT]
  · simp [hBN]
  · simp [hB]

/-- Smoothness (`ContDiffOn ℝ ∞`) of the frame coordinates of $T, N, B$ and of $\kappa, \tau$ on
$U$ for any Frenet curve in `Sol`. -/
theorem IsSolFrenetCurveOn.contDiffOn_frenet_invariants {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) :
    ContDiffOn ℝ ∞ (solGeodesicCurvature γ U) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ frameCoord1 (γ s) (solPrincipalNormal γ U s)) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ frameCoord2 (γ s) (solPrincipalNormal γ U s)) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ frameCoord3 (γ s) (solPrincipalNormal γ U s)) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ frameCoord1 (γ s) (solBinormal γ U s)) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ frameCoord2 (γ s) (solBinormal γ U s)) U ∧
      ContDiffOn ℝ ∞ (fun s ↦ frameCoord3 (γ s) (solBinormal γ U s)) U ∧
      ContDiffOn ℝ ∞ (solTorsion γ U) U := by
  obtain ⟨hx, hy, hz⟩ := hγ.contDiffOn_coords
  have hx1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hx 1
  have hy1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hy 1
  have hz1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hz 1
  have hx2 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hx 2
  have hy2 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hy 2
  have hz2 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hz 2
  simp only [iteratedDeriv_succ', iteratedDeriv_zero] at hx1 hy1 hz1 hx2 hy2 hz2
  let T1 : ℝ → ℝ := fun s ↦ deriv (fun r ↦ (γ r).x) s * exp (γ s).z
  let T2 : ℝ → ℝ := fun s ↦ deriv (fun r ↦ (γ r).y) s * exp (-(γ s).z)
  let T3 : ℝ → ℝ := fun s ↦ deriv (fun r ↦ (γ r).z) s
  have hT1 : ContDiffOn ℝ ∞ T1 U := hx1.mul hz.exp
  have hT2 : ContDiffOn ℝ ∞ T2 U := hy1.mul hz.neg.exp
  have hT3 : ContDiffOn ℝ ∞ T3 U := hz1
  let A1 : ℝ → ℝ := fun s ↦
    exp (γ s).z * (deriv (deriv (fun r ↦ (γ r).x)) s +
      2 * deriv (fun r ↦ (γ r).x) s * deriv (fun r ↦ (γ r).z) s)
  let A2 : ℝ → ℝ := fun s ↦
    exp (-(γ s).z) * (deriv (deriv (fun r ↦ (γ r).y)) s -
      2 * deriv (fun r ↦ (γ r).y) s * deriv (fun r ↦ (γ r).z) s)
  let A3 : ℝ → ℝ := fun s ↦
    deriv (deriv (fun r ↦ (γ r).z)) s -
      exp (2 * (γ s).z) * deriv (fun r ↦ (γ r).x) s ^ 2 +
      exp (-2 * (γ s).z) * deriv (fun r ↦ (γ r).y) s ^ 2
  have hA1 : ContDiffOn ℝ ∞ A1 U :=
    hz.exp.mul (hx2.add (((contDiffOn_const (c := (2 : ℝ))).mul hx1).mul hz1))
  have hA2 : ContDiffOn ℝ ∞ A2 U :=
    hz.neg.exp.mul (hy2.sub (((contDiffOn_const (c := (2 : ℝ))).mul hy1).mul hz1))
  have hA3 : ContDiffOn ℝ ∞ A3 U :=
    (hz2.sub (((contDiffOn_const (c := (2 : ℝ))).mul hz).exp.mul (hx1.pow 2))).add
      (((contDiffOn_const (c := (-2 : ℝ))).mul hz).exp.mul (hy1.pow 2))
  have hκ_eq : EqOn (solGeodesicCurvature γ U)
      (fun s ↦ √(A1 s ^ 2 + A2 s ^ 2 + A3 s ^ 2)) U := fun s hs ↦ by
    rw [solGeodesicCurvature_def, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_frameCoord_sq,
      hγ.solCovAccel_eq_frame hs]
    simp [A1, A2, A3]
  have hκ_pos_sum : ∀ s ∈ U, A1 s ^ 2 + A2 s ^ 2 + A3 s ^ 2 ≠ 0 := fun s hs ↦ by
    have hp := hγ.curvature_pos s hs
    rw [hκ_eq hs] at hp
    exact (Real.sqrt_pos.mp hp).ne'
  have hκ : ContDiffOn ℝ ∞ (solGeodesicCurvature γ U) U :=
    (((hA1.pow 2).add (hA2.pow 2)).add (hA3.pow 2)).sqrt hκ_pos_sum |>.congr hκ_eq
  have hN1_eq : EqOn (fun s ↦ frameCoord1 (γ s) (solPrincipalNormal γ U s))
      (fun s ↦ A1 s / solGeodesicCurvature γ U s) U := fun s hs ↦ by
    simp [solPrincipalNormal_def, hγ.solCovAccel_eq_frame hs, A1, div_eq_inv_mul]
  have hN2_eq : EqOn (fun s ↦ frameCoord2 (γ s) (solPrincipalNormal γ U s))
      (fun s ↦ A2 s / solGeodesicCurvature γ U s) U := fun s hs ↦ by
    simp [solPrincipalNormal_def, hγ.solCovAccel_eq_frame hs, A2, div_eq_inv_mul]
  have hN3_eq : EqOn (fun s ↦ frameCoord3 (γ s) (solPrincipalNormal γ U s))
      (fun s ↦ A3 s / solGeodesicCurvature γ U s) U := fun s hs ↦ by
    simp [solPrincipalNormal_def, hγ.solCovAccel_eq_frame hs, A3, div_eq_inv_mul]
  have hκ_ne : ∀ s ∈ U, solGeodesicCurvature γ U s ≠ 0 := fun s hs ↦ (hγ.curvature_pos s hs).ne'
  have hN1 : ContDiffOn ℝ ∞ (fun s ↦ frameCoord1 (γ s) (solPrincipalNormal γ U s)) U :=
    (hA1.div hκ hκ_ne).congr hN1_eq
  have hN2 : ContDiffOn ℝ ∞ (fun s ↦ frameCoord2 (γ s) (solPrincipalNormal γ U s)) U :=
    (hA2.div hκ hκ_ne).congr hN2_eq
  have hN3 : ContDiffOn ℝ ∞ (fun s ↦ frameCoord3 (γ s) (solPrincipalNormal γ U s)) U :=
    (hA3.div hκ hκ_ne).congr hN3_eq
  have hB1_eq : EqOn (fun s ↦ frameCoord1 (γ s) (solBinormal γ U s))
      (fun s ↦ T2 s * frameCoord3 (γ s) (solPrincipalNormal γ U s) -
        T3 s * frameCoord2 (γ s) (solPrincipalNormal γ U s)) U := fun s hs ↦ by
    dsimp only
    rw [solBinormal_def, riemannianCross_sol_eq,
      frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
      frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hs]
    simp [T2, T3]
  have hB2_eq : EqOn (fun s ↦ frameCoord2 (γ s) (solBinormal γ U s))
      (fun s ↦ T3 s * frameCoord1 (γ s) (solPrincipalNormal γ U s) -
        T1 s * frameCoord3 (γ s) (solPrincipalNormal γ U s)) U := fun s hs ↦ by
    dsimp only
    rw [solBinormal_def, riemannianCross_sol_eq,
      frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
      frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hs]
    simp [T1, T3]
  have hB3_eq : EqOn (fun s ↦ frameCoord3 (γ s) (solBinormal γ U s))
      (fun s ↦ T1 s * frameCoord2 (γ s) (solPrincipalNormal γ U s) -
        T2 s * frameCoord1 (γ s) (solPrincipalNormal γ U s)) U := fun s hs ↦ by
    dsimp only
    rw [solBinormal_def, riemannianCross_sol_eq,
      frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
      frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs]
    simp [T1, T2]
  have hB1 : ContDiffOn ℝ ∞ (fun s ↦ frameCoord1 (γ s) (solBinormal γ U s)) U :=
    ((hT2.mul hN3).sub (hT3.mul hN2)).congr hB1_eq
  have hB2 : ContDiffOn ℝ ∞ (fun s ↦ frameCoord2 (γ s) (solBinormal γ U s)) U :=
    ((hT3.mul hN1).sub (hT1.mul hN3)).congr hB2_eq
  have hB3 : ContDiffOn ℝ ∞ (fun s ↦ frameCoord3 (γ s) (solBinormal γ U s)) U :=
    ((hT1.mul hN2).sub (hT2.mul hN1)).congr hB3_eq
  have hB1' := contDiffOn_iteratedDeriv_on_open hγ.isOpen hB1 1
  have hB2' := contDiffOn_iteratedDeriv_on_open hγ.isOpen hB2 1
  have hB3' := contDiffOn_iteratedDeriv_on_open hγ.isOpen hB3 1
  simp only [iteratedDeriv_one] at hB1' hB2' hB3'
  have hτ_eq : EqOn (solTorsion γ U)
      (fun s ↦ -((deriv (fun r ↦ frameCoord1 (γ r) (solBinormal γ U r)) s +
          T1 s * frameCoord3 (γ s) (solBinormal γ U s)) *
          frameCoord1 (γ s) (solPrincipalNormal γ U s) +
        (deriv (fun r ↦ frameCoord2 (γ r) (solBinormal γ U r)) s -
          T2 s * frameCoord3 (γ s) (solBinormal γ U s)) *
          frameCoord2 (γ s) (solPrincipalNormal γ U s) +
        (deriv (fun r ↦ frameCoord3 (γ r) (solBinormal γ U r)) s -
          T1 s * frameCoord1 (γ s) (solBinormal γ U s) +
          T2 s * frameCoord2 (γ s) (solBinormal γ U s)) *
          frameCoord3 (γ s) (solPrincipalNormal γ U s))) U := fun s hs ↦ by
    dsimp only
    rw [solTorsion_def,
      alongCurveWithin_sol_eq_of_isOpen hγ.isOpen hs
        ((hγ.contMDiffOn s hs).mdifferentiableWithinAt (by simp))
        (hB1.differentiableOn (by simp) s hs)
        (hB2.differentiableOn (by simp) s hs)
        (hB3.differentiableOn (by simp) s hs),
      inner_eq_frameCoord, ← solUnitTangent_def,
      frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
      frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs]
    simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
      frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
      frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
      frameCoord3_e3, mul_one, mul_zero, add_zero, zero_add, derivWithin_of_isOpen hγ.isOpen hs]
    rfl
  have hτ : ContDiffOn ℝ ∞ (solTorsion γ U) U :=
    (((((hB1'.add (hT1.mul hB3)).mul hN1).add
      ((hB2'.sub (hT2.mul hB3)).mul hN2)).add
      (((hB3'.sub (hT1.mul hB1)).add (hT2.mul hB2)).mul hN3)).neg).congr hτ_eq
  exact ⟨hκ, hN1, hN2, hN3, hB1, hB2, hB3, hτ⟩

/-- Product rule for the inner product of two smooth sections along a curve in `Sol` on an open
set `U`. -/
private theorem hasDerivWithinAt_inner_sol_of_isOpen {γ : ℝ → Sol}
    {V W : ∀ r, TangentSpace solModelWithCorners (γ r)} {U : Set ℝ} {s : ℝ}
    (hU : IsOpen U) (hs : s ∈ U)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) solModelWithCorners γ U s)
    (hV1 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord1 (γ r) (V r)) U s)
    (hV2 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord2 (γ r) (V r)) U s)
    (hV3 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord3 (γ r) (V r)) U s)
    (hW1 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord1 (γ r) (W r)) U s)
    (hW2 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord2 (γ r) (W r)) U s)
    (hW3 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord3 (γ r) (W r)) U s) :
    HasDerivWithinAt (fun r ↦ ⟪V r, W r⟫)
      (⟪alongCurveWithin solLeviCivita γ V U s, W s⟫ +
        ⟪V s, alongCurveWithin solLeviCivita γ W U s⟫) U s := by
  have hd : HasDerivWithinAt
      (fun r ↦ frameCoord1 (γ r) (V r) * frameCoord1 (γ r) (W r) +
        frameCoord2 (γ r) (V r) * frameCoord2 (γ r) (W r) +
        frameCoord3 (γ r) (V r) * frameCoord3 (γ r) (W r))
      ((derivWithin (fun r ↦ frameCoord1 (γ r) (V r)) U s * frameCoord1 (γ s) (W s) +
          frameCoord1 (γ s) (V s) * derivWithin (fun r ↦ frameCoord1 (γ r) (W r)) U s) +
        (derivWithin (fun r ↦ frameCoord2 (γ r) (V r)) U s * frameCoord2 (γ s) (W s) +
          frameCoord2 (γ s) (V s) * derivWithin (fun r ↦ frameCoord2 (γ r) (W r)) U s) +
        (derivWithin (fun r ↦ frameCoord3 (γ r) (V r)) U s * frameCoord3 (γ s) (W s) +
          frameCoord3 (γ s) (V s) * derivWithin (fun r ↦ frameCoord3 (γ r) (W r)) U s)) U s :=
    ((hV1.hasDerivWithinAt.mul hW1.hasDerivWithinAt).add
      (hV2.hasDerivWithinAt.mul hW2.hasDerivWithinAt)).add
      (hV3.hasDerivWithinAt.mul hW3.hasDerivWithinAt)
  have heq : ⟪alongCurveWithin solLeviCivita γ V U s, W s⟫ +
      ⟪V s, alongCurveWithin solLeviCivita γ W U s⟫ =
      (derivWithin (fun r ↦ frameCoord1 (γ r) (V r)) U s * frameCoord1 (γ s) (W s) +
          frameCoord1 (γ s) (V s) * derivWithin (fun r ↦ frameCoord1 (γ r) (W r)) U s) +
        (derivWithin (fun r ↦ frameCoord2 (γ r) (V r)) U s * frameCoord2 (γ s) (W s) +
          frameCoord2 (γ s) (V s) * derivWithin (fun r ↦ frameCoord2 (γ r) (W r)) U s) +
        (derivWithin (fun r ↦ frameCoord3 (γ r) (V r)) U s * frameCoord3 (γ s) (W s) +
          frameCoord3 (γ s) (V s) * derivWithin (fun r ↦ frameCoord3 (γ r) (W r)) U s) := by
    rw [inner_eq_frameCoord, inner_eq_frameCoord,
      alongCurveWithin_sol_eq_of_isOpen hU hs hγ hV1 hV2 hV3,
      alongCurveWithin_sol_eq_of_isOpen hU hs hγ hW1 hW2 hW3]
    simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
      frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
      frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
      frameCoord3_e3, mul_one, mul_zero, add_zero, zero_add]
    ring
  rw [heq]
  exact hd.congr (fun r _ ↦ inner_eq_frameCoord (γ r) (V r) (W r))
    (inner_eq_frameCoord (γ s) (V s) (W s))

/-- **First Frenet–Serret equation** (`\label{Frenet-field}`): $\nabla_T T(s) = \kappa(s) N(s)$. -/
theorem IsSolFrenetCurveOn.alongCurveWithin_solUnitTangent {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    alongCurveWithin solLeviCivita γ (solUnitTangent γ U) U s =
      solGeodesicCurvature γ U s • solPrincipalNormal γ U s := by
  rw [← solCovAccel_def, solPrincipalNormal_def,
    smul_inv_smul₀ (hγ.curvature_pos s hs).ne']

/-- **Third Frenet–Serret equation** (`\label{Frenet-field}`): $\nabla_T B(s) = -\tau(s) N(s)$. -/
theorem IsSolFrenetCurveOn.alongCurveWithin_solBinormal {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    alongCurveWithin solLeviCivita γ (solBinormal γ U) U s =
      -(solTorsion γ U s) • solPrincipalNormal γ U s := by
  have horth := hγ.orthonormal_solFrenetFrame hs
  set T := solUnitTangent γ U s
  set N := solPrincipalNormal γ U s
  set B := solBinormal γ U s
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace solModelWithCorners (γ s)) :=
    OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_tangentSpace_sol (γ s)])).ge
  have hdecomp : ∀ v : TangentSpace solModelWithCorners (γ s),
      v = ⟪v, T⟫ • T + ⟪v, N⟫ • N + ⟪v, B⟫ • B := fun v ↦ by
    have h := b.sum_repr' v
    rw [Fin.sum_univ_three] at h
    simp only [b, OrthonormalBasis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, real_inner_comm] at h
    exact h.symm
  obtain ⟨_, hN1, hN2, hN3, hB1, hB2, hB3, _⟩ := hγ.contDiffOn_frenet_invariants
  have hmd := (hγ.contMDiffOn s hs).mdifferentiableWithinAt (by simp)
  have hT1 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord1 (γ r) (solUnitTangent γ U r)) U s :=
    ((hγ.contDiffOn_coords.1.derivWithin hγ.isOpen.uniqueDiffOn (m := ∞) (by simp)).mul
      hγ.contDiffOn_coords.2.2.exp).differentiableOn (by simp) s hs |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) fun r hr ↦ by
        dsimp only
        rw [frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hr,
          derivWithin_of_isOpen hγ.isOpen hr])
      (by rw [frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
        derivWithin_of_isOpen hγ.isOpen hs])
  have hT2 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord2 (γ r) (solUnitTangent γ U r)) U s :=
    ((hγ.contDiffOn_coords.2.1.derivWithin hγ.isOpen.uniqueDiffOn (m := ∞) (by simp)).mul
      hγ.contDiffOn_coords.2.2.neg.exp).differentiableOn (by simp) s hs |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) fun r hr ↦ by
        dsimp only
        rw [frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hr,
          derivWithin_of_isOpen hγ.isOpen hr])
      (by rw [frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
        derivWithin_of_isOpen hγ.isOpen hs])
  have hT3 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord3 (γ r) (solUnitTangent γ U r)) U s :=
    (hγ.contDiffOn_coords.2.2.derivWithin hγ.isOpen.uniqueDiffOn (m := ∞)
      (by simp)).differentiableOn (by simp) s hs |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) fun r hr ↦ by
        dsimp only
        rw [frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hr,
          derivWithin_of_isOpen hγ.isOpen hr])
      (by rw [frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
        derivWithin_of_isOpen hγ.isOpen hs])
  have hdBB : HasDerivAt (fun r ↦ ⟪solBinormal γ U r, solBinormal γ U r⟫) 0 s := by
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hγ.isOpen.mem_nhds hs) fun r hr ↦ ?_)
    have hB1' : ‖solBinormal γ U r‖ = 1 := (hγ.orthonormal_solFrenetFrame hr).1 2
    exact (real_inner_self_eq_norm_sq _).trans (by rw [hB1', one_pow])
  have hdBB' := (hasDerivWithinAt_inner_sol_of_isOpen hγ.isOpen hs hmd
    (hB1.differentiableOn (by simp) s hs) (hB2.differentiableOn (by simp) s hs)
    (hB3.differentiableOn (by simp) s hs)
    (hB1.differentiableOn (by simp) s hs) (hB2.differentiableOn (by simp) s hs)
    (hB3.differentiableOn (by simp) s hs)).hasDerivAt (hγ.isOpen.mem_nhds hs)
  have hBB : ⟪alongCurveWithin solLeviCivita γ (solBinormal γ U) U s, B⟫ = 0 := by
    have heq := hdBB.deriv.symm.trans hdBB'.deriv
    have hc := real_inner_comm B (alongCurveWithin solLeviCivita γ (solBinormal γ U) U s)
    linarith
  have hdBT : HasDerivAt (fun r ↦ ⟪solBinormal γ U r, solUnitTangent γ U r⟫) 0 s := by
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hγ.isOpen.mem_nhds hs) fun r hr ↦
        (hγ.orthonormal_solFrenetFrame hr).2 (by decide : (2 : Fin 3) ≠ 0))
  have hdBT' := (hasDerivWithinAt_inner_sol_of_isOpen hγ.isOpen hs hmd
    (hB1.differentiableOn (by simp) s hs) (hB2.differentiableOn (by simp) s hs)
    (hB3.differentiableOn (by simp) s hs) hT1 hT2 hT3).hasDerivAt (hγ.isOpen.mem_nhds hs)
  have hBT : ⟪alongCurveWithin solLeviCivita γ (solBinormal γ U) U s, T⟫ = 0 := by
    have heq := hdBT.deriv.symm.trans hdBT'.deriv
    have hBN : ⟪solBinormal γ U s, solPrincipalNormal γ U s⟫ = 0 :=
      (hγ.orthonormal_solFrenetFrame hs).2 (by decide : (2 : Fin 3) ≠ 1)
    rw [hγ.alongCurveWithin_solUnitTangent hs, inner_smul_right, hBN, mul_zero, add_zero] at heq
    exact heq.symm
  rw [hdecomp (alongCurveWithin solLeviCivita γ (solBinormal γ U) U s), hBT, hBB, solTorsion_def]
  simp [N]

/-- **Second Frenet–Serret equation** (`\label{Frenet-field}`):
$\nabla_T N(s) = -\kappa(s) T(s) + \tau(s) B(s)$. -/
theorem IsSolFrenetCurveOn.alongCurveWithin_solPrincipalNormal {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    alongCurveWithin solLeviCivita γ (solPrincipalNormal γ U) U s =
      -(solGeodesicCurvature γ U s) • solUnitTangent γ U s +
        solTorsion γ U s • solBinormal γ U s := by
  have horth := hγ.orthonormal_solFrenetFrame hs
  set T := solUnitTangent γ U s
  set N := solPrincipalNormal γ U s
  set B := solBinormal γ U s
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace solModelWithCorners (γ s)) :=
    OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_tangentSpace_sol (γ s)])).ge
  have hdecomp : ∀ v : TangentSpace solModelWithCorners (γ s),
      v = ⟪v, T⟫ • T + ⟪v, N⟫ • N + ⟪v, B⟫ • B := fun v ↦ by
    have h := b.sum_repr' v
    rw [Fin.sum_univ_three] at h
    simp only [b, OrthonormalBasis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, real_inner_comm] at h
    exact h.symm
  obtain ⟨_, hN1, hN2, hN3, hB1, hB2, hB3, _⟩ := hγ.contDiffOn_frenet_invariants
  have hmd := (hγ.contMDiffOn s hs).mdifferentiableWithinAt (by simp)
  have hT1 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord1 (γ r) (solUnitTangent γ U r)) U s :=
    ((hγ.contDiffOn_coords.1.derivWithin hγ.isOpen.uniqueDiffOn (m := ∞) (by simp)).mul
      hγ.contDiffOn_coords.2.2.exp).differentiableOn (by simp) s hs |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) fun r hr ↦ by
        dsimp only
        rw [frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hr,
          derivWithin_of_isOpen hγ.isOpen hr])
      (by rw [frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
        derivWithin_of_isOpen hγ.isOpen hs])
  have hT2 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord2 (γ r) (solUnitTangent γ U r)) U s :=
    ((hγ.contDiffOn_coords.2.1.derivWithin hγ.isOpen.uniqueDiffOn (m := ∞) (by simp)).mul
      hγ.contDiffOn_coords.2.2.neg.exp).differentiableOn (by simp) s hs |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) fun r hr ↦ by
        dsimp only
        rw [frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hr,
          derivWithin_of_isOpen hγ.isOpen hr])
      (by rw [frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
        derivWithin_of_isOpen hγ.isOpen hs])
  have hT3 : DifferentiableWithinAt ℝ (fun r ↦ frameCoord3 (γ r) (solUnitTangent γ U r)) U s :=
    (hγ.contDiffOn_coords.2.2.derivWithin hγ.isOpen.uniqueDiffOn (m := ∞)
      (by simp)).differentiableOn (by simp) s hs |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (hγ.isOpen.mem_nhds hs)) fun r hr ↦ by
        dsimp only
        rw [frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hr,
          derivWithin_of_isOpen hγ.isOpen hr])
      (by rw [frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
        derivWithin_of_isOpen hγ.isOpen hs])
  have hdNN : HasDerivAt (fun r ↦ ⟪solPrincipalNormal γ U r, solPrincipalNormal γ U r⟫)
      0 s := by
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hγ.isOpen.mem_nhds hs) fun r hr ↦ ?_)
    exact (real_inner_self_eq_norm_sq _).trans (by rw [hγ.norm_solPrincipalNormal hr, one_pow])
  have hdNN' := (hasDerivWithinAt_inner_sol_of_isOpen hγ.isOpen hs hmd
    (hN1.differentiableOn (by simp) s hs) (hN2.differentiableOn (by simp) s hs)
    (hN3.differentiableOn (by simp) s hs)
    (hN1.differentiableOn (by simp) s hs) (hN2.differentiableOn (by simp) s hs)
    (hN3.differentiableOn (by simp) s hs)).hasDerivAt (hγ.isOpen.mem_nhds hs)
  have hNN : ⟪alongCurveWithin solLeviCivita γ (solPrincipalNormal γ U) U s, N⟫ = 0 := by
    have heq := hdNN.deriv.symm.trans hdNN'.deriv
    have hc := real_inner_comm N (alongCurveWithin solLeviCivita γ (solPrincipalNormal γ U) U s)
    linarith
  have hdNT : HasDerivAt (fun r ↦ ⟪solPrincipalNormal γ U r, solUnitTangent γ U r⟫)
      0 s := by
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hγ.isOpen.mem_nhds hs) fun r hr ↦
        (hγ.orthonormal_solFrenetFrame hr).2 (by decide : (1 : Fin 3) ≠ 0))
  have hdNT' := (hasDerivWithinAt_inner_sol_of_isOpen hγ.isOpen hs hmd
    (hN1.differentiableOn (by simp) s hs) (hN2.differentiableOn (by simp) s hs)
    (hN3.differentiableOn (by simp) s hs) hT1 hT2 hT3).hasDerivAt (hγ.isOpen.mem_nhds hs)
  have hNT : ⟪alongCurveWithin solLeviCivita γ (solPrincipalNormal γ U) U s, T⟫ =
      -solGeodesicCurvature γ U s := by
    have heq := hdNT.deriv.symm.trans hdNT'.deriv
    rw [hγ.alongCurveWithin_solUnitTangent hs, inner_smul_right, real_inner_self_eq_norm_sq,
      hγ.norm_solPrincipalNormal hs, one_pow, mul_one] at heq
    linarith
  have hdNB : HasDerivAt (fun r ↦ ⟪solPrincipalNormal γ U r, solBinormal γ U r⟫)
      0 s := by
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hγ.isOpen.mem_nhds hs) fun r hr ↦
        (hγ.orthonormal_solFrenetFrame hr).2 (by decide : (1 : Fin 3) ≠ 2))
  have hdNB' := (hasDerivWithinAt_inner_sol_of_isOpen hγ.isOpen hs hmd
    (hN1.differentiableOn (by simp) s hs) (hN2.differentiableOn (by simp) s hs)
    (hN3.differentiableOn (by simp) s hs)
    (hB1.differentiableOn (by simp) s hs) (hB2.differentiableOn (by simp) s hs)
    (hB3.differentiableOn (by simp) s hs)).hasDerivAt (hγ.isOpen.mem_nhds hs)
  have hNB : ⟪alongCurveWithin solLeviCivita γ (solPrincipalNormal γ U) U s, B⟫ =
      solTorsion γ U s := by
    have heq := hdNB.deriv.symm.trans hdNB'.deriv
    rw [hγ.alongCurveWithin_solBinormal hs, inner_smul_right, real_inner_self_eq_norm_sq,
      hγ.norm_solPrincipalNormal hs, one_pow, mul_one] at heq
    linarith
  rw [hdecomp (alongCurveWithin solLeviCivita γ (solPrincipalNormal γ U) U s), hNT, hNN, hNB]
  simp [T, B]

/-! ### 4. Explicit coordinate torsion formula (`\label{torsionegeneral}`) -/

/-- Numerator polynomial $\mathcal{A}(s)$ in the explicit coordinate torsion formula
$\tau(s) = \mathcal{A}(s)/\mathcal{B}(s)$ (`\label{torsionegeneral}`). -/
@[expose] def solTorsionNum (γ : ℝ → Sol) (s : ℝ) : ℝ :=
  let x' := deriv (fun r ↦ (γ r).x) s
  let x'' := deriv (deriv (fun r ↦ (γ r).x)) s
  let x''' := iteratedDeriv 3 (fun r ↦ (γ r).x) s
  let y' := deriv (fun r ↦ (γ r).y) s
  let y'' := deriv (deriv (fun r ↦ (γ r).y)) s
  let y''' := iteratedDeriv 3 (fun r ↦ (γ r).y) s
  let z' := deriv (fun r ↦ (γ r).z) s
  let z'' := deriv (deriv (fun r ↦ (γ r).z)) s
  let z''' := iteratedDeriv 3 (fun r ↦ (γ r).z) s
  2 * exp (8 * (γ s).z) * x' ^ 5 * y' + 2 * x' * y' ^ 5 +
    exp (6 * (γ s).z) * x' *
      (3 * x'' ^ 2 * y' +
        x' ^ 2 * (y''' - 6 * y'' * z' + 8 * y' * (2 * z' ^ 2 - z'')) +
        x' * (y' * (14 * x'' * z' - x''') - 3 * x'' * y'')) +
    exp (2 * (γ s).z) * y' *
      (x' * (3 * y'' ^ 2 + 8 * y' ^ 2 * (z'' + 2 * z' ^ 2) - y' * (y''' + 14 * y'' * z')) +
        y' * (y' * (x''' + 6 * x'' * z') - 3 * x'' * y'')) +
    exp (4 * (γ s).z) *
      (-4 * x' ^ 3 * y' ^ 3 +
        x' * (-y''' * z'' + 2 * y''' * z' ^ 2 + z''' * y'' - 8 * y'' * z' ^ 3 +
          y' * (6 * z'' ^ 2 + 8 * z' ^ 4 - 4 * z''' * z')) +
        y' * (x''' * z'' + 2 * x''' * z' ^ 2 - z''' * x'' + 8 * x'' * z' ^ 3) +
        z' * (y''' * x'' - y'' * (x''' + 6 * x'' * z')))

/-- Denominator polynomial $\mathcal{B}(s)$ in the explicit coordinate torsion formula
$\tau(s) = \mathcal{A}(s)/\mathcal{B}(s)$ (`\label{torsionegeneral}`). -/
@[expose] def solTorsionDenom (γ : ℝ → Sol) (s : ℝ) : ℝ :=
  let x' := deriv (fun r ↦ (γ r).x) s
  let x'' := deriv (deriv (fun r ↦ (γ r).x)) s
  let y' := deriv (fun r ↦ (γ r).y) s
  let y'' := deriv (deriv (fun r ↦ (γ r).y)) s
  let z' := deriv (fun r ↦ (γ r).z) s
  let z'' := deriv (deriv (fun r ↦ (γ r).z)) s
  exp (4 * (γ s).z) * (z'' ^ 2 - 2 * x' ^ 2 * y' ^ 2) + exp (8 * (γ s).z) * x' ^ 4 +
    exp (6 * (γ s).z) * ((x'' + 2 * x' * z') ^ 2 - 2 * x' ^ 2 * z'') + y' ^ 4 +
    exp (2 * (γ s).z) * (2 * y' ^ 2 * z'' + (y'' - 2 * y' * z') ^ 2)

/-- Unfolding lemma for `solTorsionNum`. -/
theorem solTorsionNum_def (γ : ℝ → Sol) (s : ℝ) :
    solTorsionNum γ s =
      let x' := deriv (fun r ↦ (γ r).x) s
      let x'' := deriv (deriv (fun r ↦ (γ r).x)) s
      let x''' := iteratedDeriv 3 (fun r ↦ (γ r).x) s
      let y' := deriv (fun r ↦ (γ r).y) s
      let y'' := deriv (deriv (fun r ↦ (γ r).y)) s
      let y''' := iteratedDeriv 3 (fun r ↦ (γ r).y) s
      let z' := deriv (fun r ↦ (γ r).z) s
      let z'' := deriv (deriv (fun r ↦ (γ r).z)) s
      let z''' := iteratedDeriv 3 (fun r ↦ (γ r).z) s
      2 * exp (8 * (γ s).z) * x' ^ 5 * y' + 2 * x' * y' ^ 5 +
        exp (6 * (γ s).z) * x' *
          (3 * x'' ^ 2 * y' +
            x' ^ 2 * (y''' - 6 * y'' * z' + 8 * y' * (2 * z' ^ 2 - z'')) +
            x' * (y' * (14 * x'' * z' - x''') - 3 * x'' * y'')) +
        exp (2 * (γ s).z) * y' *
          (x' * (3 * y'' ^ 2 + 8 * y' ^ 2 * (z'' + 2 * z' ^ 2) - y' * (y''' + 14 * y'' * z')) +
            y' * (y' * (x''' + 6 * x'' * z') - 3 * x'' * y'')) +
        exp (4 * (γ s).z) *
          (-4 * x' ^ 3 * y' ^ 3 +
            x' * (-y''' * z'' + 2 * y''' * z' ^ 2 + z''' * y'' - 8 * y'' * z' ^ 3 +
              y' * (6 * z'' ^ 2 + 8 * z' ^ 4 - 4 * z''' * z')) +
            y' * (x''' * z'' + 2 * x''' * z' ^ 2 - z''' * x'' + 8 * x'' * z' ^ 3) +
            z' * (y''' * x'' - y'' * (x''' + 6 * x'' * z'))) :=
  rfl

/-- Unfolding lemma for `solTorsionDenom`. -/
theorem solTorsionDenom_def (γ : ℝ → Sol) (s : ℝ) :
    solTorsionDenom γ s =
      let x' := deriv (fun r ↦ (γ r).x) s
      let x'' := deriv (deriv (fun r ↦ (γ r).x)) s
      let y' := deriv (fun r ↦ (γ r).y) s
      let y'' := deriv (deriv (fun r ↦ (γ r).y)) s
      let z' := deriv (fun r ↦ (γ r).z) s
      let z'' := deriv (deriv (fun r ↦ (γ r).z)) s
      exp (4 * (γ s).z) * (z'' ^ 2 - 2 * x' ^ 2 * y' ^ 2) + exp (8 * (γ s).z) * x' ^ 4 +
        exp (6 * (γ s).z) * ((x'' + 2 * x' * z') ^ 2 - 2 * x' ^ 2 * z'') + y' ^ 4 +
        exp (2 * (γ s).z) * (2 * y' ^ 2 * z'' + (y'' - 2 * y' * z') ^ 2) :=
  rfl

/-- The denominator $\mathcal{B}(s)$ equals $e^{4 z(s)} \kappa(s)^2$. -/
theorem IsSolFrenetCurveOn.solTorsionDenom_eq {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    solTorsionDenom γ s = exp (4 * (γ s).z) * solGeodesicCurvature γ U s ^ 2 := by
  rw [solTorsionDenom, hγ.solGeodesicCurvature_sq_eq hs]
  set ez := exp (γ s).z
  have h_ez_ne : ez ≠ 0 := exp_ne_zero _
  have h_e2 : exp (2 * (γ s).z) = ez ^ 2 := by rw [sq, ← exp_add]; congr 1; ring
  have h_em2 : exp (-2 * (γ s).z) = (ez ^ 2)⁻¹ := by
    rw [← h_e2, ← exp_neg]; congr 1; ring
  have h_e4 : exp (4 * (γ s).z) = ez ^ 4 := by
    have : 4 * (γ s).z = (2 * (γ s).z) + (2 * (γ s).z) := by ring
    rw [this, exp_add, h_e2]; ring
  have h_e6 : exp (6 * (γ s).z) = ez ^ 6 := by
    have : 6 * (γ s).z = (4 * (γ s).z) + (2 * (γ s).z) := by ring
    rw [this, exp_add, h_e4, h_e2]; ring
  have h_e8 : exp (8 * (γ s).z) = ez ^ 8 := by
    have : 8 * (γ s).z = (4 * (γ s).z) + (4 * (γ s).z) := by ring
    rw [this, exp_add, h_e4]; ring
  rw [h_e2, h_em2, h_e4, h_e6, h_e8]
  field_simp [h_ez_ne]
  ring

/-- Along a Frenet curve in `Sol`, the torsion denominator $\mathcal{B}(s)$ is strictly positive. -/
theorem IsSolFrenetCurveOn.solTorsionDenom_pos {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    0 < solTorsionDenom γ s := by
  rw [hγ.solTorsionDenom_eq hs]
  exact mul_pos (exp_pos _) (sq_pos_of_pos (hγ.curvature_pos s hs))

/-- **Explicit torsion formula** (`\label{torsionegeneral}`):
$\tau(s) = \mathcal{A}(s) / \mathcal{B}(s)$ along any Frenet curve in `Sol`. -/
theorem IsSolFrenetCurveOn.solTorsion_eq_div {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    solTorsion γ U s = solTorsionNum γ s / solTorsionDenom γ s := by
  have hBpos := hγ.solTorsionDenom_pos hs
  rw [eq_div_iff hBpos.ne', hγ.solTorsionDenom_eq hs]
  obtain ⟨hx, hy, hz⟩ := hγ.contDiffOn_coords
  have hx1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hx 1
  have hy1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hy 1
  have hz1 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hz 1
  have hx2 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hx 2
  have hy2 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hy 2
  have hz2 := contDiffOn_iteratedDeriv_on_open hγ.isOpen hz 2
  simp only [iteratedDeriv_succ', iteratedDeriv_zero] at hx1 hy1 hz1 hx2 hy2 hz2
  -- Compute κ² * τ = ⟪T × ∇_T T, ∇_T² T⟫ via the second covariant derivative of T
  have hκ_ne : solGeodesicCurvature γ U s ≠ 0 := (hγ.curvature_pos s hs).ne'
  have hκ2_τ : solGeodesicCurvature γ U s ^ 2 * solTorsion γ U s =
      ⟪TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation (γ s)
          (solUnitTangent γ U s) (solCovAccel γ U s),
        alongCurveWithin solLeviCivita γ (solCovAccel γ U) U s⟫ := by
    have hcov_N : alongCurveWithin solLeviCivita γ (solCovAccel γ U) U s =
        derivWithin (solGeodesicCurvature γ U) U s • solPrincipalNormal γ U s +
          solGeodesicCurvature γ U s •
            alongCurveWithin solLeviCivita γ (solPrincipalNormal γ U) U s := by
      have heq : solCovAccel γ U =
          fun r ↦ solGeodesicCurvature γ U r • solPrincipalNormal γ U r :=
        funext fun r ↦ by
          by_cases hr : solGeodesicCurvature γ U r = 0
          · simp [solGeodesicCurvature_def] at hr; simp [solPrincipalNormal_def, hr]
          · simp [solPrincipalNormal_def, smul_inv_smul₀ hr]
      obtain ⟨hκ_cd, hN1, hN2, hN3, _, _, _, _⟩ := hγ.contDiffOn_frenet_invariants
      have hmd := (hγ.contMDiffOn s hs).mdifferentiableWithinAt (by simp)
      have hN_coord := (differentiableWithinAt_sectionCoord_sol_iff hmd).mpr
        ⟨hN1.differentiableOn (by simp) s hs, hN2.differentiableOn (by simp) s hs,
         hN3.differentiableOn (by simp) s hs⟩
      rw [heq, alongCurveWithin_smul solLeviCivita γ _ _ U
        (hκ_cd.differentiableOn (by simp) s hs) hN_coord]
    have hcross : TauCeti.Manifold.riemannianCross solModelWithCorners solOrientation (γ s)
        (solUnitTangent γ U s) (solCovAccel γ U s) =
        solGeodesicCurvature γ U s • solBinormal γ U s := by
      have ha : solCovAccel γ U s =
          solGeodesicCurvature γ U s • solPrincipalNormal γ U s := by
        simp [solPrincipalNormal_def, smul_inv_smul₀ hκ_ne]
      rw [ha, riemannianCross_sol_eq, solBinormal_def, riemannianCross_sol_eq]
      simp only [frameCoord1_smul, frameCoord2_smul, frameCoord3_smul, smul_add, smul_smul]
      module
    rw [hcross, hcov_N, hγ.alongCurveWithin_solPrincipalNormal hs, inner_smul_left,
      inner_add_right, inner_smul_right, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right]
    have horth := hγ.orthonormal_solFrenetFrame hs
    have hBT : ⟪solBinormal γ U s, solUnitTangent γ U s⟫ = 0 :=
      horth.2 (by decide : (2 : Fin 3) ≠ 0)
    have hBN : ⟪solBinormal γ U s, solPrincipalNormal γ U s⟫ = 0 :=
      horth.2 (by decide : (2 : Fin 3) ≠ 1)
    have hBB : ⟪solBinormal γ U s, solBinormal γ U s⟫ = 1 := by
      have hB1 : ‖solBinormal γ U s‖ = 1 := horth.1 2
      exact (real_inner_self_eq_norm_sq _).trans (by rw [hB1, one_pow])
    rw [RCLike.conj_to_real, hBN, hBT, hBB]
    ring
  have hrearr : solTorsion γ U s * (exp (4 * (γ s).z) * solGeodesicCurvature γ U s ^ 2) =
      exp (4 * (γ s).z) * (solGeodesicCurvature γ U s ^ 2 * solTorsion γ U s) := by ring
  rw [hrearr, hκ2_τ]
  -- Expand ∇_T² T in {e1, e2, e3}
  let A1 : ℝ → ℝ := fun r ↦
    exp (γ r).z * (deriv (deriv (fun q ↦ (γ q).x)) r +
      2 * deriv (fun q ↦ (γ q).x) r * deriv (fun q ↦ (γ q).z) r)
  let A2 : ℝ → ℝ := fun r ↦
    exp (-(γ r).z) * (deriv (deriv (fun q ↦ (γ q).y)) r -
      2 * deriv (fun q ↦ (γ q).y) r * deriv (fun q ↦ (γ q).z) r)
  let A3 : ℝ → ℝ := fun r ↦
    deriv (deriv (fun q ↦ (γ q).z)) r -
      exp (2 * (γ r).z) * deriv (fun q ↦ (γ q).x) r ^ 2 +
      exp (-2 * (γ r).z) * deriv (fun q ↦ (γ q).y) r ^ 2
  have hA1_eq : EqOn (fun r ↦ frameCoord1 (γ r) (solCovAccel γ U r)) A1 U := fun r hr ↦ by
    dsimp only; rw [hγ.solCovAccel_eq_frame hr]; simp [A1]
  have hA2_eq : EqOn (fun r ↦ frameCoord2 (γ r) (solCovAccel γ U r)) A2 U := fun r hr ↦ by
    dsimp only; rw [hγ.solCovAccel_eq_frame hr]; simp [A2]
  have hA3_eq : EqOn (fun r ↦ frameCoord3 (γ r) (solCovAccel γ U r)) A3 U := fun r hr ↦ by
    dsimp only; rw [hγ.solCovAccel_eq_frame hr]; simp [A3]
  have hdx := (differentiableAt_of_contDiffOn_open hγ.isOpen hx1 hs).hasDerivAt
  have hdy := (differentiableAt_of_contDiffOn_open hγ.isOpen hy1 hs).hasDerivAt
  have hdz := (differentiableAt_of_contDiffOn_open hγ.isOpen hz1 hs).hasDerivAt
  have hd2x := (differentiableAt_of_contDiffOn_open hγ.isOpen hx2 hs).hasDerivAt
  have hd2y := (differentiableAt_of_contDiffOn_open hγ.isOpen hy2 hs).hasDerivAt
  have hd2z := (differentiableAt_of_contDiffOn_open hγ.isOpen hz2 hs).hasDerivAt
  have hze := (differentiableAt_of_contDiffOn_open hγ.isOpen hz hs).hasDerivAt
  have hdA1 : HasDerivAt A1
      ((exp (γ s).z * deriv (fun r ↦ (γ r).z) s) *
          (deriv (deriv (fun r ↦ (γ r).x)) s +
            2 * deriv (fun r ↦ (γ r).x) s * deriv (fun r ↦ (γ r).z) s) +
        exp (γ s).z * (iteratedDeriv 3 (fun r ↦ (γ r).x) s +
          2 * (deriv (deriv (fun r ↦ (γ r).x)) s * deriv (fun r ↦ (γ r).z) s +
            deriv (fun r ↦ (γ r).x) s * deriv (deriv (fun r ↦ (γ r).z)) s))) s := by
    have h3 : deriv (deriv (deriv (fun r ↦ (γ r).x))) s =
        iteratedDeriv 3 (fun r ↦ (γ r).x) s := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
    rw [← h3]
    exact (hze.exp.mul (hd2x.add ((hdx.const_mul 2).mul hdz))).congr_deriv
      (by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have hdA2 : HasDerivAt A2
      ((exp (-(γ s).z) * (-deriv (fun r ↦ (γ r).z) s)) *
          (deriv (deriv (fun r ↦ (γ r).y)) s -
            2 * deriv (fun r ↦ (γ r).y) s * deriv (fun r ↦ (γ r).z) s) +
        exp (-(γ s).z) * (iteratedDeriv 3 (fun r ↦ (γ r).y) s -
          2 * (deriv (deriv (fun r ↦ (γ r).y)) s * deriv (fun r ↦ (γ r).z) s +
            deriv (fun r ↦ (γ r).y) s * deriv (deriv (fun r ↦ (γ r).z)) s))) s := by
    have h3 : deriv (deriv (deriv (fun r ↦ (γ r).y))) s =
        iteratedDeriv 3 (fun r ↦ (γ r).y) s := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
    rw [← h3]
    exact (hze.neg.exp.mul (hd2y.sub ((hdy.const_mul 2).mul hdz))).congr_deriv
      (by simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]; ring)
  have hdA3 : HasDerivAt A3
      (iteratedDeriv 3 (fun r ↦ (γ r).z) s -
        ((exp (2 * (γ s).z) * (2 * deriv (fun r ↦ (γ r).z) s)) *
            deriv (fun r ↦ (γ r).x) s ^ 2 +
          exp (2 * (γ s).z) * (2 * deriv (fun r ↦ (γ r).x) s *
            deriv (deriv (fun r ↦ (γ r).x)) s)) +
        ((exp (-2 * (γ s).z) * (-2 * deriv (fun r ↦ (γ r).z) s)) *
            deriv (fun r ↦ (γ r).y) s ^ 2 +
          exp (-2 * (γ s).z) * (2 * deriv (fun r ↦ (γ r).y) s *
            deriv (deriv (fun r ↦ (γ r).y)) s))) s := by
    have h3 : deriv (deriv (deriv (fun r ↦ (γ r).z))) s =
        iteratedDeriv 3 (fun r ↦ (γ r).z) s := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
    have hA3_sq : A3 = fun r ↦
        deriv (deriv (fun q ↦ (γ q).z)) r -
          exp (2 * (γ r).z) * (deriv (fun q ↦ (γ q).x) r * deriv (fun q ↦ (γ q).x) r) +
          exp (-2 * (γ r).z) * (deriv (fun q ↦ (γ q).y) r * deriv (fun q ↦ (γ q).y) r) := by
      ext r; simp only [A3, sq]
    rw [← h3, hA3_sq]
    exact ((hd2z.sub (((hze.const_mul 2).exp).mul (hdx.mul hdx))).add
      (((hze.const_mul (-2)).exp).mul (hdy.mul hdy))).congr_deriv
      (by simp only [Pi.mul_apply, sq]; ring)
  have hev := hγ.isOpen.mem_nhds hs
  have hfA1 := hdA1.congr_of_eventuallyEq (Filter.eventually_of_mem hev hA1_eq)
  have hfA2 := hdA2.congr_of_eventuallyEq (Filter.eventually_of_mem hev hA2_eq)
  have hfA3 := hdA3.congr_of_eventuallyEq (Filter.eventually_of_mem hev hA3_eq)
  rw [alongCurveWithin_sol_eq_of_isOpen hγ.isOpen hs
      ((hγ.contMDiffOn s hs).mdifferentiableWithinAt (by simp))
      hfA1.differentiableAt.differentiableWithinAt
      hfA2.differentiableAt.differentiableWithinAt
      hfA3.differentiableAt.differentiableWithinAt,
    riemannianCross_sol_eq, inner_eq_frameCoord, ← solUnitTangent_def]
  simp only [frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    frameCoord3_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    hγ.solCovAccel_eq_frame hs,
    frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
    frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
    frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
    frameCoord3_e3, mul_one, mul_zero, add_zero, zero_add, derivWithin_of_isOpen hγ.isOpen hs]
  rw [hfA1.deriv, hfA2.deriv, hfA3.deriv]
  -- Normalize all exponential products to powers of exp(z)
  set ez := exp (γ s).z
  have h_ez_neg : exp (-(γ s).z) = ez⁻¹ := exp_neg (γ s).z
  have h_ez_ne : ez ≠ 0 := exp_ne_zero _
  have h_e2 : exp (2 * (γ s).z) = ez ^ 2 := by
    rw [sq, ← exp_add]; congr 1; ring
  have h_em2 : exp (-2 * (γ s).z) = (ez ^ 2)⁻¹ := by
    rw [← h_e2, ← exp_neg]; congr 1; ring
  have h_e4 : exp (4 * (γ s).z) = ez ^ 4 := by
    have : 4 * (γ s).z = (2 * (γ s).z) + (2 * (γ s).z) := by ring
    rw [this, exp_add, h_e2]; ring
  have h_e6 : exp (6 * (γ s).z) = ez ^ 6 := by
    have : 6 * (γ s).z = (4 * (γ s).z) + (2 * (γ s).z) := by ring
    rw [this, exp_add, h_e4, h_e2]; ring
  have h_e8 : exp (8 * (γ s).z) = ez ^ 8 := by
    have : 8 * (γ s).z = (4 * (γ s).z) + (4 * (γ s).z) := by ring
    rw [this, exp_add, h_e4]; ring
  rw [solTorsionNum, h_ez_neg, h_e2, h_em2, h_e4, h_e6, h_e8]
  field_simp [h_ez_ne]
  ring

end Papers.arxiv_2404_01963
