module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A Characterization of Curves
   that Lie on a Totally Umbilical Surface of a Space Form", arXiv:2411.19501,
   https://arxiv.org/abs/2411.19501. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19501.SpaceFormSurfaces
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant-Torsion Curves on Totally Umbilical Surfaces of `ℍ³` and `𝕊³`

This module formalizes Section 3 of `arXiv:2411.19501` under standard Lean axioms, built on
`Papers.arxiv_2411_19501.SpaceFormSurfaces` and `TauCeti.UpperHalfSpace`:

1. Geodesic curvature decomposition (`umbilicalTangentialCovAccel`,
   `umbilicalGeodesicCurvature`), proving $\kappa^2 = H^2 + \kappa_g^2$ and showing that
   constant curvature $\kappa$ is equivalent to constant geodesic curvature $\kappa_g$, together
   with a horosphere circle counterexample to the linear slip $\kappa = H + \kappa_g$.
2. Explicit curvature formula (`thm_3_1_constant_torsion`, `\eqref{sol1}`) for
   curves of constant nonzero torsion $\tau_0 \ne 0$ and $\kappa' \ne 0$ lying on a totally
   umbilical surface in $\mathbb{H}^3$ or $\mathbb{S}^3$:
   $\kappa(s) = |H| / \sin(\tau_0 s + a_0)$, with hyperbolic and spherical specializations.
3. Explicit isometry `Φ` (`hyperboloidToUpperHalfSpaceHomeomorph`,
   `hyperboloidToUpperHalfSpace_isometry_tangent`) from `spaceFormQuadric 3 (-1)` to
   `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`, identifying the horosphere
   $U^h_{(0,0,1,-1), 1}$ with the horizontal plane of height $1$.
4. Horosphere Frenet geometry (`horosphereCurve`) and explicit constant-torsion curves
   (`hypConstTorsionHorosphereCurve`) on $(0, \pi/\tau)$ with $\kappa(s) = 1 / \sin(\tau s)$,
   $\tau(s) = \tau$, boundary blow-up $\kappa(s) \to \infty$ at $0^+$ and $(\pi/\tau)^-$, and a
   joint witness satisfying every hypothesis of `thm_3_1_constant_torsion`.

## Main declarations

- `Papers.arxiv_2411_19501.umbilicalTangentialCovAccel`,
  `Papers.arxiv_2411_19501.umbilicalGeodesicCurvature`,
  `Papers.arxiv_2411_19501.spaceFormCurvature_sq_eq_meanCurvature_sq_add_geodesicCurvature_sq`,
  `Papers.arxiv_2411_19501.spaceFormCurvature_const_iff_geodesicCurvature_const`,
  `Papers.arxiv_2411_19501.exists_horosphere_curvature_ne_add_geodesicCurvature`
- `Papers.arxiv_2411_19501.thm_3_1_constant_torsion`,
  `Papers.arxiv_2411_19501.hyp_curvature_eq_of_const_torsion`,
  `Papers.arxiv_2411_19501.sph_curvature_eq_of_const_torsion`
- `Papers.arxiv_2411_19501.hyperboloidToUpperHalfSpaceCoords`,
  `Papers.arxiv_2411_19501.upperHalfSpaceToHyperboloidCoords`,
  `Papers.arxiv_2411_19501.hyperboloidToUpperHalfSpaceHomeomorph`,
  `Papers.arxiv_2411_19501.hyperboloidToUpperHalfSpace_isometry_tangent`,
  `Papers.arxiv_2411_19501.mem_horosphere_iff_upperHalfSpace_height_eq_one`
- `Papers.arxiv_2411_19501.horosphereCurve`,
  `Papers.arxiv_2411_19501.horosphereCurve_curvature_of_angle`,
  `Papers.arxiv_2411_19501.horosphereCurve_torsion_of_angle`,
  `Papers.arxiv_2411_19501.hypConstTorsionHorosphereCurve`,
  `Papers.arxiv_2411_19501.hypConstTorsionHorosphereCurve_curvature`,
  `Papers.arxiv_2411_19501.hypConstTorsionHorosphereCurve_torsion`,
  `Papers.arxiv_2411_19501.exists_hyp_const_torsion_thm_3_1_witness`

## Source correspondence

- `characterization-curve-v3.tex`:
  - Section 3 (line 360): `umbilicalTangentialCovAccel`, `umbilicalGeodesicCurvature`,
    `spaceFormCurvature_sq_eq_meanCurvature_sq_add_geodesicCurvature_sq`,
    `spaceFormCurvature_const_iff_geodesicCurvature_const`.
  - Section 3 (`\label{tx}`, `\eqref{sol1}`, lines 369–383): `thm_3_1_constant_torsion`,
    `hyp_curvature_eq_of_const_torsion`, `sph_curvature_eq_of_const_torsion`.
  - Section 3 (lines 388–392): `hyperboloidToUpperHalfSpaceCoords`,
    `upperHalfSpaceToHyperboloidCoords`, `hyperboloidToUpperHalfSpaceHomeomorph`,
    `hyperboloidToUpperHalfSpace_isometry_tangent`,
    `mem_horosphere_iff_upperHalfSpace_height_eq_one`.
  - Section 3 (`\eqref{c1}`, `\eqref{bb2}`, `\eqref{kh}`, lines 393–438):
    `horosphereCurve`, `horosphereCurve_unitSpeed_of_angle`, `horosphereCurve_curvature_of_angle`,
    `horosphereCurve_torsion_of_angle`, `hypConstTorsionHorosphereCurve`,
    `hypConstTorsionHorosphereCurve_curvature`, `hypConstTorsionHorosphereCurve_torsion`,
    `hypConstTorsionHorosphereCurve_tendsto_zero`,
    `hypConstTorsionHorosphereCurve_tendsto_pi_div`,
    `exists_hyp_const_torsion_thm_3_1_witness`.

## Formalization Notes

- Section 3 (line 360) states $\kappa = H + \kappa_g$ for a curve on a totally umbilical surface
  of constant mean curvature $H$, whereas the orthogonal decomposition of the covariant
  acceleration yields $\kappa^2 = H^2 + \kappa_g^2$
  (`spaceFormCurvature_sq_eq_meanCurvature_sq_add_geodesicCurvature_sq`), as witnessed by the
  unit-speed circle on the horosphere `hypUmbilicalSurface ![0, 0, 1, -1] 1` where
  $H = 1$, $\kappa_g = 1$, and $\kappa = \sqrt{2} \ne 2$
  (`exists_horosphere_curvature_ne_add_geodesicCurvature`). The intended equivalence between
  constancy of $\kappa$ and constancy of $\kappa_g$ remains valid
  (`spaceFormCurvature_const_iff_geodesicCurvature_const`).
-/

public section

namespace Papers.arxiv_2411_19501

open Set
open scoped ContDiff Manifold

/-! ### 1. Geodesic Curvature Decomposition and Constant Curvature -/

section GeodesicCurvature

/-- Tangential component of covariant acceleration along a curve on `umbilicalSlice 3 c a σ`,
obtained by subtracting the normal projection onto `umbilicalNormal c a σ (α s)`. -/
@[expose] noncomputable def umbilicalTangentialCovAccel
    (c : ℝ) (a : Fin 4 → ℝ) (σ : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  curveCovAccel c α s -
    spaceFormInner c (curveCovAccel c α s) (umbilicalNormal c a σ (α s)) •
      umbilicalNormal c a σ (α s)

/-- Definitional unfolding of `umbilicalTangentialCovAccel`. -/
theorem umbilicalTangentialCovAccel_def
    (c : ℝ) (a : Fin 4 → ℝ) (σ : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    umbilicalTangentialCovAccel c a σ α s =
      curveCovAccel c α s -
        spaceFormInner c (curveCovAccel c α s) (umbilicalNormal c a σ (α s)) •
          umbilicalNormal c a σ (α s) := rfl

/-- Unsigned geodesic curvature `κ_g(s)` of a unit-speed curve `α` on `umbilicalSlice 3 c a σ`,
defined as the norm of `umbilicalTangentialCovAccel c a σ α s`. -/
@[expose] noncomputable def umbilicalGeodesicCurvature
    (c : ℝ) (a : Fin 4 → ℝ) (σ : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (spaceFormInner c (umbilicalTangentialCovAccel c a σ α s)
    (umbilicalTangentialCovAccel c a σ α s))

/-- Definitional unfolding of `umbilicalGeodesicCurvature`. -/
theorem umbilicalGeodesicCurvature_def
    (c : ℝ) (a : Fin 4 → ℝ) (σ : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    umbilicalGeodesicCurvature c a σ α s =
      Real.sqrt (spaceFormInner c (umbilicalTangentialCovAccel c a σ α s)
        (umbilicalTangentialCovAccel c a σ α s)) := rfl

/-- Unsigned geodesic curvature is always nonnegative. -/
theorem umbilicalGeodesicCurvature_nonneg
    (c : ℝ) (a : Fin 4 → ℝ) (σ : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    0 ≤ umbilicalGeodesicCurvature c a σ α s := Real.sqrt_nonneg _

/-- Normal component of covariant acceleration equals the umbilical mean curvature:
`⟨∇_{α'} α', ξ(α)⟩_c = H`. -/
theorem spaceFormInner_curveCovAccel_umbilicalNormal
    {c : ℝ} {a : Fin 4 → ℝ} {σ : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hU : IsSpaceFormUmbilical 3 c a σ) (hα : IsFrenetCurveOn c α I)
    (hmem : ∀ u ∈ I, α u ∈ umbilicalSlice 3 c a σ) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (curveCovAccel c α s) (umbilicalNormal c a σ (α s)) =
      umbilicalMeanCurvature c a σ := by
  have hc : c = -1 ∨ c = 1 := hU.isCausal
  let k := c / Real.sqrt (spaceFormInner c a a - c * σ ^ 2)
  have hξ_eq : (umbilicalNormal c a σ ∘ α) = fun u ↦ k • (a - (c * σ) • α u) := by
    funext u; rw [Function.comp_apply, umbilicalNormal_def]
  have hξ_diff : DifferentiableAt ℝ (umbilicalNormal c a σ ∘ α) s := by
    rw [hξ_eq]
    exact ((differentiableAt_const a).sub ((hα.differentiableAt hs).const_smul (c * σ))).const_smul
      k
  have hd := hasDerivAt_spaceFormInner_of_isTangentAt (hα.differentiableAt_curveTangent hs)
    hξ_diff (isTangentAt_curveTangent hα hs) (isTangentAt_umbilicalNormal hc (hmem s hs))
  have hTξ_orth : ∀ u ∈ I, spaceFormInner c (deriv α u) (umbilicalNormal c a σ (α u)) = 0 :=
    fun u hu ↦ by
      have hrel := (umbilicalSlice_frenet_relations hc hα hmem hu).1
      rw [curveTangent_def] at hrel; rw [spaceFormInner_comm]
      exact spaceFormInner_umbilicalNormal_of_orth
        ⟨isTangentAt_curveTangent hα hu, by rw [spaceFormInner_comm]; exact hrel⟩
  have hev : (fun u ↦ spaceFormInner c (deriv α u) (umbilicalNormal c a σ (α u))) =ᶠ[nhds s]
      fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) hTξ_orth
  have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℝ))
  have hweing := neg_spaceFormCovDeriv_umbilicalNormal hU
    (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) hmem) (hα.differentiableAt hs)
  have hcov_ξ : spaceFormCovDeriv c α (umbilicalNormal c a σ ∘ α) s =
      -(umbilicalMeanCurvature c a σ • deriv α s) := by rw [← hweing, neg_neg]
  change spaceFormInner c (curveCovAccel c α s) (umbilicalNormal c a σ (α s)) +
    spaceFormInner c (deriv α s) (spaceFormCovDeriv c α (umbilicalNormal c a σ ∘ α) s) = 0 at h0
  rw [hcov_ξ, spaceFormInner_neg_right, spaceFormInner_smul_right, hα.unitSpeed hs, mul_one] at h0
  linarith

/-- Orthogonal decomposition of squared Frenet curvature along an umbilical surface:
`κ(s)^2 = H^2 + κ_g(s)^2`. -/
theorem spaceFormCurvature_sq_eq_meanCurvature_sq_add_geodesicCurvature_sq
    {c : ℝ} {a : Fin 4 → ℝ} {σ : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hU : IsSpaceFormUmbilical 3 c a σ) (hα : IsFrenetCurveOn c α I)
    (hmem : ∀ u ∈ I, α u ∈ umbilicalSlice 3 c a σ) {s : ℝ} (hs : s ∈ I) :
    spaceFormCurvature c α s ^ 2 =
      umbilicalMeanCurvature c a σ ^ 2 + umbilicalGeodesicCurvature c a σ α s ^ 2 := by
  have hc : c = -1 ∨ c = 1 := hU.isCausal
  have htan_accel : IsTangentAt c (α s) (umbilicalTangentialCovAccel c a σ α s) := by
    rw [umbilicalTangentialCovAccel_def]
    exact (isTangentAt_curveCovAccel hc hα hs).sub
      ((isTangentAt_umbilicalNormal hc (hmem s hs)).smul _)
  have hkg2 : umbilicalGeodesicCurvature c a σ α s ^ 2 =
      spaceFormInner c (umbilicalTangentialCovAccel c a σ α s)
        (umbilicalTangentialCovAccel c a σ α s) := by
    rw [umbilicalGeodesicCurvature_def,
      Real.sq_sqrt (spaceFormInner_self_nonneg_of_isTangentAt hc (hα.mem_quadric hs) htan_accel)]
  have hnorm := spaceFormInner_curveCovAccel_umbilicalNormal hU hα hmem hs
  have hξself := spaceFormInner_umbilicalNormal_self hU (hmem s hs)
  rw [hkg2, umbilicalTangentialCovAccel_def, hnorm]
  simp only [spaceFormInner_sub_left, spaceFormInner_sub_right, spaceFormInner_smul_left,
    spaceFormInner_smul_right]
  rw [← sq_spaceFormCurvature hc (hα.mem_quadric hs), spaceFormInner_comm c
    (umbilicalNormal c a σ (α s)) (curveCovAccel c α s), hnorm, hξself]
  ring

/-- Along a Frenet curve contained in a totally umbilical surface, the curvature `κ` is constant
on `I` if and only if the geodesic curvature `κ_g` is constant on `I`. -/
theorem spaceFormCurvature_const_iff_geodesicCurvature_const
    {c : ℝ} {a : Fin 4 → ℝ} {σ : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hU : IsSpaceFormUmbilical 3 c a σ) (hα : IsFrenetCurveOn c α I)
    (hmem : ∀ u ∈ I, α u ∈ umbilicalSlice 3 c a σ) :
    (∃ κ₀ : ℝ, ∀ s ∈ I, spaceFormCurvature c α s = κ₀) ↔
      (∃ κg₀ : ℝ, ∀ s ∈ I, umbilicalGeodesicCurvature c a σ α s = κg₀) := by
  constructor
  · rintro ⟨κ₀, hκ⟩
    refine ⟨Real.sqrt (κ₀ ^ 2 - umbilicalMeanCurvature c a σ ^ 2), fun s hs ↦ ?_⟩
    have hsq := spaceFormCurvature_sq_eq_meanCurvature_sq_add_geodesicCurvature_sq hU hα hmem hs
    rw [hκ s hs] at hsq
    have hkg2 : umbilicalGeodesicCurvature c a σ α s ^ 2 =
        κ₀ ^ 2 - umbilicalMeanCurvature c a σ ^ 2 := by linarith
    rw [← hkg2, Real.sqrt_sq (umbilicalGeodesicCurvature_nonneg c a σ α s)]
  · rintro ⟨κg₀, hκg⟩
    refine ⟨Real.sqrt (umbilicalMeanCurvature c a σ ^ 2 + κg₀ ^ 2), fun s hs ↦ ?_⟩
    have hsq := spaceFormCurvature_sq_eq_meanCurvature_sq_add_geodesicCurvature_sq hU hα hmem hs
    rw [hκg s hs] at hsq
    rw [← hsq, Real.sqrt_sq (spaceFormCurvature_nonneg c α s)]

private noncomputable def horoCircle (s : ℝ) : Fin 4 → ℝ :=
  ![Real.sin s, 1 - Real.cos s, Real.cos s - 1, 2 - Real.cos s]

private lemma hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ s : ℝ}
    (h₀ : HasDerivAt f₀ d₀ s) (h₁ : HasDerivAt f₁ d₁ s)
    (h₂ : HasDerivAt f₂ d₂ s) (h₃ : HasDerivAt f₃ d₃ s) :
    HasDerivAt (fun t ↦ ![f₀ t, f₁ t, f₂ t, f₃ t]) ![d₀, d₁, d₂, d₃] s := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i <;> [exact h₀; exact h₁; exact h₂; exact h₃]

private lemma contDiff_vec4 {n : ℕ∞ω} {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁)
    (h₂ : ContDiff ℝ n f₂) (h₃ : ContDiff ℝ n f₃) :
    ContDiff ℝ n (fun t ↦ ![f₀ t, f₁ t, f₂ t, f₃ t]) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> [exact h₀; exact h₁; exact h₂; exact h₃]

private lemma hasDerivAt_horoCircle (s : ℝ) :
    HasDerivAt horoCircle ![Real.cos s, Real.sin s, -Real.sin s, Real.sin s] s :=
  hasDerivAt_vec4 (Real.hasDerivAt_sin s)
    (((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos s).sub (hasDerivAt_const s (1 : ℝ))).congr_deriv (by ring))
    (((hasDerivAt_const s (2 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))

private lemma hasDerivAt_deriv_horoCircle (s : ℝ) :
    HasDerivAt (deriv horoCircle) ![-Real.sin s, Real.cos s, -Real.cos s, Real.cos s] s := by
  have heq : deriv horoCircle = fun u ↦ ![Real.cos u, Real.sin u, -Real.sin u, Real.sin u] :=
    funext fun u ↦ (hasDerivAt_horoCircle u).deriv
  rw [heq]
  exact hasDerivAt_vec4 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)
    (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_sin s)

/-- Explicit unit-speed circle on the horosphere `hypUmbilicalSurface ![0, 0, 1, -1] 1` showing
that `κ = √(H^2 + κ_g^2) = √2` differs from both `H + κ_g = 2` and `|H| + κ_g = 2`. -/
theorem exists_horosphere_curvature_ne_add_geodesicCurvature :
    ∃ α : ℝ → Fin 4 → ℝ,
      IsHypHorosphere 3 ![0, 0, 1, -1] 1 ∧
      IsFrenetCurveOn (-1) α Set.univ ∧
      (∀ s : ℝ, α s ∈ hypUmbilicalSurface ![0, 0, 1, -1] 1) ∧
      umbilicalGeodesicCurvature (-1) ![0, 0, 1, -1] 1 α 0 = 1 ∧
      |hypMeanCurvature ![0, 0, 1, -1] 1| = 1 ∧
      spaceFormCurvature (-1) α 0 = Real.sqrt 2 ∧
      spaceFormCurvature (-1) α 0 ≠
        hypMeanCurvature ![0, 0, 1, -1] 1 +
          umbilicalGeodesicCurvature (-1) ![0, 0, 1, -1] 1 α 0 ∧
      spaceFormCurvature (-1) α 0 ≠
        |hypMeanCurvature ![0, 0, 1, -1] 1| +
          umbilicalGeodesicCurvature (-1) ![0, 0, 1, -1] 1 α 0 := by
  have hmem : ∀ s : ℝ, horoCircle s ∈ hypUmbilicalSurface ![0, 0, 1, -1] 1 := fun s ↦ by
    rw [mem_hypUmbilicalSurface_iff, mem_spaceFormQuadric_iff, spaceFormInner_three_apply,
      spaceFormInner_three_apply]
    refine ⟨⟨?_, fun _ ↦ ?_⟩, ?_⟩
    · simp only [horoCircle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination Real.sin_sq_add_cos_sq s
    · change 0 < 2 - Real.cos s; linarith [Real.cos_le_one s]
    · simp only [horoCircle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hhor : IsHypHorosphere 3 ![0, 0, 1, -1] 1 :=
    ⟨fun h ↦ by have h2 := congrFun h 2; norm_num at h2,
      by rw [spaceFormInner_three_apply]; norm_num, one_ne_zero, ⟨horoCircle 0, hmem 0⟩⟩
  have hcd : ContDiff ℝ 4 horoCircle := contDiff_vec4 Real.contDiff_sin
    (contDiff_const.sub Real.contDiff_cos) (Real.contDiff_cos.sub contDiff_const)
    (contDiff_const.sub Real.contDiff_cos)
  have hunit : ∀ s : ℝ, spaceFormInner (-1) (deriv horoCircle s) (deriv horoCircle s) = 1 :=
    fun s ↦ by
      rw [(hasDerivAt_horoCircle s).deriv, spaceFormInner_three_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination Real.cos_sq_add_sin_sq s
  have hcurv : ∀ s : ℝ, spaceFormCurvature (-1) horoCircle s = Real.sqrt 2 := fun s ↦ by
    have htan : ∀ᶠ u in nhds s, IsTangentAt (-1) (horoCircle u) (deriv horoCircle u) :=
      Filter.Eventually.of_forall fun u ↦ isTangentAt_deriv_of_mem_spaceFormQuadric
        (Filter.Eventually.of_forall fun v ↦ (hmem v).1)
        (hasDerivAt_horoCircle u).differentiableAt.hasDerivAt
    rw [spaceFormCurvature_def, curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed
      (hasDerivAt_horoCircle s).differentiableAt.hasDerivAt
      (hasDerivAt_deriv_horoCircle s).differentiableAt.hasDerivAt htan (hunit s),
      (hasDerivAt_deriv_horoCircle s).deriv, spaceFormInner_three_apply]
    simp only [horoCircle, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : (-Real.sin s + -1 * Real.sin s) * (-Real.sin s + -1 * Real.sin s) +
        (Real.cos s + -1 * (1 - Real.cos s)) * (Real.cos s + -1 * (1 - Real.cos s)) +
        (-Real.cos s + -1 * (Real.cos s - 1)) * (-Real.cos s + -1 * (Real.cos s - 1)) +
        -1 * (Real.cos s + -1 * (2 - Real.cos s)) * (Real.cos s + -1 * (2 - Real.cos s)) = 2 := by
      linear_combination (4 : ℝ) * Real.sin_sq_add_cos_sq s
    rw [hsq]
  have hfrenet : IsFrenetCurveOn (-1) horoCircle Set.univ :=
    ⟨isOpen_univ, isConnected_univ, hcd.contDiffOn,
      fun s _ ↦ (hmem s).1, fun s _ ↦ hunit s, fun s _ ↦ by rw [hcurv s]; positivity⟩
  have hH : hypMeanCurvature ![0, 0, 1, -1] 1 = 1 := by
    rw [hypMeanCurvature_def, spaceFormInner_three_apply]; norm_num
  have hHabs : |hypMeanCurvature ![0, 0, 1, -1] 1| = 1 := by rw [hH, abs_one]
  have hU : IsSpaceFormUmbilical 3 (-1) ![0, 0, 1, -1] 1 :=
    Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hhor))⟩
  have hsq := spaceFormCurvature_sq_eq_meanCurvature_sq_add_geodesicCurvature_sq hU hfrenet
    (fun u _ ↦ hmem u) (Set.mem_univ 0)
  rw [hcurv 0, Real.sq_sqrt (by norm_num), umbilicalMeanCurvature_neg_one, hH] at hsq
  have hkg : umbilicalGeodesicCurvature (-1) ![0, 0, 1, -1] 1 horoCircle 0 = 1 := by
    have hkg_sq : umbilicalGeodesicCurvature (-1) ![0, 0, 1, -1] 1 horoCircle 0 ^ 2 = 1 ^ 2 := by
      linarith
    nlinarith [umbilicalGeodesicCurvature_nonneg (-1) ![0, 0, 1, -1] 1 horoCircle 0]
  have hne : Real.sqrt 2 ≠ 2 := fun h ↦ by
    have h2 := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at h2; norm_num at h2
  refine ⟨horoCircle, hhor, hfrenet, hmem, hkg, hHabs, hcurv 0, ?_, ?_⟩
  · rw [hcurv 0, hH, hkg]; norm_num; exact hne
  · rw [hcurv 0, hHabs, hkg]; norm_num; exact hne

end GeodesicCurvature

/-! ### 2. Curvature of Constant-Torsion Umbilical Curves -/

section ConstantTorsionCurvature

/-- Explicit curvature formula `\eqref{sol1}` for a regular Frenet curve lying on a totally
umbilical surface in `ℍ³` or `𝕊³` with constant nonzero torsion `τ₀` and nonvanishing `κ'`:
there exists `a₀ : ℝ` such that `sin (τ₀ * s + a₀) > 0` and
`κ(s) = |H| / sin (τ₀ * s + a₀)` on `I`. -/
theorem thm_3_1_constant_torsion {c : ℝ} {aVec : Fin 4 → ℝ} {σ : ℝ}
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {τ₀ : ℝ}
    (hU : IsSpaceFormUmbilical 3 c aVec σ) (hα : IsFrenetCurveOn c α I)
    (hmem : ∀ s ∈ I, α s ∈ umbilicalSlice 3 c aVec σ) (hτ₀ : τ₀ ≠ 0)
    (hτ : ∀ s ∈ I, spaceFormTorsion c α s = τ₀)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature c α) s ≠ 0) :
    ∃ a₀ : ℝ, (∀ s ∈ I, 0 < Real.sin (τ₀ * s + a₀)) ∧
      ∀ s ∈ I, spaceFormCurvature c α s =
        |umbilicalMeanCurvature c aVec σ| / Real.sin (τ₀ * s + a₀) := by
  have hc : c = -1 ∨ c = 1 := hU.isCausal
  obtain ⟨s₀, hs₀⟩ := hα.nonempty
  have hτ_ne : ∀ s ∈ I, spaceFormTorsion c α s ≠ 0 := fun s hs ↦ by
    rw [hτ s hs]; exact hτ₀
  let κ := spaceFormCurvature c α
  let H := umbilicalMeanCurvature c aVec σ
  have hσ_and_eq : σ ≠ 0 ∧ H ≠ 0 ∧
      (∀ s ∈ I, 1 / κ s ^ 2 + deriv κ s ^ 2 / (κ s ^ 4 * τ₀ ^ 2) = 1 / H ^ 2) ∧
      (∀ s ∈ I, τ₀ / κ s - deriv (osculatingRatio c α) s = 0) := by
    rcases hU with ⟨rfl, hhyp⟩ | ⟨rfl, hsph⟩
    · have hσ0 : σ ≠ 0 := by
        intro h0; subst h0
        have hz := hyp_torsion_eq_zero_of_mem_umbilical_zero hhyp hα hmem s₀ hs₀
        exact hτ₀ (by rw [← hτ s₀ hs₀, hz])
      have hH0 : H ≠ 0 := by
        change umbilicalMeanCurvature (-1) aVec σ ≠ 0
        rw [umbilicalMeanCurvature_neg_one]
        exact (hypMeanCurvature_eq_zero_iff hhyp).not.mpr hσ0
      have heq : ∀ s ∈ I, 1 / κ s ^ 2 + deriv κ s ^ 2 / (κ s ^ 4 * τ₀ ^ 2) = 1 / H ^ 2 := by
        intro s hs
        have h1 := hyp_curvature_torsion_eq_of_mem_umbilical hhyp hσ0 hα hmem hτ_ne s hs
        change 1 / κ s ^ 2 + deriv κ s ^ 2 / (κ s ^ 4 * spaceFormTorsion (-1) α s ^ 2) =
          1 / hypMeanCurvature aVec σ ^ 2 at h1
        rw [hτ s hs] at h1
        change _ = 1 / umbilicalMeanCurvature (-1) aVec σ ^ 2
        rwa [umbilicalMeanCurvature_neg_one]
      have hode : ∀ s ∈ I, τ₀ / κ s - deriv (osculatingRatio (-1) α) s = 0 := by
        intro s hs
        have hiff := (hyp_mem_nonGeodesic_umbilical_iff_osculatingRatio hα hτ_ne hκ').mp
          ⟨aVec, σ, hhyp, hσ0, hmem⟩ s hs
        rwa [hτ s hs] at hiff
      exact ⟨hσ0, hH0, heq, hode⟩
    · have hσ0 : σ ≠ 0 := by
        intro h0; subst h0
        have hz := sph_torsion_eq_zero_of_mem_umbilical_zero hsph hα hmem s₀ hs₀
        exact hτ₀ (by rw [← hτ s₀ hs₀, hz])
      have hH0 : H ≠ 0 := by
        change umbilicalMeanCurvature 1 aVec σ ≠ 0
        rw [umbilicalMeanCurvature_one hsph.1]
        exact (sphMeanCurvature_eq_zero_iff hsph.2).not.mpr hσ0
      have heq : ∀ s ∈ I, 1 / κ s ^ 2 + deriv κ s ^ 2 / (κ s ^ 4 * τ₀ ^ 2) = 1 / H ^ 2 := by
        intro s hs
        have h1 := sph_curvature_torsion_eq_of_mem_umbilical hsph hσ0 hα hmem hτ_ne s hs
        change 1 / κ s ^ 2 + deriv κ s ^ 2 / (κ s ^ 4 * spaceFormTorsion 1 α s ^ 2) =
          1 / sphMeanCurvature σ ^ 2 at h1
        rw [hτ s hs] at h1
        change _ = 1 / umbilicalMeanCurvature 1 aVec σ ^ 2
        rwa [umbilicalMeanCurvature_one hsph.1]
      have hode : ∀ s ∈ I, τ₀ / κ s - deriv (osculatingRatio 1 α) s = 0 := by
        intro s hs
        have hiff := (sph_mem_geodesicSphere_iff_osculatingRatio hα hτ_ne hκ').mp
          ⟨aVec, σ, ⟨hsph.1, hsph.2, hσ0⟩, hmem⟩ s hs
        rwa [hτ s hs] at hiff
      exact ⟨hσ0, hH0, heq, hode⟩
  rcases hσ_and_eq with ⟨_, hH0, heq, hode⟩
  let ρ := osculatingRatio c α
  let w : ℝ → ℝ := fun s ↦ (κ s)⁻¹
  have hw_hasDeriv : ∀ s ∈ I, HasDerivAt w (-τ₀ * ρ s) s := fun s hs ↦ by
    have hw_inv : HasDerivAt w (-deriv κ s / κ s ^ 2) s :=
      (hα.differentiableAt_spaceFormCurvature hs).hasDerivAt.fun_inv (hα.curvature_ne_zero hs)
    refine hw_inv.congr_deriv ?_
    have hρ : ρ s = deriv κ s / (κ s ^ 2 * τ₀) := by
      dsimp only [ρ]; rw [osculatingRatio_def, hτ s hs]
    rw [hρ]; field_simp [hτ₀]
  have hw_deriv_eq : ∀ s ∈ I, deriv w s = -τ₀ * ρ s := fun s hs ↦ (hw_hasDeriv s hs).deriv
  have hdw_hasDeriv : ∀ s ∈ I, HasDerivAt (deriv w) (-(τ₀ ^ 2) * w s) s := fun s hs ↦ by
    have hρ_diff : DifferentiableAt ℝ ρ s :=
      (hα.differentiableOn_osculatingRatio hc hτ_ne).differentiableAt (hα.isOpen.mem_nhds hs)
    have hρ_deriv : deriv ρ s = τ₀ * w s := by
      have h := hode s hs; dsimp only [w, ρ]; rw [div_eq_mul_inv] at h; linarith
    have hneg_ρ : HasDerivAt (fun u ↦ -τ₀ * ρ u) (-(τ₀ ^ 2) * w s) s := by
      refine (hρ_diff.hasDerivAt.const_mul (-τ₀)).congr_deriv ?_; rw [hρ_deriv]; ring
    exact hneg_ρ.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) hw_deriv_eq)
  let C₁ : ℝ → ℝ := fun s ↦ |H| * (w s * Real.sin (τ₀ * s) + (deriv w s / τ₀) * Real.cos (τ₀ * s))
  let C₂ : ℝ → ℝ := fun s ↦ |H| * (w s * Real.cos (τ₀ * s) - (deriv w s / τ₀) * Real.sin (τ₀ * s))
  have hC₁_zero : ∀ s ∈ I, HasDerivAt C₁ 0 s := fun s hs ↦ by
    have harg : HasDerivAt (fun u ↦ τ₀ * u) τ₀ s := by
      simpa using (hasDerivAt_id' s).const_mul τ₀
    refine (((hw_hasDeriv s hs).mul harg.sin).add
      (((hdw_hasDeriv s hs).div_const τ₀).mul harg.cos) |>.const_mul |H|).congr_deriv ?_
    rw [hw_deriv_eq s hs]; field_simp [hτ₀]; ring
  have hC₂_zero : ∀ s ∈ I, HasDerivAt C₂ 0 s := fun s hs ↦ by
    have harg : HasDerivAt (fun u ↦ τ₀ * u) τ₀ s := by
      simpa using (hasDerivAt_id' s).const_mul τ₀
    refine (((hw_hasDeriv s hs).mul harg.cos).sub
      (((hdw_hasDeriv s hs).div_const τ₀).mul harg.sin) |>.const_mul |H|).congr_deriv ?_
    rw [hw_deriv_eq s hs]; field_simp [hτ₀]; ring
  obtain ⟨c₁, hc₁⟩ := hα.exists_const_of_hasDerivAt_zero hC₁_zero
  obtain ⟨c₂, hc₂⟩ := hα.exists_const_of_hasDerivAt_zero hC₂_zero
  have hnorm_sq : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    rw [← hc₁ s₀ hs₀, ← hc₂ s₀ hs₀]; dsimp only [C₁, C₂]
    have hdw_sq : (deriv w s₀ / τ₀) ^ 2 = deriv κ s₀ ^ 2 / (κ s₀ ^ 4 * τ₀ ^ 2) := by
      rw [hw_deriv_eq s₀ hs₀]
      have hρ : ρ s₀ = deriv κ s₀ / (κ s₀ ^ 2 * τ₀) := by
        dsimp only [ρ]; rw [osculatingRatio_def, hτ s₀ hs₀]
      rw [hρ]; field_simp [hα.curvature_ne_zero hs₀, hτ₀]
    have hinv : w s₀ ^ 2 + (deriv w s₀ / τ₀) ^ 2 = 1 / H ^ 2 := by
      have hw_sq : w s₀ ^ 2 = 1 / κ s₀ ^ 2 := by dsimp only [w]; rw [one_div, inv_pow]
      rw [hw_sq, hdw_sq]; exact heq s₀ hs₀
    calc
      (|H| * (w s₀ * Real.sin (τ₀ * s₀) + (deriv w s₀ / τ₀) * Real.cos (τ₀ * s₀))) ^ 2 +
          (|H| * (w s₀ * Real.cos (τ₀ * s₀) - (deriv w s₀ / τ₀) * Real.sin (τ₀ * s₀))) ^ 2
        = H ^ 2 * (w s₀ ^ 2 + (deriv w s₀ / τ₀) ^ 2) *
            (Real.sin (τ₀ * s₀) ^ 2 + Real.cos (τ₀ * s₀) ^ 2) := by
          rw [mul_pow, mul_pow, sq_abs]; ring
      _ = H ^ 2 * (1 / H ^ 2) * 1 := by rw [hinv, Real.sin_sq_add_cos_sq]
      _ = 1 := by field_simp [hH0]
  have hc₁_le : c₁ ≤ 1 := by nlinarith [sq_nonneg c₂]
  have hneg_le_c₁ : -1 ≤ c₁ := by nlinarith [sq_nonneg c₂]
  let a₀ : ℝ := if 0 ≤ c₂ then Real.arccos c₁ else -Real.arccos c₁
  have hcos_a₀ : Real.cos a₀ = c₁ := by
    dsimp only [a₀]; split_ifs
    · exact Real.cos_arccos hneg_le_c₁ hc₁_le
    · rw [Real.cos_neg]; exact Real.cos_arccos hneg_le_c₁ hc₁_le
  have hsin_arccos_eq : Real.sin (Real.arccos c₁) = |c₂| := by
    rw [Real.sin_arccos, show (1 : ℝ) - c₁ ^ 2 = c₂ ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hsin_a₀ : Real.sin a₀ = c₂ := by
    dsimp only [a₀]; split_ifs with hc₂_nn
    · rw [hsin_arccos_eq, abs_of_nonneg hc₂_nn]
    · rw [Real.sin_neg, hsin_arccos_eq, abs_of_neg (lt_of_not_ge hc₂_nn), neg_neg]
  have hsin_eq : ∀ s ∈ I, Real.sin (τ₀ * s + a₀) = |H| / κ s := fun s hs ↦ by
    rw [Real.sin_add, hcos_a₀, hsin_a₀, ← hc₁ s hs, ← hc₂ s hs]
    dsimp only [C₁, C₂, w]; rw [← one_div]
    linear_combination (|H| / κ s) * Real.sin_sq_add_cos_sq (τ₀ * s)
  refine ⟨a₀, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hsin_eq s hs]; exact div_pos (abs_pos.mpr hH0) (hα.curvature_pos hs)
  · have hpos : 0 < Real.sin (τ₀ * s + a₀) := by
      rw [hsin_eq s hs]; exact div_pos (abs_pos.mpr hH0) (hα.curvature_pos hs)
    have hsin_val := hsin_eq s hs
    change κ s = |H| / Real.sin (τ₀ * s + a₀)
    have hκ0 := hα.curvature_ne_zero hs
    rw [eq_div_iff hpos.ne', mul_comm, ← eq_div_iff hκ0]
    exact hsin_val

/-- Hyperbolic specialization of `thm_3_1_constant_torsion` for a Frenet curve on a totally
umbilical surface `hypUmbilicalSurface aVec σ` in `ℍ³`. -/
theorem hyp_curvature_eq_of_const_torsion {aVec : Fin 4 → ℝ} {σ : ℝ}
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {τ₀ : ℝ}
    (hU : IsHypUmbilical 3 aVec σ) (hα : IsFrenetCurveOn (-1) α I)
    (hmem : ∀ s ∈ I, α s ∈ hypUmbilicalSurface aVec σ) (hτ₀ : τ₀ ≠ 0)
    (hτ : ∀ s ∈ I, spaceFormTorsion (-1) α s = τ₀)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature (-1) α) s ≠ 0) :
    ∃ a₀ : ℝ, (∀ s ∈ I, 0 < Real.sin (τ₀ * s + a₀)) ∧
      ∀ s ∈ I, spaceFormCurvature (-1) α s =
        |hypMeanCurvature aVec σ| / Real.sin (τ₀ * s + a₀) := by
  simpa only [umbilicalMeanCurvature_neg_one] using
    thm_3_1_constant_torsion (Or.inl ⟨rfl, hU⟩) hα hmem hτ₀ hτ hκ'

/-- Spherical specialization of `thm_3_1_constant_torsion` for a Frenet curve on a totally
umbilical surface `sphUmbilicalSurface aVec σ` in `𝕊³`. -/
theorem sph_curvature_eq_of_const_torsion {aVec : Fin 4 → ℝ} {σ : ℝ}
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {τ₀ : ℝ}
    (hU : IsSphUmbilical 3 aVec σ) (hα : IsFrenetCurveOn 1 α I)
    (hmem : ∀ s ∈ I, α s ∈ sphUmbilicalSurface aVec σ) (hτ₀ : τ₀ ≠ 0)
    (hτ : ∀ s ∈ I, spaceFormTorsion 1 α s = τ₀)
    (hκ' : ∀ s ∈ I, deriv (spaceFormCurvature 1 α) s ≠ 0) :
    ∃ a₀ : ℝ, (∀ s ∈ I, 0 < Real.sin (τ₀ * s + a₀)) ∧
      ∀ s ∈ I, spaceFormCurvature 1 α s =
        |sphMeanCurvature σ| / Real.sin (τ₀ * s + a₀) := by
  simpa only [umbilicalMeanCurvature_one hU.1] using
    thm_3_1_constant_torsion (Or.inr ⟨rfl, hU⟩) hα hmem hτ₀ hτ hκ'

end ConstantTorsionCurvature

/-! ### 3. Hyperboloid-to-Upper-Half-Space Isometry `Φ` -/

section UpperHalfSpaceIsometry

/-- Every point `p ∈ spaceFormQuadric 3 (-1)` satisfies `0 < p 2 + p 3`. -/
theorem pos_add_coords_of_mem_hypQuadric {p : Fin 4 → ℝ} (hp : p ∈ spaceFormQuadric 3 (-1)) :
    0 < p 2 + p 3 := by
  have hp3 : 0 < p 3 := last_pos_of_mem_spaceFormQuadric_neg_one hp
  have hq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 3 ^ 2 = -1 := by
    have h := hp.1; rw [spaceFormInner_three_apply] at h; linarith
  have hprod : (p 2 + p 3) * (p 3 - p 2) = 1 + p 0 ^ 2 + p 1 ^ 2 := by
    linear_combination -hq
  by_contra hle
  have hle' : p 2 + p 3 ≤ 0 := le_of_not_gt hle
  have hnonpos : (p 2 + p 3) * (p 3 - p 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle' (by linarith)
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- Coordinate map `Φ` from the hyperboloid `spaceFormQuadric 3 (-1)` to the upper half-space
`ℝ³₊`: `(x₁, x₂, x₃, x₄) ↦ (x₁ / (x₃ + x₄), x₂ / (x₃ + x₄), 1 / (x₃ + x₄))`. -/
@[expose] noncomputable def hyperboloidToUpperHalfSpaceCoords (p : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![p 0 / (p 2 + p 3), p 1 / (p 2 + p 3), 1 / (p 2 + p 3)]

/-- Definitional unfolding of `hyperboloidToUpperHalfSpaceCoords`. -/
theorem hyperboloidToUpperHalfSpaceCoords_def (p : Fin 4 → ℝ) :
    hyperboloidToUpperHalfSpaceCoords p =
      ![p 0 / (p 2 + p 3), p 1 / (p 2 + p 3), 1 / (p 2 + p 3)] := rfl

/-- Inverse coordinate map `Φ⁻¹` from the upper half-space `ℝ³₊` to the hyperboloid
`spaceFormQuadric 3 (-1)`. -/
@[expose] noncomputable def upperHalfSpaceToHyperboloidCoords (q : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![q 0 / q 2, q 1 / q 2, (1 - (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2),
    (1 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2)]

/-- Definitional unfolding of `upperHalfSpaceToHyperboloidCoords`. -/
theorem upperHalfSpaceToHyperboloidCoords_def (q : Fin 3 → ℝ) :
    upperHalfSpaceToHyperboloidCoords q =
      ![q 0 / q 2, q 1 / q 2, (1 - (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2),
        (1 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2)] := rfl

/-- Any point `q : Fin 3 → ℝ` with `0 < q 2` maps under `upperHalfSpaceToHyperboloidCoords` into
`spaceFormQuadric 3 (-1)`. -/
theorem upperHalfSpaceToHyperboloidCoords_mem_hypQuadric {q : Fin 3 → ℝ} (hq : 0 < q 2) :
    upperHalfSpaceToHyperboloidCoords q ∈ spaceFormQuadric 3 (-1) := by
  rw [mem_spaceFormQuadric_iff, spaceFormInner_three_apply, upperHalfSpaceToHyperboloidCoords_def]
  refine ⟨?_, fun _ ↦ ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hq.ne']; ring
  · change 0 < (1 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2)
    exact div_pos (by positivity) (by linarith)

/-- `upperHalfSpaceToHyperboloidCoords` is a left inverse to `hyperboloidToUpperHalfSpaceCoords`
on `spaceFormQuadric 3 (-1)`. -/
theorem upperHalfSpaceToHyperboloidCoords_hyperboloidToUpperHalfSpaceCoords
    {p : Fin 4 → ℝ} (hp : p ∈ spaceFormQuadric 3 (-1)) :
    upperHalfSpaceToHyperboloidCoords (hyperboloidToUpperHalfSpaceCoords p) = p := by
  have hD : 0 < p 2 + p 3 := pos_add_coords_of_mem_hypQuadric hp
  have hq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 3 ^ 2 = -1 := by
    have h := hp.1; rw [spaceFormInner_three_apply] at h; linarith
  rw [upperHalfSpaceToHyperboloidCoords_def, hyperboloidToUpperHalfSpaceCoords_def, funext_iff]
  intro i; fin_cases i
  · change (p 0 / (p 2 + p 3)) / (1 / (p 2 + p 3)) = p 0; field_simp [hD.ne']
  · change (p 1 / (p 2 + p 3)) / (1 / (p 2 + p 3)) = p 1; field_simp [hD.ne']
  · change (1 - ((p 0 / (p 2 + p 3)) ^ 2 + (p 1 / (p 2 + p 3)) ^ 2 +
        (1 / (p 2 + p 3)) ^ 2)) / (2 * (1 / (p 2 + p 3))) = p 2
    field_simp [hD.ne']; linear_combination -hq
  · change (1 + ((p 0 / (p 2 + p 3)) ^ 2 + (p 1 / (p 2 + p 3)) ^ 2 +
        (1 / (p 2 + p 3)) ^ 2)) / (2 * (1 / (p 2 + p 3))) = p 3
    field_simp [hD.ne']; linear_combination hq

/-- `hyperboloidToUpperHalfSpaceCoords` is a left inverse to `upperHalfSpaceToHyperboloidCoords`
when `q 2 ≠ 0`. -/
theorem hyperboloidToUpperHalfSpaceCoords_upperHalfSpaceToHyperboloidCoords
    {q : Fin 3 → ℝ} (hq : q 2 ≠ 0) :
    hyperboloidToUpperHalfSpaceCoords (upperHalfSpaceToHyperboloidCoords q) = q := by
  rw [hyperboloidToUpperHalfSpaceCoords_def, upperHalfSpaceToHyperboloidCoords_def, funext_iff]
  intro i; fin_cases i
  · change (q 0 / q 2) / (((1 - (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2)) +
        ((1 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2))) = q 0
    field_simp [hq]; ring
  · change (q 1 / q 2) / (((1 - (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2)) +
        ((1 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2))) = q 1
    field_simp [hq]; ring
  · change 1 / (((1 - (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2)) +
        ((1 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) / (2 * q 2))) = q 2
    field_simp [hq]; ring

private noncomputable def upperHalfSpaceOpensToUpperHalfSpace :
    TauCeti.upperHalfSpaceOpens (EuclideanSpace ℝ (Fin 2)) →
      TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) :=
  fun u ↦ TauCeti.UpperHalfSpace.mk u.1 (TauCeti.mem_upperHalfSpaceOpens.mp u.2)

private lemma continuous_upperHalfSpaceOpensToUpperHalfSpace :
    Continuous upperHalfSpaceOpensToUpperHalfSpace := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let P := WithLp 2 (E₂ × ℝ)
  have hcomp : TauCeti.UpperHalfSpace.coe ∘ upperHalfSpaceOpensToUpperHalfSpace =
      (Subtype.val : TauCeti.upperHalfSpaceOpens E₂ → P) := by
    funext u; exact TauCeti.UpperHalfSpace.coe_mk u.1 (TauCeti.mem_upperHalfSpaceOpens.mp u.2)
  have hcd : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, P) ω
      (TauCeti.UpperHalfSpace.coe ∘ upperHalfSpaceOpensToUpperHalfSpace) := by
    rw [hcomp]; exact contMDiff_subtype_val (U := TauCeti.upperHalfSpaceOpens E₂)
  exact (TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.mp hcd).continuous

/-- Canonical homeomorphism `Φ` identifying `spaceFormQuadric 3 (-1)` with
`TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] noncomputable def hyperboloidToUpperHalfSpaceHomeomorph :
    spaceFormQuadric 3 (-1) ≃ₜ TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) where
  toFun p :=
    let q := hyperboloidToUpperHalfSpaceCoords p.1
    TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (WithLp.toLp 2 ![q 0, q 1], q 2)) (by
      simpa [q, hyperboloidToUpperHalfSpaceCoords_def] using pos_add_coords_of_mem_hypQuadric p.2)
  invFun y :=
    let u := (y : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
    let q : Fin 3 → ℝ := ![u.fst 0, u.fst 1, u.snd]
    ⟨upperHalfSpaceToHyperboloidCoords q,
      upperHalfSpaceToHyperboloidCoords_mem_hypQuadric (by
        change 0 < (y : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).snd
        rw [TauCeti.UpperHalfSpace.snd_coe]; exact TauCeti.UpperHalfSpace.height_pos y)⟩
  left_inv p := by
    refine Subtype.ext ?_; dsimp only; rw [TauCeti.UpperHalfSpace.coe_mk]
    have hq : ![hyperboloidToUpperHalfSpaceCoords p.1 0,
        hyperboloidToUpperHalfSpaceCoords p.1 1,
        hyperboloidToUpperHalfSpaceCoords p.1 2] = hyperboloidToUpperHalfSpaceCoords p.1 := by
      ext i; fin_cases i <;> rfl
    change upperHalfSpaceToHyperboloidCoords
      ![hyperboloidToUpperHalfSpaceCoords p.1 0, hyperboloidToUpperHalfSpaceCoords p.1 1,
        hyperboloidToUpperHalfSpaceCoords p.1 2] = p.1
    rw [hq]; exact upperHalfSpaceToHyperboloidCoords_hyperboloidToUpperHalfSpaceCoords p.2
  right_inv y := by
    let u := (y : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
    let q : Fin 3 → ℝ := ![u.fst 0, u.fst 1, u.snd]
    have hne : q 2 ≠ 0 := by
      change u.snd ≠ 0; dsimp only [u]; rw [TauCeti.UpperHalfSpace.snd_coe]
      exact (TauCeti.UpperHalfSpace.height_pos y).ne'
    have hinv := hyperboloidToUpperHalfSpaceCoords_upperHalfSpaceToHyperboloidCoords hne
    apply TauCeti.UpperHalfSpace.ext_fst_height
    · rw [TauCeti.UpperHalfSpace.coe_mk]
      change WithLp.toLp 2 ![hyperboloidToUpperHalfSpaceCoords
        (upperHalfSpaceToHyperboloidCoords q) 0,
        hyperboloidToUpperHalfSpaceCoords (upperHalfSpaceToHyperboloidCoords q) 1] = u.fst
      rw [hinv]; ext i; fin_cases i <;> rfl
    · rw [TauCeti.UpperHalfSpace.height_mk]
      change hyperboloidToUpperHalfSpaceCoords (upperHalfSpaceToHyperboloidCoords q) 2 =
        TauCeti.UpperHalfSpace.height y
      rw [hinv]; exact TauCeti.UpperHalfSpace.snd_coe y
  continuous_toFun := by
    let f : spaceFormQuadric 3 (-1) → TauCeti.upperHalfSpaceOpens (EuclideanSpace ℝ (Fin 2)) :=
      fun p ↦
        let q := hyperboloidToUpperHalfSpaceCoords p.1
        ⟨WithLp.toLp 2 (WithLp.toLp 2 ![q 0, q 1], q 2), by
          rw [TauCeti.mem_upperHalfSpaceOpens]
          simpa [q, hyperboloidToUpperHalfSpaceCoords_def] using
            pos_add_coords_of_mem_hypQuadric p.2⟩
    have hf_cont : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      have hD : ∀ p : spaceFormQuadric 3 (-1), p.1 2 + p.1 3 ≠ 0 := fun p ↦
        (pos_add_coords_of_mem_hypQuadric p.2).ne'
      have hp0 := (continuous_apply 0).comp (continuous_subtype_val (p := fun x ↦
        x ∈ spaceFormQuadric 3 (-1)))
      have hp1 := (continuous_apply 1).comp (continuous_subtype_val (p := fun x ↦
        x ∈ spaceFormQuadric 3 (-1)))
      have hp23 : Continuous (fun p : spaceFormQuadric 3 (-1) ↦ p.1 2 + p.1 3) :=
        ((continuous_apply 2).comp continuous_subtype_val).add
          ((continuous_apply 3).comp continuous_subtype_val)
      have hpair : Continuous (fun p : spaceFormQuadric 3 (-1) ↦
          ![hyperboloidToUpperHalfSpaceCoords p.1 0,
            hyperboloidToUpperHalfSpaceCoords p.1 1]) :=
        continuous_pi fun i ↦ by fin_cases i <;> [exact hp0.div hp23 hD; exact hp1.div hp23 hD]
      have hfst := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hpair
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 2)) ℝ).symm.continuous.comp
        (hfst.prodMk (continuous_const.div hp23 hD))
    exact continuous_upperHalfSpaceOpensToUpperHalfSpace.comp hf_cont
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hcoe : Continuous (TauCeti.UpperHalfSpace.coe :
        TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) →
          WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
      TauCeti.UpperHalfSpace.contMDiff_coe.continuous
    have hfst := (WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin 2)) ℝ).comp hcoe
    have hsnd := (WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin 2)) ℝ).comp hcoe
    have hx0 := (continuous_apply 0).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous.comp hfst)
    have hx1 := (continuous_apply 1).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous.comp hfst)
    have hne : ∀ y : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)),
        (y : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).snd ≠ 0 := fun y ↦ by
      rw [TauCeti.UpperHalfSpace.snd_coe]; exact (TauCeti.UpperHalfSpace.height_pos y).ne'
    have hne2 : ∀ y : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)),
        2 * (y : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).snd ≠ 0 :=
      fun y ↦ mul_ne_zero two_ne_zero (hne y)
    have hr2 := ((hx0.pow 2).add (hx1.pow 2)).add (hsnd.pow 2)
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact hx0.div hsnd hne
    · exact hx1.div hsnd hne
    · exact (continuous_const.sub hr2).div (continuous_const.mul hsnd) hne2
    · exact (continuous_const.add hr2).div (continuous_const.mul hsnd) hne2

private lemma hyperboloidToUpperHalfSpaceHomeomorph_mk_eq
    {p : Fin 4 → ℝ} (hp : p ∈ spaceFormQuadric 3 (-1)) :
    hyperboloidToUpperHalfSpaceHomeomorph ⟨p, hp⟩ =
      TauCeti.UpperHalfSpace.mk
        (WithLp.toLp 2 (WithLp.toLp 2 ![p 0 / (p 2 + p 3), p 1 / (p 2 + p 3)], 1 / (p 2 + p 3)))
        (by simpa [hyperboloidToUpperHalfSpaceCoords_def] using
          pos_add_coords_of_mem_hypQuadric hp) := rfl

/-- Explicit formula for `hyperboloidToUpperHalfSpaceHomeomorph` on `⟨p, hp⟩`. -/
theorem hyperboloidToUpperHalfSpaceHomeomorph_apply
    {p : Fin 4 → ℝ} (hp : p ∈ spaceFormQuadric 3 (-1)) :
    (hyperboloidToUpperHalfSpaceHomeomorph ⟨p, hp⟩ :
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      WithLp.toLp 2 (WithLp.toLp 2 ![p 0 / (p 2 + p 3), p 1 / (p 2 + p 3)], 1 / (p 2 + p 3)) := by
  rw [hyperboloidToUpperHalfSpaceHomeomorph_mk_eq, TauCeti.UpperHalfSpace.coe_mk]

/-- Height of `hyperboloidToUpperHalfSpaceHomeomorph ⟨p, hp⟩` equals `1 / (p 2 + p 3)`. -/
theorem height_hyperboloidToUpperHalfSpaceHomeomorph
    {p : Fin 4 → ℝ} (hp : p ∈ spaceFormQuadric 3 (-1)) :
    TauCeti.UpperHalfSpace.height (hyperboloidToUpperHalfSpaceHomeomorph ⟨p, hp⟩) =
      1 / (p 2 + p 3) := by
  rw [hyperboloidToUpperHalfSpaceHomeomorph_mk_eq, TauCeti.UpperHalfSpace.height_mk,
    WithLp.toLp_snd]

/-- The coordinate map `Φ = hyperboloidToUpperHalfSpaceCoords` is a Riemannian isometry on
tangent spaces of `spaceFormQuadric 3 (-1)` into the upper half-space metric
`(dx² + dy² + dz²) / z²`. -/
theorem hyperboloidToUpperHalfSpace_isometry_tangent {p v w : Fin 4 → ℝ}
    (hp : p ∈ spaceFormQuadric 3 (-1)) (hv : IsTangentAt (-1) p v) (hw : IsTangentAt (-1) p w) :
    let L := fderiv ℝ hyperboloidToUpperHalfSpaceCoords p
    (L v 0 * L w 0 + L v 1 * L w 1 + L v 2 * L w 2) /
        (hyperboloidToUpperHalfSpaceCoords p 2) ^ 2 =
      spaceFormInner (-1) v w := by
  intro L
  have hD_pos : 0 < p 2 + p 3 := pos_add_coords_of_mem_hypQuadric hp
  have hD : p 2 + p 3 ≠ 0 := hD_pos.ne'
  let D := p 2 + p 3
  let pr := fun i : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have hproj23 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2 + x 3) (pr 2 + pr 3) p :=
    (pr 2 + pr 3).hasFDerivAt
  have hinv : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x 2 + x 3)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(D ^ 2)⁻¹)).comp (pr 2 + pr 3)) p :=
    (hasFDerivAt_inv hD).comp p hproj23
  let d₀ : (Fin 4 → ℝ) →L[ℝ] ℝ := (1 / D ^ 2) • (D • pr 0 - p 0 • (pr 2 + pr 3))
  let d₁ : (Fin 4 → ℝ) →L[ℝ] ℝ := (1 / D ^ 2) • (D • pr 1 - p 1 • (pr 2 + pr 3))
  let d₂ : (Fin 4 → ℝ) →L[ℝ] ℝ := (-(1 / D ^ 2)) • (pr 2 + pr 3)
  have hd₀ : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0 / (x 2 + x 3)) d₀ p := by
    have hfun : (fun x : Fin 4 → ℝ ↦ x 0 / (x 2 + x 3)) = fun x ↦ x 0 * (x 2 + x 3)⁻¹ := by
      funext x; exact div_eq_mul_inv _ _
    rw [hfun]
    refine ((pr 0).hasFDerivAt.mul hinv).congr_fderiv ?_
    ext u
    simp only [d₀, pr, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    dsimp only [D]; field_simp [hD]; ring
  have hd₁ : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1 / (x 2 + x 3)) d₁ p := by
    have hfun : (fun x : Fin 4 → ℝ ↦ x 1 / (x 2 + x 3)) = fun x ↦ x 1 * (x 2 + x 3)⁻¹ := by
      funext x; exact div_eq_mul_inv _ _
    rw [hfun]
    refine ((pr 1).hasFDerivAt.mul hinv).congr_fderiv ?_
    ext u
    simp only [d₁, pr, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    dsimp only [D]; field_simp [hD]; ring
  have hd₂ : HasFDerivAt (fun x : Fin 4 → ℝ ↦ 1 / (x 2 + x 3)) d₂ p := by
    have hfun : (fun x : Fin 4 → ℝ ↦ 1 / (x 2 + x 3)) = fun x ↦ (x 2 + x 3)⁻¹ := by
      funext x; exact one_div _
    rw [hfun]
    refine hinv.congr_fderiv ?_
    ext u
    simp only [d₂, pr, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  let L₀ : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![d₀, d₁, d₂]
  have hF : HasFDerivAt hyperboloidToUpperHalfSpaceCoords L₀ p := by
    rw [hasFDerivAt_pi']; intro i; fin_cases i
    · simpa [L₀, hyperboloidToUpperHalfSpaceCoords_def] using hd₀
    · simpa [L₀, hyperboloidToUpperHalfSpaceCoords_def] using hd₁
    · simpa [L₀, hyperboloidToUpperHalfSpaceCoords_def] using hd₂
  have hL₀ : ∀ u : Fin 4 → ℝ,
      L u 0 = (u 0 * D - p 0 * (u 2 + u 3)) / D ^ 2 ∧
      L u 1 = (u 1 * D - p 1 * (u 2 + u 3)) / D ^ 2 ∧
      L u 2 = -(u 2 + u 3) / D ^ 2 := fun u ↦ by
    dsimp only [L]; rw [hF.fderiv]
    refine ⟨?_, ?_, ?_⟩
    · simp only [L₀, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, d₀, pr, smul_apply,
        sub_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
    · simp only [L₀, ContinuousLinearMap.pi_apply, Matrix.cons_val_one, Matrix.cons_val, d₁, pr,
        smul_apply, sub_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
    · simp only [L₀, ContinuousLinearMap.pi_apply, Matrix.cons_val, d₂, pr, smul_apply,
        add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  obtain ⟨hv0, hv1, hv2⟩ := hL₀ v
  obtain ⟨hw0, hw1, hw2⟩ := hL₀ w
  have hp_quad : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 3 ^ 2 = -1 := by
    have h := hp.1; rw [spaceFormInner_three_apply] at h; linarith
  have hpv : p 0 * v 0 + p 1 * v 1 + p 2 * v 2 - p 3 * v 3 = 0 := by
    rw [isTangentAt_iff, spaceFormInner_three_apply] at hv; linarith
  have hpw : p 0 * w 0 + p 1 * w 1 + p 2 * w 2 - p 3 * w 3 = 0 := by
    rw [isTangentAt_iff, spaceFormInner_three_apply] at hw; linarith
  rw [hv0, hv1, hv2, hw0, hw1, hw2, hyperboloidToUpperHalfSpaceCoords_def]
  simp only [Matrix.cons_val]; rw [spaceFormInner_three_apply]
  change ((v 0 * D - p 0 * (v 2 + v 3)) / D ^ 2 * ((w 0 * D - p 0 * (w 2 + w 3)) / D ^ 2) +
      (v 1 * D - p 1 * (v 2 + v 3)) / D ^ 2 * ((w 1 * D - p 1 * (w 2 + w 3)) / D ^ 2) +
      -(v 2 + v 3) / D ^ 2 * (-(w 2 + w 3) / D ^ 2)) / (1 / D) ^ 2 =
    v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + -1 * v 3 * w 3
  dsimp only [D]; field_simp [hD]
  linear_combination ((v 2 + v 3) * (w 2 + w 3)) * hp_quad -
    ((w 2 + w 3) * (p 2 + p 3)) * hpv - ((v 2 + v 3) * (p 2 + p 3)) * hpw

/-- A point `p ∈ spaceFormQuadric 3 (-1)` lies on the horosphere
`hypUmbilicalSurface ![0, 0, 1, -1] 1` iff its height in the upper half-space model equals `1`. -/
theorem mem_horosphere_iff_upperHalfSpace_height_eq_one {p : Fin 4 → ℝ}
    (hp : p ∈ spaceFormQuadric 3 (-1)) :
    p ∈ hypUmbilicalSurface ![0, 0, 1, -1] 1 ↔
      TauCeti.UpperHalfSpace.height (hyperboloidToUpperHalfSpaceHomeomorph ⟨p, hp⟩) = 1 := by
  have hD : 0 < p 2 + p 3 := pos_add_coords_of_mem_hypQuadric hp
  rw [height_hyperboloidToUpperHalfSpaceHomeomorph hp, mem_hypUmbilicalSurface_iff,
    spaceFormInner_three_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨_, h⟩
    have hsum : p 2 + p 3 = 1 := by linarith
    rw [hsum, div_one]
  · intro h; refine ⟨hp, ?_⟩
    have hsum : p 2 + p 3 = 1 := by
      have h1 : 1 / (p 2 + p 3) = 1 := h; field_simp [hD.ne'] at h1; linarith
    linarith

/-- Coordinate-level characterization of the horosphere `hypUmbilicalSurface ![0, 0, 1, -1] 1`:
`p` lies on it iff `hyperboloidToUpperHalfSpaceCoords p 2 = 1`. -/
theorem mem_horosphere_iff_upperHalfSpace_coord_eq_one {p : Fin 4 → ℝ}
    (hp : p ∈ spaceFormQuadric 3 (-1)) :
    p ∈ hypUmbilicalSurface ![0, 0, 1, -1] 1 ↔
      hyperboloidToUpperHalfSpaceCoords p 2 = 1 := by
  rw [mem_horosphere_iff_upperHalfSpace_height_eq_one hp,
    height_hyperboloidToUpperHalfSpaceHomeomorph hp, hyperboloidToUpperHalfSpaceCoords_def]
  rfl

end UpperHalfSpaceIsometry

/-! ### 4. Explicit Constant-Torsion Curves in a Horosphere of `ℍ³` -/

section HorosphereConstantTorsion

/-- Parametrization `\eqref{c1}` of a curve lying on the horosphere
`hypUmbilicalSurface ![0, 0, 1, -1] 1` in `ℍ³` from planar coordinates `x₁, x₂ : ℝ → ℝ`. -/
@[expose] noncomputable def horosphereCurve (x₁ x₂ : ℝ → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ![x₁ s, x₂ s, -(x₁ s ^ 2 + x₂ s ^ 2) / 2, 1 + (x₁ s ^ 2 + x₂ s ^ 2) / 2]

/-- Definitional unfolding of `horosphereCurve`. -/
theorem horosphereCurve_def (x₁ x₂ : ℝ → ℝ) (s : ℝ) :
    horosphereCurve x₁ x₂ s =
      ![x₁ s, x₂ s, -(x₁ s ^ 2 + x₂ s ^ 2) / 2, 1 + (x₁ s ^ 2 + x₂ s ^ 2) / 2] := rfl

/-- Every point on `horosphereCurve x₁ x₂` lies on the horosphere
`hypUmbilicalSurface ![0, 0, 1, -1] 1`. -/
theorem horosphereCurve_mem_umbilical (x₁ x₂ : ℝ → ℝ) (s : ℝ) :
    horosphereCurve x₁ x₂ s ∈ hypUmbilicalSurface ![0, 0, 1, -1] 1 := by
  rw [mem_hypUmbilicalSurface_iff, mem_spaceFormQuadric_iff, spaceFormInner_three_apply,
    spaceFormInner_three_apply, horosphereCurve_def]
  refine ⟨⟨?_, fun _ ↦ ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · change 0 < 1 + (x₁ s ^ 2 + x₂ s ^ 2) / 2; positivity
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Quadratic horosphere relation `x₁(s)^2 + x₂(s)^2 + 2 x₃(s) = 0`. -/
theorem horosphereCurve_quadric_relation (x₁ x₂ : ℝ → ℝ) (s : ℝ) :
    x₁ s ^ 2 + x₂ s ^ 2 + 2 * horosphereCurve x₁ x₂ s 2 = 0 := by
  rw [horosphereCurve_def]; simp only [Matrix.cons_val]; ring

private noncomputable def horoAngleTan (x₁ x₂ θ : ℝ → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  let c := Real.cos (θ s); let sn := Real.sin (θ s); let d := x₁ s * c + x₂ s * sn
  ![c, sn, -d, d]

private noncomputable def horoAngleE2 (x₁ x₂ θ : ℝ → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  let c := Real.cos (θ s); let sn := Real.sin (θ s); let e := x₁ s * sn - x₂ s * c
  ![-sn, c, e, -e]

private noncomputable def horoAngleXi (x₁ x₂ : ℝ → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  let r := (x₁ s ^ 2 + x₂ s ^ 2) / 2; ![-x₁ s, -x₂ s, -1 + r, -r]

private lemma hasDerivAt_horosphereCurve_of_angle {x₁ x₂ θ : ℝ → ℝ} {s : ℝ}
    (hx₁ : HasDerivAt x₁ (Real.cos (θ s)) s) (hx₂ : HasDerivAt x₂ (Real.sin (θ s)) s) :
    HasDerivAt (horosphereCurve x₁ x₂) (horoAngleTan x₁ x₂ θ s) s := by
  have hr2 : HasDerivAt (fun u ↦ x₁ u ^ 2 + x₂ u ^ 2)
      (2 * (x₁ s * Real.cos (θ s) + x₂ s * Real.sin (θ s))) s :=
    ((hx₁.pow 2).add (hx₂.pow 2)).congr_deriv (by ring)
  have hx3 : HasDerivAt (fun u ↦ -(x₁ u ^ 2 + x₂ u ^ 2) / 2)
      (-(x₁ s * Real.cos (θ s) + x₂ s * Real.sin (θ s))) s :=
    (hr2.neg.div_const 2).congr_deriv (by ring)
  have hx4 : HasDerivAt (fun u ↦ 1 + (x₁ u ^ 2 + x₂ u ^ 2) / 2)
      (x₁ s * Real.cos (θ s) + x₂ s * Real.sin (θ s)) s :=
    ((hasDerivAt_const s (1 : ℝ)).add (hr2.div_const 2)).congr_deriv (by ring)
  change HasDerivAt (horosphereCurve x₁ x₂) (horoAngleTan x₁ x₂ θ s) s
  exact hasDerivAt_vec4 hx₁ hx₂ hx3 hx4

/-- If `x₁' = cos (θ s)` and `x₂' = sin (θ s)`, then `horosphereCurve x₁ x₂` is
unit-speed at `s`. -/
theorem horosphereCurve_unitSpeed_of_angle {x₁ x₂ θ : ℝ → ℝ} {s : ℝ}
    (hx₁ : HasDerivAt x₁ (Real.cos (θ s)) s) (hx₂ : HasDerivAt x₂ (Real.sin (θ s)) s) :
    spaceFormInner (-1) (deriv (horosphereCurve x₁ x₂) s)
      (deriv (horosphereCurve x₁ x₂) s) = 1 := by
  rw [(hasDerivAt_horosphereCurve_of_angle hx₁ hx₂).deriv, spaceFormInner_three_apply]
  simp only [horoAngleTan, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination Real.cos_sq_add_sin_sq (θ s)

private lemma hasDerivAt_horoAngleTan_of_angle {x₁ x₂ θ : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hs : s ∈ I) (hθ : DifferentiableAt ℝ θ s)
    (hx₁ : ∀ u ∈ I, HasDerivAt x₁ (Real.cos (θ u)) u)
    (hx₂ : ∀ u ∈ I, HasDerivAt x₂ (Real.sin (θ u)) u) :
    HasDerivAt (horoAngleTan x₁ x₂ θ)
      (deriv θ s • horoAngleE2 x₁ x₂ θ s + horoAngleXi x₁ x₂ s + horosphereCurve x₁ x₂ s) s := by
  have hc : HasDerivAt (fun u ↦ Real.cos (θ u)) (-deriv θ s * Real.sin (θ s)) s :=
    hθ.hasDerivAt.cos.congr_deriv (by ring)
  have hsn : HasDerivAt (fun u ↦ Real.sin (θ u)) (deriv θ s * Real.cos (θ s)) s :=
    hθ.hasDerivAt.sin.congr_deriv (by ring)
  have hd : HasDerivAt (fun u ↦ x₁ u * Real.cos (θ u) + x₂ u * Real.sin (θ u))
      (1 + deriv θ s * (x₂ s * Real.cos (θ s) - x₁ s * Real.sin (θ s))) s := by
    refine (((hx₁ s hs).mul hc).add ((hx₂ s hs).mul hsn)).congr_deriv ?_
    linear_combination Real.cos_sq_add_sin_sq (θ s)
  refine (hasDerivAt_vec4 hc hsn hd.neg hd).congr_deriv ?_
  ext i; fin_cases i <;> simp [horoAngleE2, horoAngleXi, horosphereCurve_def] <;> ring

private lemma horosphereCurve_covAccel_of_angle {x₁ x₂ θ : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hθ : DifferentiableAt ℝ θ s)
    (hx₁ : ∀ u ∈ I, HasDerivAt x₁ (Real.cos (θ u)) u)
    (hx₂ : ∀ u ∈ I, HasDerivAt x₂ (Real.sin (θ u)) u) :
    curveCovAccel (-1) (horosphereCurve x₁ x₂) s =
      deriv θ s • horoAngleE2 x₁ x₂ θ s + horoAngleXi x₁ x₂ s := by
  let α := horosphereCurve x₁ x₂
  have hα_has : ∀ u ∈ I, HasDerivAt α (deriv α u) u := fun u hu ↦
    (hasDerivAt_horosphereCurve_of_angle (hx₁ u hu) (hx₂ u hu)).differentiableAt.hasDerivAt
  have htan : ∀ᶠ u in nhds s, IsTangentAt (-1) (α u) (deriv α u) :=
    Filter.eventually_of_mem (hI.mem_nhds hs) fun u hu ↦
      isTangentAt_deriv_of_mem_spaceFormQuadric
        (Filter.Eventually.of_forall fun v ↦ (horosphereCurve_mem_umbilical x₁ x₂ v).1)
        (hα_has u hu)
  have hev : deriv α =ᶠ[nhds s] horoAngleTan x₁ x₂ θ :=
    Filter.eventually_of_mem (hI.mem_nhds hs) fun u hu ↦
      (hasDerivAt_horosphereCurve_of_angle (hx₁ u hu) (hx₂ u hu)).deriv
  have hd2 := (hasDerivAt_horoAngleTan_of_angle hs hθ hx₁ hx₂).congr_of_eventuallyEq hev
  rw [curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed (hα_has s hs)
    hd2.differentiableAt.hasDerivAt htan (horosphereCurve_unitSpeed_of_angle (hx₁ s hs) (hx₂ s hs)),
    hd2.deriv]
  dsimp only [α]; simp only [neg_one_smul]; abel

private lemma horoAngleFrame_inner (x₁ x₂ θ : ℝ → ℝ) (s : ℝ) :
    spaceFormInner (-1) (horoAngleE2 x₁ x₂ θ s) (horoAngleE2 x₁ x₂ θ s) = 1 ∧
    spaceFormInner (-1) (horoAngleXi x₁ x₂ s) (horoAngleXi x₁ x₂ s) = 1 ∧
    spaceFormInner (-1) (horoAngleE2 x₁ x₂ θ s) (horoAngleXi x₁ x₂ s) = 0 ∧
    spaceFormInner (-1) (horoAngleTan x₁ x₂ θ s) (horoAngleE2 x₁ x₂ θ s) = 0 ∧
    spaceFormInner (-1) (horoAngleTan x₁ x₂ θ s) (horoAngleXi x₁ x₂ s) = 0 := by
  have hcs := Real.cos_sq_add_sin_sq (θ s)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [spaceFormInner_three_apply]
    simp only [horoAngleE2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hcs
  · rw [spaceFormInner_three_apply]
    simp only [horoAngleXi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · rw [spaceFormInner_three_apply]
    simp only [horoAngleE2, horoAngleXi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [spaceFormInner_three_apply]
    simp only [horoAngleTan, horoAngleE2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  · rw [spaceFormInner_three_apply]
    simp only [horoAngleTan, horoAngleXi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring

/-- Curvature formula `\eqref{kh}` for a horosphere curve parametrized by angle function `θ`:
`κ(s) = √(1 + θ'(s)^2)`. -/
theorem horosphereCurve_curvature_of_angle {x₁ x₂ θ : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hθ : DifferentiableAt ℝ θ s)
    (hx₁ : ∀ u ∈ I, HasDerivAt x₁ (Real.cos (θ u)) u)
    (hx₂ : ∀ u ∈ I, HasDerivAt x₂ (Real.sin (θ u)) u) :
    spaceFormCurvature (-1) (horosphereCurve x₁ x₂) s = Real.sqrt (1 + deriv θ s ^ 2) := by
  obtain ⟨hEE, hXX, hEX, _, _⟩ := horoAngleFrame_inner x₁ x₂ θ s
  have hXE : spaceFormInner (-1) (horoAngleXi x₁ x₂ s) (horoAngleE2 x₁ x₂ θ s) = 0 := by
    rw [spaceFormInner_comm]; exact hEX
  rw [spaceFormCurvature_def, horosphereCurve_covAccel_of_angle hI hs hθ hx₁ hx₂]
  simp only [spaceFormInner_add_left, spaceFormInner_add_right, spaceFormInner_smul_left,
    spaceFormInner_smul_right, hEE, hXX, hEX, hXE]
  congr 1; ring

/-- Any `C^3` angle function `θ` on an open connected interval `I` with `x₁' = cos θ` and
`x₂' = sin θ` yields a `C^4` Frenet curve `horosphereCurve x₁ x₂` in `ℍ³`. -/
theorem isFrenetCurveOn_horosphereCurve_of_angle {x₁ x₂ θ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIconn : IsConnected I) (hθ : ContDiffOn ℝ 3 θ I)
    (hx₁ : ∀ u ∈ I, HasDerivAt x₁ (Real.cos (θ u)) u)
    (hx₂ : ∀ u ∈ I, HasDerivAt x₂ (Real.sin (θ u)) u) :
    IsFrenetCurveOn (-1) (horosphereCurve x₁ x₂) I := by
  have hx₁_diff : DifferentiableOn ℝ x₁ I := fun u hu ↦
    (hx₁ u hu).differentiableAt.differentiableWithinAt
  have hx₂_diff : DifferentiableOn ℝ x₂ I := fun u hu ↦
    (hx₂ u hu).differentiableAt.differentiableWithinAt
  have hx₁_cd : ContDiffOn ℝ 4 x₁ I := (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
    ⟨hx₁_diff, by simp, hθ.cos.congr fun u hu ↦ (hx₁ u hu).deriv⟩
  have hx₂_cd : ContDiffOn ℝ 4 x₂ I := (contDiffOn_succ_iff_deriv_of_isOpen hI).mpr
    ⟨hx₂_diff, by simp, hθ.sin.congr fun u hu ↦ (hx₂ u hu).deriv⟩
  have hcd : ContDiffOn ℝ 4 (horosphereCurve x₁ x₂) I := by
    have hr2 := (hx₁_cd.pow 2).add (hx₂_cd.pow 2)
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i <;> [exact hx₁_cd; exact hx₂_cd; exact hr2.neg.div_const 2;
      exact contDiffOn_const.add (hr2.div_const 2)]
  refine ⟨hI, hIconn, hcd, fun s _ ↦ (horosphereCurve_mem_umbilical x₁ x₂ s).1,
    fun s hs ↦ horosphereCurve_unitSpeed_of_angle (hx₁ s hs) (hx₂ s hs), fun s hs ↦ ?_⟩
  rw [horosphereCurve_curvature_of_angle hI hs
    ((hθ.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hs)) hx₁ hx₂]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma signedCross4_horo_E2 (x₁ x₂ θ : ℝ → ℝ) (s : ℝ) :
    PseudoEuclidean.signedCross4 (spaceFormSign 3 (-1))
        (horosphereCurve x₁ x₂ s) (horoAngleTan x₁ x₂ θ s) (horoAngleE2 x₁ x₂ θ s) =
      -(horoAngleXi x₁ x₂ s) := by
  have hcs := Real.cos_sq_add_sin_sq (θ s)
  ext k; fin_cases k
  · change PseudoEuclidean.signedCross4 _ _ _ _ 0 = -(horoAngleXi x₁ x₂ s 0)
    rw [spaceFormSign_three_eq, PseudoEuclidean.signedCross4_apply_zero, horosphereCurve_def]
    dsimp only [horoAngleTan, horoAngleE2, horoAngleXi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination x₁ s * hcs
  · change PseudoEuclidean.signedCross4 _ _ _ _ 1 = -(horoAngleXi x₁ x₂ s 1)
    rw [spaceFormSign_three_eq, PseudoEuclidean.signedCross4_apply_one, horosphereCurve_def]
    dsimp only [horoAngleTan, horoAngleE2, horoAngleXi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination x₂ s * hcs
  · change PseudoEuclidean.signedCross4 _ _ _ _ 2 = -(horoAngleXi x₁ x₂ s 2)
    rw [spaceFormSign_three_eq, PseudoEuclidean.signedCross4_apply_two, horosphereCurve_def]
    dsimp only [horoAngleTan, horoAngleE2, horoAngleXi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (1 - (x₁ s ^ 2 + x₂ s ^ 2) / 2) * hcs
  · change PseudoEuclidean.signedCross4 _ _ _ _ 3 = -(horoAngleXi x₁ x₂ s 3)
    rw [spaceFormSign_three_eq, PseudoEuclidean.signedCross4_apply_three, horosphereCurve_def]
    dsimp only [horoAngleTan, horoAngleE2, horoAngleXi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination ((x₁ s ^ 2 + x₂ s ^ 2) / 2) * hcs

private lemma signedCross4_horo_Xi (x₁ x₂ θ : ℝ → ℝ) (s : ℝ) :
    PseudoEuclidean.signedCross4 (spaceFormSign 3 (-1))
        (horosphereCurve x₁ x₂ s) (horoAngleTan x₁ x₂ θ s) (horoAngleXi x₁ x₂ s) =
      horoAngleE2 x₁ x₂ θ s := by
  ext k; fin_cases k
  · change PseudoEuclidean.signedCross4 _ _ _ _ 0 = horoAngleE2 x₁ x₂ θ s 0
    rw [spaceFormSign_three_eq, PseudoEuclidean.signedCross4_apply_zero, horosphereCurve_def]
    dsimp only [horoAngleTan, horoAngleE2, horoAngleXi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · change PseudoEuclidean.signedCross4 _ _ _ _ 1 = horoAngleE2 x₁ x₂ θ s 1
    rw [spaceFormSign_three_eq, PseudoEuclidean.signedCross4_apply_one, horosphereCurve_def]
    dsimp only [horoAngleTan, horoAngleE2, horoAngleXi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · change PseudoEuclidean.signedCross4 _ _ _ _ 2 = horoAngleE2 x₁ x₂ θ s 2
    rw [spaceFormSign_three_eq, PseudoEuclidean.signedCross4_apply_two, horosphereCurve_def]
    dsimp only [horoAngleTan, horoAngleE2, horoAngleXi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · change PseudoEuclidean.signedCross4 _ _ _ _ 3 = horoAngleE2 x₁ x₂ θ s 3
    rw [spaceFormSign_three_eq, PseudoEuclidean.signedCross4_apply_three, horosphereCurve_def]
    dsimp only [horoAngleTan, horoAngleE2, horoAngleXi]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma hasDerivAt_horoAngleE2_of_angle {x₁ x₂ θ : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hs : s ∈ I) (hθ : DifferentiableAt ℝ θ s)
    (hx₁ : ∀ u ∈ I, HasDerivAt x₁ (Real.cos (θ u)) u)
    (hx₂ : ∀ u ∈ I, HasDerivAt x₂ (Real.sin (θ u)) u) :
    HasDerivAt (horoAngleE2 x₁ x₂ θ) (-(deriv θ s) • horoAngleTan x₁ x₂ θ s) s := by
  have hc : HasDerivAt (fun u ↦ Real.cos (θ u)) (-deriv θ s * Real.sin (θ s)) s :=
    hθ.hasDerivAt.cos.congr_deriv (by ring)
  have hsn : HasDerivAt (fun u ↦ Real.sin (θ u)) (deriv θ s * Real.cos (θ s)) s :=
    hθ.hasDerivAt.sin.congr_deriv (by ring)
  have he : HasDerivAt (fun u ↦ x₁ u * Real.sin (θ u) - x₂ u * Real.cos (θ u))
      (deriv θ s * (x₁ s * Real.cos (θ s) + x₂ s * Real.sin (θ s))) s :=
    (((hx₁ s hs).mul hsn).sub ((hx₂ s hs).mul hc)).congr_deriv (by ring)
  refine (hasDerivAt_vec4 hsn.neg hc he he.neg).congr_deriv ?_
  ext i
  fin_cases i
  · simp [horoAngleTan]
  · simp [horoAngleTan]
  · simp [horoAngleTan]; ring
  · simp [horoAngleTan]

private lemma hasDerivAt_horoAngleXi_of_angle {x₁ x₂ θ : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hs : s ∈ I)
    (hx₁ : ∀ u ∈ I, HasDerivAt x₁ (Real.cos (θ u)) u)
    (hx₂ : ∀ u ∈ I, HasDerivAt x₂ (Real.sin (θ u)) u) :
    HasDerivAt (horoAngleXi x₁ x₂) (-(horoAngleTan x₁ x₂ θ s)) s := by
  have hr : HasDerivAt (fun u ↦ (x₁ u ^ 2 + x₂ u ^ 2) / 2)
      (x₁ s * Real.cos (θ s) + x₂ s * Real.sin (θ s)) s :=
    ((((hx₁ s hs).pow 2).add ((hx₂ s hs).pow 2)).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u ↦ -1 + (x₁ u ^ 2 + x₂ u ^ 2) / 2)
      (x₁ s * Real.cos (θ s) + x₂ s * Real.sin (θ s)) s :=
    ((hasDerivAt_const s (-1 : ℝ)).add hr).congr_deriv (by ring)
  refine (hasDerivAt_vec4 (hx₁ s hs).neg (hx₂ s hs).neg h2 hr.neg).congr_deriv ?_
  ext i; fin_cases i <;> simp [horoAngleTan]

/-- Exact torsion formula for a horosphere curve parametrized by a `C^3` angle function `θ`:
`τ(s) = θ''(s) / (1 + θ'(s)^2)`. -/
theorem horosphereCurve_torsion_of_angle {x₁ x₂ θ : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hs : s ∈ I) (hθ : ContDiffOn ℝ 3 θ I)
    (hx₁ : ∀ u ∈ I, HasDerivAt x₁ (Real.cos (θ u)) u)
    (hx₂ : ∀ u ∈ I, HasDerivAt x₂ (Real.sin (θ u)) u) :
    spaceFormTorsion (-1) (horosphereCurve x₁ x₂) s =
      deriv (deriv θ) s / (1 + deriv θ s ^ 2) := by
  let α := horosphereCurve x₁ x₂
  let κ := spaceFormCurvature (-1) α
  let N := curvePrincipalNormal (-1) α
  have hθ1 : DifferentiableOn ℝ θ I := hθ.differentiableOn (by norm_num)
  have hdθ_diff : DifferentiableAt ℝ (deriv θ) s :=
    ((hθ.deriv_of_isOpen (m := 2) hI (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hI.mem_nhds hs)
  have hκ_eq : ∀ u ∈ I, κ u = Real.sqrt (1 + deriv θ u ^ 2) := fun u hu ↦
    horosphereCurve_curvature_of_angle hI hu (hθ1.differentiableAt (hI.mem_nhds hu)) hx₁ hx₂
  have hpos : 0 < 1 + deriv θ s ^ 2 := by positivity
  have hκ_diff : DifferentiableAt ℝ κ s := by
    have hrad : DifferentiableAt ℝ (fun u ↦ 1 + deriv θ u ^ 2) s :=
      (differentiableAt_const (1 : ℝ)).add (hdθ_diff.pow 2)
    exact (hrad.sqrt hpos.ne').congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hs) hκ_eq)
  have hκ_pos : 0 < κ s := by rw [hκ_eq s hs]; positivity
  obtain ⟨dinvκ, hdinvκ⟩ : ∃ d : ℝ, HasDerivAt (fun u ↦ (κ u)⁻¹) d s :=
    ⟨_, hκ_diff.hasDerivAt.inv hκ_pos.ne'⟩
  have hN_eq : ∀ u ∈ I,
      N u = (κ u)⁻¹ • (deriv θ u • horoAngleE2 x₁ x₂ θ u + horoAngleXi x₁ x₂ u) :=
    fun u hu ↦ by
      dsimp only [N, κ]
      rw [curvePrincipalNormal_def,
        horosphereCurve_covAccel_of_angle hI hu (hθ1.differentiableAt (hI.mem_nhds hu)) hx₁ hx₂]
  have hE2_has := hasDerivAt_horoAngleE2_of_angle hs (hθ1.differentiableAt (hI.mem_nhds hs)) hx₁ hx₂
  have hXi_has := hasDerivAt_horoAngleXi_of_angle hs hx₁ hx₂
  have hvec_has : HasDerivAt
      (fun u ↦ deriv θ u • horoAngleE2 x₁ x₂ θ u + horoAngleXi x₁ x₂ u)
      (deriv θ s • (-(deriv θ s) • horoAngleTan x₁ x₂ θ s) +
        deriv (deriv θ) s • horoAngleE2 x₁ x₂ θ s + -(horoAngleTan x₁ x₂ θ s)) s :=
    (hdθ_diff.hasDerivAt.smul hE2_has).add hXi_has
  have hN_has : HasDerivAt N
      ((κ s)⁻¹ • (deriv θ s • (-(deriv θ s) • horoAngleTan x₁ x₂ θ s) +
          deriv (deriv θ) s • horoAngleE2 x₁ x₂ θ s + -(horoAngleTan x₁ x₂ θ s)) +
        dinvκ • (deriv θ s • horoAngleE2 x₁ x₂ θ s + horoAngleXi x₁ x₂ s)) s :=
    (hdinvκ.smul hvec_has).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hs) hN_eq)
  have hB_eq : curveBinormal (-1) α s =
      (κ s)⁻¹ • (horoAngleE2 x₁ x₂ θ s - deriv θ s • horoAngleXi x₁ x₂ s) := by
    have hNs := hN_eq s hs; dsimp only [N, κ, α] at hNs ⊢
    rw [curveBinormal_def, curveTangent_def,
      (hasDerivAt_horosphereCurve_of_angle (hx₁ s hs) (hx₂ s hs)).deriv, hNs,
      PseudoEuclidean.signedCross4_smul_right, PseudoEuclidean.signedCross4_add_right,
      PseudoEuclidean.signedCross4_smul_right, signedCross4_horo_E2, signedCross4_horo_Xi]
    module
  obtain ⟨hEE, hXX, hEX, hTE, hTX⟩ := horoAngleFrame_inner x₁ x₂ θ s
  have hXE : spaceFormInner (-1) (horoAngleXi x₁ x₂ s) (horoAngleE2 x₁ x₂ θ s) = 0 := by
    rw [spaceFormInner_comm]; exact hEX
  have hE2B : spaceFormInner (-1) (horoAngleE2 x₁ x₂ θ s) (curveBinormal (-1) α s) = (κ s)⁻¹ := by
    rw [hB_eq, spaceFormInner_smul_right, spaceFormInner_sub_right, spaceFormInner_smul_right,
      hEE, hEX]; ring
  have hXiB : spaceFormInner (-1) (horoAngleXi x₁ x₂ s) (curveBinormal (-1) α s) =
      -(κ s)⁻¹ * deriv θ s := by
    rw [hB_eq, spaceFormInner_smul_right, spaceFormInner_sub_right, spaceFormInner_smul_right,
      hXE, hXX]; ring
  have hTB : spaceFormInner (-1) (horoAngleTan x₁ x₂ θ s) (curveBinormal (-1) α s) = 0 := by
    rw [hB_eq, spaceFormInner_smul_right, spaceFormInner_sub_right, spaceFormInner_smul_right,
      hTE, hTX]; ring
  rw [spaceFormTorsion_eq_inner_deriv (Or.inl rfl) α s, hN_has.deriv]
  simp only [spaceFormInner_add_left, spaceFormInner_smul_left, spaceFormInner_neg_left]
  rw [hE2B, hXiB, hTB, hκ_eq s hs]
  have hsq : (Real.sqrt (1 + deriv θ s ^ 2))⁻¹ ^ 2 = (1 + deriv θ s ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hpos.le]
  rw [div_eq_mul_inv, ← hsq]; ring

private noncomputable def hypConstTorsionAngle (τ u : ℝ) : ℝ :=
  -(1 / τ) * Real.log (Real.sin (τ * u))

private noncomputable def hypConstTorsionX1 (τ s : ℝ) : ℝ :=
  ∫ u in (Real.pi / (2 * τ))..s, Real.cos (hypConstTorsionAngle τ u)

private noncomputable def hypConstTorsionX2 (τ s : ℝ) : ℝ :=
  ∫ u in (Real.pi / (2 * τ))..s, Real.sin (hypConstTorsionAngle τ u)

/-- Explicit curve in the horosphere `hypUmbilicalSurface ![0, 0, 1, -1] 1` of `ℍ³` with
constant torsion `τ` on `(0, π / τ)` and initial condition `x₁(π / (2τ)) = x₂(π / (2τ)) = 0`. -/
@[expose] noncomputable def hypConstTorsionHorosphereCurve (τ s : ℝ) : Fin 4 → ℝ :=
  horosphereCurve
    (fun t ↦ ∫ u in (Real.pi / (2 * τ))..t,
      Real.cos (-(1 / τ) * Real.log (Real.sin (τ * u))))
    (fun t ↦ ∫ u in (Real.pi / (2 * τ))..t,
      Real.sin (-(1 / τ) * Real.log (Real.sin (τ * u))))
    s

/-- Definitional unfolding of `hypConstTorsionHorosphereCurve`. -/
theorem hypConstTorsionHorosphereCurve_def (τ s : ℝ) :
    hypConstTorsionHorosphereCurve τ s =
      horosphereCurve
        (fun t ↦ ∫ u in (Real.pi / (2 * τ))..t,
          Real.cos (-(1 / τ) * Real.log (Real.sin (τ * u))))
        (fun t ↦ ∫ u in (Real.pi / (2 * τ))..t,
          Real.sin (-(1 / τ) * Real.log (Real.sin (τ * u))))
        s := rfl

private lemma hypConstTorsionHorosphereCurve_eq_aux (τ : ℝ) :
    hypConstTorsionHorosphereCurve τ =
      horosphereCurve (hypConstTorsionX1 τ) (hypConstTorsionX2 τ) := rfl

private lemma sin_mul_pos_of_mem_Ioo {τ u : ℝ} (hτ : 0 < τ) (hu : u ∈ Ioo 0 (Real.pi / τ)) :
    0 < Real.sin (τ * u) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hτ hu.1) ((lt_div_iff₀' hτ).mp hu.2)

private lemma contDiffOn_hypConstTorsionAngle {τ : ℝ} (hτ : 0 < τ) :
    ContDiffOn ℝ 3 (hypConstTorsionAngle τ) (Ioo 0 (Real.pi / τ)) := by
  have harg : ContDiffOn ℝ 3 (fun u : ℝ ↦ τ * u) (Ioo 0 (Real.pi / τ)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  exact contDiffOn_const.mul ((harg.sin).log fun u hu ↦ (sin_mul_pos_of_mem_Ioo hτ hu).ne')

private lemma hasDerivAt_hypConstTorsionAngle {τ u : ℝ} (hτ : 0 < τ)
    (hu : u ∈ Ioo 0 (Real.pi / τ)) :
    HasDerivAt (hypConstTorsionAngle τ) (-Real.cos (τ * u) / Real.sin (τ * u)) u := by
  have harg : HasDerivAt (fun t : ℝ ↦ τ * t) τ u := by
    simpa using (hasDerivAt_id' u).const_mul τ
  have hlog : HasDerivAt (fun t ↦ Real.log (Real.sin (τ * t)))
      (τ * Real.cos (τ * u) / Real.sin (τ * u)) u :=
    (harg.sin.log (sin_mul_pos_of_mem_Ioo hτ hu).ne').congr_deriv (by ring)
  refine (hlog.const_mul (-(1 / τ))).congr_deriv ?_
  field_simp [hτ.ne']

private lemma hasDerivAt_deriv_hypConstTorsionAngle {τ u : ℝ} (hτ : 0 < τ)
    (hu : u ∈ Ioo 0 (Real.pi / τ)) :
    HasDerivAt (deriv (hypConstTorsionAngle τ)) (τ / Real.sin (τ * u) ^ 2) u := by
  have hsin_ne : Real.sin (τ * u) ≠ 0 := (sin_mul_pos_of_mem_Ioo hτ hu).ne'
  have harg : HasDerivAt (fun t ↦ τ * t) τ u := by simpa using (hasDerivAt_id' u).const_mul τ
  have hq : HasDerivAt (fun t ↦ -Real.cos (τ * t) / Real.sin (τ * t))
      (τ / Real.sin (τ * u) ^ 2) u := by
    refine ((harg.cos.fun_neg).div harg.sin hsin_ne).congr_deriv ?_
    field_simp [hsin_ne]; linear_combination Real.sin_sq_add_cos_sq (τ * u)
  have hev : deriv (hypConstTorsionAngle τ) =ᶠ[nhds u]
      fun t ↦ -Real.cos (τ * t) / Real.sin (τ * t) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun t ht ↦
      (hasDerivAt_hypConstTorsionAngle hτ ht).deriv
  exact hq.congr_of_eventuallyEq hev

private lemma hasDerivAt_hypConstTorsionX1 {τ s : ℝ} (hτ : 0 < τ)
    (hs : s ∈ Ioo 0 (Real.pi / τ)) :
    HasDerivAt (hypConstTorsionX1 τ) (Real.cos (hypConstTorsionAngle τ s)) s := by
  let f : ℝ → ℝ := fun u ↦ Real.cos (hypConstTorsionAngle τ u)
  have hcont : ContinuousOn f (Ioo 0 (Real.pi / τ)) :=
    (contDiffOn_hypConstTorsionAngle hτ).cos.continuousOn
  have ha : Real.pi / (2 * τ) ∈ Ioo 0 (Real.pi / τ) :=
    ⟨div_pos Real.pi_pos (by linarith), div_lt_div_of_pos_left Real.pi_pos hτ (by linarith)⟩
  have hsub := (convex_Ioo (0 : ℝ) (Real.pi / τ)).ordConnected.uIcc_subset ha hs
  have hint : IntervalIntegrable f MeasureTheory.volume (Real.pi / (2 * τ)) s :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : Measurable f :=
    Real.continuous_cos.measurable.comp (measurable_const.mul (Real.measurable_log.comp
      (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))))
  exact intervalIntegral.integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hs))

private lemma hasDerivAt_hypConstTorsionX2 {τ s : ℝ} (hτ : 0 < τ)
    (hs : s ∈ Ioo 0 (Real.pi / τ)) :
    HasDerivAt (hypConstTorsionX2 τ) (Real.sin (hypConstTorsionAngle τ s)) s := by
  let f : ℝ → ℝ := fun u ↦ Real.sin (hypConstTorsionAngle τ u)
  have hcont : ContinuousOn f (Ioo 0 (Real.pi / τ)) :=
    (contDiffOn_hypConstTorsionAngle hτ).sin.continuousOn
  have ha : Real.pi / (2 * τ) ∈ Ioo 0 (Real.pi / τ) :=
    ⟨div_pos Real.pi_pos (by linarith), div_lt_div_of_pos_left Real.pi_pos hτ (by linarith)⟩
  have hsub := (convex_Ioo (0 : ℝ) (Real.pi / τ)).ordConnected.uIcc_subset ha hs
  have hint : IntervalIntegrable f MeasureTheory.volume (Real.pi / (2 * τ)) s :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : Measurable f :=
    Real.continuous_sin.measurable.comp (measurable_const.mul (Real.measurable_log.comp
      (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id))))
  exact intervalIntegral.integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hs))

/-- For `τ > 0`, `hypConstTorsionHorosphereCurve τ` is a `C^4` Frenet curve on `Ioo 0 (π / τ)`. -/
theorem isFrenetCurveOn_hypConstTorsionHorosphereCurve {τ : ℝ} (hτ : 0 < τ) :
    IsFrenetCurveOn (-1) (hypConstTorsionHorosphereCurve τ) (Ioo 0 (Real.pi / τ)) := by
  rw [hypConstTorsionHorosphereCurve_eq_aux]
  exact isFrenetCurveOn_horosphereCurve_of_angle isOpen_Ioo
    (isConnected_Ioo (div_pos Real.pi_pos hτ)) (contDiffOn_hypConstTorsionAngle hτ)
    (fun _ hu ↦ hasDerivAt_hypConstTorsionX1 hτ hu)
    (fun _ hu ↦ hasDerivAt_hypConstTorsionX2 hτ hu)

/-- `hypConstTorsionHorosphereCurve τ` lies entirely on the horosphere
`hypUmbilicalSurface ![0, 0, 1, -1] 1`. -/
theorem hypConstTorsionHorosphereCurve_mem_horosphere (τ s : ℝ) :
    hypConstTorsionHorosphereCurve τ s ∈ hypUmbilicalSurface ![0, 0, 1, -1] 1 := by
  rw [hypConstTorsionHorosphereCurve_eq_aux]
  exact horosphereCurve_mem_umbilical _ _ s

/-- Initial condition at `s₀ = π / (2τ)`: `x₁(s₀) = 0` and `x₂(s₀) = 0`. -/
theorem hypConstTorsionHorosphereCurve_initial_zero (τ : ℝ) :
    hypConstTorsionHorosphereCurve τ (Real.pi / (2 * τ)) 0 = 0 ∧
      hypConstTorsionHorosphereCurve τ (Real.pi / (2 * τ)) 1 = 0 := by
  rw [hypConstTorsionHorosphereCurve_def, horosphereCurve_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, intervalIntegral.integral_same, and_self]

/-- Exact curvature of `hypConstTorsionHorosphereCurve τ` on `Ioo 0 (π / τ)`:
`κ(s) = 1 / sin (τ * s)`. -/
theorem hypConstTorsionHorosphereCurve_curvature {τ s : ℝ} (hτ : 0 < τ)
    (hs : s ∈ Ioo 0 (Real.pi / τ)) :
    spaceFormCurvature (-1) (hypConstTorsionHorosphereCurve τ) s = 1 / Real.sin (τ * s) := by
  have hθd := hasDerivAt_hypConstTorsionAngle hτ hs
  rw [hypConstTorsionHorosphereCurve_eq_aux, horosphereCurve_curvature_of_angle isOpen_Ioo hs
    hθd.differentiableAt (fun _ hu ↦ hasDerivAt_hypConstTorsionX1 hτ hu)
    (fun _ hu ↦ hasDerivAt_hypConstTorsionX2 hτ hu), hθd.deriv]
  have hsin_pos : 0 < Real.sin (τ * s) := sin_mul_pos_of_mem_Ioo hτ hs
  have hsq : 1 + (-Real.cos (τ * s) / Real.sin (τ * s)) ^ 2 = (1 / Real.sin (τ * s)) ^ 2 := by
    field_simp [hsin_pos.ne']; linear_combination Real.sin_sq_add_cos_sq (τ * s)
  rw [hsq, Real.sqrt_sq (one_div_nonneg.mpr hsin_pos.le)]

/-- Exact constant torsion of `hypConstTorsionHorosphereCurve τ` on `Ioo 0 (π / τ)`:
`τ(s) = τ`. -/
theorem hypConstTorsionHorosphereCurve_torsion {τ s : ℝ} (hτ : 0 < τ)
    (hs : s ∈ Ioo 0 (Real.pi / τ)) :
    spaceFormTorsion (-1) (hypConstTorsionHorosphereCurve τ) s = τ := by
  have hθ1 := hasDerivAt_hypConstTorsionAngle hτ hs
  have hθ2 := hasDerivAt_deriv_hypConstTorsionAngle hτ hs
  rw [hypConstTorsionHorosphereCurve_eq_aux, horosphereCurve_torsion_of_angle isOpen_Ioo hs
    (contDiffOn_hypConstTorsionAngle hτ) (fun _ hu ↦ hasDerivAt_hypConstTorsionX1 hτ hu)
    (fun _ hu ↦ hasDerivAt_hypConstTorsionX2 hτ hu), hθ1.deriv, hθ2.deriv]
  have hsin_ne : Real.sin (τ * s) ≠ 0 := (sin_mul_pos_of_mem_Ioo hτ hs).ne'
  have hden : 1 + (-Real.cos (τ * s) / Real.sin (τ * s)) ^ 2 = 1 / Real.sin (τ * s) ^ 2 := by
    field_simp [hsin_ne]; linear_combination Real.sin_sq_add_cos_sq (τ * s)
  rw [hden]; field_simp [hsin_ne]

/-- Curvature blow-up at the left endpoint `s → 0⁺`: `κ(s) → ∞`. -/
theorem hypConstTorsionHorosphereCurve_tendsto_zero {τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto (spaceFormCurvature (-1) (hypConstTorsionHorosphereCurve τ))
      (nhdsWithin 0 (Ioi 0)) Filter.atTop := by
  have hI : Ioo 0 (Real.pi / τ) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT (div_pos Real.pi_pos hτ)
  have hev : (fun s ↦ 1 / Real.sin (τ * s)) =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)]
      spaceFormCurvature (-1) (hypConstTorsionHorosphereCurve τ) :=
    Filter.eventually_of_mem hI fun s hs ↦ (hypConstTorsionHorosphereCurve_curvature hτ hs).symm
  refine Filter.Tendsto.congr' hev ?_
  have hsin_tend : Filter.Tendsto (fun s ↦ Real.sin (τ * s))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem hI fun s hs ↦ sin_mul_pos_of_mem_Ioo hτ hs⟩
    have hcont : ContinuousAt (fun s : ℝ ↦ Real.sin (τ * s)) 0 :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsin_tend

/-- Curvature blow-up at the right endpoint `s → (π / τ)⁻`: `κ(s) → ∞`. -/
theorem hypConstTorsionHorosphereCurve_tendsto_pi_div {τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto (spaceFormCurvature (-1) (hypConstTorsionHorosphereCurve τ))
      (nhdsWithin (Real.pi / τ) (Iio (Real.pi / τ))) Filter.atTop := by
  have hI : Ioo 0 (Real.pi / τ) ∈ nhdsWithin (Real.pi / τ) (Iio (Real.pi / τ)) :=
    Ioo_mem_nhdsLT (div_pos Real.pi_pos hτ)
  have hev : (fun s ↦ 1 / Real.sin (τ * s)) =ᶠ[nhdsWithin (Real.pi / τ) (Iio (Real.pi / τ))]
      spaceFormCurvature (-1) (hypConstTorsionHorosphereCurve τ) :=
    Filter.eventually_of_mem hI fun s hs ↦ (hypConstTorsionHorosphereCurve_curvature hτ hs).symm
  refine Filter.Tendsto.congr' hev ?_
  have hsin_tend : Filter.Tendsto (fun s ↦ Real.sin (τ * s))
      (nhdsWithin (Real.pi / τ) (Iio (Real.pi / τ))) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem hI fun s hs ↦ sin_mul_pos_of_mem_Ioo hτ hs⟩
    have hcont : ContinuousAt (fun s : ℝ ↦ Real.sin (τ * s)) (Real.pi / τ) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
    have hval : Real.sin (τ * (Real.pi / τ)) = 0 := by
      rw [mul_div_cancel₀ _ hτ.ne', Real.sin_pi]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsin_tend

/-- Joint witness showing that on `Ioo 0 (π / (2τ))`, `hypConstTorsionHorosphereCurve τ` satisfies
every hypothesis of `thm_3_1_constant_torsion` simultaneously. -/
theorem exists_hyp_const_torsion_thm_3_1_witness {τ : ℝ} (hτ : 0 < τ) :
    ∃ α : ℝ → Fin 4 → ℝ,
      IsSpaceFormUmbilical 3 (-1) ![0, 0, 1, -1] 1 ∧
      IsFrenetCurveOn (-1) α (Ioo 0 (Real.pi / (2 * τ))) ∧
      (∀ s ∈ Ioo 0 (Real.pi / (2 * τ)), α s ∈ umbilicalSlice 3 (-1) ![0, 0, 1, -1] 1) ∧
      τ ≠ 0 ∧
      (∀ s ∈ Ioo 0 (Real.pi / (2 * τ)), spaceFormTorsion (-1) α s = τ) ∧
      (∀ s ∈ Ioo 0 (Real.pi / (2 * τ)), deriv (spaceFormCurvature (-1) α) s ≠ 0) := by
  have hsub : Ioo 0 (Real.pi / (2 * τ)) ⊆ Ioo 0 (Real.pi / τ) := fun s hs ↦
    ⟨hs.1, lt_trans hs.2 (div_lt_div_of_pos_left Real.pi_pos hτ (by linarith))⟩
  have hmem : ∀ s : ℝ,
      hypConstTorsionHorosphereCurve τ s ∈ hypUmbilicalSurface ![0, 0, 1, -1] 1 :=
    fun s ↦ hypConstTorsionHorosphereCurve_mem_horosphere τ s
  have hhor : IsHypHorosphere 3 ![0, 0, 1, -1] 1 :=
    ⟨fun h ↦ by have h2 := congrFun h 2; norm_num at h2,
      by rw [spaceFormInner_three_apply]; norm_num, one_ne_zero,
      ⟨hypConstTorsionHorosphereCurve τ 0, hmem 0⟩⟩
  have hU : IsSpaceFormUmbilical 3 (-1) ![0, 0, 1, -1] 1 :=
    Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hhor))⟩
  have hfrenet_full := isFrenetCurveOn_hypConstTorsionHorosphereCurve hτ
  have hfrenet : IsFrenetCurveOn (-1) (hypConstTorsionHorosphereCurve τ)
      (Ioo 0 (Real.pi / (2 * τ))) :=
    ⟨isOpen_Ioo, isConnected_Ioo (div_pos Real.pi_pos (by linarith)),
      hfrenet_full.contDiffOn.mono hsub, fun s hs ↦ hfrenet_full.mem_quadric (hsub hs),
      fun s hs ↦ hfrenet_full.unitSpeed (hsub hs),
      fun s hs ↦ hfrenet_full.curvature_pos (hsub hs)⟩
  have hκ' : ∀ s ∈ Ioo 0 (Real.pi / (2 * τ)),
      deriv (spaceFormCurvature (-1) (hypConstTorsionHorosphereCurve τ)) s ≠ 0 :=
    fun s hs ↦ by
      have hs' := hsub hs
      have hsin_pos : 0 < Real.sin (τ * s) := sin_mul_pos_of_mem_Ioo hτ hs'
      have hcos_pos : 0 < Real.cos (τ * s) := by
        refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · linarith [mul_pos hτ hs.1, Real.pi_pos]
        · exact (lt_div_iff₀' hτ).mp (by simpa [div_div, mul_comm] using hs.2)
      have harg : HasDerivAt (fun u : ℝ ↦ τ * u) τ s := by
        simpa using (hasDerivAt_id' s).const_mul τ
      have hd : HasDerivAt (fun u ↦ 1 / Real.sin (τ * u))
          (-τ * Real.cos (τ * s) / Real.sin (τ * s) ^ 2) s := by
        simpa only [one_div] using (harg.sin.fun_inv hsin_pos.ne').congr_deriv (by ring)
      have hev : spaceFormCurvature (-1) (hypConstTorsionHorosphereCurve τ) =ᶠ[nhds s]
          fun u ↦ 1 / Real.sin (τ * u) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs') fun u hu ↦
          hypConstTorsionHorosphereCurve_curvature hτ hu
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hτ.ne') hcos_pos.ne')
        (pow_ne_zero 2 hsin_pos.ne')
  refine ⟨hypConstTorsionHorosphereCurve τ, hU, hfrenet, fun s _ ↦ hmem s, hτ.ne',
    fun s hs ↦ hypConstTorsionHorosphereCurve_torsion hτ (hsub hs), hκ'⟩

end HorosphereConstantTorsion

end Papers.arxiv_2411_19501
