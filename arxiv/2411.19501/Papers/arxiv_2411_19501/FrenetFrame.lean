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

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2411_19501.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Frenet–Serret Apparatus, Regularity, and Osculating Surface Center in Space Forms

This module formalizes the intrinsic and ambient Frenet–Serret theory of regular unit-speed $C^4$
curves in $3$-dimensional non-Euclidean space forms `spaceFormQuadric 3 c` ($c \in \{-1, 1\}$)
under standard Lean axioms, built on `Papers.arxiv_2411_19501.Model` and
`PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace`:

1. Concrete Frenet–Serret apparatus (`curveTangent`, `curveCovAccel`, `spaceFormCurvature`,
   `curvePrincipalNormal`, `curveBinormal`, `spaceFormTorsion`) using the induced covariant
   derivative `spaceFormCovDeriv` and the $4$-dimensional ternary cross product
   `PseudoEuclidean.signedCross4`.
2. Standing space-form Frenet curve predicate `IsFrenetCurveOn` on open connected domains
   $I \subseteq \mathbb{R}$, together with tangency, pairwise inner products, the ambient
   pseudo-orthonormal frame `PseudoEuclidean.IsPseudoOrthonormalFrame`, coordinate expansion,
   and Parseval identity.
3. Higher regularity: a $C^4$ Frenet curve has $C^3$ tangent, $C^2$ covariant acceleration,
   $C^2$ curvature, $C^1$ curvature derivative, $C^2$ principal normal, $C^2$ binormal, and
   $C^1$ torsion on $I$.
4. Intrinsic and ambient Frenet–Serret equations (`frenet_covDeriv_tangent`,
   `hasDerivAt_curveTangent`, `frenet_covDeriv_principalNormal`, `hasDerivAt_curvePrincipalNormal`,
   `frenet_covDeriv_binormal`, `hasDerivAt_curveBinormal`) and constancy lemmas on open connected
   intervals.
5. Osculating ratio `osculatingRatio`, osculating surface center `spaceFormOsculatingCenter`
   `\eqref{beta}`, derivative identities `\eqref{k2}` and `\eqref{k3}`, and umbilical slice
   contact relations (`umbilicalSlice_frenet_relations`), plus non-vacuity benchmarks in
   $\mathbb{S}^3$ and $\mathbb{H}^3$.

## Main declarations

- `Papers.arxiv_2411_19501.curveTangent`, `Papers.arxiv_2411_19501.curveCovAccel`,
  `Papers.arxiv_2411_19501.spaceFormCurvature`,
  `Papers.arxiv_2411_19501.curvePrincipalNormal`, `Papers.arxiv_2411_19501.curveBinormal`,
  `Papers.arxiv_2411_19501.spaceFormTorsion`
- `Papers.arxiv_2411_19501.IsFrenetCurveOn`,
  `Papers.arxiv_2411_19501.isPseudoOrthonormalFrame_frenet`,
  `Papers.arxiv_2411_19501.eq_basis_expansion_frenet`,
  `Papers.arxiv_2411_19501.spaceFormInner_self_eq_frenet_sum`
- `Papers.arxiv_2411_19501.frenet_covDeriv_tangent`,
  `Papers.arxiv_2411_19501.hasDerivAt_curveTangent`,
  `Papers.arxiv_2411_19501.frenet_covDeriv_principalNormal`,
  `Papers.arxiv_2411_19501.hasDerivAt_curvePrincipalNormal`,
  `Papers.arxiv_2411_19501.frenet_covDeriv_binormal`,
  `Papers.arxiv_2411_19501.hasDerivAt_curveBinormal`
- `Papers.arxiv_2411_19501.osculatingRatio`,
  `Papers.arxiv_2411_19501.spaceFormOsculatingCenter`,
  `Papers.arxiv_2411_19501.hasDerivAt_spaceFormOsculatingCenter`,
  `Papers.arxiv_2411_19501.hasDerivAt_umbilicalCurvatureInvariant`,
  `Papers.arxiv_2411_19501.umbilicalSlice_frenet_relations`

## Source correspondence

- `characterization-curve-v3.tex`:
  - Section 1 (lines 82, 88) and Section 2 (lines 218–230): Frenet apparatus,
    `IsFrenetCurveOn`, and the intrinsic/ambient Frenet–Serret equations.
  - Section 2.1 (lines 235–247, `\eqref{kn}`, `\eqref{bb}`) and Section 2.3 (lines 301–304):
    `umbilicalSlice_frenet_relations`.
  - Section 2.1 (lines 263–275, `\eqref{beta}`, `\eqref{k2}`, `\eqref{k3}`):
    `osculatingRatio`, `spaceFormOsculatingCenter`, `hasDerivAt_spaceFormOsculatingCenter`,
    `hasDerivAt_umbilicalCurvatureInvariant`.

## Formalization Notes

None in the unified definitions and Frenet identities formalized here; note that in the spherical
case (`c = 1`, `characterization-curve-v3.tex`, line 302), differentiating
$\langle \alpha(s), \vec{a} \rangle = \sigma$ twice yields $\kappa \langle N, \vec{a} \rangle -
\sigma = 0$ rather than $+\sigma = 0$ (as unified by $\kappa \langle N, \vec{a} \rangle_c -
c\sigma = 0$ in `umbilicalSlice_frenet_relations` and illustrated by
`exists_sph_frenetCurve_slice_sign_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2411_19501

open scoped BigOperators ContDiff
open Set

/-! ### 1. Frenet–Serret Apparatus and Standing Curve Predicate -/

section FrenetApparatus

/-- Unit tangent vector field `T(s) = α'(s)` along a curve `α : ℝ → Fin 4 → ℝ`. -/
noncomputable def curveTangent (α : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ := deriv α s

/-- Definitional unfolding of `curveTangent`. -/
theorem curveTangent_def (α : ℝ → Fin 4 → ℝ) (s : ℝ) : curveTangent α s = deriv α s := rfl

/-- Induced covariant acceleration `∇_{α'} α'` along `α` in `spaceFormQuadric 3 c`. -/
noncomputable def curveCovAccel (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  spaceFormCovDeriv c α (deriv α) s

/-- Definitional unfolding of `curveCovAccel`. -/
theorem curveCovAccel_def (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    curveCovAccel c α s = spaceFormCovDeriv c α (deriv α) s := rfl

/-- Space-form Frenet curvature `κ(s) = √⟨∇_{α'} α', ∇_{α'} α'⟩_c`. -/
noncomputable def spaceFormCurvature (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (spaceFormInner c (curveCovAccel c α s) (curveCovAccel c α s))

/-- Definitional unfolding of `spaceFormCurvature`. -/
theorem spaceFormCurvature_def (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    spaceFormCurvature c α s =
      Real.sqrt (spaceFormInner c (curveCovAccel c α s) (curveCovAccel c α s)) := rfl

/-- Space-form Frenet curvature is always nonnegative. -/
theorem spaceFormCurvature_nonneg (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    0 ≤ spaceFormCurvature c α s := Real.sqrt_nonneg _

/-- Squared curvature equals the induced metric norm squared of `curveCovAccel`. -/
theorem sq_spaceFormCurvature {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {s : ℝ}
    (hα : α s ∈ spaceFormQuadric 3 c) :
    spaceFormCurvature c α s ^ 2 =
      spaceFormInner c (curveCovAccel c α s) (curveCovAccel c α s) := by
  rw [spaceFormCurvature_def]
  exact Real.sq_sqrt (spaceFormInner_self_nonneg_of_isTangentAt hc hα
    (isTangentAt_spaceFormCovDeriv hc hα))

/-- At a point on `spaceFormQuadric 3 c` (`c ∈ {-1, 1}`), curvature is positive iff
`curveCovAccel c α s ≠ 0`. -/
theorem spaceFormCurvature_pos_iff {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {s : ℝ}
    (hα : α s ∈ spaceFormQuadric 3 c) :
    0 < spaceFormCurvature c α s ↔ curveCovAccel c α s ≠ 0 := by
  rw [spaceFormCurvature_def, Real.sqrt_pos]
  refine ⟨fun hpos h0 ↦ ?_, fun hne ↦ ?_⟩
  · rw [h0, spaceFormInner_zero_left] at hpos; exact lt_irrefl 0 hpos
  · exact spaceFormInner_self_pos_of_isTangentAt hc hα
      (isTangentAt_spaceFormCovDeriv hc hα) hne

/-- At a point on `spaceFormQuadric 3 c` (`c ∈ {-1, 1}`), curvature vanishes iff
`curveCovAccel c α s = 0`. -/
theorem spaceFormCurvature_eq_zero_iff {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {s : ℝ}
    (hα : α s ∈ spaceFormQuadric 3 c) :
    spaceFormCurvature c α s = 0 ↔ curveCovAccel c α s = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ((spaceFormCurvature_pos_iff hc hα).mpr hne).ne' h0,
    fun h0 ↦ le_antisymm ?_ (spaceFormCurvature_nonneg c α s)⟩
  exact le_of_not_gt (mt (spaceFormCurvature_pos_iff hc hα).mp (not_not.mpr h0))

/-- Principal normal vector field `N(s) = κ(s)⁻¹ • ∇_{α'} α'`. -/
noncomputable def curvePrincipalNormal (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  (spaceFormCurvature c α s)⁻¹ • curveCovAccel c α s

/-- Definitional unfolding of `curvePrincipalNormal`. -/
theorem curvePrincipalNormal_def (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    curvePrincipalNormal c α s = (spaceFormCurvature c α s)⁻¹ • curveCovAccel c α s := rfl

/-- Binormal vector field `B(s) = α(s) ×_c T(s) ×_c N(s)` via `PseudoEuclidean.signedCross4`. -/
noncomputable def curveBinormal (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  PseudoEuclidean.signedCross4 (spaceFormSign 3 c) (α s) (curveTangent α s)
    (curvePrincipalNormal c α s)

/-- Definitional unfolding of `curveBinormal`. -/
theorem curveBinormal_def (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    curveBinormal c α s = PseudoEuclidean.signedCross4 (spaceFormSign 3 c) (α s)
      (curveTangent α s) (curvePrincipalNormal c α s) := rfl

/-- Space-form Frenet torsion `τ(s) = ⟨∇_{α'} N, B⟩_c`. -/
noncomputable def spaceFormTorsion (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  spaceFormInner c (spaceFormCovDeriv c α (curvePrincipalNormal c α) s) (curveBinormal c α s)

/-- Definitional unfolding of `spaceFormTorsion`. -/
theorem spaceFormTorsion_def (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    spaceFormTorsion c α s =
      spaceFormInner c (spaceFormCovDeriv c α (curvePrincipalNormal c α) s)
        (curveBinormal c α s) := rfl

/-- Standing space-form Frenet curve predicate on `I ⊆ ℝ`: `I` is open and connected, `α` is
`C^4` on `I`, takes values in `spaceFormQuadric 3 c`, is unit-speed, and has strictly positive
curvature on `I`. -/
def IsFrenetCurveOn (c : ℝ) (α : ℝ → Fin 4 → ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ IsConnected I ∧ ContDiffOn ℝ 4 α I ∧ (∀ s ∈ I, α s ∈ spaceFormQuadric 3 c) ∧
    (∀ s ∈ I, spaceFormInner c (deriv α s) (deriv α s) = 1) ∧
    ∀ s ∈ I, 0 < spaceFormCurvature c α s

/-- Definitional unfolding of `IsFrenetCurveOn`. -/
theorem isFrenetCurveOn_def (c : ℝ) (α : ℝ → Fin 4 → ℝ) (I : Set ℝ) :
    IsFrenetCurveOn c α I =
      (IsOpen I ∧ IsConnected I ∧ ContDiffOn ℝ 4 α I ∧ (∀ s ∈ I, α s ∈ spaceFormQuadric 3 c) ∧
        (∀ s ∈ I, spaceFormInner c (deriv α s) (deriv α s) = 1) ∧
        ∀ s ∈ I, 0 < spaceFormCurvature c α s) := rfl

/-- Logical characterization of `IsFrenetCurveOn`. -/
@[simp, grind =] theorem isFrenetCurveOn_iff {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} :
    IsFrenetCurveOn c α I ↔
      IsOpen I ∧ IsConnected I ∧ ContDiffOn ℝ 4 α I ∧ (∀ s ∈ I, α s ∈ spaceFormQuadric 3 c) ∧
        (∀ s ∈ I, spaceFormInner c (deriv α s) (deriv α s) = 1) ∧
        ∀ s ∈ I, 0 < spaceFormCurvature c α s := Iff.rfl

namespace IsFrenetCurveOn

/-- The parameter domain `I` of a Frenet curve is open. -/
theorem isOpen {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) :
    IsOpen I := hα.1

/-- The parameter domain `I` of a Frenet curve is connected. -/
theorem isConnected {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) :
    IsConnected I := hα.2.1

/-- The parameter domain `I` of a Frenet curve is preconnected. -/
theorem isPreconnected {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) :
    IsPreconnected I := hα.isConnected.isPreconnected

/-- The parameter domain `I` of a Frenet curve is nonempty. -/
theorem nonempty {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) :
    I.Nonempty := hα.isConnected.nonempty

/-- A Frenet curve is `C^4` on its domain `I`. -/
theorem contDiffOn {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) :
    ContDiffOn ℝ 4 α I := hα.2.2.1

/-- A Frenet curve takes values in `spaceFormQuadric 3 c` on `I`. -/
theorem mem_quadric {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    {s : ℝ} (hs : s ∈ I) : α s ∈ spaceFormQuadric 3 c := hα.2.2.2.1 s hs

/-- A Frenet curve is unit-speed on `I`. -/
theorem unitSpeed {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    {s : ℝ} (hs : s ∈ I) : spaceFormInner c (deriv α s) (deriv α s) = 1 := hα.2.2.2.2.1 s hs

/-- A Frenet curve has strictly positive curvature on `I`. -/
theorem curvature_pos {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    {s : ℝ} (hs : s ∈ I) : 0 < spaceFormCurvature c α s := hα.2.2.2.2.2 s hs

/-- A Frenet curve is `C^4` in a neighborhood of every `s ∈ I`. -/
theorem contDiffAt {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    {s : ℝ} (hs : s ∈ I) : ContDiffAt ℝ 4 α s :=
  hα.contDiffOn.contDiffAt (hα.isOpen.mem_nhds hs)

/-- Curvature is nonzero at every `s ∈ I`. -/
theorem curvature_ne_zero {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    {s : ℝ} (hs : s ∈ I) : spaceFormCurvature c α s ≠ 0 := (hα.curvature_pos hs).ne'

/-- A Frenet curve is differentiable at every `s ∈ I`. -/
theorem differentiableAt {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    {s : ℝ} (hs : s ∈ I) : DifferentiableAt ℝ α s :=
  (hα.contDiffAt hs).differentiableAt (by norm_num)

/-- `HasDerivAt α (deriv α s) s` at every `s ∈ I`. -/
theorem hasDerivAt {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    {s : ℝ} (hs : s ∈ I) : HasDerivAt α (deriv α s) s :=
  (hα.differentiableAt hs).hasDerivAt

/-- Covariant acceleration is nonzero at every `s ∈ I` when `c ∈ {-1, 1}`. -/
theorem curveCovAccel_ne_zero {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) : curveCovAccel c α s ≠ 0 :=
  (spaceFormCurvature_pos_iff hc (hα.mem_quadric hs)).mp (hα.curvature_pos hs)

/-- `curveTangent α` is `C^3` on `I`. -/
theorem contDiffOn_curveTangent {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : ContDiffOn ℝ 3 (curveTangent α) I :=
  hα.contDiffOn.deriv_of_isOpen hα.isOpen (by norm_num)

/-- `curveTangent α` is differentiable on `I`. -/
theorem differentiableOn_curveTangent {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : DifferentiableOn ℝ (curveTangent α) I :=
  hα.contDiffOn_curveTangent.differentiableOn (by norm_num)

/-- `curveTangent α` is differentiable at every `s ∈ I`. -/
theorem differentiableAt_curveTangent {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) : DifferentiableAt ℝ (curveTangent α) s :=
  hα.differentiableOn_curveTangent.differentiableAt (hα.isOpen.mem_nhds hs)

end IsFrenetCurveOn

end FrenetApparatus

/-! ### 2. Tangency, Pairwise Inner Products, and Pseudo-Orthonormal Frame -/

section FrameAlgebra

/-- `curveTangent α s` is tangent to `spaceFormQuadric 3 c` at `α s`. -/
theorem isTangentAt_curveTangent {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    IsTangentAt c (α s) (curveTangent α s) :=
  isTangentAt_deriv_of_mem_spaceFormQuadric
    (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ hu ↦ hα.mem_quadric hu)
    (hα.hasDerivAt hs)

/-- `curveCovAccel c α s` is tangent to `spaceFormQuadric 3 c` at `α s`. -/
theorem isTangentAt_curveCovAccel {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    IsTangentAt c (α s) (curveCovAccel c α s) :=
  isTangentAt_spaceFormCovDeriv hc (hα.mem_quadric hs)

/-- `curvePrincipalNormal c α s` is tangent to `spaceFormQuadric 3 c` at `α s`. -/
theorem isTangentAt_curvePrincipalNormal {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    IsTangentAt c (α s) (curvePrincipalNormal c α s) :=
  (isTangentAt_curveCovAccel hc hα hs).smul (spaceFormCurvature c α s)⁻¹

/-- `curveBinormal c α s` is tangent to `spaceFormQuadric 3 c` at `α s`. -/
theorem isTangentAt_curveBinormal {c : ℝ} (hc : c = -1 ∨ c = 1) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    IsTangentAt c (α s) (curveBinormal c α s) := by
  rw [isTangentAt_iff, spaceFormInner_comm, curveBinormal_def, spaceFormInner_def]
  exact PseudoEuclidean.signedInner_signedCross4_left (isCausalSignVec_spaceFormSign hc) _ _ _

/-- Ambient acceleration decomposition `∇_{α'} α' = α'' + c α` along a Frenet curve. -/
theorem curveCovAccel_eq {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) :
    ∀ s ∈ I, curveCovAccel c α s = deriv (deriv α) s + c • α s := fun _ hs ↦
  spaceFormCovDeriv_deriv_of_unitSpeed (hα.hasDerivAt hs)
    (hα.differentiableAt_curveTangent hs).hasDerivAt
    (Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ hu ↦ isTangentAt_curveTangent hα hu)
    (hα.unitSpeed hs)

/-- Orthogonality of `curveTangent` and `curveCovAccel` along a unit-speed curve. -/
theorem spaceFormInner_curveTangent_curveCovAccel {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (curveTangent α s) (curveCovAccel c α s) = 0 := by
  have hd2 : HasDerivAt (deriv α) (deriv (deriv α) s) s :=
    (hα.differentiableAt_curveTangent hs).hasDerivAt
  have hd := hasDerivAt_spaceFormInner c hd2 hd2
  have hev : (fun u ↦ spaceFormInner c (deriv α u) (deriv α u)) =ᶠ[nhds s] (fun _ ↦ (1 : ℝ)) :=
    Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun u hu ↦ hα.unitSpeed hu
  have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (1 : ℝ))
  rw [spaceFormInner_comm c (deriv (deriv α) s) (deriv α s)] at h0
  have hacc : spaceFormInner c (deriv α s) (deriv (deriv α) s) = 0 := by linarith
  rw [curveTangent_def, curveCovAccel_eq hα s hs, spaceFormInner_add_right,
    spaceFormInner_smul_right, hacc, spaceFormInner_comm c (deriv α s) (α s),
    ← curveTangent_def, isTangentAt_curveTangent hα hs, mul_zero, add_zero]

/-- Self inner product `⟨T, T⟩_c = 1`. -/
theorem spaceFormInner_curveTangent_self {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (curveTangent α s) (curveTangent α s) = 1 := hα.unitSpeed hs

/-- Self inner product `⟨N, N⟩_c = 1`. -/
theorem spaceFormInner_curvePrincipalNormal_self {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (curvePrincipalNormal c α s) (curvePrincipalNormal c α s) = 1 := by
  rw [curvePrincipalNormal_def, spaceFormInner_smul_left, spaceFormInner_smul_right,
    ← sq_spaceFormCurvature hc (hα.mem_quadric hs)]
  have hκ := hα.curvature_ne_zero hs
  field_simp [hκ]

/-- Orthogonality `⟨T, N⟩_c = 0`. -/
theorem spaceFormInner_curveTangent_curvePrincipalNormal {c : ℝ} {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (curveTangent α s) (curvePrincipalNormal c α s) = 0 := by
  rw [curvePrincipalNormal_def, spaceFormInner_smul_right,
    spaceFormInner_curveTangent_curveCovAccel hα hs, mul_zero]

/-- Orthogonality `⟨N, T⟩_c = 0`. -/
theorem spaceFormInner_curvePrincipalNormal_curveTangent {c : ℝ} {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (curvePrincipalNormal c α s) (curveTangent α s) = 0 := by
  rw [spaceFormInner_comm, spaceFormInner_curveTangent_curvePrincipalNormal hα hs]

/-- Orthogonality `⟨B, α⟩_c = 0`. -/
theorem spaceFormInner_curveBinormal_pos {c : ℝ} (hc : c = -1 ∨ c = 1)
    (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    spaceFormInner c (curveBinormal c α s) (α s) = 0 := by
  rw [spaceFormInner_comm]; exact isTangentAt_curveBinormal hc α s

/-- Orthogonality `⟨B, T⟩_c = 0`. -/
theorem spaceFormInner_curveBinormal_curveTangent {c : ℝ} (hc : c = -1 ∨ c = 1)
    (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    spaceFormInner c (curveBinormal c α s) (curveTangent α s) = 0 := by
  rw [curveBinormal_def, spaceFormInner_def]
  exact PseudoEuclidean.signedInner_signedCross4_mid (isCausalSignVec_spaceFormSign hc) _ _ _

/-- Orthogonality `⟨T, B⟩_c = 0`. -/
theorem spaceFormInner_curveTangent_curveBinormal {c : ℝ} (hc : c = -1 ∨ c = 1)
    (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    spaceFormInner c (curveTangent α s) (curveBinormal c α s) = 0 := by
  rw [spaceFormInner_comm, spaceFormInner_curveBinormal_curveTangent hc]

/-- Orthogonality `⟨B, N⟩_c = 0`. -/
theorem spaceFormInner_curveBinormal_curvePrincipalNormal {c : ℝ} (hc : c = -1 ∨ c = 1)
    (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    spaceFormInner c (curveBinormal c α s) (curvePrincipalNormal c α s) = 0 := by
  rw [curveBinormal_def, spaceFormInner_def]
  exact PseudoEuclidean.signedInner_signedCross4_right (isCausalSignVec_spaceFormSign hc) _ _ _

/-- Orthogonality `⟨N, B⟩_c = 0`. -/
theorem spaceFormInner_curvePrincipalNormal_curveBinormal {c : ℝ} (hc : c = -1 ∨ c = 1)
    (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    spaceFormInner c (curvePrincipalNormal c α s) (curveBinormal c α s) = 0 := by
  rw [spaceFormInner_comm, spaceFormInner_curveBinormal_curvePrincipalNormal hc]

/-- Self inner product `⟨B, B⟩_c = 1`. -/
theorem spaceFormInner_curveBinormal_self {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (curveBinormal c α s) (curveBinormal c α s) = 1 := by
  rw [curveBinormal_def, spaceFormInner_def,
    PseudoEuclidean.signedInner_signedCross4_self (isCausalSignVec_spaceFormSign hc),
    prod_spaceFormSign]
  have hG : PseudoEuclidean.gramMatrix (PseudoEuclidean.signedBilinForm (spaceFormSign 3 c))
      ![α s, curveTangent α s, curvePrincipalNormal c α s]
      ![α s, curveTangent α s, curvePrincipalNormal c α s] = Matrix.diagonal ![c, 1, 1] := by
    ext i j
    rw [PseudoEuclidean.gramMatrix_apply, ← PseudoEuclidean.signedInner_def, ← spaceFormInner_def]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal_apply_eq]
    · exact (hα.mem_quadric hs).1
    · exact isTangentAt_curveTangent hα hs
    · exact isTangentAt_curvePrincipalNormal hc hα hs
    · rw [spaceFormInner_comm]; exact isTangentAt_curveTangent hα hs
    · exact spaceFormInner_curveTangent_self hα hs
    · exact spaceFormInner_curveTangent_curvePrincipalNormal hα hs
    · rw [spaceFormInner_comm]; exact isTangentAt_curvePrincipalNormal hc hα hs
    · exact spaceFormInner_curvePrincipalNormal_curveTangent hα hs
    · exact spaceFormInner_curvePrincipalNormal_self hc hα hs
  rw [hG, Matrix.det_diagonal, Fin.prod_univ_three]
  simpa [sq] using sq_eq_one_of_eq_neg_one_or_one hc

/-- `{α(s), T(s), N(s), B(s)}` is a pseudo-orthonormal frame in `(ℝ⁴, ⟨·, ·⟩_c)` with signature
vector `![c, 1, 1, 1]`. -/
theorem isPseudoOrthonormalFrame_frenet {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    PseudoEuclidean.IsPseudoOrthonormalFrame (spaceFormSign 3 c) ![c, 1, 1, 1]
      ![α s, curveTangent α s, curvePrincipalNormal c α s, curveBinormal c α s] := by
  refine ⟨fun i ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases i
    · exact sq_eq_one_of_eq_neg_one_or_one hc
    · norm_num
    · norm_num
    · norm_num
  · rw [← spaceFormInner_def]
    fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · exact (hα.mem_quadric hs).1
    · exact isTangentAt_curveTangent hα hs
    · exact isTangentAt_curvePrincipalNormal hc hα hs
    · exact isTangentAt_curveBinormal hc α s
    · rw [spaceFormInner_comm]; exact isTangentAt_curveTangent hα hs
    · exact spaceFormInner_curveTangent_self hα hs
    · exact spaceFormInner_curveTangent_curvePrincipalNormal hα hs
    · exact spaceFormInner_curveTangent_curveBinormal hc α s
    · rw [spaceFormInner_comm]; exact isTangentAt_curvePrincipalNormal hc hα hs
    · exact spaceFormInner_curvePrincipalNormal_curveTangent hα hs
    · exact spaceFormInner_curvePrincipalNormal_self hc hα hs
    · exact spaceFormInner_curvePrincipalNormal_curveBinormal hc α s
    · exact spaceFormInner_curveBinormal_pos hc α s
    · exact spaceFormInner_curveBinormal_curveTangent hc α s
    · exact spaceFormInner_curveBinormal_curvePrincipalNormal hc α s
    · exact spaceFormInner_curveBinormal_self hc hα hs

/-- Coordinate expansion of any ambient vector `v : Fin 4 → ℝ` in the space-form Frenet frame
`{α(s), T(s), N(s), B(s)}`. -/
theorem eq_basis_expansion_frenet {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) (v : Fin 4 → ℝ) :
    v = (c * spaceFormInner c v (α s)) • α s +
        spaceFormInner c v (curveTangent α s) • curveTangent α s +
        spaceFormInner c v (curvePrincipalNormal c α s) • curvePrincipalNormal c α s +
        spaceFormInner c v (curveBinormal c α s) • curveBinormal c α s := by
  have hexp := PseudoEuclidean.eq_sum_dualOneForm_smul (isCausalSignVec_spaceFormSign hc)
    (isPseudoOrthonormalFrame_frenet hc hα hs) v
  rw [Fin.sum_univ_four] at hexp
  simpa only [PseudoEuclidean.dualOneForm_apply, ← spaceFormInner_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_mul] using hexp

/-- Parseval identity for `spaceFormInner c v v` in the space-form Frenet frame
`{α(s), T(s), N(s), B(s)}`. -/
theorem spaceFormInner_self_eq_frenet_sum {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I)
    (v : Fin 4 → ℝ) :
    spaceFormInner c v v =
      c * spaceFormInner c v (α s) ^ 2 +
        spaceFormInner c v (curveTangent α s) ^ 2 +
        spaceFormInner c v (curvePrincipalNormal c α s) ^ 2 +
        spaceFormInner c v (curveBinormal c α s) ^ 2 := by
  conv_lhs => rw [eq_basis_expansion_frenet hc hα hs v]
  simp only [spaceFormInner_add_left, spaceFormInner_add_right, spaceFormInner_smul_left,
    spaceFormInner_smul_right]
  rw [(hα.mem_quadric hs).1, isTangentAt_curveTangent hα hs,
    isTangentAt_curvePrincipalNormal hc hα hs, isTangentAt_curveBinormal hc α s,
    spaceFormInner_curveTangent_self hα hs,
    spaceFormInner_curveTangent_curvePrincipalNormal hα hs,
    spaceFormInner_curveTangent_curveBinormal hc α s,
    spaceFormInner_curvePrincipalNormal_self hc hα hs,
    spaceFormInner_curvePrincipalNormal_curveBinormal hc α s,
    spaceFormInner_curveBinormal_self hc hα hs,
    spaceFormInner_comm c (curveTangent α s) (α s), isTangentAt_curveTangent hα hs,
    spaceFormInner_comm c (curvePrincipalNormal c α s) (α s),
    isTangentAt_curvePrincipalNormal hc hα hs,
    spaceFormInner_comm c (curvePrincipalNormal c α s) (curveTangent α s),
    spaceFormInner_curveTangent_curvePrincipalNormal hα hs,
    spaceFormInner_curveBinormal_pos hc α s,
    spaceFormInner_curveBinormal_curveTangent hc α s,
    spaceFormInner_curveBinormal_curvePrincipalNormal hc α s]
  have hc2 : c ^ 2 = 1 := sq_eq_one_of_eq_neg_one_or_one hc
  linear_combination (c * spaceFormInner c v (α s) ^ 2) * hc2

end FrameAlgebra

/-! ### 3. Higher Regularity of Frenet Invariants -/

section Regularity

private lemma contDiffOn_spaceFormInner {n : WithTop ℕ∞} {c : ℝ} {f g : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hf : ContDiffOn ℝ n f I) (hg : ContDiffOn ℝ n g I) :
    ContDiffOn ℝ n (fun s ↦ spaceFormInner c (f s) (g s)) I := by
  have hfi := contDiffOn_pi.mp hf
  have hgi := contDiffOn_pi.mp hg
  have heq : (fun s ↦ spaceFormInner c (f s) (g s)) =
      fun s ↦ f s 0 * g s 0 + f s 1 * g s 1 + f s 2 * g s 2 + c * f s 3 * g s 3 := by
    funext s; exact spaceFormInner_three_apply c (f s) (g s)
  rw [heq]
  exact ((((hfi 0).mul (hgi 0)).add ((hfi 1).mul (hgi 1))).add
    ((hfi 2).mul (hgi 2))).add ((contDiffOn_const.mul (hfi 3)).mul (hgi 3))

private lemma contDiffOn_signedCross4 {n : WithTop ℕ∞} {ε : Fin 4 → ℝ}
    {x y z : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hx : ContDiffOn ℝ n x I) (hy : ContDiffOn ℝ n y I) (hz : ContDiffOn ℝ n z I) :
    ContDiffOn ℝ n (fun s ↦ PseudoEuclidean.signedCross4 ε (x s) (y s) (z s)) I := by
  have hxi := contDiffOn_pi.mp hx
  have hyi := contDiffOn_pi.mp hy
  have hzi := contDiffOn_pi.mp hz
  refine contDiffOn_pi.mpr fun k ↦ ?_
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, PseudoEuclidean.signedCross4_apply_zero]
    exact contDiffOn_const.mul (((((((hxi 1).mul (hyi 2)).mul (hzi 3)).sub
      (((hxi 1).mul (hyi 3)).mul (hzi 2))).sub
      (((hxi 2).mul (hyi 1)).mul (hzi 3))).add
      (((hxi 2).mul (hyi 3)).mul (hzi 1))).add
      (((hxi 3).mul (hyi 1)).mul (hzi 2)) |>.sub
      (((hxi 3).mul (hyi 2)).mul (hzi 1)))
  · simp only [Fin.mk_one, Fin.isValue, PseudoEuclidean.signedCross4_apply_one]
    exact (contDiffOn_const.mul (((((((hxi 0).mul (hyi 2)).mul (hzi 3)).sub
      (((hxi 0).mul (hyi 3)).mul (hzi 2))).sub
      (((hxi 2).mul (hyi 0)).mul (hzi 3))).add
      (((hxi 2).mul (hyi 3)).mul (hzi 0))).add
      (((hxi 3).mul (hyi 0)).mul (hzi 2)) |>.sub
      (((hxi 3).mul (hyi 2)).mul (hzi 0)))).neg
  · simp only [Fin.reduceFinMk, Fin.isValue, PseudoEuclidean.signedCross4_apply_two]
    exact contDiffOn_const.mul (((((((hxi 0).mul (hyi 1)).mul (hzi 3)).sub
      (((hxi 0).mul (hyi 3)).mul (hzi 1))).sub
      (((hxi 1).mul (hyi 0)).mul (hzi 3))).add
      (((hxi 1).mul (hyi 3)).mul (hzi 0))).add
      (((hxi 3).mul (hyi 0)).mul (hzi 1)) |>.sub
      (((hxi 3).mul (hyi 1)).mul (hzi 0)))
  · simp only [Fin.reduceFinMk, Fin.isValue, PseudoEuclidean.signedCross4_apply_three]
    exact (contDiffOn_const.mul (((((((hxi 0).mul (hyi 1)).mul (hzi 2)).sub
      (((hxi 0).mul (hyi 2)).mul (hzi 1))).sub
      (((hxi 1).mul (hyi 0)).mul (hzi 2))).add
      (((hxi 1).mul (hyi 2)).mul (hzi 0))).add
      (((hxi 2).mul (hyi 0)).mul (hzi 1)) |>.sub
      (((hxi 2).mul (hyi 1)).mul (hzi 0)))).neg

/-- `spaceFormTorsion` equals `⟨N', B⟩_c` when `c ∈ {-1, 1}`. -/
theorem spaceFormTorsion_eq_inner_deriv {c : ℝ} (hc : c = -1 ∨ c = 1) (α : ℝ → Fin 4 → ℝ)
    (s : ℝ) :
    spaceFormTorsion c α s =
      spaceFormInner c (deriv (curvePrincipalNormal c α) s) (curveBinormal c α s) := by
  rw [spaceFormTorsion_def, spaceFormCovDeriv_def, spaceFormInner_sub_left,
    spaceFormInner_smul_left, spaceFormInner_comm c (α s), spaceFormInner_curveBinormal_pos hc,
    mul_zero, sub_zero]

namespace IsFrenetCurveOn

/-- `curveCovAccel c α` is `C^2` on `I`. -/
theorem contDiffOn_curveCovAccel {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : ContDiffOn ℝ 2 (curveCovAccel c α) I := by
  have hd2 : ContDiffOn ℝ 2 (deriv (deriv α)) I :=
    hα.contDiffOn_curveTangent.deriv_of_isOpen hα.isOpen (by norm_num)
  have hsum : ContDiffOn ℝ 2 (fun s ↦ deriv (deriv α) s + c • α s) I :=
    hd2.add ((hα.contDiffOn.of_le (by norm_num)).const_smul c)
  exact hsum.congr fun s hs ↦ curveCovAccel_eq hα s hs

/-- `curveCovAccel c α` is differentiable on `I`. -/
theorem differentiableOn_curveCovAccel {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : DifferentiableOn ℝ (curveCovAccel c α) I :=
  hα.contDiffOn_curveCovAccel.differentiableOn (by norm_num)

/-- `spaceFormCurvature c α` is `C^2` on `I`. -/
theorem contDiffOn_spaceFormCurvature {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : ContDiffOn ℝ 2 (spaceFormCurvature c α) I := by
  have hsq : ContDiffOn ℝ 2
      (fun s ↦ spaceFormInner c (curveCovAccel c α s) (curveCovAccel c α s)) I :=
    contDiffOn_spaceFormInner hα.contDiffOn_curveCovAccel hα.contDiffOn_curveCovAccel
  exact hsq.sqrt fun s hs ↦ (Real.sqrt_pos.mp (hα.curvature_pos hs)).ne'

/-- `spaceFormCurvature c α` is differentiable on `I`. -/
theorem differentiableOn_spaceFormCurvature {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : DifferentiableOn ℝ (spaceFormCurvature c α) I :=
  hα.contDiffOn_spaceFormCurvature.differentiableOn (by norm_num)

/-- `spaceFormCurvature c α` is differentiable at every `s ∈ I`. -/
theorem differentiableAt_spaceFormCurvature {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (spaceFormCurvature c α) s :=
  hα.differentiableOn_spaceFormCurvature.differentiableAt (hα.isOpen.mem_nhds hs)

/-- `deriv (spaceFormCurvature c α)` is `C^1` on `I`. -/
theorem contDiffOn_deriv_spaceFormCurvature {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : ContDiffOn ℝ 1 (deriv (spaceFormCurvature c α)) I :=
  hα.contDiffOn_spaceFormCurvature.deriv_of_isOpen hα.isOpen (by norm_num)

/-- `deriv (spaceFormCurvature c α)` is differentiable on `I`. -/
theorem differentiableOn_deriv_spaceFormCurvature {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : DifferentiableOn ℝ (deriv (spaceFormCurvature c α)) I :=
  hα.contDiffOn_deriv_spaceFormCurvature.differentiableOn one_ne_zero

/-- `curvePrincipalNormal c α` is `C^2` on `I`. -/
theorem contDiffOn_curvePrincipalNormal {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : ContDiffOn ℝ 2 (curvePrincipalNormal c α) I :=
  (hα.contDiffOn_spaceFormCurvature.inv fun _ hs ↦ hα.curvature_ne_zero hs).smul
    hα.contDiffOn_curveCovAccel

/-- `curvePrincipalNormal c α` is differentiable on `I`. -/
theorem differentiableOn_curvePrincipalNormal {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : DifferentiableOn ℝ (curvePrincipalNormal c α) I :=
  hα.contDiffOn_curvePrincipalNormal.differentiableOn (by norm_num)

/-- `curvePrincipalNormal c α` is differentiable at every `s ∈ I`. -/
theorem differentiableAt_curvePrincipalNormal {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (curvePrincipalNormal c α) s :=
  hα.differentiableOn_curvePrincipalNormal.differentiableAt (hα.isOpen.mem_nhds hs)

/-- `curveBinormal c α` is `C^2` on `I`. -/
theorem contDiffOn_curveBinormal {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : ContDiffOn ℝ 2 (curveBinormal c α) I :=
  contDiffOn_signedCross4 (hα.contDiffOn.of_le (by norm_num))
    (hα.contDiffOn_curveTangent.of_le (by norm_num)) hα.contDiffOn_curvePrincipalNormal

/-- `curveBinormal c α` is differentiable on `I`. -/
theorem differentiableOn_curveBinormal {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) : DifferentiableOn ℝ (curveBinormal c α) I :=
  hα.contDiffOn_curveBinormal.differentiableOn (by norm_num)

/-- `curveBinormal c α` is differentiable at every `s ∈ I`. -/
theorem differentiableAt_curveBinormal {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (curveBinormal c α) s :=
  hα.differentiableOn_curveBinormal.differentiableAt (hα.isOpen.mem_nhds hs)

/-- `spaceFormTorsion c α` is `C^1` on `I` when `c ∈ {-1, 1}`. -/
theorem contDiffOn_spaceFormTorsion {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) : ContDiffOn ℝ 1 (spaceFormTorsion c α) I := by
  have hdN : ContDiffOn ℝ 1 (deriv (curvePrincipalNormal c α)) I :=
    hα.contDiffOn_curvePrincipalNormal.deriv_of_isOpen hα.isOpen (by norm_num)
  have hB1 : ContDiffOn ℝ 1 (curveBinormal c α) I :=
    hα.contDiffOn_curveBinormal.of_le (by norm_num)
  exact (contDiffOn_spaceFormInner hdN hB1).congr fun s _ ↦
    spaceFormTorsion_eq_inner_deriv hc α s

/-- `spaceFormTorsion c α` is differentiable on `I` when `c ∈ {-1, 1}`. -/
theorem differentiableOn_spaceFormTorsion {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) : DifferentiableOn ℝ (spaceFormTorsion c α) I :=
  (hα.contDiffOn_spaceFormTorsion hc).differentiableOn one_ne_zero

end IsFrenetCurveOn

end Regularity

/-! ### 4. Space-Form Frenet–Serret Equations and Constancy Helpers -/

section FrenetSerretEquations

/-- First intrinsic Frenet–Serret equation: `∇_{α'} T = κ N`. -/
theorem frenet_covDeriv_tangent {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormCovDeriv c α (curveTangent α) s =
      spaceFormCurvature c α s • curvePrincipalNormal c α s := by
  rw [curvePrincipalNormal_def, smul_inv_smul₀ (hα.curvature_ne_zero hs)]; rfl

/-- First ambient Frenet–Serret derivative: `HasDerivAt T (κ N - c α) s`. -/
theorem hasDerivAt_curveTangent {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (curveTangent α)
      (spaceFormCurvature c α s • curvePrincipalNormal c α s - c • α s) s := by
  have hd := (hα.differentiableAt_curveTangent hs).hasDerivAt
  have heq : deriv (curveTangent α) s =
      spaceFormCurvature c α s • curvePrincipalNormal c α s - c • α s := by
    rw [← frenet_covDeriv_tangent hα hs]
    change deriv (deriv α) s = curveCovAccel c α s - c • α s
    rw [curveCovAccel_eq hα s hs]; abel
  rwa [← heq]

/-- Second intrinsic Frenet–Serret equation: `∇_{α'} N = -κ T + τ B`. -/
theorem frenet_covDeriv_principalNormal {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormCovDeriv c α (curvePrincipalNormal c α) s =
      -(spaceFormCurvature c α s) • curveTangent α s +
        spaceFormTorsion c α s • curveBinormal c α s := by
  set D := spaceFormCovDeriv c α (curvePrincipalNormal c α) s
  have hαD : spaceFormInner c D (α s) = 0 := by
    rw [spaceFormInner_comm]
    exact isTangentAt_spaceFormCovDeriv hc (V := curvePrincipalNormal c α) (hα.mem_quadric hs)
  have hTD : spaceFormInner c D (curveTangent α s) = -spaceFormCurvature c α s := by
    have hd := hasDerivAt_spaceFormInner_of_isTangentAt
      (hα.differentiableAt_curveTangent hs) (hα.differentiableAt_curvePrincipalNormal hs)
      (isTangentAt_curveTangent hα hs) (isTangentAt_curvePrincipalNormal hc hα hs)
    have hev : (fun u ↦ spaceFormInner c (curveTangent α u) (curvePrincipalNormal c α u)) =ᶠ[nhds s]
        (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun u hu ↦
        spaceFormInner_curveTangent_curvePrincipalNormal hα hu
    have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℝ))
    rw [frenet_covDeriv_tangent hα hs, spaceFormInner_smul_left,
      spaceFormInner_curvePrincipalNormal_self hc hα hs, mul_one,
      spaceFormInner_comm c (curveTangent α s) D] at h0
    linarith
  have hND : spaceFormInner c D (curvePrincipalNormal c α s) = 0 := by
    have hNd := hα.differentiableAt_curvePrincipalNormal hs
    have hNT := isTangentAt_curvePrincipalNormal hc hα hs
    have hd := hasDerivAt_spaceFormInner_of_isTangentAt hNd hNd hNT hNT
    have hev : (fun u ↦ spaceFormInner c (curvePrincipalNormal c α u)
        (curvePrincipalNormal c α u)) =ᶠ[nhds s] (fun _ ↦ (1 : ℝ)) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun u hu ↦
        spaceFormInner_curvePrincipalNormal_self hc hα hu
    have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (1 : ℝ))
    rw [spaceFormInner_comm c (curvePrincipalNormal c α s) D] at h0
    linarith
  have hBD : spaceFormInner c D (curveBinormal c α s) = spaceFormTorsion c α s := rfl
  rw [eq_basis_expansion_frenet hc hα hs D, hαD, hTD, hND, hBD]
  simp only [mul_zero, zero_smul, zero_add, add_zero, neg_smul]

/-- Second ambient Frenet–Serret derivative: `HasDerivAt N (-κ T + τ B) s`. -/
theorem hasDerivAt_curvePrincipalNormal {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (curvePrincipalNormal c α)
      (-(spaceFormCurvature c α s) • curveTangent α s +
        spaceFormTorsion c α s • curveBinormal c α s) s := by
  have hNd := (hα.differentiableAt_curvePrincipalNormal hs).hasDerivAt
  have htan : ∀ᶠ u in nhds s, IsTangentAt c (α u) (curvePrincipalNormal c α u) :=
    Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun u hu ↦
      isTangentAt_curvePrincipalNormal hc hα hu
  have heq := deriv_eq_spaceFormCovDeriv_sub (hα.hasDerivAt hs) hNd htan
  rw [show deriv α s = curveTangent α s from rfl,
    spaceFormInner_curveTangent_curvePrincipalNormal hα hs, mul_zero,
    zero_smul, sub_zero, frenet_covDeriv_principalNormal hc hα hs] at heq
  rwa [← heq]

/-- Third intrinsic Frenet–Serret equation: `∇_{α'} B = -τ N`. -/
theorem frenet_covDeriv_binormal {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormCovDeriv c α (curveBinormal c α) s =
      -(spaceFormTorsion c α s) • curvePrincipalNormal c α s := by
  set D := spaceFormCovDeriv c α (curveBinormal c α) s
  have hαD : spaceFormInner c D (α s) = 0 := by
    rw [spaceFormInner_comm]
    exact isTangentAt_spaceFormCovDeriv hc (V := curveBinormal c α) (hα.mem_quadric hs)
  have hTD : spaceFormInner c D (curveTangent α s) = 0 := by
    have hd := hasDerivAt_spaceFormInner_of_isTangentAt
      (hα.differentiableAt_curveTangent hs) (hα.differentiableAt_curveBinormal hs)
      (isTangentAt_curveTangent hα hs) (isTangentAt_curveBinormal hc α s)
    have hev : (fun u ↦ spaceFormInner c (curveTangent α u) (curveBinormal c α u)) =ᶠ[nhds s]
        (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ _ ↦
        spaceFormInner_curveTangent_curveBinormal hc α _
    have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℝ))
    rw [frenet_covDeriv_tangent hα hs, spaceFormInner_smul_left,
      spaceFormInner_curvePrincipalNormal_curveBinormal hc α s, mul_zero, zero_add,
      spaceFormInner_comm] at h0
    exact h0
  have hND : spaceFormInner c D (curvePrincipalNormal c α s) = -spaceFormTorsion c α s := by
    have hd := hasDerivAt_spaceFormInner_of_isTangentAt
      (hα.differentiableAt_curvePrincipalNormal hs) (hα.differentiableAt_curveBinormal hs)
      (isTangentAt_curvePrincipalNormal hc hα hs) (isTangentAt_curveBinormal hc α s)
    have hev : (fun u ↦ spaceFormInner c (curvePrincipalNormal c α u)
        (curveBinormal c α u)) =ᶠ[nhds s] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ _ ↦
        spaceFormInner_curvePrincipalNormal_curveBinormal hc α _
    have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℝ))
    rw [← spaceFormTorsion_def, spaceFormInner_comm c (curvePrincipalNormal c α s) D] at h0
    linarith
  have hBD : spaceFormInner c D (curveBinormal c α s) = 0 := by
    have hBd := hα.differentiableAt_curveBinormal hs
    have hBT := isTangentAt_curveBinormal hc α s
    have hd := hasDerivAt_spaceFormInner_of_isTangentAt hBd hBd hBT hBT
    have hev : (fun u ↦ spaceFormInner c (curveBinormal c α u) (curveBinormal c α u)) =ᶠ[nhds s]
        (fun _ ↦ (1 : ℝ)) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun u hu ↦
        spaceFormInner_curveBinormal_self hc hα hu
    have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (1 : ℝ))
    rw [spaceFormInner_comm c (curveBinormal c α s) D] at h0
    linarith
  rw [eq_basis_expansion_frenet hc hα hs D, hαD, hTD, hND, hBD]
  simp only [mul_zero, zero_smul, zero_add, add_zero]

/-- Third ambient Frenet–Serret derivative: `HasDerivAt B (-τ N) s`. -/
theorem hasDerivAt_curveBinormal {c : ℝ} (hc : c = -1 ∨ c = 1) {α : ℝ → Fin 4 → ℝ}
    {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (curveBinormal c α) (-(spaceFormTorsion c α s) • curvePrincipalNormal c α s) s := by
  have hBd := (hα.differentiableAt_curveBinormal hs).hasDerivAt
  have htan : ∀ᶠ u in nhds s, IsTangentAt c (α u) (curveBinormal c α u) :=
    Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) fun _ _ ↦ isTangentAt_curveBinormal hc α _
  have heq := deriv_eq_spaceFormCovDeriv_sub (hα.hasDerivAt hs) hBd htan
  rw [show deriv α s = curveTangent α s from rfl,
    spaceFormInner_curveTangent_curveBinormal hc α s, mul_zero, zero_smul,
    sub_zero, frenet_covDeriv_binormal hc hα hs] at heq
  rwa [← heq]

/-- Norm-squared relation `⟨N'(s), N'(s)⟩_c = κ(s)^2 + τ(s)^2`. -/
theorem spaceFormInner_self_deriv_curvePrincipalNormal {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (deriv (curvePrincipalNormal c α) s) (deriv (curvePrincipalNormal c α) s) =
      spaceFormCurvature c α s ^ 2 + spaceFormTorsion c α s ^ 2 := by
  rw [(hasDerivAt_curvePrincipalNormal hc hα hs).deriv]
  simp only [spaceFormInner_add_left, spaceFormInner_add_right, spaceFormInner_smul_left,
    spaceFormInner_smul_right]
  rw [spaceFormInner_curveTangent_self hα hs, spaceFormInner_curveTangent_curveBinormal hc α s,
    spaceFormInner_curveBinormal_curveTangent hc α s, spaceFormInner_curveBinormal_self hc hα hs]
  ring

/-- Constancy of a function with zero derivative on an open connected domain `I`. -/
theorem exists_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hopen : IsOpen I) (hconn : IsConnected I) {f : ℝ → E}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) : ∃ v : E, ∀ s ∈ I, f s = v :=
  hopen.exists_is_const_of_deriv_eq_zero hconn.isPreconnected
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hf s hs).deriv)

/-- Two values of a function with zero derivative on an open connected domain `I` agree. -/
theorem eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hopen : IsOpen I) (hconn : IsConnected I) {f : ℝ → E}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ := by
  obtain ⟨v, hv⟩ := exists_const_of_hasDerivAt_zero hopen hconn hf
  rw [hv s₁ hs₁, hv s₂ hs₂]

/-- Constancy helper specialized to the domain `I` of a Frenet curve. -/
theorem IsFrenetCurveOn.exists_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    {f : ℝ → E} (hf : ∀ s ∈ I, HasDerivAt f 0 s) : ∃ v : E, ∀ s ∈ I, f s = v :=
  Papers.arxiv_2411_19501.exists_const_of_hasDerivAt_zero hα.isOpen hα.isConnected hf

/-- Pointwise equality helper specialized to the domain `I` of a Frenet curve. -/
theorem IsFrenetCurveOn.eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    {f : ℝ → E} (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ :=
  Papers.arxiv_2411_19501.eq_of_hasDerivAt_zero hα.isOpen hα.isConnected hf hs₁ hs₂

end FrenetSerretEquations

/-! ### 5. Osculating Center, Derivative Identities, and Umbilical Slice Contact -/

section OsculatingCenter

/-- Binormal coefficient `κ' / (κ^2 τ)` of the osculating surface center. -/
noncomputable def osculatingRatio (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  deriv (spaceFormCurvature c α) s / (spaceFormCurvature c α s ^ 2 * spaceFormTorsion c α s)

/-- Definitional unfolding of `osculatingRatio`. -/
theorem osculatingRatio_def (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    osculatingRatio c α s =
      deriv (spaceFormCurvature c α) s / (spaceFormCurvature c α s ^ 2 * spaceFormTorsion c α s) :=
  rfl

/-- When `τ ≠ 0` on `I` and `c ∈ {-1, 1}`, `osculatingRatio c α` is `C^1` on `I`. -/
theorem IsFrenetCurveOn.contDiffOn_osculatingRatio {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    (hτ : ∀ s ∈ I, spaceFormTorsion c α s ≠ 0) :
    ContDiffOn ℝ 1 (osculatingRatio c α) I := by
  have hκ1 : ContDiffOn ℝ 1 (spaceFormCurvature c α) I :=
    hα.contDiffOn_spaceFormCurvature.of_le (by norm_num)
  have hden : ContDiffOn ℝ 1 (fun s ↦ spaceFormCurvature c α s ^ 2 * spaceFormTorsion c α s) I :=
    (hκ1.pow 2).mul (hα.contDiffOn_spaceFormTorsion hc)
  exact hα.contDiffOn_deriv_spaceFormCurvature.div hden fun s hs ↦
    mul_ne_zero (pow_ne_zero 2 (hα.curvature_ne_zero hs)) (hτ s hs)

/-- When `τ ≠ 0` on `I` and `c ∈ {-1, 1}`, `osculatingRatio c α` is differentiable on `I`. -/
theorem IsFrenetCurveOn.differentiableOn_osculatingRatio {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    (hτ : ∀ s ∈ I, spaceFormTorsion c α s ≠ 0) :
    DifferentiableOn ℝ (osculatingRatio c α) I :=
  (hα.contDiffOn_osculatingRatio hc hτ).differentiableOn one_ne_zero

/-- Osculating surface center `β(s) = α(s) + κ(s)⁻¹ N(s) - (κ'(s) / (κ(s)^2 τ(s))) B(s)`. -/
noncomputable def spaceFormOsculatingCenter (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  α s + (spaceFormCurvature c α s)⁻¹ • curvePrincipalNormal c α s -
    osculatingRatio c α s • curveBinormal c α s

/-- Definitional unfolding of `spaceFormOsculatingCenter`. -/
theorem spaceFormOsculatingCenter_def (c : ℝ) (α : ℝ → Fin 4 → ℝ) (s : ℝ) :
    spaceFormOsculatingCenter c α s =
      α s + (spaceFormCurvature c α s)⁻¹ • curvePrincipalNormal c α s -
        osculatingRatio c α s • curveBinormal c α s := rfl

/-- Pairing `α(s)` with `spaceFormOsculatingCenter c α s` equals `c`. -/
theorem spaceFormInner_quadric_spaceFormOsculatingCenter {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (α s) (spaceFormOsculatingCenter c α s) = c := by
  rw [spaceFormOsculatingCenter_def, spaceFormInner_sub_right, spaceFormInner_add_right,
    spaceFormInner_smul_right, spaceFormInner_smul_right, (hα.mem_quadric hs).1,
    isTangentAt_curvePrincipalNormal hc hα hs, isTangentAt_curveBinormal hc α s]
  ring

/-- Self inner product of `spaceFormOsculatingCenter c α s` equals
`c + 1 / κ(s)^2 + osculatingRatio c α s ^ 2`. -/
theorem spaceFormInner_self_spaceFormOsculatingCenter {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I) {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (spaceFormOsculatingCenter c α s) (spaceFormOsculatingCenter c α s) =
      c + 1 / spaceFormCurvature c α s ^ 2 + osculatingRatio c α s ^ 2 := by
  rw [spaceFormOsculatingCenter_def]
  simp only [spaceFormInner_sub_left, spaceFormInner_sub_right, spaceFormInner_add_left,
    spaceFormInner_add_right, spaceFormInner_smul_left, spaceFormInner_smul_right]
  rw [(hα.mem_quadric hs).1, isTangentAt_curvePrincipalNormal hc hα hs,
    isTangentAt_curveBinormal hc α s, spaceFormInner_comm c (curvePrincipalNormal c α s) (α s),
    isTangentAt_curvePrincipalNormal hc hα hs, spaceFormInner_curveBinormal_pos hc α s,
    spaceFormInner_curvePrincipalNormal_self hc hα hs,
    spaceFormInner_curvePrincipalNormal_curveBinormal hc α s,
    spaceFormInner_curveBinormal_curvePrincipalNormal hc α s,
    spaceFormInner_curveBinormal_self hc hα hs]
  ring

/-- Derivative formula (`HasDerivAt`) for `spaceFormOsculatingCenter`:
`β'(s) = (τ(s) / κ(s) - (κ'(s) / (κ(s)^2 τ(s)))') B(s)`. -/
theorem hasDerivAt_spaceFormOsculatingCenter {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    (hτ : ∀ u ∈ I, spaceFormTorsion c α u ≠ 0) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (spaceFormOsculatingCenter c α)
      ((spaceFormTorsion c α s / spaceFormCurvature c α s - deriv (osculatingRatio c α) s) •
        curveBinormal c α s) s := by
  let κ := spaceFormCurvature c α
  let τ := spaceFormTorsion c α
  let T := curveTangent α
  let N := curvePrincipalNormal c α
  let B := curveBinormal c α
  let ρ := osculatingRatio c α
  have hκ0 : κ s ≠ 0 := hα.curvature_ne_zero hs
  have hτ0 : τ s ≠ 0 := hτ s hs
  have hα_has : HasDerivAt α (T s) s := hα.hasDerivAt hs
  have hκ_has : HasDerivAt κ (deriv κ s) s :=
    (hα.differentiableAt_spaceFormCurvature hs).hasDerivAt
  have hκinv_has : HasDerivAt (fun u ↦ (κ u)⁻¹) (-deriv κ s / κ s ^ 2) s := hκ_has.inv hκ0
  have hN_has : HasDerivAt N (-κ s • T s + τ s • B s) s :=
    hasDerivAt_curvePrincipalNormal hc hα hs
  have hρ_has : HasDerivAt ρ (deriv ρ s) s :=
    ((hα.differentiableOn_osculatingRatio hc hτ).differentiableAt
      (hα.isOpen.mem_nhds hs)).hasDerivAt
  have hB_has : HasDerivAt B (-τ s • N s) s := hasDerivAt_curveBinormal hc hα hs
  have hcenter_has := (hα_has.add (hκinv_has.smul hN_has)).sub (hρ_has.smul hB_has)
  change HasDerivAt (fun u ↦ α u + (κ u)⁻¹ • N u - ρ u • B u) _ s
  refine hcenter_has.congr_deriv ?_
  have hT_coeff : (1 : ℝ) + (κ s)⁻¹ * (-κ s) = 0 := by field_simp [hκ0]; ring
  have hN_coeff : -deriv κ s / κ s ^ 2 - ρ s * (-τ s) = 0 := by
    dsimp only [κ, τ, ρ] at hκ0 hτ0 ⊢
    rw [osculatingRatio_def]; field_simp [hκ0, hτ0]; ring
  have hB_coeff : (κ s)⁻¹ * τ s - deriv ρ s = τ s / κ s - deriv ρ s := by ring
  rw [smul_add, smul_smul, smul_smul, smul_smul]
  calc
    T s + (((κ s)⁻¹ * (-κ s)) • T s + ((κ s)⁻¹ * τ s) • B s + (-deriv κ s / κ s ^ 2) • N s) -
        ((ρ s * (-τ s)) • N s + deriv ρ s • B s)
      = ((1 : ℝ) + (κ s)⁻¹ * (-κ s)) • T s +
          (-deriv κ s / κ s ^ 2 - ρ s * (-τ s)) • N s +
          ((κ s)⁻¹ * τ s - deriv ρ s) • B s := by module
    _ = (τ s / κ s - deriv ρ s) • B s := by
      rw [hT_coeff, hN_coeff, hB_coeff, zero_smul, zero_smul, zero_add, zero_add]

/-- Derivative formula (`deriv`) for `spaceFormOsculatingCenter`. -/
theorem deriv_spaceFormOsculatingCenter {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    (hτ : ∀ u ∈ I, spaceFormTorsion c α u ≠ 0) {s : ℝ} (hs : s ∈ I) :
    deriv (spaceFormOsculatingCenter c α) s =
      (spaceFormTorsion c α s / spaceFormCurvature c α s - deriv (osculatingRatio c α) s) •
        curveBinormal c α s :=
  (hasDerivAt_spaceFormOsculatingCenter hc hα hτ hs).deriv

/-- Derivative identity for `1 / κ^2 + (κ')^2 / (κ^4 τ^2)` along a Frenet curve with `τ ≠ 0`. -/
theorem hasDerivAt_umbilicalCurvatureInvariant {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hα : IsFrenetCurveOn c α I)
    (hτ : ∀ u ∈ I, spaceFormTorsion c α u ≠ 0) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt
      (fun u ↦ 1 / spaceFormCurvature c α u ^ 2 +
        deriv (spaceFormCurvature c α) u ^ 2 /
          (spaceFormCurvature c α u ^ 4 * spaceFormTorsion c α u ^ 2))
      (2 * osculatingRatio c α s *
        (deriv (osculatingRatio c α) s - spaceFormTorsion c α s / spaceFormCurvature c α s))
      s := by
  let κ := spaceFormCurvature c α
  let τ := spaceFormTorsion c α
  let ρ := osculatingRatio c α
  have hκ0 : κ s ≠ 0 := hα.curvature_ne_zero hs
  have hτ0 : τ s ≠ 0 := hτ s hs
  have hκ_has : HasDerivAt κ (deriv κ s) s :=
    (hα.differentiableAt_spaceFormCurvature hs).hasDerivAt
  have hρ_has : HasDerivAt ρ (deriv ρ s) s :=
    ((hα.differentiableOn_osculatingRatio hc hτ).differentiableAt
      (hα.isOpen.mem_nhds hs)).hasDerivAt
  have hterm1 : HasDerivAt (fun u ↦ 1 / κ u ^ 2) (-2 * deriv κ s / κ s ^ 3) s := by
    have hsq : HasDerivAt (fun u ↦ κ u ^ 2) (2 * κ s * deriv κ s) s := by
      simpa [mul_assoc] using hκ_has.fun_pow 2
    simpa [one_div] using (hsq.fun_inv (pow_ne_zero 2 hκ0)).congr_deriv (by field_simp [hκ0])
  have hterm2 : HasDerivAt (fun u ↦ ρ u ^ 2) (2 * ρ s * deriv ρ s) s := by
    simpa [mul_assoc] using hρ_has.fun_pow 2
  have heq : (fun u ↦ 1 / κ u ^ 2 + ρ u ^ 2) =
      fun u ↦ 1 / κ u ^ 2 + deriv κ u ^ 2 / (κ u ^ 4 * τ u ^ 2) := by
    funext u; dsimp [ρ]; rw [osculatingRatio_def, div_pow, mul_pow]; ring
  rw [← heq]
  refine (hterm1.add hterm2).congr_deriv ?_
  dsimp only [κ, τ, ρ] at hκ0 hτ0 ⊢
  rw [osculatingRatio_def]; field_simp [hκ0, hτ0]; ring

/-- Slice-contact Frenet relations along a Frenet curve contained in `umbilicalSlice 3 c a σ`. -/
theorem umbilicalSlice_frenet_relations {c : ℝ} (hc : c = -1 ∨ c = 1)
    {α : ℝ → Fin 4 → ℝ} {I : Set ℝ} {a : Fin 4 → ℝ} {σ : ℝ}
    (hα : IsFrenetCurveOn c α I) (hslice : ∀ u ∈ I, α u ∈ umbilicalSlice 3 c a σ)
    {s : ℝ} (hs : s ∈ I) :
    spaceFormInner c (curveTangent α s) a = 0 ∧
      (spaceFormCurvature c α s * spaceFormInner c (curvePrincipalNormal c α s) a - c * σ = 0) ∧
      (deriv (spaceFormCurvature c α) s * spaceFormInner c (curvePrincipalNormal c α s) a +
        spaceFormCurvature c α s * spaceFormTorsion c α s *
          spaceFormInner c (curveBinormal c α s) a = 0) := by
  have hT : ∀ r ∈ I, spaceFormInner c (curveTangent α r) a = 0 := fun r hr ↦ by
    have hd := hasDerivAt_spaceFormInner c (hα.hasDerivAt hr) (hasDerivAt_const r a)
    have hev : (fun u ↦ spaceFormInner c (α u) a) =ᶠ[nhds r] (fun _ ↦ σ) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hr) fun u hu ↦ (hslice u hu).2
    have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const r σ)
    rw [spaceFormInner_zero_right, add_zero] at h0
    exact h0
  have hN : ∀ r ∈ I,
      spaceFormCurvature c α r * spaceFormInner c (curvePrincipalNormal c α r) a - c * σ = 0 :=
    fun r hr ↦ by
      have hd := hasDerivAt_spaceFormInner c (hasDerivAt_curveTangent hα hr)
        (hasDerivAt_const r a)
      have hev : (fun u ↦ spaceFormInner c (curveTangent α u) a) =ᶠ[nhds r] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (hα.isOpen.mem_nhds hr) hT
      have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const r (0 : ℝ))
      rw [spaceFormInner_sub_left, spaceFormInner_smul_left, spaceFormInner_smul_left,
        (hslice r hr).2, spaceFormInner_zero_right, add_zero] at h0
      exact h0
  have hB :
      deriv (spaceFormCurvature c α) s * spaceFormInner c (curvePrincipalNormal c α s) a +
        spaceFormCurvature c α s * spaceFormTorsion c α s *
          spaceFormInner c (curveBinormal c α s) a = 0 := by
    have hκ_has : HasDerivAt (spaceFormCurvature c α) (deriv (spaceFormCurvature c α) s) s :=
      (hα.differentiableAt_spaceFormCurvature hs).hasDerivAt
    have hNa_has : HasDerivAt (fun u ↦ spaceFormInner c (curvePrincipalNormal c α u) a)
        (spaceFormTorsion c α s * spaceFormInner c (curveBinormal c α s) a) s := by
      have hd := hasDerivAt_spaceFormInner c (hasDerivAt_curvePrincipalNormal hc hα hs)
        (hasDerivAt_const s a)
      refine hd.congr_deriv ?_
      rw [spaceFormInner_add_left, spaceFormInner_smul_left, spaceFormInner_smul_left,
        hT s hs, mul_zero, zero_add, spaceFormInner_zero_right, add_zero]
    have hprod : HasDerivAt
        (fun u ↦ spaceFormCurvature c α u * spaceFormInner c (curvePrincipalNormal c α u) a -
          c * σ)
        (deriv (spaceFormCurvature c α) s * spaceFormInner c (curvePrincipalNormal c α s) a +
          spaceFormCurvature c α s *
            (spaceFormTorsion c α s * spaceFormInner c (curveBinormal c α s) a)) s :=
      (hκ_has.mul hNa_has).sub_const (c * σ)
    have hev : (fun u ↦ spaceFormCurvature c α u *
        spaceFormInner c (curvePrincipalNormal c α u) a - c * σ) =ᶠ[nhds s] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (hα.isOpen.mem_nhds hs) hN
    have h0 := (hprod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℝ))
    linarith
  exact ⟨hT s hs, hN s hs, hB⟩

end OsculatingCenter

/-! ### 6. Non-Vacuity Benchmarks in `𝕊³` and `ℍ³` -/

section Benchmarks

private lemma contDiff_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : ContDiff ℝ 4 f₀) (h₁ : ContDiff ℝ 4 f₁)
    (h₂ : ContDiff ℝ 4 f₂) (h₃ : ContDiff ℝ 4 f₃) :
    ContDiff ℝ 4 (fun t ↦ ![f₀ t, f₁ t, f₂ t, f₃ t]) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

private lemma hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ s : ℝ}
    (h₀ : HasDerivAt f₀ d₀ s) (h₁ : HasDerivAt f₁ d₁ s)
    (h₂ : HasDerivAt f₂ d₂ s) (h₃ : HasDerivAt f₃ d₃ s) :
    HasDerivAt (fun t ↦ ![f₀ t, f₁ t, f₂ t, f₃ t]) ![d₀, d₁, d₂, d₃] s := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

private lemma hasDerivAt_cos_mul (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.cos (b * t)) (-(a * b) * Real.sin (b * s)) s := by
  have h : HasDerivAt (fun t ↦ a * Real.cos (b * t)) (a * (-Real.sin (b * s) * (b * 1))) s :=
    ((Real.hasDerivAt_cos (b * s)).comp s ((hasDerivAt_id s).const_mul b)).const_mul a
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.sin (b * t)) (a * b * Real.cos (b * s)) s := by
  have h : HasDerivAt (fun t ↦ a * Real.sin (b * t)) (a * (Real.cos (b * s) * (b * 1))) s :=
    ((Real.hasDerivAt_sin (b * s)).comp s ((hasDerivAt_id s).const_mul b)).const_mul a
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_neg_sin_mul (b s : ℝ) :
    HasDerivAt (fun t ↦ -Real.sin (b * t)) (-b * Real.cos (b * s)) s := by
  have h : HasDerivAt (fun t ↦ -Real.sin (b * t)) (-(Real.cos (b * s) * (b * 1))) s :=
    ((Real.hasDerivAt_sin (b * s)).comp s ((hasDerivAt_id s).const_mul b)).neg
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_cos_one_mul (b s : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (b * t)) (-b * Real.sin (b * s)) s := by
  have h : HasDerivAt (fun t ↦ Real.cos (b * t)) (-Real.sin (b * s) * (b * 1)) s :=
    (Real.hasDerivAt_cos (b * s)).comp s ((hasDerivAt_id s).const_mul b)
  exact h.congr_deriv (by ring)

private noncomputable def sphBenchCurve (s : ℝ) : Fin 4 → ℝ :=
  ![(4 / 5 : ℝ) * Real.cos (5 / 4 * s), (4 / 5 : ℝ) * Real.sin (5 / 4 * s), 0, 3 / 5]

private noncomputable def hypBenchCurve (s : ℝ) : Fin 4 → ℝ :=
  ![(3 / 4 : ℝ) * Real.cos (4 / 3 * s), (3 / 4 : ℝ) * Real.sin (4 / 3 * s), 0, 5 / 4]

private noncomputable def sphHelixCurve (s : ℝ) : Fin 4 → ℝ :=
  ![(4 / 5 : ℝ) * Real.cos (3 / 4 * s), (4 / 5 : ℝ) * Real.sin (3 / 4 * s),
    (3 / 5 : ℝ) * Real.cos (4 / 3 * s), (3 / 5 : ℝ) * Real.sin (4 / 3 * s)]

private lemma hasDerivAt_sphBenchCurve (s : ℝ) :
    HasDerivAt sphBenchCurve ![-Real.sin (5 / 4 * s), Real.cos (5 / 4 * s), 0, 0] s :=
  hasDerivAt_vec4
    ((hasDerivAt_cos_mul (4 / 5) (5 / 4) s).congr_deriv (by ring))
    ((hasDerivAt_sin_mul (4 / 5) (5 / 4) s).congr_deriv (by ring))
    (hasDerivAt_const s 0) (hasDerivAt_const s (3 / 5))

private lemma hasDerivAt_deriv_sphBenchCurve (s : ℝ) :
    HasDerivAt (deriv sphBenchCurve)
      ![-(5 / 4) * Real.cos (5 / 4 * s), -(5 / 4) * Real.sin (5 / 4 * s), 0, 0] s := by
  have heq : deriv sphBenchCurve =
      fun u ↦ ![-Real.sin (5 / 4 * u), Real.cos (5 / 4 * u), 0, 0] :=
    funext fun u ↦ (hasDerivAt_sphBenchCurve u).deriv
  rw [heq]
  exact hasDerivAt_vec4
    ((hasDerivAt_neg_sin_mul (5 / 4) s).congr_deriv (by ring))
    ((hasDerivAt_cos_one_mul (5 / 4) s).congr_deriv (by ring))
    (hasDerivAt_const s 0) (hasDerivAt_const s 0)

/-- Non-vacuity benchmark in `𝕊³`: existence of a Frenet curve on `univ` lying on
`sphUmbilicalSurface ![0, 0, 0, 1] (3 / 5)` with `κ = 3 / 4`, illustrating the `c = 1` sign
in `umbilicalSlice_frenet_relations`. -/
theorem exists_sph_frenetCurve_slice_sign_witness :
    ∃ α : ℝ → Fin 4 → ℝ,
      IsFrenetCurveOn 1 α Set.univ ∧
      (∀ s : ℝ, α s ∈ sphUmbilicalSurface ![0, 0, 0, 1] (3 / 5)) ∧
      (∀ s : ℝ, spaceFormCurvature 1 α s = 3 / 4) ∧
      (∀ s : ℝ, spaceFormCurvature 1 α s *
        spaceFormInner 1 (curvePrincipalNormal 1 α s) ![0, 0, 0, 1] - (3 / 5 : ℝ) = 0) ∧
      (spaceFormCurvature 1 α 0 *
        spaceFormInner 1 (curvePrincipalNormal 1 α 0) ![0, 0, 0, 1] + (3 / 5 : ℝ) ≠ 0) := by
  have hcont : ContDiff ℝ 4 sphBenchCurve := contDiff_vec4
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    contDiff_const contDiff_const
  have hquad : ∀ s : ℝ, sphBenchCurve s ∈ spaceFormQuadric 3 1 := fun s ↦ by
    rw [mem_spaceFormQuadric_iff, spaceFormInner_three_apply]
    refine ⟨?_, fun h ↦ by norm_num at h⟩
    simp only [sphBenchCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (16 / 25 : ℝ) * Real.cos_sq_add_sin_sq (5 / 4 * s)
  have hunit : ∀ s : ℝ, spaceFormInner 1 (deriv sphBenchCurve s) (deriv sphBenchCurve s) = 1 :=
    fun s ↦ by
      rw [(hasDerivAt_sphBenchCurve s).deriv, spaceFormInner_three_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination Real.sin_sq_add_cos_sq (5 / 4 * s)
  have hcov : ∀ s : ℝ, curveCovAccel 1 sphBenchCurve s =
      ![-(9 / 20 : ℝ) * Real.cos (5 / 4 * s), -(9 / 20 : ℝ) * Real.sin (5 / 4 * s), 0, 3 / 5] :=
    fun s ↦ by
      have htan : ∀ᶠ u in nhds s, IsTangentAt 1 (sphBenchCurve u) (deriv sphBenchCurve u) :=
        Filter.Eventually.of_forall fun u ↦ isTangentAt_deriv_of_mem_spaceFormQuadric
          (Filter.Eventually.of_forall hquad)
          (hasDerivAt_sphBenchCurve u).differentiableAt.hasDerivAt
      rw [curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed
        (hasDerivAt_sphBenchCurve s).differentiableAt.hasDerivAt
        (hasDerivAt_deriv_sphBenchCurve s).differentiableAt.hasDerivAt htan (hunit s),
        (hasDerivAt_deriv_sphBenchCurve s).deriv]
      ext i; fin_cases i <;> simp [sphBenchCurve] <;> ring
  have hcurv : ∀ s : ℝ, spaceFormCurvature 1 sphBenchCurve s = 3 / 4 := fun s ↦ by
    rw [spaceFormCurvature_def, hcov s, spaceFormInner_three_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : (-(9 / 20 : ℝ) * Real.cos (5 / 4 * s)) * (-(9 / 20) * Real.cos (5 / 4 * s)) +
        (-(9 / 20) * Real.sin (5 / 4 * s)) * (-(9 / 20) * Real.sin (5 / 4 * s)) + 0 * 0 +
        1 * (3 / 5) * (3 / 5) = (3 / 4) ^ 2 := by
      linear_combination (81 / 400 : ℝ) * Real.cos_sq_add_sin_sq (5 / 4 * s)
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hfrenet : IsFrenetCurveOn 1 sphBenchCurve Set.univ :=
    ⟨isOpen_univ, isConnected_univ, hcont.contDiffOn,
      fun s _ ↦ hquad s, fun s _ ↦ hunit s, fun s _ ↦ by rw [hcurv s]; norm_num⟩
  have hslice : ∀ s : ℝ, sphBenchCurve s ∈ sphUmbilicalSurface ![0, 0, 0, 1] (3 / 5) := fun s ↦ by
    rw [mem_sphUmbilicalSurface_iff]
    exact ⟨hquad s, by rw [spaceFormInner_three_apply]; simp [sphBenchCurve]⟩
  have hrel : ∀ s : ℝ, spaceFormCurvature 1 sphBenchCurve s *
      spaceFormInner 1 (curvePrincipalNormal 1 sphBenchCurve s) ![0, 0, 0, 1] -
      (3 / 5 : ℝ) = 0 := fun s ↦ by
    simpa using (umbilicalSlice_frenet_relations (Or.inr rfl) hfrenet
      (fun u _ ↦ hslice u) (Set.mem_univ s)).2.1
  exact ⟨sphBenchCurve, hfrenet, hslice, hcurv, hrel, by have h0 := hrel 0; linarith⟩

private lemma hasDerivAt_sphHelixCurve (s : ℝ) :
    HasDerivAt sphHelixCurve ![-(3 / 5) * Real.sin (3 / 4 * s), (3 / 5) * Real.cos (3 / 4 * s),
      -(4 / 5) * Real.sin (4 / 3 * s), (4 / 5) * Real.cos (4 / 3 * s)] s :=
  hasDerivAt_vec4
    ((hasDerivAt_cos_mul (4 / 5) (3 / 4) s).congr_deriv (by ring))
    ((hasDerivAt_sin_mul (4 / 5) (3 / 4) s).congr_deriv (by ring))
    ((hasDerivAt_cos_mul (3 / 5) (4 / 3) s).congr_deriv (by ring))
    ((hasDerivAt_sin_mul (3 / 5) (4 / 3) s).congr_deriv (by ring))

private lemma hasDerivAt_deriv_sphHelixCurve (s : ℝ) :
    HasDerivAt (deriv sphHelixCurve)
      ![-(9 / 20) * Real.cos (3 / 4 * s), -(9 / 20) * Real.sin (3 / 4 * s),
        -(16 / 15) * Real.cos (4 / 3 * s), -(16 / 15) * Real.sin (4 / 3 * s)] s := by
  have heq : deriv sphHelixCurve = fun u ↦
      ![-(3 / 5) * Real.sin (3 / 4 * u), (3 / 5) * Real.cos (3 / 4 * u),
        -(4 / 5) * Real.sin (4 / 3 * u), (4 / 5) * Real.cos (4 / 3 * u)] :=
    funext fun u ↦ (hasDerivAt_sphHelixCurve u).deriv
  rw [heq]
  exact hasDerivAt_vec4
    ((hasDerivAt_sin_mul (-(3 / 5)) (3 / 4) s).congr_deriv (by ring))
    ((hasDerivAt_cos_mul (3 / 5) (3 / 4) s).congr_deriv (by ring))
    ((hasDerivAt_sin_mul (-(4 / 5)) (4 / 3) s).congr_deriv (by ring))
    ((hasDerivAt_cos_mul (4 / 5) (4 / 3) s).congr_deriv (by ring))

/-- Non-vacuity benchmark in `𝕊³` with nonvanishing torsion: existence of a Frenet curve on
`univ` with constant curvature `7 / 12` and `τ ^ 2 = 1` (`τ ≠ 0`). -/
theorem exists_sph_frenetCurve_nonzero_torsion :
    ∃ α : ℝ → Fin 4 → ℝ,
      IsFrenetCurveOn 1 α Set.univ ∧
      (∀ s : ℝ, spaceFormCurvature 1 α s = 7 / 12) ∧
      (∀ s : ℝ, spaceFormTorsion 1 α s ^ 2 = 1) := by
  have hcont : ContDiff ℝ 4 sphHelixCurve := contDiff_vec4
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hquad : ∀ s : ℝ, sphHelixCurve s ∈ spaceFormQuadric 3 1 := fun s ↦ by
    rw [mem_spaceFormQuadric_iff, spaceFormInner_three_apply]
    refine ⟨?_, fun h ↦ by norm_num at h⟩
    simp only [sphHelixCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (16 / 25 : ℝ) * Real.cos_sq_add_sin_sq (3 / 4 * s) +
      (9 / 25 : ℝ) * Real.cos_sq_add_sin_sq (4 / 3 * s)
  have hunit : ∀ s : ℝ, spaceFormInner 1 (deriv sphHelixCurve s) (deriv sphHelixCurve s) = 1 :=
    fun s ↦ by
      rw [(hasDerivAt_sphHelixCurve s).deriv, spaceFormInner_three_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq (3 / 4 * s) +
        (16 / 25 : ℝ) * Real.sin_sq_add_cos_sq (4 / 3 * s)
  have hcov : ∀ s : ℝ, curveCovAccel 1 sphHelixCurve s =
      ![(7 / 20 : ℝ) * Real.cos (3 / 4 * s), (7 / 20 : ℝ) * Real.sin (3 / 4 * s),
        -(7 / 15 : ℝ) * Real.cos (4 / 3 * s), -(7 / 15 : ℝ) * Real.sin (4 / 3 * s)] :=
    fun s ↦ by
      have htan : ∀ᶠ u in nhds s, IsTangentAt 1 (sphHelixCurve u) (deriv sphHelixCurve u) :=
        Filter.Eventually.of_forall fun u ↦ isTangentAt_deriv_of_mem_spaceFormQuadric
          (Filter.Eventually.of_forall hquad)
          (hasDerivAt_sphHelixCurve u).differentiableAt.hasDerivAt
      rw [curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed
        (hasDerivAt_sphHelixCurve s).differentiableAt.hasDerivAt
        (hasDerivAt_deriv_sphHelixCurve s).differentiableAt.hasDerivAt htan (hunit s),
        (hasDerivAt_deriv_sphHelixCurve s).deriv]
      ext i; fin_cases i <;> simp [sphHelixCurve] <;> ring
  have hcurv : ∀ s : ℝ, spaceFormCurvature 1 sphHelixCurve s = 7 / 12 := fun s ↦ by
    rw [spaceFormCurvature_def, hcov s, spaceFormInner_three_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : ((7 / 20 : ℝ) * Real.cos (3 / 4 * s)) * ((7 / 20) * Real.cos (3 / 4 * s)) +
        ((7 / 20) * Real.sin (3 / 4 * s)) * ((7 / 20) * Real.sin (3 / 4 * s)) +
        (-(7 / 15) * Real.cos (4 / 3 * s)) * (-(7 / 15) * Real.cos (4 / 3 * s)) +
        1 * (-(7 / 15) * Real.sin (4 / 3 * s)) * (-(7 / 15) * Real.sin (4 / 3 * s)) =
        (7 / 12) ^ 2 := by
      linear_combination (49 / 400 : ℝ) * Real.cos_sq_add_sin_sq (3 / 4 * s) +
        (49 / 225 : ℝ) * Real.cos_sq_add_sin_sq (4 / 3 * s)
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hfrenet : IsFrenetCurveOn 1 sphHelixCurve Set.univ :=
    ⟨isOpen_univ, isConnected_univ, hcont.contDiffOn,
      fun s _ ↦ hquad s, fun s _ ↦ hunit s, fun s _ ↦ by rw [hcurv s]; norm_num⟩
  have hN_fn : curvePrincipalNormal 1 sphHelixCurve = fun u ↦
      ![(3 / 5 : ℝ) * Real.cos (3 / 4 * u), (3 / 5 : ℝ) * Real.sin (3 / 4 * u),
        -(4 / 5 : ℝ) * Real.cos (4 / 3 * u), -(4 / 5 : ℝ) * Real.sin (4 / 3 * u)] := by
    funext u; rw [curvePrincipalNormal_def, hcurv u, hcov u]
    ext i; fin_cases i <;> simp <;> ring
  have hdN : ∀ s : ℝ, HasDerivAt (curvePrincipalNormal 1 sphHelixCurve)
      ![-(9 / 20) * Real.sin (3 / 4 * s), (9 / 20) * Real.cos (3 / 4 * s),
        (16 / 15) * Real.sin (4 / 3 * s), -(16 / 15) * Real.cos (4 / 3 * s)] s := fun s ↦ by
    rw [hN_fn]
    exact hasDerivAt_vec4
      ((hasDerivAt_cos_mul (3 / 5) (3 / 4) s).congr_deriv (by ring))
      ((hasDerivAt_sin_mul (3 / 5) (3 / 4) s).congr_deriv (by ring))
      ((hasDerivAt_cos_mul (-(4 / 5)) (4 / 3) s).congr_deriv (by ring))
      ((hasDerivAt_sin_mul (-(4 / 5)) (4 / 3) s).congr_deriv (by ring))
  refine ⟨sphHelixCurve, hfrenet, hcurv, fun s ↦ ?_⟩
  have hnorm := spaceFormInner_self_deriv_curvePrincipalNormal (Or.inr rfl) hfrenet (Set.mem_univ s)
  rw [(hdN s).deriv, spaceFormInner_three_apply, hcurv s] at hnorm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hnorm
  have hsq : (-(9 / 20 : ℝ) * Real.sin (3 / 4 * s)) * (-(9 / 20) * Real.sin (3 / 4 * s)) +
      ((9 / 20) * Real.cos (3 / 4 * s)) * ((9 / 20) * Real.cos (3 / 4 * s)) +
      ((16 / 15) * Real.sin (4 / 3 * s)) * ((16 / 15) * Real.sin (4 / 3 * s)) +
      1 * (-(16 / 15) * Real.cos (4 / 3 * s)) * (-(16 / 15) * Real.cos (4 / 3 * s)) =
      (7 / 12) ^ 2 + 1 := by
    linear_combination (81 / 400 : ℝ) * Real.sin_sq_add_cos_sq (3 / 4 * s) +
      (256 / 225 : ℝ) * Real.sin_sq_add_cos_sq (4 / 3 * s)
  linarith

private lemma hasDerivAt_hypBenchCurve (s : ℝ) :
    HasDerivAt hypBenchCurve ![-Real.sin (4 / 3 * s), Real.cos (4 / 3 * s), 0, 0] s :=
  hasDerivAt_vec4
    ((hasDerivAt_cos_mul (3 / 4) (4 / 3) s).congr_deriv (by ring))
    ((hasDerivAt_sin_mul (3 / 4) (4 / 3) s).congr_deriv (by ring))
    (hasDerivAt_const s 0) (hasDerivAt_const s (5 / 4))

private lemma hasDerivAt_deriv_hypBenchCurve (s : ℝ) :
    HasDerivAt (deriv hypBenchCurve)
      ![-(4 / 3) * Real.cos (4 / 3 * s), -(4 / 3) * Real.sin (4 / 3 * s), 0, 0] s := by
  have heq : deriv hypBenchCurve =
      fun u ↦ ![-Real.sin (4 / 3 * u), Real.cos (4 / 3 * u), 0, 0] :=
    funext fun u ↦ (hasDerivAt_hypBenchCurve u).deriv
  rw [heq]
  exact hasDerivAt_vec4
    ((hasDerivAt_neg_sin_mul (4 / 3) s).congr_deriv (by ring))
    ((hasDerivAt_cos_one_mul (4 / 3) s).congr_deriv (by ring))
    (hasDerivAt_const s 0) (hasDerivAt_const s 0)

/-- Non-vacuity benchmark in `ℍ³`: existence of a Frenet curve on `univ` lying on
`hypUmbilicalSurface ![0, 0, 0, 1] (-5 / 4)` with `κ = 5 / 3`. -/
theorem exists_hyp_frenetCurve_slice_witness :
    ∃ α : ℝ → Fin 4 → ℝ,
      IsFrenetCurveOn (-1) α Set.univ ∧
      (∀ s : ℝ, α s ∈ hypUmbilicalSurface ![0, 0, 0, 1] (-5 / 4)) ∧
      (∀ s : ℝ, spaceFormCurvature (-1) α s = 5 / 3) ∧
      (∀ s : ℝ, spaceFormCurvature (-1) α s *
        spaceFormInner (-1) (curvePrincipalNormal (-1) α s) ![0, 0, 0, 1] + (-5 / 4 : ℝ) = 0) := by
  have hcont : ContDiff ℝ 4 hypBenchCurve := contDiff_vec4
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    contDiff_const contDiff_const
  have hquad : ∀ s : ℝ, hypBenchCurve s ∈ spaceFormQuadric 3 (-1) := fun s ↦ by
    rw [mem_spaceFormQuadric_iff, spaceFormInner_three_apply]
    refine ⟨?_, fun _ ↦ by simp [hypBenchCurve]⟩
    simp only [hypBenchCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (9 / 16 : ℝ) * Real.cos_sq_add_sin_sq (4 / 3 * s)
  have hunit : ∀ s : ℝ, spaceFormInner (-1) (deriv hypBenchCurve s) (deriv hypBenchCurve s) = 1 :=
    fun s ↦ by
      rw [(hasDerivAt_hypBenchCurve s).deriv, spaceFormInner_three_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination Real.sin_sq_add_cos_sq (4 / 3 * s)
  have hcov : ∀ s : ℝ, curveCovAccel (-1) hypBenchCurve s =
      ![-(25 / 12 : ℝ) * Real.cos (4 / 3 * s), -(25 / 12 : ℝ) * Real.sin (4 / 3 * s),
        0, -(5 / 4)] := fun s ↦ by
    have htan : ∀ᶠ u in nhds s, IsTangentAt (-1) (hypBenchCurve u) (deriv hypBenchCurve u) :=
      Filter.Eventually.of_forall fun u ↦ isTangentAt_deriv_of_mem_spaceFormQuadric
        (Filter.Eventually.of_forall hquad)
        (hasDerivAt_hypBenchCurve u).differentiableAt.hasDerivAt
    rw [curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed
      (hasDerivAt_hypBenchCurve s).differentiableAt.hasDerivAt
      (hasDerivAt_deriv_hypBenchCurve s).differentiableAt.hasDerivAt htan (hunit s),
      (hasDerivAt_deriv_hypBenchCurve s).deriv]
    ext i; fin_cases i <;> simp [hypBenchCurve] <;> ring
  have hcurv : ∀ s : ℝ, spaceFormCurvature (-1) hypBenchCurve s = 5 / 3 := fun s ↦ by
    rw [spaceFormCurvature_def, hcov s, spaceFormInner_three_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : (-(25 / 12 : ℝ) * Real.cos (4 / 3 * s)) * (-(25 / 12) * Real.cos (4 / 3 * s)) +
        (-(25 / 12) * Real.sin (4 / 3 * s)) * (-(25 / 12) * Real.sin (4 / 3 * s)) + 0 * 0 +
        (-1) * (-(5 / 4)) * (-(5 / 4)) = (5 / 3) ^ 2 := by
      linear_combination (625 / 144 : ℝ) * Real.cos_sq_add_sin_sq (4 / 3 * s)
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hfrenet : IsFrenetCurveOn (-1) hypBenchCurve Set.univ :=
    ⟨isOpen_univ, isConnected_univ, hcont.contDiffOn,
      fun s _ ↦ hquad s, fun s _ ↦ hunit s, fun s _ ↦ by rw [hcurv s]; norm_num⟩
  have hslice : ∀ s : ℝ, hypBenchCurve s ∈ hypUmbilicalSurface ![0, 0, 0, 1] (-5 / 4) :=
    fun s ↦ by
      rw [mem_hypUmbilicalSurface_iff]
      exact ⟨hquad s, by rw [spaceFormInner_three_apply]; simp [hypBenchCurve]; norm_num⟩
  refine ⟨hypBenchCurve, hfrenet, hslice, hcurv, fun s ↦ ?_⟩
  simpa using (umbilicalSlice_frenet_relations (Or.inl rfl) hfrenet
    (fun u _ ↦ hslice u) (Set.mem_univ s)).2.1

end Benchmarks

end Papers.arxiv_2411_19501
