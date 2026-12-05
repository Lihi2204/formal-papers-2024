module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mahdi, Jan Sieber, Krasimira
   Tsaneva-Atanasova, "Alpha-Delta Transitions in Cortical Rhythms as grazing bifurcations",
   arXiv:2411.16449, https://arxiv.org/abs/2411.16449. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Filippov
public import Papers.arxiv_2411_16449.Equilibria

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Piecewise-Smooth Filippov Geometry and Reduced Feedback Subsystem

This module formalizes Section 3.4 (Part 1) of Mahdi, Sieber, and Tsaneva-Atanasova
(`arXiv:2411.16449`), analyzing the discontinuous $\epsilon = 0$ limit of the dimensionless
six-dimensional Jansen–Rit system `\eqref{nondimwitheps}` via Filippov theory and deriving the
four-dimensional negative-feedback subsystem `\eqref{y1dot}`–`\eqref{y2dot}`.

## Main declarations

* `Papers.arxiv_2411_16449.branchPhaseField`,
  `Papers.arxiv_2411_16449.singularPhaseField`,
  `Papers.arxiv_2411_16449.tendsto_nondimPhaseField_nhdsGT_zero`: piecewise-affine six-dimensional
  vector fields and convergence `nondimPhaseField Q ε x → singularPhaseField Q x` as `ε → 0⁺` off
  the three switching hyperplanes.
* `Papers.arxiv_2411_16449.switchFun1`, `Papers.arxiv_2411_16449.switchFun2`,
  `Papers.arxiv_2411_16449.switchFun3`, `Papers.arxiv_2411_16449.normalLin1`,
  `Papers.arxiv_2411_16449.normalLin2`, `Papers.arxiv_2411_16449.normalLin3`: switching
  functions $h_1, h_2, h_3$ and constant linear normal functionals $\nabla h_1, \nabla h_2,
  \nabla h_3$.
* `Papers.arxiv_2411_16449.discontPlane1`–`discontPlane3`,
  `Papers.arxiv_2411_16449.tangentPlane1`–`tangentPlane3`: codimension-$1$ discontinuity
  hyperplanes $D_1, D_2, D_3$ and codimension-$2$ tangency surfaces $D_1', D_2', D_3'$.
* `Papers.arxiv_2411_16449.not_isFilippovSliding_branchPhaseField1`–`3`,
  `Papers.arxiv_2411_16449.filippovSlidingRegion_discontPlane1_eq_empty`–`3`,
  `Papers.arxiv_2411_16449.filippovCrossingRegion_discontPlane1_eq`–`3`,
  `Papers.arxiv_2411_16449.filippovTangentSet_discontPlane1_eq`–`3`: proof via
  `PaperLib.Analysis.ODE.Filippov` that inertia forces normal continuity across every switching
  hyperplane, ruling out Filippov sliding (`filippovSlidingRegion = ∅`) and partitioning each
  $D_k$ into transversal crossing ($D_k \setminus D_k'$) and tangency ($D_k'$).
* `Papers.arxiv_2411_16449.erratum_paperTangentPlane1_counterexample`,
  `Papers.arxiv_2411_16449.disjoint_paperTangentPlane1Erratum_discontPlane1`: explicit
  counterexample and disjointness theorem for the sign-reversed formula
  $D_1' = \{(y, \dot y) : y_2 - y_3 = y_{0,1}, \dot y_2 = \dot y_3\}$ printed in the source text.
* `Papers.arxiv_2411_16449.paperSlidingVecErratum`,
  `Papers.arxiv_2411_16449.erratum_paperSlidingVec_counterexample`: explicit verification
  contrasting the swapped-weight Filippov sliding formula printed in Section 3.4 against the exact
  tangent sliding vector `ODE.filippovSlidingVec`.
* `Papers.arxiv_2411_16449.reducedPhaseField`,
  `Papers.arxiv_2411_16449.reducedLift`,
  `Papers.arxiv_2411_16449.isReducedFeedbackSolution_iff_sixDim_invariant`: four-dimensional
  negative-feedback subsystem `\eqref{y1dot}`–`\eqref{y2dot}` and exact invariant-manifold
  reduction theorem when $y_3 \equiv 2\alpha_2/G$ and $y_1 > y_{0,3}$.

## Source correspondence

* `main.tex`, Section 3.4:
  - Switching functions $h_1, h_2, h_3$ and discontinuity surfaces $D_1, D_2, D_3$:
    `switchFun1`–`3`, `discontPlane1`–`3`.
  - Inertial continuity of $\langle \nabla h_k, f_\pm \rangle$ and absence of sliding:
    `not_isFilippovSliding_branchPhaseField1`–`3`,
    `filippovSlidingRegion_discontPlane1_eq_empty`–`3`.
  - Codimension-$2$ tangency surfaces $D_1', D_2', D_3'$ and pseudo-equilibria:
    `tangentPlane1`–`3`, `filippovTangentSet_discontPlane1_eq`–`3`,
    `eqSaddle_phase_mem_tangentPlane3`, `eqHopfPseudo_phase_mem_tangentPlane1_and_tangentPlane2`.
  - Four-dimensional reduced system `\eqref{y1dot}`–`\eqref{y2dot}`: `reducedPhaseField`,
    `reducedLift`, `isReducedFeedbackSolution_iff_sixDim_invariant`.

## Formalization Notes

* In Section 3.4, the codimension-$2$ tangency set associated with
  $D_1 = \{y : y_3 - y_2 = y_{0,1}\}$ is written as
  $D_1' = \{(y, \dot y) : y_2 - y_3 = y_{0,1}, \dot y_2 = \dot y_3\}$, reversing the sign of
  $y_3 - y_2$. Because $y_{0,1} > 0$, this reversed-sign set is disjoint from $D_1$
  (`disjoint_paperTangentPlane1Erratum_discontPlane1`). The exact Filippov tangency set on $D_1$ is
  $D_1' = \{(y, \dot y) : y_3 - y_2 = y_{0,1}, \dot y_2 = \dot y_3\}$
  (`filippovTangentSet_discontPlane1_eq`, `erratum_paperTangentPlane1_counterexample`).
* In Section 3.4 (display following `h(x) = 0`), the general Filippov sliding vector field is
  printed with swapped scalar weights
  $\dot x = \frac{f_+(x) h'(x) f_+(x) - f_-(x) h'(x) f_-(x)}{h'(x) f_+(x) - h'(x) f_-(x)}$
  instead of
  $\frac{f_-(x) h'(x) f_+(x) - f_+(x) h'(x) f_-(x)}{h'(x) f_+(x) - h'(x) f_-(x)}$
  (`ODE.filippovSlidingVec`). Whenever $h'(x) f_+(x) + h'(x) f_-(x) \neq 0$, the printed formula
  satisfies $h'(x) \dot x = h'(x) f_+(x) + h'(x) f_-(x) \neq 0$ and fails tangency to
  $\{h = 0\}$ (`erratum_paperSlidingVec_counterexample`).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2411_16449

/-! ### 1. Piecewise-Affine Six-Dimensional Vector Fields and Singular Limit -/

/-- Six-dimensional piecewise-affine branch vector field on `Fin 6 → ℝ` obtained by fixing
the three binary activations `(u₁, u₂, u₃)` in `\eqref{nondimwitheps}`. -/
noncomputable def branchPhaseField (Q : NondimParams) (u1 u2 u3 : ℝ)
    (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![x 3,
    x 4,
    x 5,
    (2 / Q.G) * u1 - 2 * x 3 - x 0,
    2 * Q.bStar * Q.alpha4 * u2 - 2 * Q.bStar * x 4 - Q.bStar ^ 2 * x 1,
    (2 * Q.alpha2 / Q.G) * u3 - 2 * x 5 - x 2]

theorem branchPhaseField_def (Q : NondimParams) (u1 u2 u3 : ℝ) (x : Fin 6 → ℝ) :
    branchPhaseField Q u1 u2 u3 x =
      ![x 3,
        x 4,
        x 5,
        (2 / Q.G) * u1 - 2 * x 3 - x 0,
        2 * Q.bStar * Q.alpha4 * u2 - 2 * Q.bStar * x 4 - Q.bStar ^ 2 * x 1,
        (2 * Q.alpha2 / Q.G) * u3 - 2 * x 5 - x 2] := rfl

/-- Singular-limit (`ε = 0`) piecewise-smooth six-dimensional Jansen–Rit vector field. -/
noncomputable def singularPhaseField (Q : NondimParams) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  branchPhaseField Q
    (heaviside (x 2 - x 1 - Q.y01))
    (heaviside (x 0 - Q.y02))
    (heaviside (x 0 - Q.y03)) x

theorem singularPhaseField_def (Q : NondimParams) (x : Fin 6 → ℝ) :
    singularPhaseField Q x =
      branchPhaseField Q
        (heaviside (x 2 - x 1 - Q.y01))
        (heaviside (x 0 - Q.y02))
        (heaviside (x 0 - Q.y03)) x := rfl

/-! ### 2. Switching Functions, Normal Functionals, Hyperplanes, and Tangent Sets -/

/-- Switching function `h₁(y, v) = y₃ - y₂ - y_{0,1}` governing pyramidal activation `u₁`. -/
def switchFun1 (Q : NondimParams) (x : Fin 6 → ℝ) : ℝ := x 2 - x 1 - Q.y01

/-- Switching function `h₂(y, v) = y₁ - y_{0,2}` governing inhibitory activation `u₂`. -/
def switchFun2 (Q : NondimParams) (x : Fin 6 → ℝ) : ℝ := x 0 - Q.y02

/-- Switching function `h₃(y, v) = y₁ - y_{0,3}` governing excitatory-interneuron
activation `u₃`. -/
def switchFun3 (Q : NondimParams) (x : Fin 6 → ℝ) : ℝ := x 0 - Q.y03

theorem switchFun1_def (Q : NondimParams) (x : Fin 6 → ℝ) :
    switchFun1 Q x = x 2 - x 1 - Q.y01 := rfl

theorem switchFun2_def (Q : NondimParams) (x : Fin 6 → ℝ) :
    switchFun2 Q x = x 0 - Q.y02 := rfl

theorem switchFun3_def (Q : NondimParams) (x : Fin 6 → ℝ) :
    switchFun3 Q x = x 0 - Q.y03 := rfl

/-- Continuous linear gradient functional `∇h₁ : (Fin 6 → ℝ) →L[ℝ] ℝ`, `v ↦ v₃ - v₂`. -/
def normalCLM1 : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1

/-- Continuous linear gradient functional `∇h₂ : (Fin 6 → ℝ) →L[ℝ] ℝ`, `v ↦ v₁`. -/
def normalCLM2 : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0

/-- Continuous linear gradient functional `∇h₃ : (Fin 6 → ℝ) →L[ℝ] ℝ`, `v ↦ v₁`. -/
def normalCLM3 : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0

/-- Constant linear gradient functional `∇h₁ : (Fin 6 → ℝ) →ₗ[ℝ] ℝ`, `v ↦ v₃ - v₂`. -/
def normalLin1 : (Fin 6 → ℝ) →ₗ[ℝ] ℝ := normalCLM1.toLinearMap

/-- Constant linear gradient functional `∇h₂ : (Fin 6 → ℝ) →ₗ[ℝ] ℝ`, `v ↦ v₁`. -/
def normalLin2 : (Fin 6 → ℝ) →ₗ[ℝ] ℝ := normalCLM2.toLinearMap

/-- Constant linear gradient functional `∇h₃ : (Fin 6 → ℝ) →ₗ[ℝ] ℝ`, `v ↦ v₁`. -/
def normalLin3 : (Fin 6 → ℝ) →ₗ[ℝ] ℝ := normalCLM3.toLinearMap

@[simp] theorem normalCLM1_apply (v : Fin 6 → ℝ) : normalCLM1 v = v 2 - v 1 := rfl
@[simp] theorem normalCLM2_apply (v : Fin 6 → ℝ) : normalCLM2 v = v 0 := rfl
@[simp] theorem normalCLM3_apply (v : Fin 6 → ℝ) : normalCLM3 v = v 0 := rfl
@[simp] theorem normalLin1_apply (v : Fin 6 → ℝ) : normalLin1 v = v 2 - v 1 := rfl
@[simp] theorem normalLin2_apply (v : Fin 6 → ℝ) : normalLin2 v = v 0 := rfl
@[simp] theorem normalLin3_apply (v : Fin 6 → ℝ) : normalLin3 v = v 0 := rfl

theorem hasFDerivAt_switchFun1 (Q : NondimParams) (x : Fin 6 → ℝ) :
    HasFDerivAt (switchFun1 Q) normalCLM1 x := by
  have heq : switchFun1 Q = fun z : Fin 6 → ℝ ↦ normalCLM1 z + (-Q.y01) := by
    ext z
    simp [switchFun1_def]
    ring
  rw [heq]
  exact normalCLM1.hasFDerivAt.add_const (-Q.y01)

theorem hasFDerivAt_switchFun2 (Q : NondimParams) (x : Fin 6 → ℝ) :
    HasFDerivAt (switchFun2 Q) normalCLM2 x := by
  have heq : switchFun2 Q = fun z : Fin 6 → ℝ ↦ normalCLM2 z + (-Q.y02) := by
    ext z
    simp [switchFun2_def]
    ring
  rw [heq]
  exact normalCLM2.hasFDerivAt.add_const (-Q.y02)

theorem hasFDerivAt_switchFun3 (Q : NondimParams) (x : Fin 6 → ℝ) :
    HasFDerivAt (switchFun3 Q) normalCLM3 x := by
  have heq : switchFun3 Q = fun z : Fin 6 → ℝ ↦ normalCLM3 z + (-Q.y03) := by
    ext z
    simp [switchFun3_def]
    ring
  rw [heq]
  exact normalCLM3.hasFDerivAt.add_const (-Q.y03)

/-- Codimension-`1` discontinuity hyperplane `D₁ = {(y, v) : y₃ - y₂ = y_{0,1}}`. -/
def discontPlane1 (Q : NondimParams) : Set (Fin 6 → ℝ) := {x | switchFun1 Q x = 0}

/-- Codimension-`1` discontinuity hyperplane `D₂ = {(y, v) : y₁ = y_{0,2}}`. -/
def discontPlane2 (Q : NondimParams) : Set (Fin 6 → ℝ) := {x | switchFun2 Q x = 0}

/-- Codimension-`1` discontinuity hyperplane `D₃ = {(y, v) : y₁ = y_{0,3}}`. -/
def discontPlane3 (Q : NondimParams) : Set (Fin 6 → ℝ) := {x | switchFun3 Q x = 0}

@[simp, grind =]
theorem mem_discontPlane1_iff {Q : NondimParams} {x : Fin 6 → ℝ} :
    x ∈ discontPlane1 Q ↔ x 2 - x 1 = Q.y01 := by
  simp [discontPlane1, switchFun1_def, sub_eq_zero]

@[simp, grind =]
theorem mem_discontPlane2_iff {Q : NondimParams} {x : Fin 6 → ℝ} :
    x ∈ discontPlane2 Q ↔ x 0 = Q.y02 := by
  simp [discontPlane2, switchFun2_def, sub_eq_zero]

@[simp, grind =]
theorem mem_discontPlane3_iff {Q : NondimParams} {x : Fin 6 → ℝ} :
    x ∈ discontPlane3 Q ↔ x 0 = Q.y03 := by
  simp [discontPlane3, switchFun3_def, sub_eq_zero]

/-- Since `y_{0,3} < y_{0,2}`, the hyperplanes `D₂` and `D₃` are disjoint. -/
theorem disjoint_discontPlane2_discontPlane3 {Q : NondimParams} (hQ : Q.IsValid) :
    Disjoint (discontPlane2 Q) (discontPlane3 Q) := by
  rw [Set.disjoint_left]
  intro x hx2 hx3
  rw [mem_discontPlane2_iff] at hx2
  rw [mem_discontPlane3_iff] at hx3
  linarith [hQ.y03_lt_y02]

/-- Codimension-`2` tangency surface `D₁' = {(y, v) : y₃ - y₂ = y_{0,1}, v₂ = v₃}`. -/
def tangentPlane1 (Q : NondimParams) : Set (Fin 6 → ℝ) :=
  {x ∈ discontPlane1 Q | x 4 = x 5}

/-- Codimension-`2` tangency surface `D₂' = {(y, v) : y₁ = y_{0,2}, v₁ = 0}`. -/
def tangentPlane2 (Q : NondimParams) : Set (Fin 6 → ℝ) :=
  {x ∈ discontPlane2 Q | x 3 = 0}

/-- Codimension-`2` tangency surface `D₃' = {(y, v) : y₁ = y_{0,3}, v₁ = 0}`. -/
def tangentPlane3 (Q : NondimParams) : Set (Fin 6 → ℝ) :=
  {x ∈ discontPlane3 Q | x 3 = 0}

@[simp, grind =]
theorem mem_tangentPlane1_iff {Q : NondimParams} {x : Fin 6 → ℝ} :
    x ∈ tangentPlane1 Q ↔ x 2 - x 1 = Q.y01 ∧ x 4 = x 5 := by
  simp [tangentPlane1]

@[simp, grind =]
theorem mem_tangentPlane2_iff {Q : NondimParams} {x : Fin 6 → ℝ} :
    x ∈ tangentPlane2 Q ↔ x 0 = Q.y02 ∧ x 3 = 0 := by
  simp [tangentPlane2]

@[simp, grind =]
theorem mem_tangentPlane3_iff {Q : NondimParams} {x : Fin 6 → ℝ} :
    x ∈ tangentPlane3 Q ↔ x 0 = Q.y03 ∧ x 3 = 0 := by
  simp [tangentPlane3]

/-- Union `D = D₁' ∪ D₂' ∪ D₃'` of all codimension-`2` tangency surfaces in `Fin 6 → ℝ`. -/
def singularTangentUnion (Q : NondimParams) : Set (Fin 6 → ℝ) :=
  tangentPlane1 Q ∪ tangentPlane2 Q ∪ tangentPlane3 Q

/-- Off the three switching hyperplanes `D₁ ∪ D₂ ∪ D₃`, the smooth vector field
`nondimPhaseField Q ε x` converges to `singularPhaseField Q x` as `ε → 0⁺`. -/
theorem tendsto_nondimPhaseField_nhdsGT_zero {Q : NondimParams} (hQ : Q.IsValid)
    {x : Fin 6 → ℝ}
    (hx : x ∉ discontPlane1 Q ∪ discontPlane2 Q ∪ discontPlane3 Q) :
    Tendsto (fun ε : ℝ ↦ nondimPhaseField Q ε x) (𝓝[>] 0) (𝓝 (singularPhaseField Q x)) := by
  simp only [mem_union, not_or, mem_discontPlane1_iff, mem_discontPlane2_iff,
    mem_discontPlane3_iff] at hx
  rcases hx with ⟨⟨hx1, hx2⟩, hx3⟩
  have ha1 := hQ.a1_pos
  have ha2 := hQ.a2_pos
  have ha3 := hQ.a3_pos
  have h1 : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a1) (x 2 - x 1 - Q.y01))
      (𝓝[>] 0) (𝓝 (heaviside (x 2 - x 1 - Q.y01))) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hx1) with h | h
    · rw [heaviside_of_nonpos h.le]
      exact tendsto_dimlessSigm_lt (sub_lt_zero.mp h) ha1
    · rw [heaviside_of_pos h]
      exact tendsto_dimlessSigm_gt (sub_pos.mp h) ha1
  have h2 : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a2) (x 0 - Q.y02))
      (𝓝[>] 0) (𝓝 (heaviside (x 0 - Q.y02))) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hx2) with h | h
    · rw [heaviside_of_nonpos h.le]
      exact tendsto_dimlessSigm_lt (sub_lt_zero.mp h) ha2
    · rw [heaviside_of_pos h]
      exact tendsto_dimlessSigm_gt (sub_pos.mp h) ha2
  have h3 : Tendsto (fun ε : ℝ ↦ dimlessSigm (ε / Q.a3) (x 0 - Q.y03))
      (𝓝[>] 0) (𝓝 (heaviside (x 0 - Q.y03))) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hx3) with h | h
    · rw [heaviside_of_nonpos h.le]
      exact tendsto_dimlessSigm_lt (sub_lt_zero.mp h) ha3
    · rw [heaviside_of_pos h]
      exact tendsto_dimlessSigm_gt (sub_pos.mp h) ha3
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact ((h1.const_mul (2 / Q.G)).sub_const (2 * x 3)).sub_const (x 0)
  · exact ((h2.const_mul (2 * Q.bStar * Q.alpha4)).sub_const (2 * Q.bStar * x 4)).sub_const
      (Q.bStar ^ 2 * x 1)
  · exact ((h3.const_mul (2 * Q.alpha2 / Q.G)).sub_const (2 * x 5)).sub_const (x 2)

/-! ### 3. Inertial Normal Continuity, Absence of Filippov Sliding, and Transversal Crossing -/

/-- Across `D₁`, the normal derivative `⟨∇h₁, f(x)⟩ = v₃ - v₂` is continuous across all
discrete activation branches `(u₁, u₂, u₃)`. -/
theorem normalLin1_branchPhaseField (Q : NondimParams) (u1 u2 u3 : ℝ) (x : Fin 6 → ℝ) :
    normalLin1 (branchPhaseField Q u1 u2 u3 x) = x 5 - x 4 := by
  simp [branchPhaseField_def]

/-- Across `D₂`, the normal derivative `⟨∇h₂, f(x)⟩ = v₁` is continuous across all
discrete activation branches `(u₁, u₂, u₃)`. -/
theorem normalLin2_branchPhaseField (Q : NondimParams) (u1 u2 u3 : ℝ) (x : Fin 6 → ℝ) :
    normalLin2 (branchPhaseField Q u1 u2 u3 x) = x 3 := by
  simp [branchPhaseField_def]

/-- Across `D₃`, the normal derivative `⟨∇h₃, f(x)⟩ = v₁` is continuous across all
discrete activation branches `(u₁, u₂, u₃)`. -/
theorem normalLin3_branchPhaseField (Q : NondimParams) (u1 u2 u3 : ℝ) (x : Fin 6 → ℝ) :
    normalLin3 (branchPhaseField Q u1 u2 u3 x) = x 3 := by
  simp [branchPhaseField_def]

/-- Along any branch trajectory, the time derivative of `h₁(x(t)) = y₃(t) - y₂(t) - y_{0,1}`
equals `v₃(t) - v₂(t)` independently of `(u₁, u₂, u₃)`. -/
theorem hasDerivAt_switchFun1_along {Q : NondimParams} {u1 u2 u3 t : ℝ}
    {x : ℝ → Fin 6 → ℝ} {v : Fin 6 → ℝ}
    (hx : HasDerivAt x (branchPhaseField Q u1 u2 u3 v) t) :
    HasDerivAt (fun s ↦ switchFun1 Q (x s)) (v 5 - v 4) t :=
  ((hasFDerivAt_switchFun1 Q (x t)).comp_hasDerivAt t hx).congr_deriv
    (by simp [branchPhaseField_def])

/-- Along any branch trajectory, the time derivative of `h₂(x(t)) = y₁(t) - y_{0,2}`
equals `v₁(t)` independently of `(u₁, u₂, u₃)`. -/
theorem hasDerivAt_switchFun2_along {Q : NondimParams} {u1 u2 u3 t : ℝ}
    {x : ℝ → Fin 6 → ℝ} {v : Fin 6 → ℝ}
    (hx : HasDerivAt x (branchPhaseField Q u1 u2 u3 v) t) :
    HasDerivAt (fun s ↦ switchFun2 Q (x s)) (v 3) t :=
  ((hasFDerivAt_switchFun2 Q (x t)).comp_hasDerivAt t hx).congr_deriv
    (by simp [branchPhaseField_def])

/-- Along any branch trajectory, the time derivative of `h₃(x(t)) = y₁(t) - y_{0,3}`
equals `v₁(t)` independently of `(u₁, u₂, u₃)`. -/
theorem hasDerivAt_switchFun3_along {Q : NondimParams} {u1 u2 u3 t : ℝ}
    {x : ℝ → Fin 6 → ℝ} {v : Fin 6 → ℝ}
    (hx : HasDerivAt x (branchPhaseField Q u1 u2 u3 v) t) :
    HasDerivAt (fun s ↦ switchFun3 Q (x s)) (v 3) t :=
  ((hasFDerivAt_switchFun3 Q (x t)).comp_hasDerivAt t hx).congr_deriv
    (by simp [branchPhaseField_def])

/-- **No Filippov sliding on `D₁`**: for any two activation branches `(u₁, u₂, u₃)` and
`(u₁', u₂', u₃')`, the two half-space vector fields never point in strictly opposite normal
directions across `D₁`. -/
theorem not_isFilippovSliding_branchPhaseField1 (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) (x : Fin 6 → ℝ) :
    ¬ ODE.IsFilippovSliding normalLin1
      (branchPhaseField Q u1 u2 u3 x) (branchPhaseField Q u1' u2' u3' x) := by
  simp only [ODE.isFilippovSliding_iff, normalLin1_branchPhaseField, not_lt]
  exact mul_self_nonneg (x 5 - x 4)

/-- **No Filippov sliding on `D₂`**: the two half-space vector fields never point in strictly
opposite normal directions across `D₂`. -/
theorem not_isFilippovSliding_branchPhaseField2 (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) (x : Fin 6 → ℝ) :
    ¬ ODE.IsFilippovSliding normalLin2
      (branchPhaseField Q u1 u2 u3 x) (branchPhaseField Q u1' u2' u3' x) := by
  simp only [ODE.isFilippovSliding_iff, normalLin2_branchPhaseField, not_lt]
  exact mul_self_nonneg (x 3)

/-- **No Filippov sliding on `D₃`**: the two half-space vector fields never point in strictly
opposite normal directions across `D₃`. -/
theorem not_isFilippovSliding_branchPhaseField3 (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) (x : Fin 6 → ℝ) :
    ¬ ODE.IsFilippovSliding normalLin3
      (branchPhaseField Q u1 u2 u3 x) (branchPhaseField Q u1' u2' u3' x) := by
  simp only [ODE.isFilippovSliding_iff, normalLin3_branchPhaseField, not_lt]
  exact mul_self_nonneg (x 3)

/-- The Filippov sliding region on `D₁` is empty for any pair of branches. -/
theorem filippovSlidingRegion_discontPlane1_eq_empty (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) :
    ODE.filippovSlidingRegion (discontPlane1 Q) (fun _ ↦ normalLin1)
      (branchPhaseField Q u1 u2 u3) (branchPhaseField Q u1' u2' u3') = ∅ := by
  ext x
  simp only [ODE.mem_filippovSlidingRegion_iff, ODE.isFilippovSliding_iff,
    normalLin1_branchPhaseField, mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun _ ↦ mul_self_nonneg (x 5 - x 4)

/-- The Filippov sliding region on `D₂` is empty for any pair of branches. -/
theorem filippovSlidingRegion_discontPlane2_eq_empty (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) :
    ODE.filippovSlidingRegion (discontPlane2 Q) (fun _ ↦ normalLin2)
      (branchPhaseField Q u1 u2 u3) (branchPhaseField Q u1' u2' u3') = ∅ := by
  ext x
  simp only [ODE.mem_filippovSlidingRegion_iff, ODE.isFilippovSliding_iff,
    normalLin2_branchPhaseField, mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun _ ↦ mul_self_nonneg (x 3)

/-- The Filippov sliding region on `D₃` is empty for any pair of branches. -/
theorem filippovSlidingRegion_discontPlane3_eq_empty (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) :
    ODE.filippovSlidingRegion (discontPlane3 Q) (fun _ ↦ normalLin3)
      (branchPhaseField Q u1 u2 u3) (branchPhaseField Q u1' u2' u3') = ∅ := by
  ext x
  simp only [ODE.mem_filippovSlidingRegion_iff, ODE.isFilippovSliding_iff,
    normalLin3_branchPhaseField, mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun _ ↦ mul_self_nonneg (x 3)

/-- Transversal crossing on `D₁`: `x ∈ D₁` lies in `ODE.filippovCrossingRegion` iff `v₂ ≠ v₃`,
i.e., `x ∈ discontPlane1 Q \ tangentPlane1 Q`. -/
theorem filippovCrossingRegion_discontPlane1_eq (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) :
    ODE.filippovCrossingRegion (discontPlane1 Q) (fun _ ↦ normalLin1)
      (branchPhaseField Q u1 u2 u3) (branchPhaseField Q u1' u2' u3') =
      discontPlane1 Q \ tangentPlane1 Q := by
  ext x
  simp only [ODE.mem_filippovCrossingRegion_iff, ODE.isFilippovCrossing_iff,
    normalLin1_branchPhaseField, mul_self_pos, sub_ne_zero, Set.mem_sdiff,
    mem_discontPlane1_iff, mem_tangentPlane1_iff, not_and]
  exact ⟨fun ⟨h1, hne⟩ ↦ ⟨h1, fun _ h45 ↦ hne h45.symm⟩,
    fun ⟨h1, hnot⟩ ↦ ⟨h1, fun h54 ↦ hnot h1 h54.symm⟩⟩

/-- Transversal crossing on `D₂`: `x ∈ D₂` lies in `ODE.filippovCrossingRegion` iff `v₁ ≠ 0`,
i.e., `x ∈ discontPlane2 Q \ tangentPlane2 Q`. -/
theorem filippovCrossingRegion_discontPlane2_eq (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) :
    ODE.filippovCrossingRegion (discontPlane2 Q) (fun _ ↦ normalLin2)
      (branchPhaseField Q u1 u2 u3) (branchPhaseField Q u1' u2' u3') =
      discontPlane2 Q \ tangentPlane2 Q := by
  ext x
  simp only [ODE.mem_filippovCrossingRegion_iff, ODE.isFilippovCrossing_iff,
    normalLin2_branchPhaseField, mul_self_pos, Set.mem_sdiff, mem_discontPlane2_iff,
    mem_tangentPlane2_iff, not_and]
  exact ⟨fun ⟨h1, hne⟩ ↦ ⟨h1, fun _ ↦ hne⟩, fun ⟨h1, hnot⟩ ↦ ⟨h1, hnot h1⟩⟩

/-- Transversal crossing on `D₃`: `x ∈ D₃` lies in `ODE.filippovCrossingRegion` iff `v₁ ≠ 0`,
i.e., `x ∈ discontPlane3 Q \ tangentPlane3 Q`. -/
theorem filippovCrossingRegion_discontPlane3_eq (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) :
    ODE.filippovCrossingRegion (discontPlane3 Q) (fun _ ↦ normalLin3)
      (branchPhaseField Q u1 u2 u3) (branchPhaseField Q u1' u2' u3') =
      discontPlane3 Q \ tangentPlane3 Q := by
  ext x
  simp only [ODE.mem_filippovCrossingRegion_iff, ODE.isFilippovCrossing_iff,
    normalLin3_branchPhaseField, mul_self_pos, Set.mem_sdiff, mem_discontPlane3_iff,
    mem_tangentPlane3_iff, not_and]
  exact ⟨fun ⟨h1, hne⟩ ↦ ⟨h1, fun _ ↦ hne⟩, fun ⟨h1, hnot⟩ ↦ ⟨h1, hnot h1⟩⟩

/-- **Exact characterization of `D₁'`**: `tangentPlane1 Q` is identically the Filippov tangency
set on `D₁` (`y₃ - y₂ = y_{0,1}` and `v₂ = v₃`). -/
theorem filippovTangentSet_discontPlane1_eq (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) :
    ODE.filippovTangentSet (discontPlane1 Q) (fun _ ↦ normalLin1)
      (branchPhaseField Q u1 u2 u3) (branchPhaseField Q u1' u2' u3') =
      tangentPlane1 Q := by
  ext x
  simp only [ODE.mem_filippovTangentSet_iff, ODE.isFilippovTangent_iff,
    normalLin1_branchPhaseField, mul_self_eq_zero, sub_eq_zero, mem_discontPlane1_iff,
    mem_tangentPlane1_iff]
  exact and_congr_right fun _ ↦ eq_comm

/-- **Exact characterization of `D₂'`**: `tangentPlane2 Q` is identically the Filippov tangency
set on `D₂` (`y₁ = y_{0,2}` and `v₁ = 0`). -/
theorem filippovTangentSet_discontPlane2_eq (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) :
    ODE.filippovTangentSet (discontPlane2 Q) (fun _ ↦ normalLin2)
      (branchPhaseField Q u1 u2 u3) (branchPhaseField Q u1' u2' u3') =
      tangentPlane2 Q := by
  ext x
  simp only [ODE.mem_filippovTangentSet_iff, ODE.isFilippovTangent_iff,
    normalLin2_branchPhaseField, mul_self_eq_zero, mem_discontPlane2_iff,
    mem_tangentPlane2_iff]

/-- **Exact characterization of `D₃'`**: `tangentPlane3 Q` is identically the Filippov tangency
set on `D₃` (`y₁ = y_{0,3}` and `v₁ = 0`). -/
theorem filippovTangentSet_discontPlane3_eq (Q : NondimParams)
    (u1 u2 u3 u1' u2' u3' : ℝ) :
    ODE.filippovTangentSet (discontPlane3 Q) (fun _ ↦ normalLin3)
      (branchPhaseField Q u1 u2 u3) (branchPhaseField Q u1' u2' u3') =
      tangentPlane3 Q := by
  ext x
  simp only [ODE.mem_filippovTangentSet_iff, ODE.isFilippovTangent_iff,
    normalLin3_branchPhaseField, mul_self_eq_zero, mem_discontPlane3_iff,
    mem_tangentPlane3_iff]

/-! ### 4. Pseudo-Equilibria on Codimension-2 Tangency Sets & Erratum Counterexample for `D₁'` -/

/-- Embeds a static triple `(y₁, y₂, y₃)` into six-dimensional phase space
`(y₁, y₂, y₃, 0, 0, 0)`. -/
def eqToPhase (p : ℝ × ℝ × ℝ) : Fin 6 → ℝ := ![p.1, p.2.1, p.2.2, 0, 0, 0]

/-- The small-activity saddle pseudo-equilibrium `y_{eq₂} = (y_{0,3}, 0, y_{0,1})` lies in the
codimension-`2` tangency surface `D₃'` for every `Q`. -/
theorem eqSaddle_phase_mem_tangentPlane3 (Q : NondimParams) :
    eqToPhase (eqSaddle Q) ∈ tangentPlane3 Q := by
  rw [eqToPhase, eqSaddle_def]
  simp

/-- The oscillatory-regime Hopf pseudo-equilibrium `y_{eq₄} = (y_{0,2}, 2α₂/G - y_{0,1}, 2α₂/G)`
lies in `D₁' ∩ D₂'` for every `Q`. -/
theorem eqHopfPseudo_phase_mem_tangentPlane1_and_tangentPlane2 (Q : NondimParams) :
    eqToPhase (eqHopfPseudo Q) ∈ tangentPlane1 Q ∩ tangentPlane2 Q := by
  rw [eqToPhase, eqHopfPseudo_def]
  simp

/-- The reversed-sign formula `{(y, v) : y₂ - y₃ = y_{0,1}, v₂ = v₃}` printed for `D₁'` in
Section 3.4 of `arXiv:2411.16449`. -/
def paperTangentPlane1Erratum (Q : NondimParams) : Set (Fin 6 → ℝ) :=
  {x | x 1 - x 2 = Q.y01 ∧ x 4 = x 5}

/-- Whenever `y_{0,1} > 0`, the reversed-sign set `paperTangentPlane1Erratum Q` is completely
disjoint from the discontinuity hyperplane `D₁` (and hence disjoint from `tangentPlane1 Q`). -/
theorem disjoint_paperTangentPlane1Erratum_discontPlane1 {Q : NondimParams} (hQ : Q.IsValid) :
    Disjoint (paperTangentPlane1Erratum Q) (discontPlane1 Q) := by
  rw [Set.disjoint_left]
  intro x hxE hxD
  rw [paperTangentPlane1Erratum, Set.mem_ofPred_eq] at hxE
  rw [mem_discontPlane1_iff] at hxD
  linarith [hQ.y01_pos]

/-- **Erratum counterexample for `D₁'` (Section 3.4)**: for every valid parameter record `Q`
(in particular `nondimBaseline`), `x = (0, 0, y_{0,1}, 0, 0, 0)` belongs to `D₁` and is a genuine
Filippov tangency point (`tangentPlane1 Q`), yet violates the printed condition
`y₂ - y₃ = y_{0,1}` (since `y₂ - y₃ = -y_{0,1} ≠ y_{0,1}`). -/
theorem erratum_paperTangentPlane1_counterexample {Q : NondimParams} (hQ : Q.IsValid) :
    let x : Fin 6 → ℝ := ![0, 0, Q.y01, 0, 0, 0]
    x ∈ discontPlane1 Q ∧
    x ∈ ODE.filippovTangentSet (discontPlane1 Q) (fun _ ↦ normalLin1)
      (branchPhaseField Q 1 1 1) (branchPhaseField Q 0 1 1) ∧
    x ∈ tangentPlane1 Q ∧
    x ∉ paperTangentPlane1Erratum Q := by
  intro x
  have hx1 : x ∈ discontPlane1 Q := by
    simp [x]
  have hxT : x ∈ tangentPlane1 Q := by
    simp [x]
  have hxF : x ∈ ODE.filippovTangentSet (discontPlane1 Q) (fun _ ↦ normalLin1)
      (branchPhaseField Q 1 1 1) (branchPhaseField Q 0 1 1) := by
    rw [filippovTangentSet_discontPlane1_eq]
    exact hxT
  have hxNot : x ∉ paperTangentPlane1Erratum Q :=
    Set.disjoint_right.mp (disjoint_paperTangentPlane1Erratum_discontPlane1 hQ) hx1
  exact ⟨hx1, hxF, hxT, hxNot⟩

/-- The swapped-weight Filippov sliding formula
`(ν(v₊) • v₊ - ν(v₋) • v₋) / (ν(v₊) - ν(v₋))` printed in Section 3.4 of `arXiv:2411.16449`
(where `v₊` and `v₋` were inadvertently not exchanged in the numerator). -/
noncomputable def paperSlidingVecErratum (ν : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    (vPlus vMinus : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((ν vPlus - ν vMinus)⁻¹) • (ν vPlus • vPlus - ν vMinus • vMinus)

/-- **Erratum counterexample for the general Filippov sliding formula (Section 3.4)**: for an
attracting discontinuity with `h(x₁, x₂) = x₁`, `f₊(x) = (-1, 0)`, and `f₋(x) = (2, 0)`, the
true Filippov sliding vector `ODE.filippovSlidingVec ν f₊ f₋` is tangent to `{h = 0}` (`ν v = 0`),
whereas `paperSlidingVecErratum ν f₊ f₋` evaluates to `(1, 0)` with `ν v = 1 ≠ 0` (the sum
`ν(f₊) + ν(f₋)` rather than `0`). -/
theorem erratum_paperSlidingVec_counterexample :
    let ν : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let vPlus : Fin 2 → ℝ := ![-1, 0]
    let vMinus : Fin 2 → ℝ := ![2, 0]
    ODE.IsFilippovSliding ν vPlus vMinus ∧
    ν (ODE.filippovSlidingVec ν vPlus vMinus) = 0 ∧
    paperSlidingVecErratum ν vPlus vMinus = ![1, 0] ∧
    ν (paperSlidingVecErratum ν vPlus vMinus) ≠ 0 := by
  intro ν vPlus vMinus
  have hsl : ODE.IsFilippovSliding ν vPlus vMinus := by
    rw [ODE.isFilippovSliding_iff]
    norm_num [ν, vPlus, vMinus]
  have hzero : ν (ODE.filippovSlidingVec ν vPlus vMinus) = 0 :=
    ODE.map_filippovSlidingVec_eq_zero hsl.map_ne
  have herr : paperSlidingVecErratum ν vPlus vMinus = ![1, 0] := by
    ext i
    fin_cases i <;> norm_num [paperSlidingVecErratum, ν, vPlus, vMinus]
  have hne : ν (paperSlidingVecErratum ν vPlus vMinus) ≠ 0 := by
    rw [herr]
    norm_num [ν]
  exact ⟨hsl, hzero, herr, hne⟩

/-! ### 5. Four-Dimensional Reduced Negative-Feedback Subsystem `\eqref{y1dot}`–`\eqref{y2dot}` -/

/-- Constant excitatory-interneuron activity `y_{3,eq} = 2 α₂ / G` when `y₁(t) > y_{0,3}`. -/
noncomputable def y3Eq (Q : NondimParams) : ℝ := 2 * Q.alpha2 / Q.G

theorem y3Eq_def (Q : NondimParams) : y3Eq Q = 2 * Q.alpha2 / Q.G := rfl

/-- Four-dimensional reduced piecewise-affine vector field `\eqref{y1dot}`–`\eqref{y2dot}` for
`(y₁, y₂, v₁, v₂)` under switches `(u₁, u₂)`. -/
noncomputable def reducedPhaseField (Q : NondimParams) (u1 u2 : ℝ)
    (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 2,
    z 3,
    (2 / Q.G) * u1 - 2 * z 2 - z 0,
    2 * Q.bStar * Q.alpha4 * u2 - 2 * Q.bStar * z 3 - Q.bStar ^ 2 * z 1]

theorem reducedPhaseField_def (Q : NondimParams) (u1 u2 : ℝ) (z : Fin 4 → ℝ) :
    reducedPhaseField Q u1 u2 z =
      ![z 2,
        z 3,
        (2 / Q.G) * u1 - 2 * z 2 - z 0,
        2 * Q.bStar * Q.alpha4 * u2 - 2 * Q.bStar * z 3 - Q.bStar ^ 2 * z 1] := rfl

/-- Lifts a four-dimensional state `(y₁, y₂, v₁, v₂)` to the invariant manifold
`{(y₁, y₂, 2α₂/G, v₁, v₂, 0)}` in `Fin 6 → ℝ`. -/
noncomputable def reducedLift (Q : NondimParams) (z : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![z 0, z 1, y3Eq Q, z 2, z 3, 0]

theorem reducedLift_def (Q : NondimParams) (z : Fin 4 → ℝ) :
    reducedLift Q z = ![z 0, z 1, y3Eq Q, z 2, z 3, 0] := rfl

/-- Commutation of the invariant-manifold lift with the `u₃ = 1` six-dimensional phase field. -/
theorem branchPhaseField_reducedLift (Q : NondimParams) (u1 u2 : ℝ) (z : Fin 4 → ℝ) :
    branchPhaseField Q u1 u2 1 (reducedLift Q z) =
      ![reducedPhaseField Q u1 u2 z 0,
        reducedPhaseField Q u1 u2 z 1,
        0,
        reducedPhaseField Q u1 u2 z 2,
        reducedPhaseField Q u1 u2 z 3,
        0] := by
  ext i
  fin_cases i <;>
    simp [branchPhaseField_def, reducedPhaseField_def, reducedLift_def, y3Eq_def]

private lemma hasDerivAt_fin_iff {n : ℕ} {f : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (v i) t := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i) := by
    ext x
    simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
  refine forall_congr' fun i ↦ ?_
  rw [hasDerivAt_iff_hasFDerivAt]

/-- **Exact four-dimensional invariant reduction (`\eqref{y1dot}`–`\eqref{y2dot}`)**: along any
trajectory with `y₁(t) > y_{0,3}` and `y₃(t) ≡ 2 α₂ / G` (so `u₃ ≡ 1`), `(y₁, y₂)` solves the
four-dimensional piecewise-linear ODE `\eqref{y1dot}`–`\eqref{y2dot}` iff
`(y₁, y₂, 2 α₂ / G, ẏ₁, ẏ₂, 0)` solves the full six-dimensional singular-limit ODE. -/
theorem isReducedFeedbackSolution_iff_sixDim_invariant {Q : NondimParams}
    {y1 y2 v1 v2 : ℝ → ℝ} (hy3_gt : ∀ t, Q.y03 < y1 t) :
    (∀ t,
      let z : Fin 4 → ℝ := ![y1 t, y2 t, v1 t, v2 t]
      let u1 : ℝ := if y2 t < 2 * Q.alpha2 / Q.G - Q.y01 then 1 else 0
      let u2 : ℝ := if y1 t < Q.y02 then 0 else 1
      HasDerivAt (fun s ↦ ![y1 s, y2 s, v1 s, v2 s]) (reducedPhaseField Q u1 u2 z) t) ↔
    (∀ t,
      let x : Fin 6 → ℝ := ![y1 t, y2 t, y3Eq Q, v1 t, v2 t, 0]
      let u1 : ℝ := if y2 t < 2 * Q.alpha2 / Q.G - Q.y01 then 1 else 0
      let u2 : ℝ := if y1 t < Q.y02 then 0 else 1
      let u3 : ℝ := if Q.y03 < y1 t then 1 else 0
      HasDerivAt (fun s ↦ ![y1 s, y2 s, y3Eq Q, v1 s, v2 s, 0])
        (branchPhaseField Q u1 u2 u3 x) t) := by
  have hu3 : ∀ t, (if Q.y03 < y1 t then (1 : ℝ) else 0) = 1 :=
    fun t ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hy3_gt t))
  refine forall_congr' fun t ↦ ?_
  dsimp only
  rw [hu3 t]
  have hlift : ![y1 t, y2 t, y3Eq Q, v1 t, v2 t, 0] =
      reducedLift Q ![y1 t, y2 t, v1 t, v2 t] := by
    ext i
    fin_cases i <;> rfl
  rw [hlift, branchPhaseField_reducedLift]
  rw [hasDerivAt_fin_iff, hasDerivAt_fin_iff]
  constructor
  · intro h i
    fin_cases i
    · simpa using h 0
    · simpa using h 1
    · simpa using hasDerivAt_const t (y3Eq Q)
    · simpa using h 2
    · simpa using h 3
    · simpa using hasDerivAt_const t (0 : ℝ)
  · intro h i
    fin_cases i
    · simpa using h 0
    · simpa using h 1
    · simpa using h 3
    · simpa using h 4

end Papers.arxiv_2411_16449
