module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danlin Li, Johannes Milz, "Criticality
   measure-based error estimates for infinite dimensional optimization", arXiv:2402.15948,
   https://arxiv.org/abs/2402.15948, DOI: https://doi.org/10.1137/24M1647023. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Danlin Li and Johannes Milz,
"Criticality measure-based error estimates for infinite dimensional optimization",
arXiv:2402.15948 (v1, February 23, 2024), https://arxiv.org/abs/2402.15948
(published in SIAM Journal on Numerical Analysis, https://doi.org/10.1137/24m1647023).
Original paper copyright (c) 2024 Danlin Li and Johannes Milz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv-2402.15948/README.md for full attribution details.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2402_15948.Preliminaries
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Infinite-Dimensional Composite Optimization, Subspace Discretizations, and Gelfand Projections

This module formalizes the abstract reduced PDE-constrained composite optimization problem on a
real Hilbert space $U$ with state Banach space $Y$, its Galerkin/subspace discretizations on
families of closed subspaces $(U_h)_{h > 0}$ and $(Y_h)_{h > 0}$, the Riesz and Hilbert-adjoint
representation of the discretized reduced gradient via orthogonal projection onto $U_h$, Gelfand
triple embeddings $\widehat{U} \hookrightarrow U \hookrightarrow \widehat{U}^*$ with quantitative
projection accuracy, compactness of the dense embedding $\iota_{\widehat{U}, U}$ when the
projection error rate vanishes as $h \to 0^+$ (alongside a counterexample on $\ell^2(\mathbb{N})$
when the nondecreasing rate jumps at $0$), and uniform higher-regularity and gradient-approximation
hypotheses on bounded control domains.

## Main declarations

* `IsInfiniteDimOptProblem`, `reducedObj`,
  `IsInfiniteDimOptProblem.contDiffOn_reducedObj`,
  `IsInfiniteDimOptProblem.differentiableAt_reducedObj`,
  `IsInfiniteDimOptProblem.isCompositePrelim`: reduced problem $\min_{u \in U}
  \widehat{J}(u) + \psi(u)$ with $\widehat{J}(u) = J(S(u), u)$ and its composite structure.
* `IsDiscretizedOptProblem`, `isDiscretizedOptProblem_of_completeSpace`,
  `discAmbientObj`, `discSubspaceObj`,
  `contDiffOn_discAmbientObj`, `differentiableAt_discAmbientObj`,
  `contDiffOn_discSubspaceObj`, `differentiableAt_discSubspaceObj`,
  `isCompositePrelim_discSubspaceObj`, `isDiscretizedOptProblem_top`,
  `discAmbientObj_top`: discretized objectives $\widehat{J}_h$ and $\widehat{j}_h$,
  regularity, composite structure on $U_h$, and exact state-map specialization $Y_h = Y$, $S_h = S$.
* `fderiv_discSubspaceObj`,
  `toDual_symm_comp_subtypeL_eq_orthogonalProjectionOnto`,
  `adjoint_subtypeL_eq_orthogonalProjectionOnto`,
  `subtypeL_comp_orthogonalProjectionOnto_eq_starProjection`,
  `inner_orthogonalProjectionOnto_coe_left`,
  `inner_starProjection_coe_left`, `norm_orthogonalProjectionOnto_le`,
  `norm_starProjection_le`, `gateauxGrad_discSubspaceObj`,
  `coe_gateauxGrad_discSubspaceObj`,
  `norm_coe_gateauxGrad_discSubspaceObj_sub_starProjection_le`: Fréchet chain rule,
  Riesz and Hilbert-adjoint characterizations of $\Pi_h$, discretized gradient formula
  $\nabla \widehat{j}_h(u_h) = \Pi_h \nabla \widehat{J}_h(u_h)$, and projected gradient bound.
* `IsErrorRate`, `isErrorRate_zero`, `isErrorRate_const_mul`,
  `IsGelfandProjection`, `gelfandDualMap`,
  `gelfandDualMap_eq_gelfandDual`,
  `IsGelfandProjection.injective_gelfandDualMap`,
  `IsGelfandProjection.denseRange_gelfandDualMap`: error-rate functions and Gelfand
  triple $\widehat{U} \hookrightarrow U \hookrightarrow \widehat{U}^*$ with projection accuracy.
* `isCompactOperator_of_isGelfandProjection`,
  `isCompactOperator_of_isGelfandProjection_continuousWithinAt`,
  `lpSingleZeroSubmodule`,
  `isGelfandProjection_id_lp_two_not_isCompactOperator`,
  `exists_isGelfandProjection_not_isCompactOperator`: compactness of $\iota$ when
  $\lim_{h \to 0^+} \rho_\Pi(h) = 0$ and $\ell^2(\mathbb{N})$ counterexample for jumping $\rho_\Pi$.
* `IsUniformlyBoundedGrad`, `norm_starProjection_gateauxGrad_sub_le`,
  `norm_gateauxGrad_sub_starProjection_le`: uniform boundedness/regularity of
  $\nabla \widehat{J}$ on $W_U$ and resulting $\Pi_h \nabla \widehat{J}$ approximation bound.

## Source correspondence

Read against `ErrorEstimates4PDE-arXiv.tex` (`arXiv:2402.15948v1`),
Section 3 (lines 548–695) and Section 4.0 (lines 699–805):

* `\label{eq:infiniteproblem}`, `\label{assumption:trueproblem}`, `\label{eq:trueobjective}`
  (Assumption 2, lines 551–593): `IsInfiniteDimOptProblem`, `reducedObj`,
  `IsInfiniteDimOptProblem.contDiffOn_reducedObj`,
  `IsInfiniteDimOptProblem.differentiableAt_reducedObj`,
  `IsInfiniteDimOptProblem.isCompositePrelim`.
* `\label{eq:discretizedproblem}`, `\label{assumption:discretizedproblem}`,
  `\label{eq:discretizedobjective}`, Remark 1 (Assumption 3, lines 556–633, 687–691):
  `IsDiscretizedOptProblem`, `isDiscretizedOptProblem_of_completeSpace`,
  `discAmbientObj`, `discSubspaceObj`,
  `contDiffOn_discAmbientObj`, `differentiableAt_discAmbientObj`,
  `contDiffOn_discSubspaceObj`, `differentiableAt_discSubspaceObj`,
  `isCompositePrelim_discSubspaceObj`, `isDiscretizedOptProblem_top`,
  `discAmbientObj_top`.
* Chain rule, Riesz representation, `\label{eq:nablajh}`, `\label{eq:projectionontoUh}`,
  `\label{eq:Feb720241153}` (lines 634–685 and 935–940): `fderiv_discSubspaceObj`,
  `toDual_symm_comp_subtypeL_eq_orthogonalProjectionOnto`,
  `adjoint_subtypeL_eq_orthogonalProjectionOnto`,
  `subtypeL_comp_orthogonalProjectionOnto_eq_starProjection`,
  `inner_orthogonalProjectionOnto_coe_left`,
  `inner_starProjection_coe_left`, `norm_orthogonalProjectionOnto_le`,
  `norm_starProjection_le`, `gateauxGrad_discSubspaceObj`,
  `coe_gateauxGrad_discSubspaceObj`,
  `norm_coe_gateauxGrad_discSubspaceObj_sub_starProjection_le`.
* `\label{assumption:gelfand-projection}` and Gelfand triple (Assumption 4, lines 708–738):
  `IsErrorRate`, `isErrorRate_zero`, `isErrorRate_const_mul`,
  `IsGelfandProjection`, `gelfandDualMap`,
  `gelfandDualMap_eq_gelfandDual`,
  `IsGelfandProjection.injective_gelfandDualMap`,
  `IsGelfandProjection.denseRange_gelfandDualMap`.
* Unlabelled compactness lemma (lines 752–767):
  `isCompactOperator_of_isGelfandProjection`,
  `isCompactOperator_of_isGelfandProjection_continuousWithinAt`,
  `lpSingleZeroSubmodule`,
  `isGelfandProjection_id_lp_two_not_isCompactOperator`,
  `exists_isGelfandProjection_not_isCompactOperator`.
* `\label{assumption:uniformbounded}`, `\label{eq:gradientbound}`, `\label{eq:gradienterror}`
  (Assumption 5, lines 772–804): `IsUniformlyBoundedGrad`,
  `norm_starProjection_gateauxGrad_sub_le`,
  `norm_gateauxGrad_sub_starProjection_le`.

## Formalization notes

* **Unlabelled compactness lemma (`arXiv:2402.15948v1`, Section 4, lines 752–767)**:
  `\label{assumption:gelfand-projection}` assumes only that $\rho_\Pi : [0, \infty) \to [0, \infty)$
  is nondecreasing with $\rho_\Pi(0) = 0$, without requiring right-continuity at $0$. For
  $U = \widehat{U} = \ell^2(\mathbb{N})$, $\iota_{\widehat{U}, U} =
  \mathrm{id}_{\ell^2(\mathbb{N})}$, $U_h = \mathrm{span}\{e_0\}$ for all $h > 0$, and the step
  rate $\rho_\Pi(h) = 0$ for $h \le 0$ and $\rho_\Pi(h) = 1$ for $h > 0$, every standing and local
  hypothesis holds because $\|\Pi_h v - v\|_U = \|\Pi_{U_h^\perp} v\|_U \le \|v\|_U$, whereas
  $\mathrm{id}_{\ell^2(\mathbb{N})}$ is not compact
  (`isGelfandProjection_id_lp_two_not_isCompactOperator`,
  `exists_isGelfandProjection_not_isCompactOperator`). Adding the right-hand limit
  condition $\lim_{h \to 0^+} \rho_\Pi(h) = 0$ used in line 763 of the proof (or right-continuity
  of $\rho_\Pi$ at $0$, as satisfied by $\rho_\Pi(h) = c h$) restores compactness of
  $\iota_{\widehat{U}, U}$ (`isCompactOperator_of_isGelfandProjection`,
  `isCompactOperator_of_isGelfandProjection_continuousWithinAt`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2402_15948

/-! ### 1. Infinite-dimensional composite optimization problem -/

section ReducedObjDef
variable {U Y : Type*}

/-- Reduced objective functional $\widehat{J}(u) = J(S(u), u)$ associated with an objective
$J : Y \times U \to \mathbb{R}$ and control-to-state mapping $S : U \to Y$. -/
def reducedObj (J : Y × U → ℝ) (S : U → Y) (u : U) : ℝ := J (S u, u)

/-- Definitional unfolding of `reducedObj`. -/
theorem reducedObj_def (J : Y × U → ℝ) (S : U → Y) (u : U) : reducedObj J S u = J (S u, u) := by rfl

@[simp, grind =]
theorem reducedObj_apply (J : Y × U → ℝ) (S : U → Y) (u : U) : reducedObj J S u = J (S u, u) := by
  rfl

end ReducedObjDef

section InfiniteDimOptProblem
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Standing hypotheses on the infinite-dimensional reduced composite optimization problem
$\min_{u \in U} \widehat{J}(u) + \psi(u)$ on a real Hilbert space $U$ with state space $Y$:
$Y$ is complete, $U$ and $Y$ are separable, $\psi : U \to \overline{\mathbb{R}}$ is proper, closed,
and convex, $J : Y \times U \to \mathbb{R}$ is $C^1$, $V_U \subseteq U$ is open with
$\mathrm{dom}(\psi) \subseteq V_U$, and $S : U \to Y$ is $C^1$ on $V_U$. -/
def IsInfiniteDimOptProblem (V_U : Set U) (J : Y × U → ℝ) (S : U → Y) (ψ : U → EReal) : Prop :=
  CompleteSpace Y ∧ TopologicalSpace.SeparableSpace U ∧ TopologicalSpace.SeparableSpace Y ∧
    IsProperClosedConvex ψ ∧ ContDiff ℝ 1 J ∧ IsOpen V_U ∧ effectiveDom ψ ⊆ V_U ∧
    ContDiffOn ℝ 1 S V_U

/-- Definitional unfolding of `IsInfiniteDimOptProblem`. -/
theorem isInfiniteDimOptProblem_def (V_U : Set U) (J : Y × U → ℝ) (S : U → Y) (ψ : U → EReal) :
    IsInfiniteDimOptProblem V_U J S ψ =
      (CompleteSpace Y ∧ TopologicalSpace.SeparableSpace U ∧ TopologicalSpace.SeparableSpace Y ∧
        IsProperClosedConvex ψ ∧ ContDiff ℝ 1 J ∧ IsOpen V_U ∧ effectiveDom ψ ⊆ V_U ∧
        ContDiffOn ℝ 1 S V_U) := by rfl

@[simp, grind =]
theorem isInfiniteDimOptProblem_iff {V_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal} :
    IsInfiniteDimOptProblem V_U J S ψ ↔
      CompleteSpace Y ∧ TopologicalSpace.SeparableSpace U ∧ TopologicalSpace.SeparableSpace Y ∧
        IsProperClosedConvex ψ ∧ ContDiff ℝ 1 J ∧ IsOpen V_U ∧ effectiveDom ψ ⊆ V_U ∧
        ContDiffOn ℝ 1 S V_U := by rfl

section Projections
variable {V_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}

/-- Extract `CompleteSpace Y` from `IsInfiniteDimOptProblem`. -/
theorem IsInfiniteDimOptProblem.completeSpace_Y (h : IsInfiniteDimOptProblem V_U J S ψ) :
    CompleteSpace Y := h.1
/-- Extract `TopologicalSpace.SeparableSpace U` from `IsInfiniteDimOptProblem`. -/
theorem IsInfiniteDimOptProblem.separableSpace_U (h : IsInfiniteDimOptProblem V_U J S ψ) :
    TopologicalSpace.SeparableSpace U := h.2.1
/-- Extract `TopologicalSpace.SeparableSpace Y` from `IsInfiniteDimOptProblem`. -/
theorem IsInfiniteDimOptProblem.separableSpace_Y (h : IsInfiniteDimOptProblem V_U J S ψ) :
    TopologicalSpace.SeparableSpace Y := h.2.2.1
/-- Extract `IsProperClosedConvex ψ` from `IsInfiniteDimOptProblem`. -/
theorem IsInfiniteDimOptProblem.isProperClosedConvex (h : IsInfiniteDimOptProblem V_U J S ψ) :
    IsProperClosedConvex ψ := h.2.2.2.1
/-- Extract `ContDiff ℝ 1 J` from `IsInfiniteDimOptProblem`. -/
theorem IsInfiniteDimOptProblem.contDiff_J (h : IsInfiniteDimOptProblem V_U J S ψ) :
    ContDiff ℝ 1 J := h.2.2.2.2.1
/-- Extract `IsOpen V_U` from `IsInfiniteDimOptProblem`. -/
theorem IsInfiniteDimOptProblem.isOpen_V_U (h : IsInfiniteDimOptProblem V_U J S ψ) :
    IsOpen V_U := h.2.2.2.2.2.1
/-- Extract `effectiveDom ψ ⊆ V_U` from `IsInfiniteDimOptProblem`. -/
theorem IsInfiniteDimOptProblem.effectiveDom_subset (h : IsInfiniteDimOptProblem V_U J S ψ) :
    effectiveDom ψ ⊆ V_U := h.2.2.2.2.2.2.1
/-- Extract `ContDiffOn ℝ 1 S V_U` from `IsInfiniteDimOptProblem`. -/
theorem IsInfiniteDimOptProblem.contDiffOn_S (h : IsInfiniteDimOptProblem V_U J S ψ) :
    ContDiffOn ℝ 1 S V_U := h.2.2.2.2.2.2.2

/-- Under `IsInfiniteDimOptProblem V_U J S ψ`, $\widehat{J}$ is $C^1$ on $V_U$. -/
theorem IsInfiniteDimOptProblem.contDiffOn_reducedObj (h : IsInfiniteDimOptProblem V_U J S ψ) :
    ContDiffOn ℝ 1 (reducedObj J S) V_U :=
  h.contDiff_J.comp_contDiffOn (h.contDiffOn_S.prodMk contDiffOn_id)

/-- Under `IsInfiniteDimOptProblem V_U J S ψ`, $\widehat{J}$ is Fréchet differentiable on $V_U$. -/
theorem IsInfiniteDimOptProblem.differentiableAt_reducedObj
    (h : IsInfiniteDimOptProblem V_U J S ψ) {u : U} (hu : u ∈ V_U) :
    DifferentiableAt ℝ (reducedObj J S) u :=
  (h.contDiffOn_reducedObj.differentiableOn one_ne_zero).differentiableAt
    (h.isOpen_V_U.mem_nhds hu)

/-- Under `IsInfiniteDimOptProblem V_U J S ψ`, $(V_U, \widehat{J}, \psi)$ satisfies
`IsCompositePrelim`. -/
theorem IsInfiniteDimOptProblem.isCompositePrelim (h : IsInfiniteDimOptProblem V_U J S ψ) :
    IsCompositePrelim V_U (reducedObj J S) ψ :=
  isCompositePrelim_iff.mpr ⟨h.isProperClosedConvex, h.isOpen_V_U, h.effectiveDom_subset,
    fun _ hu ↦ (h.differentiableAt_reducedObj hu).gateauxDifferentiableAt⟩

end Projections
end InfiniteDimOptProblem

/-! ### 2. Subspace discretizations and discretized objectives -/

section DiscAmbientObjDef
variable {U Y : Type*} [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- Ambient discretized reduced objective $\widehat{J}_h(u) = J(\iota_{Y_h, Y} S_h(u), u)$. -/
def discAmbientObj (J : Y × U → ℝ) (Y_h : ℝ → Submodule ℝ Y)
    (S_h : (h : ℝ) → U → Y_h h) (h : ℝ) (u : U) : ℝ := J ((Y_h h).subtypeL (S_h h u), u)

/-- Definitional unfolding of `discAmbientObj`. -/
theorem discAmbientObj_def (J : Y × U → ℝ) (Y_h : ℝ → Submodule ℝ Y)
    (S_h : (h : ℝ) → U → Y_h h) (h : ℝ) (u : U) :
    discAmbientObj J Y_h S_h h u = J ((Y_h h).subtypeL (S_h h u), u) := by rfl

@[simp, grind =]
theorem discAmbientObj_apply (J : Y × U → ℝ) (Y_h : ℝ → Submodule ℝ Y)
    (S_h : (h : ℝ) → U → Y_h h) (h : ℝ) (u : U) :
    discAmbientObj J Y_h S_h h u = J (S_h h u, u) := by rfl

/-- Under $Y_h = \top$ and $S_h(u) = \langle S(u), \mathrm{trivial}\rangle$, $\widehat{J}_h =
\widehat{J}$. -/
@[simp]
theorem discAmbientObj_top (J : Y × U → ℝ) (S : U → Y) (h : ℝ) :
    discAmbientObj J (fun _ ↦ (⊤ : Submodule ℝ Y)) (fun _ u ↦ ⟨S u, trivial⟩) h =
      reducedObj J S := by ext u; rfl

end DiscAmbientObjDef

section DiscSubspaceObjDef
variable {U Y : Type*} [TopologicalSpace U] [AddCommMonoid U] [Module ℝ U]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- Subspace-restricted discretized reduced objective
$\widehat{j}_h(u_h) = \widehat{J}_h(\iota_{U_h, U} u_h)$ for $u_h \in U_h$. -/
def discSubspaceObj (J : Y × U → ℝ) (U_h : ℝ → Submodule ℝ U) (Y_h : ℝ → Submodule ℝ Y)
    (S_h : (h : ℝ) → U → Y_h h) (h : ℝ) (u_h : U_h h) : ℝ :=
  discAmbientObj J Y_h S_h h ((U_h h).subtypeL u_h)

/-- Definitional unfolding of `discSubspaceObj`. -/
theorem discSubspaceObj_def (J : Y × U → ℝ) (U_h : ℝ → Submodule ℝ U) (Y_h : ℝ → Submodule ℝ Y)
    (S_h : (h : ℝ) → U → Y_h h) (h : ℝ) (u_h : U_h h) :
    discSubspaceObj J U_h Y_h S_h h u_h = discAmbientObj J Y_h S_h h ((U_h h).subtypeL u_h) := by
  rfl

@[simp, grind =]
theorem discSubspaceObj_apply (J : Y × U → ℝ) (U_h : ℝ → Submodule ℝ U) (Y_h : ℝ → Submodule ℝ Y)
    (S_h : (h : ℝ) → U → Y_h h) (h : ℝ) (u_h : U_h h) :
    discSubspaceObj J U_h Y_h S_h h u_h = J (S_h h u_h, u_h) := by rfl

end DiscSubspaceObjDef

section DiscretizedOptProblem
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Standing hypotheses on the family of subspace-discretized optimization problems
$\min_{u_h \in U_h} \widehat{j}_h(u_h) + \psi_h(u_h)$ indexed by $h > 0$: for every $h > 0$,
$U_h \subseteq U$ is closed, $\psi_h : U_h \to \overline{\mathbb{R}}$ is proper, closed, and convex
with $\mathrm{dom}(\psi_h) \subseteq V_U$, and $S_h : U \to Y_h$ is $C^1$ on $V_U$. -/
def IsDiscretizedOptProblem (V_U : Set U) (U_h : ℝ → Submodule ℝ U) (Y_h : ℝ → Submodule ℝ Y)
    (S_h : (h : ℝ) → U → Y_h h) (ψ_h : (h : ℝ) → U_h h → EReal) : Prop :=
  ∀ h > 0, IsClosed (U_h h : Set U) ∧ IsProperClosedConvex (ψ_h h) ∧
    (∀ u_h ∈ effectiveDom (ψ_h h), (u_h : U) ∈ V_U) ∧ ContDiffOn ℝ 1 (S_h h) V_U

/-- Definitional unfolding of `IsDiscretizedOptProblem`. -/
theorem isDiscretizedOptProblem_def (V_U : Set U) (U_h : ℝ → Submodule ℝ U)
    (Y_h : ℝ → Submodule ℝ Y) (S_h : (h : ℝ) → U → Y_h h) (ψ_h : (h : ℝ) → U_h h → EReal) :
    IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h =
      (∀ h > 0, IsClosed (U_h h : Set U) ∧ IsProperClosedConvex (ψ_h h) ∧
        (∀ u_h ∈ effectiveDom (ψ_h h), (u_h : U) ∈ V_U) ∧ ContDiffOn ℝ 1 (S_h h) V_U) := by rfl

@[simp, grind =]
theorem isDiscretizedOptProblem_iff {V_U : Set U} {U_h : ℝ → Submodule ℝ U}
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h} {ψ_h : (h : ℝ) → U_h h → EReal} :
    IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h ↔
      ∀ h > 0, IsClosed (U_h h : Set U) ∧ IsProperClosedConvex (ψ_h h) ∧
        (∀ u_h ∈ effectiveDom (ψ_h h), (u_h : U) ∈ V_U) ∧ ContDiffOn ℝ 1 (S_h h) V_U := by rfl

section Projections
variable {V_U : Set U} {U_h : ℝ → Submodule ℝ U} {Y_h : ℝ → Submodule ℝ Y}
  {S_h : (h : ℝ) → U → Y_h h} {ψ_h : (h : ℝ) → U_h h → EReal}

/-- Extract closedness of $U_h$ for $h > 0$ from `IsDiscretizedOptProblem`. -/
theorem IsDiscretizedOptProblem.isClosed_U_h (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    {h : ℝ} (hh : 0 < h) : IsClosed (U_h h : Set U) := (hDisc h hh).1
/-- Extract `IsProperClosedConvex (ψ_h h)` for $h > 0$ from `IsDiscretizedOptProblem`. -/
theorem IsDiscretizedOptProblem.isProperClosedConvex
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h) {h : ℝ} (hh : 0 < h) :
    IsProperClosedConvex (ψ_h h) := (hDisc h hh).2.1
/-- Extract $\mathrm{dom}(\psi_h) \subseteq U_h \cap V_U$ for $h > 0$. -/
theorem IsDiscretizedOptProblem.coe_mem_V_U_of_mem_effectiveDom
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h) {h : ℝ} (hh : 0 < h)
    {u_h : U_h h} (hu_h : u_h ∈ effectiveDom (ψ_h h)) : (u_h : U) ∈ V_U :=
  (hDisc h hh).2.2.1 u_h hu_h
/-- Preimage inclusion `effectiveDom (ψ_h h) ⊆ (U_h h).subtype ⁻¹' V_U` for $h > 0$. -/
theorem IsDiscretizedOptProblem.effectiveDom_subset_preimage
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h) {h : ℝ} (hh : 0 < h) :
    effectiveDom (ψ_h h) ⊆ (U_h h).subtype ⁻¹' V_U :=
  fun _ hu_h ↦ hDisc.coe_mem_V_U_of_mem_effectiveDom hh hu_h
/-- Extract `ContDiffOn ℝ 1 (S_h h) V_U` for $h > 0$ from `IsDiscretizedOptProblem`. -/
theorem IsDiscretizedOptProblem.contDiffOn_S_h (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    {h : ℝ} (hh : 0 < h) : ContDiffOn ℝ 1 (S_h h) V_U := (hDisc h hh).2.2.2

end Projections

/-- Constructor for `IsDiscretizedOptProblem` when each subspace $U_h$ is complete. -/
theorem isDiscretizedOptProblem_of_completeSpace
    {V_U : Set U} {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h} {ψ_h : (h : ℝ) → U_h h → EReal}
    (hψ_h : ∀ h > 0, IsProperClosedConvex (ψ_h h))
    (hdom : ∀ h > 0, ∀ u_h ∈ effectiveDom (ψ_h h), (u_h : U) ∈ V_U)
    (hS_h : ∀ h > 0, ContDiffOn ℝ 1 (S_h h) V_U) :
    IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h :=
  fun h hh ↦ ⟨(completeSpace_coe_iff_isComplete.mp inferInstance).isClosed,
    hψ_h h hh, hdom h hh, hS_h h hh⟩

section Regularity
variable {V_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
  {U_h : ℝ → Submodule ℝ U} {Y_h : ℝ → Submodule ℝ Y}
  {S_h : (h : ℝ) → U → Y_h h} {ψ_h : (h : ℝ) → U_h h → EReal}

/-- For $h > 0$, the ambient discretized objective $\widehat{J}_h$ is $C^1$ on $V_U$. -/
theorem contDiffOn_discAmbientObj (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h) {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ 1 (discAmbientObj J Y_h S_h h) V_U :=
  hTrue.contDiff_J.comp_contDiffOn
    (((Y_h h).subtypeL.contDiff.comp_contDiffOn (hDisc.contDiffOn_S_h hh)).prodMk contDiffOn_id)

/-- For $h > 0$, $\widehat{J}_h$ is Fréchet differentiable at every $u \in V_U$. -/
theorem differentiableAt_discAmbientObj (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    {h : ℝ} (hh : 0 < h) {u : U} (hu : u ∈ V_U) :
    DifferentiableAt ℝ (discAmbientObj J Y_h S_h h) u :=
  ((contDiffOn_discAmbientObj hTrue hDisc hh).differentiableOn one_ne_zero).differentiableAt
    (hTrue.isOpen_V_U.mem_nhds hu)

/-- For $h > 0$, $\widehat{j}_h$ is $C^1$ on `(U_h h).subtype ⁻¹' V_U`. -/
theorem contDiffOn_discSubspaceObj (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h) {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ 1 (discSubspaceObj J U_h Y_h S_h h) ((U_h h).subtype ⁻¹' V_U) :=
  (contDiffOn_discAmbientObj hTrue hDisc hh).comp (U_h h).subtypeL.contDiff.contDiffOn
    (fun _ hu_h ↦ hu_h)

/-- For $h > 0$, $\widehat{j}_h$ is Fréchet differentiable at $u_h \in U_h$ with
$(u_h : U) \in V_U$. -/
theorem differentiableAt_discSubspaceObj (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    {h : ℝ} (hh : 0 < h) {u_h : U_h h} (hu_h : (u_h : U) ∈ V_U) :
    DifferentiableAt ℝ (discSubspaceObj J U_h Y_h S_h h) u_h :=
  ((contDiffOn_discSubspaceObj hTrue hDisc hh).differentiableOn one_ne_zero).differentiableAt
    ((hTrue.isOpen_V_U.preimage continuous_subtype_val).mem_nhds hu_h)

/-- For $h > 0$, the discretized problem on $U_h$ satisfies `IsCompositePrelim`. -/
theorem isCompositePrelim_discSubspaceObj (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h) {h : ℝ} (hh : 0 < h) :
    IsCompositePrelim ((U_h h).subtype ⁻¹' V_U) (discSubspaceObj J U_h Y_h S_h h) (ψ_h h) :=
  isCompositePrelim_iff.mpr
    ⟨hDisc.isProperClosedConvex hh, hTrue.isOpen_V_U.preimage continuous_subtype_val,
      hDisc.effectiveDom_subset_preimage hh,
      fun _ hu_h ↦ (differentiableAt_discSubspaceObj hTrue hDisc hh hu_h).gateauxDifferentiableAt⟩

/-- Chain rule $\mathrm{D}_{u_h} \widehat{j}_h(u_h) = \mathrm{D}_u \widehat{J}_h(u_h) \circ
\iota_{U_h, U}$ for $h > 0$ and $u_h \in U_h \cap V_U$. -/
theorem fderiv_discSubspaceObj (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    {h : ℝ} (hh : 0 < h) {u_h : U_h h} (hu_h : (u_h : U) ∈ V_U) :
    fderiv ℝ (discSubspaceObj J U_h Y_h S_h h) u_h =
      (fderiv ℝ (discAmbientObj J Y_h S_h h) (u_h : U)).comp (U_h h).subtypeL :=
  ((differentiableAt_discAmbientObj hTrue hDisc hh hu_h).hasFDerivAt.comp u_h
    (U_h h).subtypeL.hasFDerivAt).fderiv

end Regularity

/-- Exact state-map specialization ($Y_h = \top$, $S_h(u) = \langle S(u), \mathrm{trivial}\rangle$)
yielding `IsDiscretizedOptProblem`. -/
theorem isDiscretizedOptProblem_top
    {V_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} {ψ_h : (h : ℝ) → U_h h → EReal}
    (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hClosed : ∀ h > 0, IsClosed (U_h h : Set U))
    (hψ_h : ∀ h > 0, IsProperClosedConvex (ψ_h h))
    (hdom : ∀ h > 0, ∀ u_h ∈ effectiveDom (ψ_h h), (u_h : U) ∈ V_U) :
    IsDiscretizedOptProblem V_U U_h (fun _ ↦ (⊤ : Submodule ℝ Y))
      (fun _ u ↦ ⟨S u, trivial⟩) ψ_h := by
  let e : Y →ₗᵢ[ℝ] (⊤ : Submodule ℝ Y) :=
    { toLinearMap := Submodule.topEquiv.symm.toLinearMap, norm_map' := fun _ ↦ rfl }
  exact fun h hh ↦ ⟨hClosed h hh, hψ_h h hh, hdom h hh,
    e.toContinuousLinearMap.contDiff.comp_contDiffOn hTrue.contDiffOn_S⟩

end DiscretizedOptProblem

/-! ### 3. Riesz representation, Hilbert adjoint, orthogonal projection, and gradient formulas -/

section SubspaceProjectionIdentities
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Composing $\iota_{U_h, U}$ with `orthogonalProjectionOnto` yields `(U_h h).starProjection`. -/
theorem subtypeL_comp_orthogonalProjectionOnto_eq_starProjection
    (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)] (h : ℝ) :
    (U_h h).subtypeL.comp (U_h h).orthogonalProjectionOnto = (U_h h).starProjection := rfl

/-- Orthogonality relation $\langle \Pi_h v, w_h \rangle_U = \langle v, w_h \rangle_U$ via
`orthogonalProjectionOnto`. -/
theorem inner_orthogonalProjectionOnto_coe_left
    (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)] (h : ℝ) (v : U) (w_h : U_h h) :
    ⟪((U_h h).orthogonalProjectionOnto v : U), (w_h : U)⟫_ℝ = ⟪v, (w_h : U)⟫_ℝ := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have horth := (U_h h).starProjection_inner_eq_zero v w_h w_h.2
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth.symm

/-- Orthogonality relation $\langle \Pi_h v, w_h \rangle_U = \langle v, w_h \rangle_U$ via
`starProjection`. -/
theorem inner_starProjection_coe_left
    (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)] (h : ℝ) (v : U) (w_h : U_h h) :
    ⟪(U_h h).starProjection v, (w_h : U)⟫_ℝ = ⟪v, (w_h : U)⟫_ℝ :=
  inner_orthogonalProjectionOnto_coe_left U_h h v w_h

/-- Norm nonexpansiveness $\|\Pi_h v\|_{U_h} \le \|v\|_U$ of `orthogonalProjectionOnto`. -/
theorem norm_orthogonalProjectionOnto_le
    (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)] (h : ℝ) (v : U) :
    ‖(U_h h).orthogonalProjectionOnto v‖ ≤ ‖v‖ := (U_h h).norm_orthogonalProjectionOnto_apply_le v

/-- Norm nonexpansiveness $\|\Pi_h v\|_U \le \|v\|_U$ of `starProjection`. -/
theorem norm_starProjection_le
    (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)] (h : ℝ) (v : U) :
    ‖(U_h h).starProjection v‖ ≤ ‖v‖ := (U_h h).norm_starProjection_apply_le v

end SubspaceProjectionIdentities

section SubspaceAdjointAndRiesz
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Riesz representation $R_K (\iota_{K, U}^* R_U^{-1} v) = \Pi_K v$ of the orthogonal projection
onto a complete subspace $K \subseteq U$. -/
theorem toDual_symm_comp_subtypeL_eq_orthogonalProjectionOnto
    (K : Submodule ℝ U) [CompleteSpace K] (v : U) :
    (InnerProductSpace.toDual ℝ K).symm (((InnerProductSpace.toDual ℝ U) v).comp K.subtypeL) =
      K.orthogonalProjectionOnto v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.subtype_apply, InnerProductSpace.toDual_apply_apply, Submodule.coe_inner,
    Submodule.coe_orthogonalProjectionOnto_apply]
  have horth := K.starProjection_inner_eq_zero v w w.2
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth

/-- The Hilbert adjoint of $\iota_{U_h, U} : U_h \to U$ equals
`(U_h h).orthogonalProjectionOnto`. -/
theorem adjoint_subtypeL_eq_orthogonalProjectionOnto
    (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)] (h : ℝ) :
    ContinuousLinearMap.adjoint (U_h h).subtypeL = (U_h h).orthogonalProjectionOnto :=
  (U_h h).adjoint_subtypeL

end SubspaceAdjointAndRiesz

section DiscretizedGradients
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {V_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
  {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
  {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h} {ψ_h : (h : ℝ) → U_h h → EReal}

/-- **Discretized gradient projection formula** (`orthogonalProjectionOnto` form): for $h > 0$ and
$u_h \in U_h \cap V_U$, $\nabla \widehat{j}_h(u_h) = \Pi_h \nabla \widehat{J}_h(u_h)$. -/
theorem gateauxGrad_discSubspaceObj (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    {h : ℝ} (hh : 0 < h) {u_h : U_h h} (hu_h : (u_h : U) ∈ V_U) :
    gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h =
      (U_h h).orthogonalProjectionOnto (gateauxGrad (discAmbientObj J Y_h S_h h) (u_h : U)) := by
  have hdiff_sub := differentiableAt_discSubspaceObj hTrue hDisc hh hu_h
  have hdiff_amb := differentiableAt_discAmbientObj hTrue hDisc hh hu_h
  rw [gateauxGrad_def, hdiff_sub.gateauxDeriv_eq_fderiv, fderiv_discSubspaceObj hTrue hDisc hh hu_h,
    ← hdiff_amb.gateauxDeriv_eq_fderiv, ← toDual_gateauxGrad,
    toDual_symm_comp_subtypeL_eq_orthogonalProjectionOnto]

/-- **Discretized gradient projection formula** (ambient `starProjection` form). -/
theorem coe_gateauxGrad_discSubspaceObj (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    {h : ℝ} (hh : 0 < h) {u_h : U_h h} (hu_h : (u_h : U) ∈ V_U) :
    ((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U) =
      (U_h h).starProjection (gateauxGrad (discAmbientObj J Y_h S_h h) (u_h : U)) := by
  rw [gateauxGrad_discSubspaceObj hTrue hDisc hh hu_h, Submodule.coe_orthogonalProjectionOnto_apply]

/-- **Projected gradient difference bound**: for $h > 0$ and $u_h \in U_h \cap V_U$,
$\|\nabla \widehat{j}_h(u_h) - \Pi_h \nabla \widehat{J}(u_h)\|_U \le
\|\nabla \widehat{J}_h(u_h) - \nabla \widehat{J}(u_h)\|_U$. -/
theorem norm_coe_gateauxGrad_discSubspaceObj_sub_starProjection_le
    (hTrue : IsInfiniteDimOptProblem V_U J S ψ)
    (hDisc : IsDiscretizedOptProblem V_U U_h Y_h S_h ψ_h)
    {h : ℝ} (hh : 0 < h) {u_h : U_h h} (hu_h : (u_h : U) ∈ V_U) :
    ‖((gateauxGrad (discSubspaceObj J U_h Y_h S_h h) u_h : U_h h) : U) -
        (U_h h).starProjection (gateauxGrad (reducedObj J S) (u_h : U))‖ ≤
      ‖gateauxGrad (discAmbientObj J Y_h S_h h) (u_h : U) -
        gateauxGrad (reducedObj J S) (u_h : U)‖ := by
  rw [coe_gateauxGrad_discSubspaceObj hTrue hDisc hh hu_h, ← map_sub]
  exact (U_h h).norm_starProjection_apply_le _

end DiscretizedGradients

/-! ### 4. Quantitative error-rate functions -/

section ErrorRate

/-- A function $\rho : \mathbb{R} \to \mathbb{R}$ is an *error-rate function* on $[0, \infty)$ if
it is nondecreasing on $[0, \infty)$, nonnegative on $[0, \infty)$, and satisfies $\rho(0) = 0$. -/
def IsErrorRate (ρ : ℝ → ℝ) : Prop :=
  MonotoneOn ρ (Set.Ici 0) ∧ (∀ h ≥ 0, 0 ≤ ρ h) ∧ ρ 0 = 0

/-- Definitional unfolding of `IsErrorRate`. -/
theorem isErrorRate_def (ρ : ℝ → ℝ) :
    IsErrorRate ρ = (MonotoneOn ρ (Set.Ici 0) ∧ (∀ h ≥ 0, 0 ≤ ρ h) ∧ ρ 0 = 0) := by rfl

@[simp, grind =]
theorem isErrorRate_iff {ρ : ℝ → ℝ} :
    IsErrorRate ρ ↔ MonotoneOn ρ (Set.Ici 0) ∧ (∀ h ≥ 0, 0 ≤ ρ h) ∧ ρ 0 = 0 := by rfl

/-- Extract monotonicity on $[0, \infty)$ from `IsErrorRate`. -/
theorem IsErrorRate.monotoneOn {ρ : ℝ → ℝ} (hρ : IsErrorRate ρ) : MonotoneOn ρ (Set.Ici 0) := hρ.1

/-- Extract nonnegativity $\rho(h) \ge 0$ for $h \ge 0$ from `IsErrorRate`. -/
theorem IsErrorRate.nonneg {ρ : ℝ → ℝ} (hρ : IsErrorRate ρ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ ρ h :=
  hρ.2.1 h hh

/-- Extract $\rho(0) = 0$ from `IsErrorRate`. -/
theorem IsErrorRate.map_zero {ρ : ℝ → ℝ} (hρ : IsErrorRate ρ) : ρ 0 = 0 := hρ.2.2

/-- Construct `IsErrorRate ρ` from monotonicity on $[0, \infty)$ and $\rho(0) = 0$. -/
theorem IsErrorRate.of_monotoneOn {ρ : ℝ → ℝ} (hmono : MonotoneOn ρ (Set.Ici 0)) (h0 : ρ 0 = 0) :
    IsErrorRate ρ := ⟨hmono, fun _ hh ↦ h0 ▸ hmono (Set.mem_Ici.mpr le_rfl) hh hh, h0⟩

/-- The identically zero function is an error-rate function. -/
theorem isErrorRate_zero : IsErrorRate (fun _ ↦ 0) := ⟨monotoneOn_const, fun _ _ ↦ le_rfl, rfl⟩

/-- Any nonnegative linear rate $h \mapsto c h$ ($c \ge 0$) is an error-rate function. -/
theorem isErrorRate_const_mul {c : ℝ} (hc : 0 ≤ c) : IsErrorRate (fun h ↦ c * h) :=
  IsErrorRate.of_monotoneOn (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc) (mul_zero c)

end ErrorRate

/-! ### 5. Gelfand triple projections, compactness, and counterexample -/

section GelfandProjectionDefs
variable {U UHat : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup UHat] [NormedSpace ℝ UHat]

/-- Standing Gelfand-projection hypotheses on a reflexive Banach space $\widehat{U}$, injective
dense continuous linear embedding $\iota : \widehat{U} \to U$, complete subspace family $(U_h)$,
and error rate $\rho_\Pi$ satisfying $\|\Pi_h(\iota v) - \iota v\|_U \le
\rho_\Pi(h) \|v\|_{\widehat{U}}$ for all $v \in \widehat{U}$ and $h > 0$. -/
def IsGelfandProjection (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (ι : UHat →L[ℝ] U) (ρ_Pi : ℝ → ℝ) : Prop :=
  CompleteSpace UHat ∧ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ UHat) ∧
    Function.Injective ι ∧ DenseRange ι ∧ IsErrorRate ρ_Pi ∧
    ∀ v : UHat, ∀ h > 0, ‖(U_h h).starProjection (ι v) - ι v‖ ≤ ρ_Pi h * ‖v‖

/-- Definitional unfolding of `IsGelfandProjection`. -/
theorem isGelfandProjection_def (U_h : ℝ → Submodule ℝ U) [∀ h, CompleteSpace (U_h h)]
    (ι : UHat →L[ℝ] U) (ρ_Pi : ℝ → ℝ) :
    IsGelfandProjection U_h ι ρ_Pi =
      (CompleteSpace UHat ∧ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ UHat) ∧
        Function.Injective ι ∧ DenseRange ι ∧ IsErrorRate ρ_Pi ∧
        ∀ v : UHat, ∀ h > 0, ‖(U_h h).starProjection (ι v) - ι v‖ ≤ ρ_Pi h * ‖v‖) := by rfl

@[simp, grind =]
theorem isGelfandProjection_iff {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)]
    {ι : UHat →L[ℝ] U} {ρ_Pi : ℝ → ℝ} :
    IsGelfandProjection U_h ι ρ_Pi ↔
      CompleteSpace UHat ∧ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ UHat) ∧
        Function.Injective ι ∧ DenseRange ι ∧ IsErrorRate ρ_Pi ∧
        ∀ v : UHat, ∀ h > 0, ‖(U_h h).starProjection (ι v) - ι v‖ ≤ ρ_Pi h * ‖v‖ := by rfl

section Projections
variable {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)] {ι : UHat →L[ℝ] U} {ρ_Pi : ℝ → ℝ}

/-- Extract `CompleteSpace UHat` from `IsGelfandProjection`. -/
theorem IsGelfandProjection.completeSpace_UHat (hG : IsGelfandProjection U_h ι ρ_Pi) :
    CompleteSpace UHat := hG.1
/-- Extract reflexivity (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ UHat)`). -/
theorem IsGelfandProjection.surjective_inclusionInDoubleDual (hG : IsGelfandProjection U_h ι ρ_Pi) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ UHat) := hG.2.1
/-- Extract `Function.Injective ι` from `IsGelfandProjection`. -/
theorem IsGelfandProjection.injective_ι (hG : IsGelfandProjection U_h ι ρ_Pi) :
    Function.Injective ι := hG.2.2.1
/-- Extract `DenseRange ι` from `IsGelfandProjection`. -/
theorem IsGelfandProjection.denseRange_ι (hG : IsGelfandProjection U_h ι ρ_Pi) :
    DenseRange ι := hG.2.2.2.1
/-- Extract `IsErrorRate ρ_Pi` from `IsGelfandProjection`. -/
theorem IsGelfandProjection.isErrorRate (hG : IsGelfandProjection U_h ι ρ_Pi) :
    IsErrorRate ρ_Pi := hG.2.2.2.2.1
/-- Extract $\|\Pi_h(\iota v) - \iota v\|_U \le \rho_\Pi(h) \|v\|_{\widehat{U}}$ for $h > 0$. -/
theorem IsGelfandProjection.norm_starProjection_sub_le (hG : IsGelfandProjection U_h ι ρ_Pi)
    (v : UHat) {h : ℝ} (hh : 0 < h) :
    ‖(U_h h).starProjection (ι v) - ι v‖ ≤ ρ_Pi h * ‖v‖ := hG.2.2.2.2.2 v h hh

end Projections
end GelfandProjectionDefs

section GelfandDualAndCompactness
variable {U UHat : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup UHat] [NormedSpace ℝ UHat]

/-- Canonical Gelfand pivot-to-dual embedding $U \to \widehat{U}^*$ obtained by composing the
Riesz isomorphism $U \simeq U^*$ with the Banach transpose $\iota^* : U^* \to \widehat{U}^*$. -/
def gelfandDualMap (ι : UHat →L[ℝ] U) : U →L[ℝ] StrongDual ℝ UHat :=
  (ContinuousLinearMap.precomp ℝ ι).comp
    (InnerProductSpace.toDual ℝ U).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `gelfandDualMap`. -/
theorem gelfandDualMap_def (ι : UHat →L[ℝ] U) :
    gelfandDualMap ι = (ContinuousLinearMap.precomp ℝ ι).comp
      (InnerProductSpace.toDual ℝ U).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem gelfandDualMap_apply (ι : UHat →L[ℝ] U) (u : U) (v : UHat) :
    gelfandDualMap ι u v = ⟪u, ι v⟫_ℝ := by simp [gelfandDualMap_def]

/-- `gelfandDualMap` agrees with `ContinuousLinearMap.gelfandDual`. -/
theorem gelfandDualMap_eq_gelfandDual (ι : UHat →L[ℝ] U) : gelfandDualMap ι = ι.gelfandDual := by
  ext u v; simp

/-- Under `IsGelfandProjection`, $U \to \widehat{U}^*$ is injective since $\iota(\widehat{U})$ is
dense in $U$. -/
theorem IsGelfandProjection.injective_gelfandDualMap
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)] {ι : UHat →L[ℝ] U} {ρ_Pi : ℝ → ℝ}
    (hG : IsGelfandProjection U_h ι ρ_Pi) : Function.Injective (gelfandDualMap ι) := by
  rw [gelfandDualMap_eq_gelfandDual]; exact ι.gelfandDual_injective hG.denseRange_ι

/-- Under `IsGelfandProjection`, $U \to \widehat{U}^*$ has dense range in $\widehat{U}^*$,
completing the Gelfand triple $\widehat{U} \hookrightarrow U \hookrightarrow \widehat{U}^*$. -/
theorem IsGelfandProjection.denseRange_gelfandDualMap
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)] {ι : UHat →L[ℝ] U} {ρ_Pi : ℝ → ℝ}
    (hG : IsGelfandProjection U_h ι ρ_Pi) : DenseRange (gelfandDualMap ι) := by
  let S : Submodule ℝ (StrongDual ℝ UHat) := LinearMap.range (gelfandDualMap ι).toLinearMap
  intro φ
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range, ← S.topologicalClosure_coe]
  by_contra hφ
  obtain ⟨Φ, c, hΦS, hcφ⟩ :=
    geometric_hahn_banach_closed_point S.topologicalClosure.convex S.isClosed_topologicalClosure hφ
  have hc_pos : 0 < c := by simpa only [map_zero] using hΦS 0 S.topologicalClosure.zero_mem
  obtain ⟨v, hv⟩ := hG.surjective_inclusionInDoubleDual Φ
  have hΦ_eval : ∀ ψ : StrongDual ℝ UHat, Φ ψ = ψ v := fun ψ ↦ by rw [← hv, NormedSpace.dual_def]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 : Φ φ = 0 := by rw [hΦ_eval, hv0, map_zero]
    linarith
  have hιv_ne : ι v ≠ 0 := fun h0 ↦ hv_ne (hG.injective_ι (by rw [h0, map_zero]))
  have hnorm_ne : ‖ι v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hιv_ne)
  let u : U := (c / ‖ι v‖ ^ 2) • ι v
  have hlt : Φ (gelfandDualMap ι u) < c := hΦS _ (S.le_topologicalClosure ⟨u, rfl⟩)
  have heq : Φ (gelfandDualMap ι u) = c := by
    rw [hΦ_eval, gelfandDualMap_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ c hnorm_ne]
  exact hlt.ne heq

/-- **Compactness of the Gelfand embedding under vanishing right-hand error rate**: if
`IsGelfandProjection U_h ι ρ_Pi` holds, each subspace $U_h$ ($h > 0$) is finite-dimensional, and
$\lim_{h \to 0^+} \rho_\Pi(h) = 0$, then $\iota : \widehat{U} \to U$ is a compact operator. -/
theorem isCompactOperator_of_isGelfandProjection
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)] {ι : UHat →L[ℝ] U} {ρ_Pi : ℝ → ℝ}
    (hG : IsGelfandProjection U_h ι ρ_Pi) (hfin : ∀ h > 0, FiniteDimensional ℝ (U_h h))
    (hlim : Tendsto ρ_Pi (𝓝[>] 0) (𝓝 0)) : IsCompactOperator ι := by
  let T : ℝ → UHat →L[ℝ] U := fun h ↦ (U_h h).starProjection.comp ι
  have hT_comp : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsCompactOperator (T h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : FiniteDimensional ℝ (U_h h) := hfin h hh
    exact (isCompactOperator_of_locallyCompactSpace_dom
      ((U_h h).orthogonalProjectionOnto.comp ι)).clm_comp (U_h h).subtypeL
  have hT_norm : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖T h - ι‖ ≤ ρ_Pi h := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine ContinuousLinearMap.opNorm_le_bound _ (hG.isErrorRate.nonneg hh.le) fun v ↦ ?_
    simpa only [T, sub_apply, ContinuousLinearMap.comp_apply] using
      hG.norm_starProjection_sub_le v hh
  have hT_zero : Tendsto (fun h ↦ ‖T h - ι‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hT_norm
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hT_zero) hT_comp

/-- Right-continuous error-rate corollary of `isCompactOperator_of_isGelfandProjection`: if
`IsGelfandProjection U_h ι ρ_Pi` holds, each $U_h$ ($h > 0$) is finite-dimensional, and $\rho_\Pi$
is continuous within $[0, \infty)$ at $0$, then $\iota$ is a compact operator. -/
theorem isCompactOperator_of_isGelfandProjection_continuousWithinAt
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)] {ι : UHat →L[ℝ] U} {ρ_Pi : ℝ → ℝ}
    (hG : IsGelfandProjection U_h ι ρ_Pi) (hfin : ∀ h > 0, FiniteDimensional ℝ (U_h h))
    (hcont : ContinuousWithinAt ρ_Pi (Set.Ici 0) 0) : IsCompactOperator ι := by
  refine isCompactOperator_of_isGelfandProjection hG hfin ?_
  have hlim0 : Tendsto ρ_Pi (𝓝[Set.Ici 0] 0) (𝓝 0) := by
    simpa only [hG.isErrorRate.map_zero] using hcont.tendsto
  exact hlim0.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

end GelfandDualAndCompactness

/-! ### 6. Uniformly bounded higher-regularity gradients -/

section UniformlyBoundedGrad
variable {U Y UHat : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup UHat] [NormedSpace ℝ UHat]

/-- Standing uniform regularity and gradient-consistency hypotheses on a bounded control subset
$W_U \subseteq V_U$: $\mathrm{dom}(\psi) \subseteq W_U$ and $\mathrm{dom}(\psi_h) \subseteq W_U$
for $h > 0$; $\nabla \widehat{J}$ is $L_{\nabla \widehat{J}}$-Lipschitz on $W_U$ with
$L_{\nabla \widehat{J}} > 0$; for all $h > 0$ and $v_h \in W_U \cap U_h$, $\nabla \widehat{J}(v_h)$
lifts along $\iota$ to $g \in \widehat{U}$ with $\|g\|_{\widehat{U}} \le \ell_{\nabla \widehat{J}}$
($\ell_{\nabla \widehat{J}} > 0$); and $\|\nabla \widehat{J}_h(v_h) - \nabla \widehat{J}(v_h)\|_U
\le \rho_{\nabla \widehat{J}}(h)$ for an error-rate function $\rho_{\nabla \widehat{J}}$. -/
def IsUniformlyBoundedGrad (V_U W_U : Set U) (J : Y × U → ℝ) (S : U → Y) (ψ : U → EReal)
    (U_h : ℝ → Submodule ℝ U) (Y_h : ℝ → Submodule ℝ Y) (S_h : (h : ℝ) → U → Y_h h)
    (ψ_h : (h : ℝ) → U_h h → EReal) (ι : UHat →L[ℝ] U) (L_gradJ ℓ_gradJ : ℝ)
    (ρ_gradJ : ℝ → ℝ) : Prop :=
  Bornology.IsBounded W_U ∧ W_U ⊆ V_U ∧ effectiveDom ψ ⊆ W_U ∧
    (∀ h > 0, ∀ u_h ∈ effectiveDom (ψ_h h), (u_h : U) ∈ W_U) ∧ 0 < L_gradJ ∧
    (∀ u₁ ∈ W_U, ∀ u₂ ∈ W_U,
      ‖gateauxGrad (reducedObj J S) u₁ - gateauxGrad (reducedObj J S) u₂‖ ≤ L_gradJ * ‖u₁ - u₂‖) ∧
    0 < ℓ_gradJ ∧
    (∀ h > 0, ∀ v_h : U_h h, (v_h : U) ∈ W_U →
      ∃ g : UHat, ι g = gateauxGrad (reducedObj J S) (v_h : U) ∧ ‖g‖ ≤ ℓ_gradJ) ∧
    IsErrorRate ρ_gradJ ∧
    (∀ h > 0, ∀ v_h : U_h h, (v_h : U) ∈ W_U →
      ‖gateauxGrad (discAmbientObj J Y_h S_h h) (v_h : U) -
        gateauxGrad (reducedObj J S) (v_h : U)‖ ≤ ρ_gradJ h)

/-- Definitional unfolding of `IsUniformlyBoundedGrad`. -/
theorem isUniformlyBoundedGrad_def (V_U W_U : Set U) (J : Y × U → ℝ) (S : U → Y) (ψ : U → EReal)
    (U_h : ℝ → Submodule ℝ U) (Y_h : ℝ → Submodule ℝ Y) (S_h : (h : ℝ) → U → Y_h h)
    (ψ_h : (h : ℝ) → U_h h → EReal) (ι : UHat →L[ℝ] U) (L_gradJ ℓ_gradJ : ℝ) (ρ_gradJ : ℝ → ℝ) :
    IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ =
      (Bornology.IsBounded W_U ∧ W_U ⊆ V_U ∧ effectiveDom ψ ⊆ W_U ∧
        (∀ h > 0, ∀ u_h ∈ effectiveDom (ψ_h h), (u_h : U) ∈ W_U) ∧ 0 < L_gradJ ∧
        (∀ u₁ ∈ W_U, ∀ u₂ ∈ W_U, ‖gateauxGrad (reducedObj J S) u₁ -
          gateauxGrad (reducedObj J S) u₂‖ ≤ L_gradJ * ‖u₁ - u₂‖) ∧ 0 < ℓ_gradJ ∧
        (∀ h > 0, ∀ v_h : U_h h, (v_h : U) ∈ W_U →
          ∃ g : UHat, ι g = gateauxGrad (reducedObj J S) (v_h : U) ∧ ‖g‖ ≤ ℓ_gradJ) ∧
        IsErrorRate ρ_gradJ ∧ (∀ h > 0, ∀ v_h : U_h h, (v_h : U) ∈ W_U →
          ‖gateauxGrad (discAmbientObj J Y_h S_h h) (v_h : U) -
            gateauxGrad (reducedObj J S) (v_h : U)‖ ≤ ρ_gradJ h)) := by rfl

@[simp, grind =]
theorem isUniformlyBoundedGrad_iff {V_U W_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {U_h : ℝ → Submodule ℝ U} {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {ι : UHat →L[ℝ] U} {L_gradJ ℓ_gradJ : ℝ} {ρ_gradJ : ℝ → ℝ} :
    IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ ↔
      Bornology.IsBounded W_U ∧ W_U ⊆ V_U ∧ effectiveDom ψ ⊆ W_U ∧
        (∀ h > 0, ∀ u_h ∈ effectiveDom (ψ_h h), (u_h : U) ∈ W_U) ∧ 0 < L_gradJ ∧
        (∀ u₁ ∈ W_U, ∀ u₂ ∈ W_U, ‖gateauxGrad (reducedObj J S) u₁ -
          gateauxGrad (reducedObj J S) u₂‖ ≤ L_gradJ * ‖u₁ - u₂‖) ∧ 0 < ℓ_gradJ ∧
        (∀ h > 0, ∀ v_h : U_h h, (v_h : U) ∈ W_U →
          ∃ g : UHat, ι g = gateauxGrad (reducedObj J S) (v_h : U) ∧ ‖g‖ ≤ ℓ_gradJ) ∧
        IsErrorRate ρ_gradJ ∧ (∀ h > 0, ∀ v_h : U_h h, (v_h : U) ∈ W_U →
          ‖gateauxGrad (discAmbientObj J Y_h S_h h) (v_h : U) -
            gateauxGrad (reducedObj J S) (v_h : U)‖ ≤ ρ_gradJ h) := by rfl

section Projections
variable {V_U W_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
  {U_h : ℝ → Submodule ℝ U} {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
  {ψ_h : (h : ℝ) → U_h h → EReal} {ι : UHat →L[ℝ] U} {L_gradJ ℓ_gradJ : ℝ} {ρ_gradJ : ℝ → ℝ}

/-- Extract `Bornology.IsBounded W_U` from `IsUniformlyBoundedGrad`. -/
theorem IsUniformlyBoundedGrad.isBounded_W_U
    (h : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ) :
    Bornology.IsBounded W_U := h.1
/-- Extract `W_U ⊆ V_U` from `IsUniformlyBoundedGrad`. -/
theorem IsUniformlyBoundedGrad.W_U_subset_V_U
    (h : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ) :
    W_U ⊆ V_U := h.2.1
/-- Extract `effectiveDom ψ ⊆ W_U` from `IsUniformlyBoundedGrad`. -/
theorem IsUniformlyBoundedGrad.effectiveDom_subset_W_U
    (h : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ) :
    effectiveDom ψ ⊆ W_U := h.2.2.1
/-- Extract $(u_h : U) \in W_U$ for $h > 0$ and $u_h \in \mathrm{dom}(\psi_h)$. -/
theorem IsUniformlyBoundedGrad.coe_mem_W_U_of_mem_effectiveDom
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    {h : ℝ} (hh : 0 < h) {u_h : U_h h} (hu_h : u_h ∈ effectiveDom (ψ_h h)) :
    (u_h : U) ∈ W_U := hUnif.2.2.2.1 h hh u_h hu_h
/-- Extract `0 < L_gradJ` from `IsUniformlyBoundedGrad`. -/
theorem IsUniformlyBoundedGrad.L_gradJ_pos
    (h : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ) :
    0 < L_gradJ := h.2.2.2.2.1
/-- Extract the Lipschitz bound on $\nabla \widehat{J}$ over $W_U$. -/
theorem IsUniformlyBoundedGrad.norm_gateauxGrad_reducedObj_sub_le
    (h : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    {u₁ u₂ : U} (hu₁ : u₁ ∈ W_U) (hu₂ : u₂ ∈ W_U) :
    ‖gateauxGrad (reducedObj J S) u₁ - gateauxGrad (reducedObj J S) u₂‖ ≤ L_gradJ * ‖u₁ - u₂‖ :=
  h.2.2.2.2.2.1 u₁ hu₁ u₂ hu₂
/-- Extract `0 < ℓ_gradJ` from `IsUniformlyBoundedGrad`. -/
theorem IsUniformlyBoundedGrad.ell_gradJ_pos
    (h : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ) :
    0 < ℓ_gradJ := h.2.2.2.2.2.2.1
/-- Extract the $\widehat{U}$-regularity lift $g \in \widehat{U}$ of $\nabla \widehat{J}(v_h)$. -/
theorem IsUniformlyBoundedGrad.exists_map_eq_gateauxGrad_reducedObj
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    {h : ℝ} (hh : 0 < h) {v_h : U_h h} (hv_h : (v_h : U) ∈ W_U) :
    ∃ g : UHat, ι g = gateauxGrad (reducedObj J S) (v_h : U) ∧ ‖g‖ ≤ ℓ_gradJ :=
  hUnif.2.2.2.2.2.2.2.1 h hh v_h hv_h
/-- Extract `IsErrorRate ρ_gradJ` from `IsUniformlyBoundedGrad`. -/
theorem IsUniformlyBoundedGrad.isErrorRate_gradJ
    (h : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ) :
    IsErrorRate ρ_gradJ := h.2.2.2.2.2.2.2.2.1
/-- Extract $\|\nabla \widehat{J}_h(v_h) - \nabla \widehat{J}(v_h)\|_U \le \rho_{\nabla
\widehat{J}}(h)$ for $h > 0$ and $v_h \in W_U \cap U_h$. -/
theorem IsUniformlyBoundedGrad.norm_gateauxGrad_discAmbientObj_sub_le
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    {h : ℝ} (hh : 0 < h) {v_h : U_h h} (hv_h : (v_h : U) ∈ W_U) :
    ‖gateauxGrad (discAmbientObj J Y_h S_h h) (v_h : U) -
        gateauxGrad (reducedObj J S) (v_h : U)‖ ≤ ρ_gradJ h :=
  hUnif.2.2.2.2.2.2.2.2.2 h hh v_h hv_h

end Projections

/-- Combining `IsGelfandProjection` and `IsUniformlyBoundedGrad`, for every $h > 0$ and
$v_h \in W_U \cap U_h$, $\|\Pi_h \nabla \widehat{J}(v_h) - \nabla \widehat{J}(v_h)\|_U \le
\rho_\Pi(h) \ell_{\nabla \widehat{J}}$. -/
theorem norm_starProjection_gateauxGrad_sub_le
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)] {ι : UHat →L[ℝ] U} {ρ_Pi : ℝ → ℝ}
    {V_U W_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {L_gradJ ℓ_gradJ : ℝ} {ρ_gradJ : ℝ → ℝ}
    (hG : IsGelfandProjection U_h ι ρ_Pi)
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    {h : ℝ} (hh : 0 < h) {v_h : U_h h} (hv_h : (v_h : U) ∈ W_U) :
    ‖(U_h h).starProjection (gateauxGrad (reducedObj J S) (v_h : U)) -
        gateauxGrad (reducedObj J S) (v_h : U)‖ ≤ ρ_Pi h * ℓ_gradJ := by
  obtain ⟨g, hg_eq, hg_norm⟩ := hUnif.exists_map_eq_gateauxGrad_reducedObj hh hv_h
  rw [← hg_eq]
  exact (hG.norm_starProjection_sub_le g hh).trans
    (mul_le_mul_of_nonneg_left hg_norm (hG.isErrorRate.nonneg hh.le))

/-- Symmetric subtraction variant of `norm_starProjection_gateauxGrad_sub_le`:
$\|\nabla \widehat{J}(v_h) - \Pi_h \nabla \widehat{J}(v_h)\|_U \le
\rho_\Pi(h) \ell_{\nabla \widehat{J}}$. -/
theorem norm_gateauxGrad_sub_starProjection_le
    {U_h : ℝ → Submodule ℝ U} [∀ h, CompleteSpace (U_h h)] {ι : UHat →L[ℝ] U} {ρ_Pi : ℝ → ℝ}
    {V_U W_U : Set U} {J : Y × U → ℝ} {S : U → Y} {ψ : U → EReal}
    {Y_h : ℝ → Submodule ℝ Y} {S_h : (h : ℝ) → U → Y_h h}
    {ψ_h : (h : ℝ) → U_h h → EReal} {L_gradJ ℓ_gradJ : ℝ} {ρ_gradJ : ℝ → ℝ}
    (hG : IsGelfandProjection U_h ι ρ_Pi)
    (hUnif : IsUniformlyBoundedGrad V_U W_U J S ψ U_h Y_h S_h ψ_h ι L_gradJ ℓ_gradJ ρ_gradJ)
    {h : ℝ} (hh : 0 < h) {v_h : U_h h} (hv_h : (v_h : U) ∈ W_U) :
    ‖gateauxGrad (reducedObj J S) (v_h : U) -
        (U_h h).starProjection (gateauxGrad (reducedObj J S) (v_h : U))‖ ≤ ρ_Pi h * ℓ_gradJ := by
  rw [norm_sub_rev]
  exact norm_starProjection_gateauxGrad_sub_le hG hUnif hh hv_h

end UniformlyBoundedGrad

/-! ### 7. Infinite-dimensional $\ell^2(\mathbb{N})$ counterexample for discontinuous $\rho_\Pi$ -/

section LpCounterexample

/-- One-dimensional subspace $\mathrm{span}\{e_0\} \subset \ell^2(\mathbb{N})$ spanned by the
zeroth standard unit vector. -/
def lpSingleZeroSubmodule : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ {lp.single 2 0 (1 : ℝ)}

/-- Definitional unfolding of `lpSingleZeroSubmodule`. -/
theorem lpSingleZeroSubmodule_def :
    lpSingleZeroSubmodule = Submodule.span ℝ {lp.single 2 0 (1 : ℝ)} := by rfl

/-- `lpSingleZeroSubmodule` is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalLpSingleZeroSubmodule :
    FiniteDimensional ℝ lpSingleZeroSubmodule := by
  rw [lpSingleZeroSubmodule_def]; infer_instance

/-- `lpSingleZeroSubmodule` is a complete subspace of $\ell^2(\mathbb{N})$. -/
instance instCompleteSpaceLpSingleZeroSubmodule :
    CompleteSpace lpSingleZeroSubmodule := inferInstance

private lemma linearIndependent_lp_single :
    LinearIndependent ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (f : ℕ → ℝ) i) hc
  simp only [lp.coeFn_sum, lp.coeFn_zero, Pi.zero_apply, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, lp.single_apply] at hval
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun hi_not ↦ absurd hi hi_not)] at hval
  simpa using hval

private lemma not_isCompactOperator_id_lp_two :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hcomp
  have : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := lp (fun _ : ℕ ↦ ℝ) 2)).mp hcomp
  have : Finite ℕ :=
    Cardinal.lt_aleph0_iff_finite.mp linearIndependent_lp_single.lt_aleph0_of_finite
  exact not_finite ℕ

private lemma surjective_inclusionInDoubleDual_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
  let D := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H := Φ.comp D.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨D.symm ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨y, rfl⟩ := D.surjective f
  exact InnerProductSpace.toDual_apply_apply.trans
    ((real_inner_comm (D.symm ψ) y).trans InnerProductSpace.toDual_symm_apply)

/-- On the separable infinite-dimensional Hilbert space $U = \widehat{U} = \ell^2(\mathbb{N})$,
with one-dimensional subspaces $U_h = \mathrm{span}\{e_0\}$ and step error rate
$\rho_\Pi(h) = 0$ for $h \le 0$ and $\rho_\Pi(h) = 1$ for $h > 0$, the identity map
$\iota = \mathrm{id}_{\ell^2(\mathbb{N})}$ satisfies `IsGelfandProjection`, every $U_h$ is
finite-dimensional, and `IsInfiniteDimOptProblem`, `IsDiscretizedOptProblem`, and
`IsUniformlyBoundedGrad` simultaneously hold for quadratic tracking $\frac{1}{2}\|u\|^2$ on the
closed unit ball, yet $\iota$ is not a compact operator. -/
theorem isGelfandProjection_id_lp_two_not_isCompactOperator :
    IsInfiniteDimOptProblem Set.univ
        (fun p : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2)
        (fun _ : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (0 : lp (fun _ : ℕ ↦ ℝ) 2))
        (VariationalAnalysis.charIndicator {(0 : lp (fun _ : ℕ ↦ ℝ) 2)}) ∧
      IsDiscretizedOptProblem Set.univ
        (fun _ : ℝ ↦ lpSingleZeroSubmodule) (fun _ : ℝ ↦ lpSingleZeroSubmodule)
        (fun _ _ ↦ 0) (fun _ ↦ VariationalAnalysis.charIndicator {(0 : lpSingleZeroSubmodule)}) ∧
      IsGelfandProjection (fun _ : ℝ ↦ lpSingleZeroSubmodule)
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
        (fun h : ℝ ↦ if h ≤ 0 then 0 else 1) ∧
      (∀ h > 0, FiniteDimensional ℝ ((fun _ : ℝ ↦ lpSingleZeroSubmodule) h)) ∧
      IsUniformlyBoundedGrad Set.univ (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
        (fun p : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2)
        (fun _ : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (0 : lp (fun _ : ℕ ↦ ℝ) 2))
        (VariationalAnalysis.charIndicator {(0 : lp (fun _ : ℕ ↦ ℝ) 2)})
        (fun _ : ℝ ↦ lpSingleZeroSubmodule) (fun _ : ℝ ↦ lpSingleZeroSubmodule)
        (fun _ _ ↦ 0) (fun _ ↦ VariationalAnalysis.charIndicator {(0 : lpSingleZeroSubmodule)})
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) 1 1 (fun _ ↦ 0) ∧
      ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  let U := lp (fun _ : ℕ ↦ ℝ) 2
  let ρ_Pi : ℝ → ℝ := fun h ↦ if h ≤ 0 then 0 else 1
  let J : U × U → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2
  let S : U → U := fun _ ↦ 0
  have hsep : TopologicalSpace.SeparableSpace U := lp.separableSpace (by norm_num)
  have hJ_diff : ContDiff ℝ 1 J := contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hψ : IsProperClosedConvex (VariationalAnalysis.charIndicator {(0 : U)}) :=
    isProperClosedConvex_charIndicator (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hTrue : IsInfiniteDimOptProblem Set.univ J S
      (VariationalAnalysis.charIndicator {(0 : U)}) :=
    ⟨inferInstance, hsep, hsep, hψ, hJ_diff, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hDisc : IsDiscretizedOptProblem Set.univ (fun _ ↦ lpSingleZeroSubmodule)
      (fun _ ↦ lpSingleZeroSubmodule) (fun _ _ ↦ 0)
      (fun _ ↦ VariationalAnalysis.charIndicator {(0 : lpSingleZeroSubmodule)}) :=
    isDiscretizedOptProblem_of_completeSpace
      (fun _ _ ↦ isProperClosedConvex_charIndicator (Set.singleton_nonempty 0) isClosed_singleton
        (convex_singleton 0))
      (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ contDiffOn_const)
  have hρ : IsErrorRate ρ_Pi := by
    refine IsErrorRate.of_monotoneOn (fun a _ b _ hab ↦ ?_) (ite_eq_left le_rfl)
    dsimp only [ρ_Pi]; split_ifs <;> linarith
  have hG : IsGelfandProjection (fun _ ↦ lpSingleZeroSubmodule)
      (ContinuousLinearMap.id ℝ U) ρ_Pi := by
    refine ⟨inferInstance, surjective_inclusionInDoubleDual_hilbert, Function.injective_id,
      denseRange_id, hρ, fun v h hh ↦ ?_⟩
    rw [show ρ_Pi h = 1 from ite_eq_right (not_le.mpr hh), one_mul, ContinuousLinearMap.id_apply,
      norm_sub_rev, ← lpSingleZeroSubmodule.starProjection_orthogonal_val v]
    exact lpSingleZeroSubmoduleᗮ.norm_starProjection_apply_le v
  have hgrad : ∀ u : U, gateauxGrad (reducedObj J S) u = u := fun u ↦ by
    have hf : HasFDerivAt (reducedObj J S) (InnerProductSpace.toDual ℝ U u) u := by
      refine (((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext w
      simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      ring
    exact gateauxGrad_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt.mpr hf)
  have hgrad_amb : ∀ h : ℝ, discAmbientObj J (fun _ ↦ lpSingleZeroSubmodule)
      (fun _ _ ↦ 0) h = reducedObj J S := fun _ ↦ by ext u; rfl
  have hUnif : IsUniformlyBoundedGrad Set.univ (Metric.closedBall (0 : U) 1) J S
      (VariationalAnalysis.charIndicator {(0 : U)}) (fun _ ↦ lpSingleZeroSubmodule)
      (fun _ ↦ lpSingleZeroSubmodule) (fun _ _ ↦ 0)
      (fun _ ↦ VariationalAnalysis.charIndicator {(0 : lpSingleZeroSubmodule)})
      (ContinuousLinearMap.id ℝ U) 1 1 (fun _ ↦ 0) := by
    refine ⟨Metric.isBounded_closedBall, subset_univ _, ?_, ?_, zero_lt_one, ?_, zero_lt_one, ?_,
      isErrorRate_zero, ?_⟩
    · rw [effectiveDom_charIndicator, Set.singleton_subset_iff]
      exact Metric.mem_closedBall_self zero_le_one
    · intro _ _ u_h hu_h
      rw [effectiveDom_charIndicator, Set.mem_singleton_iff] at hu_h
      subst hu_h; simp
    · intro u₁ _ u₂ _; rw [hgrad u₁, hgrad u₂, one_mul]
    · intro _ _ v_h hv_h
      refine ⟨(v_h : U), by simp [hgrad], ?_⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hv_h
    · intro h _ _ _; rw [hgrad_amb h, sub_self, norm_zero]
  exact ⟨hTrue, hDisc, hG, fun _ _ ↦ inferInstance, hUnif, not_isCompactOperator_id_lp_two⟩

/-- Existential formulation on $\ell^2(\mathbb{N})$ showing that `IsGelfandProjection` together
with finite-dimensionality of every $U_h$ ($h > 0$) does not imply compactness of $\iota$ without
right-continuity of $\rho_\Pi$ at $0$. -/
theorem exists_isGelfandProjection_not_isCompactOperator :
    ∃ (U_h : ℝ → Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : ∀ h, CompleteSpace (U_h h))
      (ι : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (ρ_Pi : ℝ → ℝ),
      IsGelfandProjection U_h ι ρ_Pi ∧
        (∀ h > 0, FiniteDimensional ℝ (U_h h)) ∧
        ¬ IsCompactOperator ι := by
  have h := isGelfandProjection_id_lp_two_not_isCompactOperator
  exact ⟨_, fun _ ↦ inferInstance, _, _, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end LpCounterexample

end Papers.arxiv_2402_15948

end
