module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov, Sh. B. Redjepov, J. B.
   Usmonov, "2D Moore CA with new boundary conditions and its reversibility", arXiv:2406.06195,
   https://arxiv.org/abs/2406.06195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# 2D Finite Grid Cellular Automata with Moore Neighborhoods and Mixed Boundary Conditions

This module defines the lattice boundary configurations, mixed boundary maps, local Moore
neighborhood rules, matrix-to-vector linear identifications, rule transition matrices, and
canonical block-tridiagonal / corner-perturbed matrix constructors on finite `m × n` grids.

## Main declarations

* `BoundaryType`, `CornerRule`, `BoundaryConfig`: elementary boundary types (`adiabatic`, `null`,
  `periodic`, `reflexive`), corner resolution rules, and full 4-side / 4-corner configurations,
  together with `pureBC`, `phiBC`, `psiBC`, `tauBC`, `sigmaBC`, `lambdaBC`, `xiBC`, `phi90BC`,
  `phi180BC`, `phi270BC`, and clockwise rotations `rot90`, `rot180`, `rot270`.
* `mixedPhi`, `mixedPsi`, `mixedTau`, `mixedSigma`, `mixedLambda`, `mixedXi`, `mixedPhi90`,
  `mixedPhi180`, `mixedPhi270`: non-bijective boundary maps on `BoundaryType`.
* `MooreRule`, `MooreRule.vonNeumann`, `MooreRule.rot90`, `MooreRule.rot180`, `MooreRule.rot270`:
  8-neighbor Moore transition weights and rotations.
* `axisResolve`, `ghostResolve`, `ghostEval`, `mooreStep`: ghost-cell coordinate resolution and
  the 2D linear Moore update operator on `Matrix (Fin m) (Fin n) R`.
* `configToVec`, `mooreLinearMap`, `ruleLinearMap`, `ruleMatrix`: row-major flattening equivalence
  via `finProdFinEquiv` and the `mn × mn` rule transition matrix.
* `shiftSuper`, `shiftSub`, `unitMat`, `blockA`, `blockB`, `blockC`, `blockMatrixOf`,
  `blockTridiagBlocks`, `blockTridiagCorner`: canonical `n × n` shift/unit blocks and block
  assembly via `Matrix.comp` and `finProdFinEquiv`.

## Source correspondence

Corresponds to `Aritcle.tex` (`arXiv:2406.06195`, Sections 2–3):

* `\label{1}`, `\label{rem1}`: `MooreRule`, `MooreRule.vonNeumann`, `mooreStep`.
* `\label{tab:T1}`–`\label{tab:T4}`: `BoundaryType`, `pureBC`, `axisResolve`, `ghostResolve`.
* `\label{eq2}`: `configToVec`, `ruleLinearMap`, `ruleMatrix`.
* `\label{nrfunc0}`–`\label{pafunc0}`, `\label{ptable}`: `mixedPhi`–`mixedPhi270`,
  `phiBC`–`phi270BC`, `MooreRule.rot90`, `MooreRule.rot180`, `MooreRule.rot270`.
* `\label{T0}`, `\label{equa1}`: `shiftSuper`,
  `shiftSub`, `unitMat`, `blockA`, `blockB`, `blockC`, `blockMatrixOf`, `blockTridiagCorner`.

## Formalization Notes

In `Aritcle.tex` Section 3.1, the rotated boundary map for `90°` swaps side labels in prose,
whereas the explicit equations and rule matrix determine `phi90BC` (`Top = null`, `Right = null`,
`Bottom = reflexive`, `Left = reflexive`). In Section 3.1 (`270°`), the prose mapping repeats
`\phi` with `\theta`; the rule matrix determines `phi270BC` (`Top = reflexive`,
`Right = reflexive`, `Bottom = null`, `Left = null`). Under the clockwise side cycle
`(Top, Right, Bottom, Left) = (α, η, π, ρ)`, `mixedPhi`–`mixedPhi270` produce all 9 side
assignments coherently.
-/

public section

namespace Papers.arxiv_2406_06195

open scoped Matrix

/-! ### Boundary types and mixed boundary configurations -/

/-- Elementary boundary condition types on a 2D finite lattice:
adiabatic (`α`), null (`η`), periodic (`π`), and reflexive (`ρ`). -/
inductive BoundaryType : Type
  | adiabatic
  | null
  | periodic
  | reflexive
  deriving DecidableEq, Repr

/-- Explicit equivalence between `BoundaryType` and `Fin 4`. -/
def boundaryTypeEquivFin4 : BoundaryType ≃ Fin 4 where
  toFun
    | .adiabatic => 0
    | .null => 1
    | .periodic => 2
    | .reflexive => 3
  invFun i := match i with
    | 0 => .adiabatic
    | 1 => .null
    | 2 => .periodic
    | 3 => .reflexive
  left_inv b := by cases b <;> rfl
  right_inv i := by
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

/-- `Fintype` instance on `BoundaryType` inherited from `Fin 4`. -/
instance instFintypeBoundaryType : Fintype BoundaryType :=
  Fintype.ofEquiv (Fin 4) boundaryTypeEquivFin4.symm

/-- Resolution rule for an out-of-bounds diagonal corner ghost cell:
either forced to zero (`null`) or resolved independently along row and column axes (`sides`). -/
inductive CornerRule : Type
  | null
  | sides (rowBC colBC : BoundaryType)
  deriving DecidableEq, Repr

/-- Swap the row and column boundary types of a `CornerRule` (used under 90° grid rotation). -/
def CornerRule.swap : CornerRule → CornerRule
  | .null => .null
  | .sides rowBC colBC => .sides colBC rowBC

@[simp] theorem CornerRule.swap_null : CornerRule.null.swap = .null := by rfl
@[simp] theorem CornerRule.swap_sides (rowBC colBC : BoundaryType) :
    (CornerRule.sides rowBC colBC).swap = .sides colBC rowBC := by rfl
@[simp] theorem CornerRule.swap_swap (cr : CornerRule) : cr.swap.swap = cr := by
  cases cr <;> rfl

/-- Complete boundary configuration specifying the four edge boundary types (`top`, `bottom`,
`left`, `right`) and the four diagonal corner rules (`tl`, `tr`, `bl`, `br`). -/
@[ext]
structure BoundaryConfig : Type where
  /-- Boundary condition along the top edge (`r = -1`). -/
  top : BoundaryType
  /-- Boundary condition along the bottom edge (`r = m`). -/
  bottom : BoundaryType
  /-- Boundary condition along the left edge (`c = -1`). -/
  left : BoundaryType
  /-- Boundary condition along the right edge (`c = n`). -/
  right : BoundaryType
  /-- Corner rule at the top-left diagonal neighbor `(-1, -1)`. -/
  tl : CornerRule
  /-- Corner rule at the top-right diagonal neighbor `(-1, n)`. -/
  tr : CornerRule
  /-- Corner rule at the bottom-left diagonal neighbor `(m, -1)`. -/
  bl : CornerRule
  /-- Corner rule at the bottom-right diagonal neighbor `(m, n)`. -/
  br : CornerRule
  deriving DecidableEq, Repr

/-- Non-bijective mixed boundary map `φ` mapping `{α, ρ} ↦ η` and `{η, π} ↦ ρ`. -/
def mixedPhi : BoundaryType → BoundaryType
  | .adiabatic | .reflexive => .null
  | .null | .periodic => .reflexive

/-- Non-bijective mixed boundary map `ψ` mapping `{α, ρ} ↦ η` and `{η, π} ↦ π`. -/
def mixedPsi : BoundaryType → BoundaryType
  | .adiabatic | .reflexive => .null
  | .null | .periodic => .periodic

/-- Non-bijective mixed boundary map `τ` mapping `{α, ρ} ↦ η` and `{η, π} ↦ α`. -/
def mixedTau : BoundaryType → BoundaryType
  | .adiabatic | .reflexive => .null
  | .null | .periodic => .adiabatic

/-- Non-bijective mixed boundary map `σ` mapping `{α, ρ} ↦ ρ` and `{η, π} ↦ α`. -/
def mixedSigma : BoundaryType → BoundaryType
  | .adiabatic | .reflexive => .reflexive
  | .null | .periodic => .adiabatic

/-- Non-bijective mixed boundary map `λ` mapping `{α, ρ} ↦ ρ` and `{η, π} ↦ π`. -/
def mixedLambda : BoundaryType → BoundaryType
  | .adiabatic | .reflexive => .reflexive
  | .null | .periodic => .periodic

/-- Non-bijective mixed boundary map `ξ` mapping `{α, ρ} ↦ π` and `{η, π} ↦ α`. -/
def mixedXi : BoundaryType → BoundaryType
  | .adiabatic | .reflexive => .periodic
  | .null | .periodic => .adiabatic

/-- 90°-rotated mixed boundary map `φ_{90°}` mapping `{α, η} ↦ η` and `{π, ρ} ↦ ρ`. -/
def mixedPhi90 : BoundaryType → BoundaryType
  | .adiabatic | .null => .null
  | .periodic | .reflexive => .reflexive

/-- 180°-rotated mixed boundary map `φ_{180°}` mapping `{η, π} ↦ η` and `{α, ρ} ↦ ρ`. -/
def mixedPhi180 : BoundaryType → BoundaryType
  | .null | .periodic => .null
  | .adiabatic | .reflexive => .reflexive

/-- 270°-rotated mixed boundary map `φ_{270°}` mapping `{π, ρ} ↦ η` and `{α, η} ↦ ρ`. -/
def mixedPhi270 : BoundaryType → BoundaryType
  | .periodic | .reflexive => .null
  | .adiabatic | .null => .reflexive

section MixedMapSimp

@[simp] theorem mixedPhi_adiabatic : mixedPhi .adiabatic = .null := by rfl
@[simp] theorem mixedPhi_null : mixedPhi .null = .reflexive := by rfl
@[simp] theorem mixedPhi_periodic : mixedPhi .periodic = .reflexive := by rfl
@[simp] theorem mixedPhi_reflexive : mixedPhi .reflexive = .null := by rfl
@[simp] theorem mixedPsi_adiabatic : mixedPsi .adiabatic = .null := by rfl
@[simp] theorem mixedPsi_null : mixedPsi .null = .periodic := by rfl
@[simp] theorem mixedPsi_periodic : mixedPsi .periodic = .periodic := by rfl
@[simp] theorem mixedPsi_reflexive : mixedPsi .reflexive = .null := by rfl
@[simp] theorem mixedTau_adiabatic : mixedTau .adiabatic = .null := by rfl
@[simp] theorem mixedTau_null : mixedTau .null = .adiabatic := by rfl
@[simp] theorem mixedTau_periodic : mixedTau .periodic = .adiabatic := by rfl
@[simp] theorem mixedTau_reflexive : mixedTau .reflexive = .null := by rfl
@[simp] theorem mixedSigma_adiabatic : mixedSigma .adiabatic = .reflexive := by rfl
@[simp] theorem mixedSigma_null : mixedSigma .null = .adiabatic := by rfl
@[simp] theorem mixedSigma_periodic : mixedSigma .periodic = .adiabatic := by rfl
@[simp] theorem mixedSigma_reflexive : mixedSigma .reflexive = .reflexive := by rfl
@[simp] theorem mixedLambda_adiabatic : mixedLambda .adiabatic = .reflexive := by rfl
@[simp] theorem mixedLambda_null : mixedLambda .null = .periodic := by rfl
@[simp] theorem mixedLambda_periodic : mixedLambda .periodic = .periodic := by rfl
@[simp] theorem mixedLambda_reflexive : mixedLambda .reflexive = .reflexive := by rfl
@[simp] theorem mixedXi_adiabatic : mixedXi .adiabatic = .periodic := by rfl
@[simp] theorem mixedXi_null : mixedXi .null = .adiabatic := by rfl
@[simp] theorem mixedXi_periodic : mixedXi .periodic = .adiabatic := by rfl
@[simp] theorem mixedXi_reflexive : mixedXi .reflexive = .periodic := by rfl
@[simp] theorem mixedPhi90_adiabatic : mixedPhi90 .adiabatic = .null := by rfl
@[simp] theorem mixedPhi90_null : mixedPhi90 .null = .null := by rfl
@[simp] theorem mixedPhi90_periodic : mixedPhi90 .periodic = .reflexive := by rfl
@[simp] theorem mixedPhi90_reflexive : mixedPhi90 .reflexive = .reflexive := by rfl
@[simp] theorem mixedPhi180_adiabatic : mixedPhi180 .adiabatic = .reflexive := by rfl
@[simp] theorem mixedPhi180_null : mixedPhi180 .null = .null := by rfl
@[simp] theorem mixedPhi180_periodic : mixedPhi180 .periodic = .null := by rfl
@[simp] theorem mixedPhi180_reflexive : mixedPhi180 .reflexive = .reflexive := by rfl
@[simp] theorem mixedPhi270_adiabatic : mixedPhi270 .adiabatic = .reflexive := by rfl
@[simp] theorem mixedPhi270_null : mixedPhi270 .null = .reflexive := by rfl
@[simp] theorem mixedPhi270_periodic : mixedPhi270 .periodic = .null := by rfl
@[simp] theorem mixedPhi270_reflexive : mixedPhi270 .reflexive = .null := by rfl

end MixedMapSimp

/-- Uniform boundary configuration applying a single `BoundaryType` to all edges and corners. -/
def pureBC (b : BoundaryType) : BoundaryConfig :=
  ⟨b, b, b, b, .sides b b, .sides b b, .sides b b, .sides b b⟩

/-- Definitional expansion of `pureBC`. -/
theorem pureBC_def (b : BoundaryType) :
    pureBC b = ⟨b, b, b, b, .sides b b, .sides b b, .sides b b, .sides b b⟩ := by rfl

@[simp] theorem pureBC_top (b : BoundaryType) : (pureBC b).top = b := by rfl
@[simp] theorem pureBC_bottom (b : BoundaryType) : (pureBC b).bottom = b := by rfl
@[simp] theorem pureBC_left (b : BoundaryType) : (pureBC b).left = b := by rfl
@[simp] theorem pureBC_right (b : BoundaryType) : (pureBC b).right = b := by rfl
@[simp] theorem pureBC_tl (b : BoundaryType) : (pureBC b).tl = .sides b b := by rfl
@[simp] theorem pureBC_tr (b : BoundaryType) : (pureBC b).tr = .sides b b := by rfl
@[simp] theorem pureBC_bl (b : BoundaryType) : (pureBC b).bl = .sides b b := by rfl
@[simp] theorem pureBC_br (b : BoundaryType) : (pureBC b).br = .sides b b := by rfl

/-- Boundary configuration induced by `φ`: Top/Left null, Bottom/Right reflexive. -/
def phiBC : BoundaryConfig :=
  ⟨.null, .reflexive, .null, .reflexive, .sides .null .null,
    .sides .null .null, .sides .reflexive .reflexive, .sides .reflexive .reflexive⟩

/-- Boundary configuration induced by `ψ`: Top/Left null, Bottom/Right periodic. -/
def psiBC : BoundaryConfig :=
  ⟨.null, .periodic, .null, .periodic, .sides .null .null,
    .sides .null .null, .sides .periodic .periodic, .sides .periodic .periodic⟩

/-- Boundary configuration induced by `τ`: Top/Left null, Bottom/Right adiabatic. -/
def tauBC : BoundaryConfig :=
  ⟨.null, .adiabatic, .null, .adiabatic, .sides .null .null,
    .sides .null .null, .sides .adiabatic .adiabatic, .sides .adiabatic .adiabatic⟩

/-- Boundary configuration induced by `σ`: Top/Left reflexive, Bottom/Right adiabatic. -/
def sigmaBC : BoundaryConfig :=
  ⟨.reflexive, .adiabatic, .reflexive, .adiabatic, .sides .reflexive .reflexive,
    .sides .reflexive .reflexive, .sides .adiabatic .adiabatic, .sides .adiabatic .adiabatic⟩

/-- Boundary configuration induced by `λ`: Top/Left reflexive, Bottom/Right periodic. -/
def lambdaBC : BoundaryConfig :=
  ⟨.reflexive, .periodic, .reflexive, .periodic, .sides .reflexive .reflexive,
    .sides .reflexive .reflexive, .sides .periodic .periodic, .sides .periodic .periodic⟩

/-- Boundary configuration induced by `ξ`: Top/Left periodic, Bottom/Right adiabatic. -/
def xiBC : BoundaryConfig :=
  ⟨.periodic, .adiabatic, .periodic, .adiabatic, .sides .periodic .periodic,
    .sides .periodic .periodic, .sides .adiabatic .adiabatic, .sides .adiabatic .adiabatic⟩

/-- Boundary configuration induced by `φ_{90°}`: Top/Right null, Bottom/Left reflexive. -/
def phi90BC : BoundaryConfig :=
  ⟨.null, .reflexive, .reflexive, .null, .sides .reflexive .reflexive,
    .sides .null .null, .sides .reflexive .reflexive, .sides .null .null⟩

/-- Boundary configuration induced by `φ_{180°}`: Top/Left reflexive, Bottom/Right null. -/
def phi180BC : BoundaryConfig :=
  ⟨.reflexive, .null, .reflexive, .null, .sides .reflexive .reflexive,
    .sides .reflexive .reflexive, .sides .null .null, .sides .null .null⟩

/-- Boundary configuration induced by `φ_{270°}`: Top/Right reflexive, Bottom/Left null. -/
def phi270BC : BoundaryConfig :=
  ⟨.reflexive, .null, .null, .reflexive, .sides .null .null,
    .sides .reflexive .reflexive, .sides .null .null, .sides .reflexive .reflexive⟩

section PresetBCAPI

theorem phiBC_def : phiBC = ⟨.null, .reflexive, .null, .reflexive, .sides .null .null,
    .sides .null .null, .sides .reflexive .reflexive, .sides .reflexive .reflexive⟩ := by rfl
theorem psiBC_def : psiBC = ⟨.null, .periodic, .null, .periodic, .sides .null .null,
    .sides .null .null, .sides .periodic .periodic, .sides .periodic .periodic⟩ := by rfl
theorem tauBC_def : tauBC = ⟨.null, .adiabatic, .null, .adiabatic, .sides .null .null,
    .sides .null .null, .sides .adiabatic .adiabatic, .sides .adiabatic .adiabatic⟩ := by rfl
theorem sigmaBC_def : sigmaBC = ⟨.reflexive, .adiabatic, .reflexive, .adiabatic,
    .sides .reflexive .reflexive, .sides .reflexive .reflexive,
    .sides .adiabatic .adiabatic, .sides .adiabatic .adiabatic⟩ := by rfl
theorem lambdaBC_def : lambdaBC = ⟨.reflexive, .periodic, .reflexive, .periodic,
    .sides .reflexive .reflexive, .sides .reflexive .reflexive,
    .sides .periodic .periodic, .sides .periodic .periodic⟩ := by rfl
theorem xiBC_def : xiBC = ⟨.periodic, .adiabatic, .periodic, .adiabatic,
    .sides .periodic .periodic, .sides .periodic .periodic,
    .sides .adiabatic .adiabatic, .sides .adiabatic .adiabatic⟩ := by rfl
theorem phi90BC_def : phi90BC = ⟨.null, .reflexive, .reflexive, .null,
    .sides .reflexive .reflexive, .sides .null .null,
    .sides .reflexive .reflexive, .sides .null .null⟩ := by rfl
theorem phi180BC_def : phi180BC = ⟨.reflexive, .null, .reflexive, .null,
    .sides .reflexive .reflexive, .sides .reflexive .reflexive,
    .sides .null .null, .sides .null .null⟩ := by rfl
theorem phi270BC_def : phi270BC = ⟨.reflexive, .null, .null, .reflexive,
    .sides .null .null, .sides .reflexive .reflexive,
    .sides .null .null, .sides .reflexive .reflexive⟩ := by rfl

@[simp] theorem phiBC_top : phiBC.top = .null := by rfl
@[simp] theorem phiBC_bottom : phiBC.bottom = .reflexive := by rfl
@[simp] theorem phiBC_left : phiBC.left = .null := by rfl
@[simp] theorem phiBC_right : phiBC.right = .reflexive := by rfl
@[simp] theorem phiBC_tl : phiBC.tl = .sides .null .null := by rfl
@[simp] theorem phiBC_tr : phiBC.tr = .sides .null .null := by rfl
@[simp] theorem phiBC_bl : phiBC.bl = .sides .reflexive .reflexive := by rfl
@[simp] theorem phiBC_br : phiBC.br = .sides .reflexive .reflexive := by rfl
@[simp] theorem psiBC_top : psiBC.top = .null := by rfl
@[simp] theorem psiBC_bottom : psiBC.bottom = .periodic := by rfl
@[simp] theorem psiBC_left : psiBC.left = .null := by rfl
@[simp] theorem psiBC_right : psiBC.right = .periodic := by rfl
@[simp] theorem psiBC_tl : psiBC.tl = .sides .null .null := by rfl
@[simp] theorem psiBC_tr : psiBC.tr = .sides .null .null := by rfl
@[simp] theorem psiBC_bl : psiBC.bl = .sides .periodic .periodic := by rfl
@[simp] theorem psiBC_br : psiBC.br = .sides .periodic .periodic := by rfl
@[simp] theorem tauBC_top : tauBC.top = .null := by rfl
@[simp] theorem tauBC_bottom : tauBC.bottom = .adiabatic := by rfl
@[simp] theorem tauBC_left : tauBC.left = .null := by rfl
@[simp] theorem tauBC_right : tauBC.right = .adiabatic := by rfl
@[simp] theorem tauBC_tl : tauBC.tl = .sides .null .null := by rfl
@[simp] theorem tauBC_tr : tauBC.tr = .sides .null .null := by rfl
@[simp] theorem tauBC_bl : tauBC.bl = .sides .adiabatic .adiabatic := by rfl
@[simp] theorem tauBC_br : tauBC.br = .sides .adiabatic .adiabatic := by rfl
@[simp] theorem sigmaBC_top : sigmaBC.top = .reflexive := by rfl
@[simp] theorem sigmaBC_bottom : sigmaBC.bottom = .adiabatic := by rfl
@[simp] theorem sigmaBC_left : sigmaBC.left = .reflexive := by rfl
@[simp] theorem sigmaBC_right : sigmaBC.right = .adiabatic := by rfl
@[simp] theorem sigmaBC_tl : sigmaBC.tl = .sides .reflexive .reflexive := by rfl
@[simp] theorem sigmaBC_tr : sigmaBC.tr = .sides .reflexive .reflexive := by rfl
@[simp] theorem sigmaBC_bl : sigmaBC.bl = .sides .adiabatic .adiabatic := by rfl
@[simp] theorem sigmaBC_br : sigmaBC.br = .sides .adiabatic .adiabatic := by rfl
@[simp] theorem lambdaBC_top : lambdaBC.top = .reflexive := by rfl
@[simp] theorem lambdaBC_bottom : lambdaBC.bottom = .periodic := by rfl
@[simp] theorem lambdaBC_left : lambdaBC.left = .reflexive := by rfl
@[simp] theorem lambdaBC_right : lambdaBC.right = .periodic := by rfl
@[simp] theorem lambdaBC_tl : lambdaBC.tl = .sides .reflexive .reflexive := by rfl
@[simp] theorem lambdaBC_tr : lambdaBC.tr = .sides .reflexive .reflexive := by rfl
@[simp] theorem lambdaBC_bl : lambdaBC.bl = .sides .periodic .periodic := by rfl
@[simp] theorem lambdaBC_br : lambdaBC.br = .sides .periodic .periodic := by rfl
@[simp] theorem xiBC_top : xiBC.top = .periodic := by rfl
@[simp] theorem xiBC_bottom : xiBC.bottom = .adiabatic := by rfl
@[simp] theorem xiBC_left : xiBC.left = .periodic := by rfl
@[simp] theorem xiBC_right : xiBC.right = .adiabatic := by rfl
@[simp] theorem xiBC_tl : xiBC.tl = .sides .periodic .periodic := by rfl
@[simp] theorem xiBC_tr : xiBC.tr = .sides .periodic .periodic := by rfl
@[simp] theorem xiBC_bl : xiBC.bl = .sides .adiabatic .adiabatic := by rfl
@[simp] theorem xiBC_br : xiBC.br = .sides .adiabatic .adiabatic := by rfl
@[simp] theorem phi90BC_top : phi90BC.top = .null := by rfl
@[simp] theorem phi90BC_bottom : phi90BC.bottom = .reflexive := by rfl
@[simp] theorem phi90BC_left : phi90BC.left = .reflexive := by rfl
@[simp] theorem phi90BC_right : phi90BC.right = .null := by rfl
@[simp] theorem phi90BC_tl : phi90BC.tl = .sides .reflexive .reflexive := by rfl
@[simp] theorem phi90BC_tr : phi90BC.tr = .sides .null .null := by rfl
@[simp] theorem phi90BC_bl : phi90BC.bl = .sides .reflexive .reflexive := by rfl
@[simp] theorem phi90BC_br : phi90BC.br = .sides .null .null := by rfl
@[simp] theorem phi180BC_top : phi180BC.top = .reflexive := by rfl
@[simp] theorem phi180BC_bottom : phi180BC.bottom = .null := by rfl
@[simp] theorem phi180BC_left : phi180BC.left = .reflexive := by rfl
@[simp] theorem phi180BC_right : phi180BC.right = .null := by rfl
@[simp] theorem phi180BC_tl : phi180BC.tl = .sides .reflexive .reflexive := by rfl
@[simp] theorem phi180BC_tr : phi180BC.tr = .sides .reflexive .reflexive := by rfl
@[simp] theorem phi180BC_bl : phi180BC.bl = .sides .null .null := by rfl
@[simp] theorem phi180BC_br : phi180BC.br = .sides .null .null := by rfl
@[simp] theorem phi270BC_top : phi270BC.top = .reflexive := by rfl
@[simp] theorem phi270BC_bottom : phi270BC.bottom = .null := by rfl
@[simp] theorem phi270BC_left : phi270BC.left = .null := by rfl
@[simp] theorem phi270BC_right : phi270BC.right = .reflexive := by rfl
@[simp] theorem phi270BC_tl : phi270BC.tl = .sides .null .null := by rfl
@[simp] theorem phi270BC_tr : phi270BC.tr = .sides .reflexive .reflexive := by rfl
@[simp] theorem phi270BC_bl : phi270BC.bl = .sides .null .null := by rfl
@[simp] theorem phi270BC_br : phi270BC.br = .sides .reflexive .reflexive := by rfl

end PresetBCAPI

/-- Rotate a `BoundaryConfig` clockwise by 90°. -/
def BoundaryConfig.rot90 (bc : BoundaryConfig) : BoundaryConfig where
  top := bc.left
  right := bc.top
  bottom := bc.right
  left := bc.bottom
  tl := bc.bl.swap
  tr := bc.tl.swap
  br := bc.tr.swap
  bl := bc.br.swap

/-- Rotate a `BoundaryConfig` by 180°. -/
def BoundaryConfig.rot180 (bc : BoundaryConfig) : BoundaryConfig :=
  bc.rot90.rot90

/-- Rotate a `BoundaryConfig` clockwise by 270°. -/
def BoundaryConfig.rot270 (bc : BoundaryConfig) : BoundaryConfig :=
  bc.rot90.rot180

theorem BoundaryConfig.rot90_def (bc : BoundaryConfig) :
    bc.rot90 = ⟨bc.left, bc.right, bc.bottom, bc.top,
      bc.bl.swap, bc.tl.swap, bc.br.swap, bc.tr.swap⟩ := by rfl

theorem BoundaryConfig.rot180_def (bc : BoundaryConfig) :
    bc.rot180 = ⟨bc.bottom, bc.top, bc.right, bc.left, bc.br, bc.bl, bc.tr, bc.tl⟩ := by
  cases bc
  simp [BoundaryConfig.rot180, BoundaryConfig.rot90]

theorem BoundaryConfig.rot270_def (bc : BoundaryConfig) :
    bc.rot270 = ⟨bc.right, bc.left, bc.top, bc.bottom,
      bc.tr.swap, bc.br.swap, bc.tl.swap, bc.bl.swap⟩ := by
  cases bc
  simp [BoundaryConfig.rot270, BoundaryConfig.rot180, BoundaryConfig.rot90]

@[simp] theorem BoundaryConfig.rot90_phiBC : phiBC.rot90 = phi90BC := by rfl
@[simp] theorem BoundaryConfig.rot90_phi90BC : phi90BC.rot90 = phi180BC := by rfl
@[simp] theorem BoundaryConfig.rot90_phi180BC : phi180BC.rot90 = phi270BC := by rfl
@[simp] theorem BoundaryConfig.rot90_phi270BC : phi270BC.rot90 = phiBC := by rfl
@[simp] theorem BoundaryConfig.rot180_phiBC : phiBC.rot180 = phi180BC := by rfl
@[simp] theorem BoundaryConfig.rot270_phiBC : phiBC.rot270 = phi270BC := by rfl
@[simp] theorem BoundaryConfig.rot90_pureBC (b : BoundaryType) :
    (pureBC b).rot90 = pureBC b := by rfl
@[simp] theorem BoundaryConfig.rot180_pureBC (b : BoundaryType) :
    (pureBC b).rot180 = pureBC b := by rfl
@[simp] theorem BoundaryConfig.rot270_pureBC (b : BoundaryType) :
    (pureBC b).rot270 = pureBC b := by rfl
@[simp] theorem BoundaryConfig.rot90_rot90 (bc : BoundaryConfig) :
    bc.rot90.rot90 = bc.rot180 := by rfl
@[simp] theorem BoundaryConfig.rot180_rot180 (bc : BoundaryConfig) :
    bc.rot180.rot180 = bc := by
  cases bc; simp [BoundaryConfig.rot180_def]
@[simp] theorem BoundaryConfig.rot90_rot180 (bc : BoundaryConfig) :
    bc.rot90.rot180 = bc.rot270 := by rfl
@[simp] theorem BoundaryConfig.rot180_rot90 (bc : BoundaryConfig) :
    bc.rot180.rot90 = bc.rot270 := by
  cases bc; simp [BoundaryConfig.rot180_def, BoundaryConfig.rot90_def, BoundaryConfig.rot270_def]
@[simp] theorem BoundaryConfig.rot90_rot270 (bc : BoundaryConfig) :
    bc.rot90.rot270 = bc := by
  cases bc; simp [BoundaryConfig.rot90_def, BoundaryConfig.rot270_def]
@[simp] theorem BoundaryConfig.rot270_rot90 (bc : BoundaryConfig) :
    bc.rot270.rot90 = bc := by
  cases bc; simp [BoundaryConfig.rot90_def, BoundaryConfig.rot270_def]

/-! ### Moore neighborhood rules and rotations -/

/-- Local linear rule weights `(a, b, c, d, e, f, g, h)` for the 8-cell Moore neighborhood
ordered clockwise starting from the northwest neighbor `(i - 1, j - 1)`. -/
@[ext]
structure MooreRule (R : Type*) where
  /-- Weight `a` at `(i - 1, j - 1)` (northwest). -/
  nw : R
  /-- Weight `b` at `(i - 1, j)` (north). -/
  n : R
  /-- Weight `c` at `(i - 1, j + 1)` (northeast). -/
  ne : R
  /-- Weight `d` at `(i, j + 1)` (east). -/
  e : R
  /-- Weight `e` at `(i + 1, j + 1)` (southeast). -/
  se : R
  /-- Weight `f` at `(i + 1, j)` (south). -/
  s : R
  /-- Weight `g` at `(i + 1, j - 1)` (southwest). -/
  sw : R
  /-- Weight `h` at `(i, j - 1)` (west). -/
  w : R

/-- Specialization of a Moore rule to the 4-neighbor von Neumann stencil (`a = c = e = g = 0`). -/
def MooreRule.vonNeumann {R : Type*} [Zero R] (b d f h : R) : MooreRule R :=
  ⟨0, b, 0, d, 0, f, 0, h⟩

theorem MooreRule.vonNeumann_def {R : Type*} [Zero R] (b d f h : R) :
    MooreRule.vonNeumann b d f h = ⟨0, b, 0, d, 0, f, 0, h⟩ := by rfl

@[simp] theorem MooreRule.vonNeumann_nw {R : Type*} [Zero R] (b d f h : R) :
    (MooreRule.vonNeumann b d f h).nw = 0 := by rfl
@[simp] theorem MooreRule.vonNeumann_n {R : Type*} [Zero R] (b d f h : R) :
    (MooreRule.vonNeumann b d f h).n = b := by rfl
@[simp] theorem MooreRule.vonNeumann_ne {R : Type*} [Zero R] (b d f h : R) :
    (MooreRule.vonNeumann b d f h).ne = 0 := by rfl
@[simp] theorem MooreRule.vonNeumann_e {R : Type*} [Zero R] (b d f h : R) :
    (MooreRule.vonNeumann b d f h).e = d := by rfl
@[simp] theorem MooreRule.vonNeumann_se {R : Type*} [Zero R] (b d f h : R) :
    (MooreRule.vonNeumann b d f h).se = 0 := by rfl
@[simp] theorem MooreRule.vonNeumann_s {R : Type*} [Zero R] (b d f h : R) :
    (MooreRule.vonNeumann b d f h).s = f := by rfl
@[simp] theorem MooreRule.vonNeumann_sw {R : Type*} [Zero R] (b d f h : R) :
    (MooreRule.vonNeumann b d f h).sw = 0 := by rfl
@[simp] theorem MooreRule.vonNeumann_w {R : Type*} [Zero R] (b d f h : R) :
    (MooreRule.vonNeumann b d f h).w = h := by rfl

/-- Rotate a Moore neighborhood rule clockwise by 90°. -/
def MooreRule.rot90 {R : Type*} (r : MooreRule R) : MooreRule R :=
  ⟨r.sw, r.w, r.nw, r.n, r.ne, r.e, r.se, r.s⟩

/-- Rotate a Moore neighborhood rule by 180°. -/
def MooreRule.rot180 {R : Type*} (r : MooreRule R) : MooreRule R :=
  ⟨r.se, r.s, r.sw, r.w, r.nw, r.n, r.ne, r.e⟩

/-- Rotate a Moore neighborhood rule clockwise by 270°. -/
def MooreRule.rot270 {R : Type*} (r : MooreRule R) : MooreRule R :=
  ⟨r.ne, r.e, r.se, r.s, r.sw, r.w, r.nw, r.n⟩

theorem MooreRule.rot90_def {R : Type*} (r : MooreRule R) :
    r.rot90 = ⟨r.sw, r.w, r.nw, r.n, r.ne, r.e, r.se, r.s⟩ := by rfl
theorem MooreRule.rot180_def {R : Type*} (r : MooreRule R) :
    r.rot180 = ⟨r.se, r.s, r.sw, r.w, r.nw, r.n, r.ne, r.e⟩ := by rfl
theorem MooreRule.rot270_def {R : Type*} (r : MooreRule R) :
    r.rot270 = ⟨r.ne, r.e, r.se, r.s, r.sw, r.w, r.nw, r.n⟩ := by rfl

section MooreRotSimp

variable {R : Type*} (r : MooreRule R)

@[simp] theorem MooreRule.rot90_nw : r.rot90.nw = r.sw := by rfl
@[simp] theorem MooreRule.rot90_n : r.rot90.n = r.w := by rfl
@[simp] theorem MooreRule.rot90_ne : r.rot90.ne = r.nw := by rfl
@[simp] theorem MooreRule.rot90_e : r.rot90.e = r.n := by rfl
@[simp] theorem MooreRule.rot90_se : r.rot90.se = r.ne := by rfl
@[simp] theorem MooreRule.rot90_s : r.rot90.s = r.e := by rfl
@[simp] theorem MooreRule.rot90_sw : r.rot90.sw = r.se := by rfl
@[simp] theorem MooreRule.rot90_w : r.rot90.w = r.s := by rfl
@[simp] theorem MooreRule.rot180_nw : r.rot180.nw = r.se := by rfl
@[simp] theorem MooreRule.rot180_n : r.rot180.n = r.s := by rfl
@[simp] theorem MooreRule.rot180_ne : r.rot180.ne = r.sw := by rfl
@[simp] theorem MooreRule.rot180_e : r.rot180.e = r.w := by rfl
@[simp] theorem MooreRule.rot180_se : r.rot180.se = r.nw := by rfl
@[simp] theorem MooreRule.rot180_s : r.rot180.s = r.n := by rfl
@[simp] theorem MooreRule.rot180_sw : r.rot180.sw = r.ne := by rfl
@[simp] theorem MooreRule.rot180_w : r.rot180.w = r.e := by rfl
@[simp] theorem MooreRule.rot270_nw : r.rot270.nw = r.ne := by rfl
@[simp] theorem MooreRule.rot270_n : r.rot270.n = r.e := by rfl
@[simp] theorem MooreRule.rot270_ne : r.rot270.ne = r.se := by rfl
@[simp] theorem MooreRule.rot270_e : r.rot270.e = r.s := by rfl
@[simp] theorem MooreRule.rot270_se : r.rot270.se = r.sw := by rfl
@[simp] theorem MooreRule.rot270_s : r.rot270.s = r.w := by rfl
@[simp] theorem MooreRule.rot270_sw : r.rot270.sw = r.nw := by rfl
@[simp] theorem MooreRule.rot270_w : r.rot270.w = r.n := by rfl
@[simp] theorem MooreRule.rot90_rot90 : r.rot90.rot90 = r.rot180 := by rfl
@[simp] theorem MooreRule.rot180_rot180 : r.rot180.rot180 = r := by rfl
@[simp] theorem MooreRule.rot90_rot180 : r.rot90.rot180 = r.rot270 := by rfl
@[simp] theorem MooreRule.rot180_rot90 : r.rot180.rot90 = r.rot270 := by rfl
@[simp] theorem MooreRule.rot90_rot270 : r.rot90.rot270 = r := by rfl
@[simp] theorem MooreRule.rot270_rot90 : r.rot270.rot90 = r := by rfl

end MooreRotSimp

/-! ### Ghost-cell resolution and 2D linear Moore CA step -/

/-- Resolve an integer coordinate `z` along a one-dimensional axis of length `L` under boundary
condition `bc`, returning `none` when the boundary evaluates to `0` or is out of range. -/
def axisResolve (bc : BoundaryType) (L : ℕ) (z : ℤ) : Option (Fin L) :=
  if h : 0 ≤ z ∧ z < L then some ⟨z.toNat, by omega⟩
  else if z = -1 then
    match bc with
    | .adiabatic => if h0 : 0 < L then some ⟨0, h0⟩ else none
    | .null => none
    | .periodic => if h0 : 0 < L then some ⟨L - 1, by omega⟩ else none
    | .reflexive => if h1 : 1 < L then some ⟨1, h1⟩ else none
  else if z = L then
    match bc with
    | .adiabatic => if h0 : 0 < L then some ⟨L - 1, by omega⟩ else none
    | .null => none
    | .periodic => if h0 : 0 < L then some ⟨0, h0⟩ else none
    | .reflexive => if h1 : 1 < L then some ⟨L - 2, by omega⟩ else none
  else none

theorem axisResolve_def (bc : BoundaryType) (L : ℕ) (z : ℤ) :
    axisResolve bc L z =
      if h : 0 ≤ z ∧ z < L then some ⟨z.toNat, by omega⟩
      else if z = -1 then
        match bc with
        | .adiabatic => if h0 : 0 < L then some ⟨0, h0⟩ else none
        | .null => none
        | .periodic => if h0 : 0 < L then some ⟨L - 1, by omega⟩ else none
        | .reflexive => if h1 : 1 < L then some ⟨1, h1⟩ else none
      else if z = L then
        match bc with
        | .adiabatic => if h0 : 0 < L then some ⟨L - 1, by omega⟩ else none
        | .null => none
        | .periodic => if h0 : 0 < L then some ⟨0, h0⟩ else none
        | .reflexive => if h1 : 1 < L then some ⟨L - 2, by omega⟩ else none
      else none := by rfl

section AxisResolveAPI

@[simp]
theorem axisResolve_zero (bc : BoundaryType) (z : ℤ) : axisResolve bc 0 z = none :=
  Subsingleton.elim _ _

theorem axisResolve_of_mem (bc : BoundaryType) {L : ℕ} {z : ℤ} (h0 : 0 ≤ z) (hL : z < L) :
    axisResolve bc L z = some ⟨z.toNat, by omega⟩ := by
  rw [axisResolve_def]
  split_ifs <;> first | rfl | (exfalso; omega)

@[simp]
theorem axisResolve_coe (bc : BoundaryType) {L : ℕ} (i : Fin L) :
    axisResolve bc L i = some i := by
  rw [axisResolve_of_mem bc (Int.natCast_nonneg i.1) (Int.ofNat_lt.mpr i.isLt)]
  exact congrArg some (Fin.ext (Int.toNat_natCast i.1))

@[simp] theorem axisResolve_neg_one_adiabatic {L : ℕ} (h0 : 0 < L) :
    axisResolve .adiabatic L (-1) = some ⟨0, h0⟩ := by
  rw [axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem axisResolve_neg_one_null (L : ℕ) :
    axisResolve .null L (-1) = none := by
  rw [axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem axisResolve_neg_one_periodic {L : ℕ} (h0 : 0 < L) :
    axisResolve .periodic L (-1) = some ⟨L - 1, by omega⟩ := by
  rw [axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem axisResolve_neg_one_reflexive {L : ℕ} (h1 : 1 < L) :
    axisResolve .reflexive L (-1) = some ⟨1, h1⟩ := by
  rw [axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem axisResolve_length_adiabatic {L : ℕ} (h0 : 0 < L) :
    axisResolve .adiabatic L L = some ⟨L - 1, by omega⟩ := by
  rw [axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem axisResolve_length_null (L : ℕ) :
    axisResolve .null L L = none := by
  rw [axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem axisResolve_length_periodic {L : ℕ} (h0 : 0 < L) :
    axisResolve .periodic L L = some ⟨0, h0⟩ := by
  rw [axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp] theorem axisResolve_length_reflexive {L : ℕ} (h1 : 1 < L) :
    axisResolve .reflexive L L = some ⟨L - 2, by omega⟩ := by
  rw [axisResolve_def]; split_ifs <;> first | rfl | (exfalso; omega)

end AxisResolveAPI

/-- Resolve an integer corner coordinate `(r, c)` using a `CornerRule`. -/
def cornerResolve (m n : ℕ) (cr : CornerRule) (r c : ℤ) : Option (Fin m × Fin n) :=
  match cr with
  | .null => none
  | .sides rowBC colBC =>
    match axisResolve rowBC m r, axisResolve colBC n c with
    | some i, some j => some (i, j)
    | _, _ => none

@[simp]
theorem cornerResolve_null (m n : ℕ) (r c : ℤ) :
    cornerResolve m n .null r c = none := by rfl

@[simp]
theorem cornerResolve_sides (m n : ℕ) (rowBC colBC : BoundaryType) (r c : ℤ) :
    cornerResolve m n (.sides rowBC colBC) r c =
      (axisResolve rowBC m r).bind fun i ↦ (axisResolve colBC n c).map (i, ·) := by
  dsimp only [cornerResolve]
  cases axisResolve rowBC m r <;> cases axisResolve colBC n c <;> rfl

/-- Resolve integer grid coordinates `(r, c)` on an `m × n` grid under boundary configuration
`bc`, returning `none` when the cell is a null ghost cell or out of neighbor range. -/
def ghostResolve (m n : ℕ) (bc : BoundaryConfig) (r c : ℤ) : Option (Fin m × Fin n) :=
  if hr : 0 ≤ r ∧ r < m then
    if hc : 0 ≤ c ∧ c < n then some (⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩)
    else if c = -1 then (axisResolve bc.left n c).map (⟨r.toNat, by omega⟩, ·)
    else if c = n then (axisResolve bc.right n c).map (⟨r.toNat, by omega⟩, ·)
    else none
  else if hc : 0 ≤ c ∧ c < n then
    if r = -1 then (axisResolve bc.top m r).map (·, ⟨c.toNat, by omega⟩)
    else if r = m then (axisResolve bc.bottom m r).map (·, ⟨c.toNat, by omega⟩)
    else none
  else if r = -1 ∧ c = -1 then cornerResolve m n bc.tl r c
  else if r = -1 ∧ c = n then cornerResolve m n bc.tr r c
  else if r = m ∧ c = -1 then cornerResolve m n bc.bl r c
  else if r = m ∧ c = n then cornerResolve m n bc.br r c
  else none

theorem ghostResolve_def (m n : ℕ) (bc : BoundaryConfig) (r c : ℤ) :
    ghostResolve m n bc r c =
      if hr : 0 ≤ r ∧ r < m then
        if hc : 0 ≤ c ∧ c < n then some (⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩)
        else if c = -1 then (axisResolve bc.left n c).map (⟨r.toNat, by omega⟩, ·)
        else if c = n then (axisResolve bc.right n c).map (⟨r.toNat, by omega⟩, ·)
        else none
      else if hc : 0 ≤ c ∧ c < n then
        if r = -1 then (axisResolve bc.top m r).map (·, ⟨c.toNat, by omega⟩)
        else if r = m then (axisResolve bc.bottom m r).map (·, ⟨c.toNat, by omega⟩)
        else none
      else if r = -1 ∧ c = -1 then cornerResolve m n bc.tl r c
      else if r = -1 ∧ c = n then cornerResolve m n bc.tr r c
      else if r = m ∧ c = -1 then cornerResolve m n bc.bl r c
      else if r = m ∧ c = n then cornerResolve m n bc.br r c
      else none := by rfl

section GhostResolveAPI

@[simp]
theorem ghostResolve_coe (bc : BoundaryConfig) {m n : ℕ} (i : Fin m) (j : Fin n) :
    ghostResolve m n bc i j = some (i, j) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [ghostResolve_def]
  split_ifs <;>
    first
    | exact congrArg some (Prod.ext (Fin.ext (Int.toNat_natCast i.1))
        (Fin.ext (Int.toNat_natCast j.1)))
    | (exfalso; omega)

theorem ghostResolve_top (bc : BoundaryConfig) {m n : ℕ} (j : Fin n) :
    ghostResolve m n bc (-1) j = (axisResolve bc.top m (-1)).map (·, j) := by
  have hj := j.isLt
  rw [ghostResolve_def]
  split_ifs <;> first | (simp [Int.toNat_natCast]; done) | (exfalso; omega)

theorem ghostResolve_bottom (bc : BoundaryConfig) {m n : ℕ} (j : Fin n) :
    ghostResolve m n bc m j = (axisResolve bc.bottom m m).map (·, j) := by
  have hj := j.isLt
  rw [ghostResolve_def]
  split_ifs <;> first | (simp [Int.toNat_natCast]; done) | (exfalso; omega)

theorem ghostResolve_left (bc : BoundaryConfig) {m n : ℕ} (i : Fin m) :
    ghostResolve m n bc i (-1) = (axisResolve bc.left n (-1)).map (i, ·) := by
  have hi := i.isLt
  rw [ghostResolve_def]
  split_ifs <;> first | (simp [Int.toNat_natCast]; done) | (exfalso; omega)

theorem ghostResolve_right (bc : BoundaryConfig) {m n : ℕ} (i : Fin m) :
    ghostResolve m n bc i n = (axisResolve bc.right n n).map (i, ·) := by
  have hi := i.isLt
  rw [ghostResolve_def]
  split_ifs <;> first | (simp [Int.toNat_natCast]; done) | (exfalso; omega)

theorem ghostResolve_tl (bc : BoundaryConfig) (m n : ℕ) :
    ghostResolve m n bc (-1) (-1) = cornerResolve m n bc.tl (-1) (-1) := by
  rw [ghostResolve_def,
    dite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    dite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]

theorem ghostResolve_tr (bc : BoundaryConfig) (m n : ℕ) :
    ghostResolve m n bc (-1) n = cornerResolve m n bc.tr (-1) n := by
  rw [ghostResolve_def,
    dite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    dite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]

theorem ghostResolve_bl (bc : BoundaryConfig) (m n : ℕ) :
    ghostResolve m n bc m (-1) = cornerResolve m n bc.bl m (-1) := by
  rw [ghostResolve_def,
    dite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    dite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]

theorem ghostResolve_br (bc : BoundaryConfig) (m n : ℕ) :
    ghostResolve m n bc m n = cornerResolve m n bc.br m n := by
  rw [ghostResolve_def,
    dite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    dite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]

end GhostResolveAPI

/-- Evaluate configuration matrix `C` at integer coordinates `(r, c)` under boundary
configuration `bc`, returning `0` when the ghost coordinate resolves to `none`. -/
def ghostEval {R : Type*} [Zero R] (m n : ℕ) (bc : BoundaryConfig)
    (C : Matrix (Fin m) (Fin n) R) (r c : ℤ) : R :=
  (ghostResolve m n bc r c).elim 0 (fun p ↦ C p.1 p.2)

theorem ghostEval_def {R : Type*} [Zero R] (m n : ℕ) (bc : BoundaryConfig)
    (C : Matrix (Fin m) (Fin n) R) (r c : ℤ) :
    ghostEval m n bc C r c = (ghostResolve m n bc r c).elim 0 (fun p ↦ C p.1 p.2) := by rfl

section GhostEvalAPI

@[simp]
theorem ghostEval_coe {R : Type*} [Zero R] {m n : ℕ} (bc : BoundaryConfig)
    (C : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    ghostEval m n bc C i j = C i j := by
  simp [ghostEval_def]

theorem ghostEval_eq_of_resolve_some {R : Type*} [Zero R] {m n : ℕ} (bc : BoundaryConfig)
    (C : Matrix (Fin m) (Fin n) R) {r c : ℤ} {i : Fin m} {j : Fin n}
    (h : ghostResolve m n bc r c = some (i, j)) : ghostEval m n bc C r c = C i j := by
  rw [ghostEval_def, h]; rfl

theorem ghostEval_eq_of_resolve_none {R : Type*} [Zero R] {m n : ℕ} (bc : BoundaryConfig)
    (C : Matrix (Fin m) (Fin n) R) {r c : ℤ} (h : ghostResolve m n bc r c = none) :
    ghostEval m n bc C r c = 0 := by
  rw [ghostEval_def, h]; rfl

@[simp]
theorem ghostEval_zero {R : Type*} [Zero R] (m n : ℕ) (bc : BoundaryConfig) (r c : ℤ) :
    ghostEval m n bc (0 : Matrix (Fin m) (Fin n) R) r c = 0 := by
  rw [ghostEval_def]
  cases ghostResolve m n bc r c <;> rfl

@[simp]
theorem ghostEval_add {R : Type*} [AddZeroClass R] (m n : ℕ) (bc : BoundaryConfig)
    (C₁ C₂ : Matrix (Fin m) (Fin n) R) (r c : ℤ) :
    ghostEval m n bc (C₁ + C₂) r c =
      ghostEval m n bc C₁ r c + ghostEval m n bc C₂ r c := by
  rw [ghostEval_def, ghostEval_def, ghostEval_def]
  cases ghostResolve m n bc r c with
  | none => simp
  | some p => rfl

@[simp]
theorem ghostEval_smul {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig) (k : R)
    (C : Matrix (Fin m) (Fin n) R) (r c : ℤ) :
    ghostEval m n bc (k • C) r c = k * ghostEval m n bc C r c := by
  rw [ghostEval_def, ghostEval_def]
  cases ghostResolve m n bc r c with
  | none => simp
  | some p => rfl

theorem ghostEval_single {R : Type*} [Zero R] {m n : ℕ} (bc : BoundaryConfig)
    (i' : Fin m) (j' : Fin n) (a : R) (r c : ℤ) :
    ghostEval m n bc (Matrix.single i' j' a) r c =
      if ghostResolve m n bc r c = some (i', j') then a else 0 := by
  rw [ghostEval_def]
  cases h : ghostResolve m n bc r c with
  | none => simp
  | some p =>
    rcases p with ⟨pi, pj⟩
    by_cases hp : (pi, pj) = (i', j')
    · cases hp; simp
    · have hp' : ¬(i' = pi ∧ j' = pj) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
      simp [hp, Matrix.single_apply_of_ne i' j' a pi pj hp']

end GhostEvalAPI

/-- One global transition step of the 2D linear Moore CA with boundary configuration `bc` and
local rule weights `w` acting on configuration matrix `C`. -/
def mooreStep {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig) (w : MooreRule R)
    (C : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦
    w.nw * ghostEval m n bc C ((i : ℤ) - 1) ((j : ℤ) - 1) +
    w.n  * ghostEval m n bc C ((i : ℤ) - 1) (j : ℤ) +
    w.ne * ghostEval m n bc C ((i : ℤ) - 1) ((j : ℤ) + 1) +
    w.e  * ghostEval m n bc C (i : ℤ)       ((j : ℤ) + 1) +
    w.se * ghostEval m n bc C ((i : ℤ) + 1) ((j : ℤ) + 1) +
    w.s  * ghostEval m n bc C ((i : ℤ) + 1) (j : ℤ) +
    w.sw * ghostEval m n bc C ((i : ℤ) + 1) ((j : ℤ) - 1) +
    w.w  * ghostEval m n bc C (i : ℤ)       ((j : ℤ) - 1)

theorem mooreStep_def {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig) (w : MooreRule R)
    (C : Matrix (Fin m) (Fin n) R) :
    mooreStep m n bc w C =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦
        w.nw * ghostEval m n bc C ((i : ℤ) - 1) ((j : ℤ) - 1) +
        w.n  * ghostEval m n bc C ((i : ℤ) - 1) (j : ℤ) +
        w.ne * ghostEval m n bc C ((i : ℤ) - 1) ((j : ℤ) + 1) +
        w.e  * ghostEval m n bc C (i : ℤ)       ((j : ℤ) + 1) +
        w.se * ghostEval m n bc C ((i : ℤ) + 1) ((j : ℤ) + 1) +
        w.s  * ghostEval m n bc C ((i : ℤ) + 1) (j : ℤ) +
        w.sw * ghostEval m n bc C ((i : ℤ) + 1) ((j : ℤ) - 1) +
        w.w  * ghostEval m n bc C (i : ℤ)       ((j : ℤ) - 1) := by rfl

section MooreStepAPI

@[simp]
theorem mooreStep_apply {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    mooreStep m n bc w C i j =
      w.nw * ghostEval m n bc C ((i : ℤ) - 1) ((j : ℤ) - 1) +
      w.n  * ghostEval m n bc C ((i : ℤ) - 1) (j : ℤ) +
      w.ne * ghostEval m n bc C ((i : ℤ) - 1) ((j : ℤ) + 1) +
      w.e  * ghostEval m n bc C (i : ℤ)       ((j : ℤ) + 1) +
      w.se * ghostEval m n bc C ((i : ℤ) + 1) ((j : ℤ) + 1) +
      w.s  * ghostEval m n bc C ((i : ℤ) + 1) (j : ℤ) +
      w.sw * ghostEval m n bc C ((i : ℤ) + 1) ((j : ℤ) - 1) +
      w.w  * ghostEval m n bc C (i : ℤ)       ((j : ℤ) - 1) := by rfl

@[simp]
theorem mooreStep_zero {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) : mooreStep m n bc w 0 = 0 := by
  ext i j
  simp [mooreStep_apply, ghostEval_zero]

/-- Additivity of `mooreStep` in the configuration matrix. -/
theorem mooreStep_add {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig) (w : MooreRule R)
    (C₁ C₂ : Matrix (Fin m) (Fin n) R) :
    mooreStep m n bc w (C₁ + C₂) = mooreStep m n bc w C₁ + mooreStep m n bc w C₂ := by
  ext i j
  simp only [mooreStep_apply, Matrix.add_apply, ghostEval_add, mul_add]
  ac_rfl

/-- Scalar homogeneity of `mooreStep` in the configuration matrix. -/
theorem mooreStep_smul {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (k : R) (C : Matrix (Fin m) (Fin n) R) :
    mooreStep m n bc w (k • C) = k • mooreStep m n bc w C := by
  ext i j
  simp only [mooreStep_apply, Matrix.smul_apply, smul_eq_mul, ghostEval_smul, mul_add]
  simp only [mul_left_comm]

/-- Explicit neighbor-contribution sum of `mooreStep` on a matrix unit `Matrix.single i' j' 1`. -/
theorem mooreStep_single_row {R : Type*} [Semiring R] {m n : ℕ} (bc : BoundaryConfig)
    (w : MooreRule R) (i i' : Fin m) (j j' : Fin n) :
    mooreStep m n bc w (Matrix.single i' j' 1) i j =
      (if ghostResolve m n bc ((i : ℤ) - 1) ((j : ℤ) - 1) = some (i', j') then w.nw else 0) +
      (if ghostResolve m n bc ((i : ℤ) - 1) (j : ℤ)       = some (i', j') then w.n  else 0) +
      (if ghostResolve m n bc ((i : ℤ) - 1) ((j : ℤ) + 1) = some (i', j') then w.ne else 0) +
      (if ghostResolve m n bc (i : ℤ)       ((j : ℤ) + 1) = some (i', j') then w.e  else 0) +
      (if ghostResolve m n bc ((i : ℤ) + 1) ((j : ℤ) + 1) = some (i', j') then w.se else 0) +
      (if ghostResolve m n bc ((i : ℤ) + 1) (j : ℤ)       = some (i', j') then w.s  else 0) +
      (if ghostResolve m n bc ((i : ℤ) + 1) ((j : ℤ) - 1) = some (i', j') then w.sw else 0) +
      (if ghostResolve m n bc (i : ℤ)       ((j : ℤ) - 1) = some (i', j') then w.w  else 0) := by
  simp only [mooreStep_apply, ghostEval_single, mul_ite, mul_one, mul_zero]

end MooreStepAPI

/-! ### Vector flattening and rule transition matrices -/

/-- Row coordinate recovered from `finProdFinEquiv (i, j)`. -/
theorem divNat_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.left_inv (i, j))

/-- Column coordinate recovered from `finProdFinEquiv (i, j)`. -/
theorem modNat_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.left_inv (i, j))

/-- Row-major linear equivalence identifying `m × n` configuration matrices with `mn`-vectors
via `finProdFinEquiv`. -/
def configToVec (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (m * n) → R) where
  toFun C k := C k.divNat k.modNat
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv C := by
    ext i j
    simp only [Matrix.of_apply]
    rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv]
  right_inv v := by
    ext k
    exact congrArg v (finProdFinEquiv.right_inv k)

theorem configToVec_def (R : Type*) [Semiring R] (m n : ℕ) (C : Matrix (Fin m) (Fin n) R) :
    configToVec R m n C = fun k ↦ C k.divNat k.modNat := by rfl

section ConfigToVecAPI

@[simp]
theorem configToVec_apply (R : Type*) [Semiring R] (m n : ℕ) (C : Matrix (Fin m) (Fin n) R)
    (k : Fin (m * n)) : configToVec R m n C k = C k.divNat k.modNat := by rfl

theorem configToVec_apply_prod (R : Type*) [Semiring R] {m n : ℕ} (C : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    configToVec R m n C (finProdFinEquiv (i, j)) = C i j := by
  rw [configToVec_apply, divNat_finProdFinEquiv, modNat_finProdFinEquiv]

@[simp]
theorem configToVec_symm_apply (R : Type*) [Semiring R] {m n : ℕ} (v : Fin (m * n) → R)
    (i : Fin m) (j : Fin n) :
    (configToVec R m n).symm v i j = v (finProdFinEquiv (i, j)) := by rfl

@[simp]
theorem configToVec_single (R : Type*) [Semiring R] {m n : ℕ} (i : Fin m) (j : Fin n) (r : R) :
    configToVec R m n (Matrix.single i j r) = Pi.single (finProdFinEquiv (i, j)) r := by
  ext k
  rw [configToVec_apply, Matrix.single_apply, Pi.single_apply]
  have hiff : (i = k.divNat ∧ j = k.modNat) ↔ k = finProdFinEquiv (i, j) := by
    constructor
    · rintro ⟨rfl, rfl⟩; exact (finProdFinEquiv.right_inv k).symm
    · rintro rfl; exact ⟨(divNat_finProdFinEquiv i j).symm, (modNat_finProdFinEquiv i j).symm⟩
  by_cases hk : k = finProdFinEquiv (i, j)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr hk) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hk hn)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hk),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

end ConfigToVecAPI

/-- `mooreStep` packaged as an `R`-linear endomorphism on `Matrix (Fin m) (Fin n) R`. -/
def mooreLinearMap {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) : Matrix (Fin m) (Fin n) R →ₗ[R] Matrix (Fin m) (Fin n) R where
  toFun := mooreStep m n bc w
  map_add' := mooreStep_add m n bc w
  map_smul' := mooreStep_smul m n bc w

theorem mooreLinearMap_def {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) : (mooreLinearMap m n bc w : _ → _) = mooreStep m n bc w := by rfl

@[simp]
theorem mooreLinearMap_apply {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) :
    mooreLinearMap m n bc w C = mooreStep m n bc w C := by rfl

/-- The linear transition operator `T_R` acting on flattened `mn`-vectors. -/
def ruleLinearMap {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) : (Fin (m * n) → R) →ₗ[R] (Fin (m * n) → R) :=
  (configToVec R m n).toLinearMap.comp
    ((mooreLinearMap m n bc w).comp (configToVec R m n).symm.toLinearMap)

theorem ruleLinearMap_def {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) :
    ruleLinearMap m n bc w =
      (configToVec R m n).toLinearMap.comp
        ((mooreLinearMap m n bc w).comp (configToVec R m n).symm.toLinearMap) := by rfl

@[simp]
theorem ruleLinearMap_apply {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (v : Fin (m * n) → R) :
    ruleLinearMap m n bc w v =
      configToVec R m n (mooreStep m n bc w ((configToVec R m n).symm v)) := by rfl

/-- The `mn × mn` transition rule matrix `T_R` of the 2D finite Moore CA. -/
def ruleMatrix {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) : Matrix (Fin (m * n)) (Fin (m * n)) R :=
  LinearMap.toMatrix' (ruleLinearMap m n bc w)

theorem ruleMatrix_def {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) :
    ruleMatrix m n bc w = LinearMap.toMatrix' (ruleLinearMap m n bc w) := by rfl

section RuleMatrixAPI

@[simp]
theorem ruleMatrix_mulVec {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) :
    ruleMatrix m n bc w *ᵥ configToVec R m n C = configToVec R m n (mooreStep m n bc w C) := by
  rw [ruleMatrix_def, LinearMap.toMatrix'_mulVec, ruleLinearMap_apply,
    LinearEquiv.symm_apply_apply]

/-- Matrix-vector action of `ruleMatrix` on a flattened `mn`-vector. -/
theorem ruleMatrix_mulVec_eq {R : Type*} [CommSemiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) (v : Fin (m * n) → R) :
    ruleMatrix m n bc w *ᵥ v =
      configToVec R m n (mooreStep m n bc w ((configToVec R m n).symm v)) := by
  rw [ruleMatrix_def, LinearMap.toMatrix'_mulVec, ruleLinearMap_apply]

@[simp]
theorem ruleMatrix_apply {R : Type*} [CommSemiring R] {m n : ℕ} (bc : BoundaryConfig)
    (w : MooreRule R) (k l : Fin (m * n)) :
    ruleMatrix m n bc w k l =
      mooreStep m n bc w (Matrix.single l.divNat l.modNat 1) k.divNat k.modNat := by
  rw [ruleMatrix_def, LinearMap.toMatrix'_apply, ruleLinearMap_apply]
  have hsingle : Pi.single l (1 : R) =
      configToVec R m n (Matrix.single l.divNat l.modNat 1) := by
    rw [configToVec_single, show finProdFinEquiv (l.divNat, l.modNat) = l from
      finProdFinEquiv.right_inv l]
  rw [hsingle, LinearEquiv.symm_apply_apply, configToVec_apply]

/-- Entry of `ruleMatrix` at row-major indices `(i, j)` and `(i', j')`. -/
theorem ruleMatrix_entry {R : Type*} [CommSemiring R] {m n : ℕ} (bc : BoundaryConfig)
    (w : MooreRule R) (i i' : Fin m) (j j' : Fin n) :
    ruleMatrix m n bc w (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) =
      mooreStep m n bc w (Matrix.single i' j' 1) i j := by
  rw [ruleMatrix_apply, divNat_finProdFinEquiv, modNat_finProdFinEquiv,
    divNat_finProdFinEquiv, modNat_finProdFinEquiv]

end RuleMatrixAPI

/-! ### Canonical block matrices and corner perturbations -/

/-- Superdiagonal shift matrix `P` of size `n × n` with `1` at `(i, i + 1)`. -/
def shiftSuper (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ if i.1 + 1 = j.1 then (1 : R) else 0

theorem shiftSuper_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    shiftSuper R n = Matrix.of fun (i j : Fin n) ↦ if i.1 + 1 = j.1 then (1 : R) else 0 := by rfl

@[simp]
theorem shiftSuper_apply (R : Type*) [Zero R] [One R] (n : ℕ) (i j : Fin n) :
    shiftSuper R n i j = if i.1 + 1 = j.1 then 1 else 0 := by rfl

/-- Subdiagonal shift matrix `Q` of size `n × n` with `1` at `(i + 1, i)`. -/
def shiftSub (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ if i.1 = j.1 + 1 then (1 : R) else 0

theorem shiftSub_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    shiftSub R n = Matrix.of fun (i j : Fin n) ↦ if i.1 = j.1 + 1 then (1 : R) else 0 := by rfl

@[simp]
theorem shiftSub_apply (R : Type*) [Zero R] [One R] (n : ℕ) (i j : Fin n) :
    shiftSub R n i j = if i.1 = j.1 + 1 then 1 else 0 := by rfl

@[simp]
theorem shiftSuper_transpose (R : Type*) [Zero R] [One R] (n : ℕ) :
    (shiftSuper R n)ᵀ = shiftSub R n := by
  ext i j; simp [eq_comm]

@[simp]
theorem shiftSub_transpose (R : Type*) [Zero R] [One R] (n : ℕ) :
    (shiftSub R n)ᵀ = shiftSuper R n := by
  ext i j; simp [eq_comm]

/-- Matrix unit `ε_{r,c}` of size `n × n` with `1` at `(r, c)` and `0` elsewhere. -/
def unitMat (R : Type*) [Zero R] [One R] {n : ℕ} (r c : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.single r c 1

theorem unitMat_def (R : Type*) [Zero R] [One R] {n : ℕ} (r c : Fin n) :
    unitMat R r c = Matrix.single r c 1 := by rfl

@[simp]
theorem unitMat_apply_same (R : Type*) [Zero R] [One R] {n : ℕ} (r c : Fin n) :
    unitMat R r c r c = 1 :=
  Matrix.single_apply_same r c 1

@[simp]
theorem unitMat_apply_of_ne (R : Type*) [Zero R] [One R] {n : ℕ} {r c i j : Fin n}
    (h : ¬(r = i ∧ c = j)) : unitMat R r c i j = 0 :=
  Matrix.single_apply_of_ne r c 1 i j h

theorem unitMat_apply (R : Type*) [Zero R] [One R] {n : ℕ} (r c i j : Fin n) :
    unitMat R r c i j = if r = i ∧ c = j then 1 else 0 :=
  Matrix.single_apply r c 1 i j

@[simp]
theorem unitMat_transpose (R : Type*) [Zero R] [One R] {n : ℕ} (r c : Fin n) :
    (unitMat R r c)ᵀ = unitMat R c r :=
  Matrix.transpose_single r c 1

/-- Interior diagonal block `A = d P + h Q`. -/
def blockA {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  w.e • shiftSuper R n + w.w • shiftSub R n

/-- Interior superdiagonal block `B = f I + e P + g Q`. -/
def blockB {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  w.s • (1 : Matrix (Fin n) (Fin n) R) + w.se • shiftSuper R n + w.sw • shiftSub R n

/-- Interior subdiagonal block `C = b I + c P + a Q`. -/
def blockC {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  w.n • (1 : Matrix (Fin n) (Fin n) R) + w.ne • shiftSuper R n + w.nw • shiftSub R n

theorem blockA_def {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) :
    blockA w n = w.e • shiftSuper R n + w.w • shiftSub R n := by rfl

theorem blockB_def {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) :
    blockB w n =
      w.s • (1 : Matrix (Fin n) (Fin n) R) + w.se • shiftSuper R n + w.sw • shiftSub R n := by
  rfl

theorem blockC_def {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) :
    blockC w n =
      w.n • (1 : Matrix (Fin n) (Fin n) R) + w.ne • shiftSuper R n + w.nw • shiftSub R n := by
  rfl

@[simp]
theorem blockA_apply {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (i j : Fin n) :
    blockA w n i j =
      if i.1 + 1 = j.1 then w.e else if i.1 = j.1 + 1 then w.w else 0 := by
  rw [blockA_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, shiftSuper_apply, shiftSub_apply]
  split_ifs <;> first | (simp; done) | (exfalso; omega)

@[simp]
theorem blockB_apply {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (i j : Fin n) :
    blockB w n i j =
      if i = j then w.s
      else if i.1 + 1 = j.1 then w.se
      else if i.1 = j.1 + 1 then w.sw
      else 0 := by
  rw [blockB_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    shiftSuper_apply, shiftSub_apply]
  split_ifs <;> first | (simp_all [Fin.ext_iff]; done) | (exfalso; omega)

@[simp]
theorem blockC_apply {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (i j : Fin n) :
    blockC w n i j =
      if i = j then w.n
      else if i.1 + 1 = j.1 then w.ne
      else if i.1 = j.1 + 1 then w.nw
      else 0 := by
  rw [blockC_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    shiftSuper_apply, shiftSub_apply]
  split_ifs <;> first | (simp_all [Fin.ext_iff]; done) | (exfalso; omega)

/-- Assemble an `m × m` block matrix of `n × n` blocks into a flat `mn × mn` matrix using
`Matrix.comp` and `finProdFinEquiv`. -/
def blockMatrixOf {R : Type*} (m n : ℕ) (B : Fin m → Fin m → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R (Matrix.of B)).reindex
    finProdFinEquiv finProdFinEquiv

theorem blockMatrixOf_def {R : Type*} (m n : ℕ)
    (B : Fin m → Fin m → Matrix (Fin n) (Fin n) R) :
    blockMatrixOf m n B =
      (Matrix.comp (Fin m) (Fin m) (Fin n) (Fin n) R (Matrix.of B)).reindex
        finProdFinEquiv finProdFinEquiv := by rfl

section BlockMatrixOfAPI

@[simp]
theorem blockMatrixOf_apply {R : Type*} {m n : ℕ}
    (B : Fin m → Fin m → Matrix (Fin n) (Fin n) R) (k l : Fin (m * n)) :
    blockMatrixOf m n B k l = B k.divNat l.divNat k.modNat l.modNat := by
  rw [blockMatrixOf_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.comp_apply]
  rfl

theorem blockMatrixOf_apply_prod {R : Type*} {m n : ℕ}
    (B : Fin m → Fin m → Matrix (Fin n) (Fin n) R) (bi bj : Fin m) (ri rj : Fin n) :
    blockMatrixOf m n B (finProdFinEquiv (bi, ri)) (finProdFinEquiv (bj, rj)) =
      B bi bj ri rj := by
  rw [blockMatrixOf_apply, divNat_finProdFinEquiv, modNat_finProdFinEquiv,
    divNat_finProdFinEquiv, modNat_finProdFinEquiv]

/-- Equivalence characterizing when `ruleMatrix` agrees with a `blockMatrixOf` assembly. -/
theorem ruleMatrix_eq_blockMatrixOf_iff {R : Type*} [CommSemiring R] {m n : ℕ}
    (bc : BoundaryConfig) (w : MooreRule R) (B : Fin m → Fin m → Matrix (Fin n) (Fin n) R) :
    ruleMatrix m n bc w = blockMatrixOf m n B ↔
      ∀ (bi bj : Fin m) (ri rj : Fin n),
        mooreStep m n bc w (Matrix.single bj rj 1) bi ri = B bi bj ri rj := by
  constructor
  · intro h bi bj ri rj
    rw [← ruleMatrix_entry, h, blockMatrixOf_apply_prod]
  · intro h
    ext k l
    rw [ruleMatrix_apply, blockMatrixOf_apply]
    exact h k.divNat l.divNat k.modNat l.modNat

@[simp]
theorem blockMatrixOf_zero {R : Type*} [Zero R] (m n : ℕ) :
    blockMatrixOf m n (0 : Fin m → Fin m → Matrix (Fin n) (Fin n) R) = 0 := by
  ext k l; simp

@[simp]
theorem blockMatrixOf_one {R : Type*} [Zero R] [One R] (m n : ℕ) :
    blockMatrixOf m n (fun bi bj ↦ if bi = bj then (1 : Matrix (Fin n) (Fin n) R) else 0) =
      (1 : Matrix (Fin (m * n)) (Fin (m * n)) R) := by
  ext k l
  rw [blockMatrixOf_apply]
  by_cases hdiv : k.divNat = l.divNat
  · by_cases hmod : k.modNat = l.modNat
    · have hkl : k = l := finProdFinEquiv.symm.injective (Prod.ext hdiv hmod)
      simp [Matrix.one_apply, hkl]
    · have hkl : k ≠ l := fun h ↦ hmod (congrArg Fin.modNat h)
      simp [hdiv, hmod, hkl]
  · have hkl : k ≠ l := fun h ↦ hdiv (congrArg Fin.divNat h)
    simp [hdiv, hkl]

@[simp]
theorem blockMatrixOf_add {R : Type*} [Add R] {m n : ℕ}
    (B₁ B₂ : Fin m → Fin m → Matrix (Fin n) (Fin n) R) :
    blockMatrixOf m n (B₁ + B₂) = blockMatrixOf m n B₁ + blockMatrixOf m n B₂ := by
  ext k l; simp

@[simp]
theorem blockMatrixOf_smul {R : Type*} [SMul R R] {m n : ℕ} (c : R)
    (B : Fin m → Fin m → Matrix (Fin n) (Fin n) R) :
    blockMatrixOf m n (c • B) = c • blockMatrixOf m n B := by
  ext k l; simp

/-- Block matrix multiplication corresponds to blockwise matrix multiplication and summation. -/
theorem blockMatrixOf_mul {R : Type*} [NonUnitalNonAssocSemiring R] {m n : ℕ}
    (B₁ B₂ : Fin m → Fin m → Matrix (Fin n) (Fin n) R) :
    blockMatrixOf m n B₁ * blockMatrixOf m n B₂ =
      blockMatrixOf m n (fun bi bj ↦ ∑ bk : Fin m, B₁ bi bk * B₂ bk bj) := by
  ext k l
  simp only [Matrix.mul_apply, blockMatrixOf_apply, Matrix.sum_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bk _ ↦ Finset.sum_congr rfl fun rk _ ↦ ?_
  simp only [divNat_finProdFinEquiv, modNat_finProdFinEquiv]

@[simp]
theorem blockMatrixOf_transpose {R : Type*} {m n : ℕ}
    (B : Fin m → Fin m → Matrix (Fin n) (Fin n) R) :
    (blockMatrixOf m n B)ᵀ = blockMatrixOf m n (fun bi bj ↦ (B bj bi)ᵀ) := by
  ext k l; simp

end BlockMatrixOfAPI

/-- Block selector for an `m × m` block-tridiagonal matrix with boundary top/bottom rows and
optional top-right (`cornerTR`) and bottom-left (`cornerBL`) corner blocks. -/
def blockTridiagBlocks {R : Type*} [Zero R] (m n : ℕ)
    (topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL :
      Matrix (Fin n) (Fin n) R) (bi bj : Fin m) : Matrix (Fin n) (Fin n) R :=
  if bi.1 = 0 then
    if bj.1 = 0 then topDiag
    else if bj.1 = 1 then topSup
    else if bj.1 + 1 = m then cornerTR
    else 0
  else if bi.1 + 1 = m then
    if bj.1 + 1 = m then botDiag
    else if bj.1 + 2 = m then botSub
    else if bj.1 = 0 then cornerBL
    else 0
  else
    if bj.1 + 1 = bi.1 then midSub
    else if bj.1 = bi.1 then midDiag
    else if bi.1 + 1 = bj.1 then midSup
    else 0

theorem blockTridiagBlocks_def {R : Type*} [Zero R] (m n : ℕ)
    (topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL :
      Matrix (Fin n) (Fin n) R) (bi bj : Fin m) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
        cornerTR cornerBL bi bj =
      if bi.1 = 0 then
        if bj.1 = 0 then topDiag else if bj.1 = 1 then topSup
        else if bj.1 + 1 = m then cornerTR else 0
      else if bi.1 + 1 = m then
        if bj.1 + 1 = m then botDiag else if bj.1 + 2 = m then botSub
        else if bj.1 = 0 then cornerBL else 0
      else
        if bj.1 + 1 = bi.1 then midSub else if bj.1 = bi.1 then midDiag
        else if bi.1 + 1 = bj.1 then midSup else 0 := by rfl

section BlockTridiagBlocksAPI

variable {R : Type*} [Zero R] {m n : ℕ}
variable (topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL :
  Matrix (Fin n) (Fin n) R)

@[simp]
theorem blockTridiagBlocks_zero_zero {bi bj : Fin m} (hi : bi.1 = 0) (hj : bj.1 = 0) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = topDiag := by
  rw [blockTridiagBlocks_def]; split_ifs; rfl

@[simp]
theorem blockTridiagBlocks_zero_one {bi bj : Fin m} (hi : bi.1 = 0) (hj : bj.1 = 1) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = topSup := by
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp]
theorem blockTridiagBlocks_zero_last {bi bj : Fin m} (hm : 2 < m) (hi : bi.1 = 0)
    (hj : bj.1 + 1 = m) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = cornerTR := by
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp]
theorem blockTridiagBlocks_last_last {bi bj : Fin m} (hm : 1 < m) (hi : bi.1 + 1 = m)
    (hj : bj.1 + 1 = m) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = botDiag := by
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp]
theorem blockTridiagBlocks_last_prev {bi bj : Fin m} (hm : 1 < m) (hi : bi.1 + 1 = m)
    (hj : bj.1 + 2 = m) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = botSub := by
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp]
theorem blockTridiagBlocks_last_zero {bi bj : Fin m} (hm : 2 < m) (hi : bi.1 + 1 = m)
    (hj : bj.1 = 0) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = cornerBL := by
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp]
theorem blockTridiagBlocks_mid_sub {bi bj : Fin m} (him : bi.1 + 1 ≠ m) (hj : bj.1 + 1 = bi.1) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = midSub := by
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp]
theorem blockTridiagBlocks_mid_diag {bi bj : Fin m} (hi0 : bi.1 ≠ 0) (him : bi.1 + 1 ≠ m)
    (hj : bj.1 = bi.1) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = midDiag := by
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | (exfalso; omega)

theorem blockTridiagBlocks_mid_sup {bi bj : Fin m} (hi0 : bi.1 ≠ 0) (him : bi.1 + 1 ≠ m)
    (hj : bi.1 + 1 = bj.1) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = midSup := by
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp]
theorem blockTridiagBlocks_top_zero {bi bj : Fin m} (hi : bi.1 = 0)
    (hj0 : bj.1 ≠ 0) (hj1 : bj.1 ≠ 1) (hjm : bj.1 + 1 ≠ m) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = 0 := by
  rw [blockTridiagBlocks_def]; split_ifs; rfl

@[simp]
theorem blockTridiagBlocks_bot_zero {bi bj : Fin m} (him : bi.1 + 1 = m)
    (hjm1 : bj.1 + 1 ≠ m) (hjm2 : bj.1 + 2 ≠ m) (hj0 : bj.1 ≠ 0) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = 0 := by
  have := bj.isLt
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp]
theorem blockTridiagBlocks_mid_zero {bi bj : Fin m} (hi0 : bi.1 ≠ 0) (him : bi.1 + 1 ≠ m)
    (hsub : bj.1 + 1 ≠ bi.1) (hdiag : bj.1 ≠ bi.1) (hsup : bi.1 + 1 ≠ bj.1) :
    blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
      cornerTR cornerBL bi bj = 0 := by
  rw [blockTridiagBlocks_def]; split_ifs <;> first | rfl | contradiction

end BlockTridiagBlocksAPI

/-- Assemble a flat `mn × mn` block-tridiagonal matrix with boundary top/bottom rows and
optional top-right (`cornerTR`) and bottom-left (`cornerBL`) corner blocks. -/
def blockTridiagCorner {R : Type*} [Zero R] (m n : ℕ)
    (topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL :
      Matrix (Fin n) (Fin n) R) : Matrix (Fin (m * n)) (Fin (m * n)) R :=
  blockMatrixOf m n
    (blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL)

theorem blockTridiagCorner_def {R : Type*} [Zero R] (m n : ℕ)
    (topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL :
      Matrix (Fin n) (Fin n) R) :
    blockTridiagCorner m n topDiag topSup midSub midDiag midSup botSub botDiag
        cornerTR cornerBL =
      blockMatrixOf m n
        (blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
          cornerTR cornerBL) := by rfl

@[simp]
theorem blockTridiagCorner_apply {R : Type*} [Zero R] {m n : ℕ}
    (topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL :
      Matrix (Fin n) (Fin n) R) (k l : Fin (m * n)) :
    blockTridiagCorner m n topDiag topSup midSub midDiag midSup botSub botDiag
        cornerTR cornerBL k l =
      blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
        cornerTR cornerBL k.divNat l.divNat k.modNat l.modNat := by
  rw [blockTridiagCorner_def, blockMatrixOf_apply]

theorem blockTridiagCorner_apply_prod {R : Type*} [Zero R] {m n : ℕ}
    (topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL :
      Matrix (Fin n) (Fin n) R) (bi bj : Fin m) (ri rj : Fin n) :
    blockTridiagCorner m n topDiag topSup midSub midDiag midSup botSub botDiag
        cornerTR cornerBL (finProdFinEquiv (bi, ri)) (finProdFinEquiv (bj, rj)) =
      blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
        cornerTR cornerBL bi bj ri rj := by
  rw [blockTridiagCorner_def, blockMatrixOf_apply_prod]

/-- Equivalence characterizing when `ruleMatrix` agrees with a `blockTridiagCorner` matrix. -/
theorem ruleMatrix_eq_blockTridiagCorner_iff {R : Type*} [CommSemiring R] {m n : ℕ}
    (bc : BoundaryConfig) (w : MooreRule R)
    (topDiag topSup midSub midDiag midSup botSub botDiag cornerTR cornerBL :
      Matrix (Fin n) (Fin n) R) :
    ruleMatrix m n bc w =
      blockTridiagCorner m n topDiag topSup midSub midDiag midSup botSub botDiag
        cornerTR cornerBL ↔
      ∀ (bi bj : Fin m) (ri rj : Fin n),
        mooreStep m n bc w (Matrix.single bj rj 1) bi ri =
          blockTridiagBlocks m n topDiag topSup midSub midDiag midSup botSub botDiag
            cornerTR cornerBL bi bj ri rj :=
  ruleMatrix_eq_blockMatrixOf_iff bc w _

end Papers.arxiv_2406_06195
