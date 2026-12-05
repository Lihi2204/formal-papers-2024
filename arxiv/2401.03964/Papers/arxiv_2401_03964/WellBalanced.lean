module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Knobloch, Dmitri Kuzmin, Abhinav Jha,
   "Well-balanced convex limiting for finite element discretizations of steady
   convection-diffusion-reaction equations", arXiv:2401.03964 (v1),
   https://arxiv.org/abs/2401.03964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2401_03964.Discretization

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Well-Balanced Bar States, Fictitious Nodes, and Correction Factors

This module formalizes Sections 4.1–4.3 (`\label{sec:well_balanced}`) of Knobloch, Kuzmin, and Jha
(`arXiv:2401.03964v1`):

1. **Constant-coefficient linear steady-state equilibrium (`linearEquilibriumState`)**:
   $\hat{u}(\mathbf{x}) = \hat{f} (\mathbf{x} \cdot \hat{\mathbf{v}}) / |\hat{\mathbf{v}}|^2$
   solving $-\varepsilon \Delta \hat{u} + \hat{\mathbf{v}} \cdot \nabla \hat{u} = \hat{f}$.
2. **Balancing fluxes $P_{ij}$ and source-modified bar states $\bar{u}_{ij}^s$ and fluxes
   $f_{ij}^s$**:
   incorporating net nodal sources $s_i = f(\mathbf{x}_i) - c(\mathbf{x}_i) u_i$ into the bar
   states and antidiffusive fluxes under non-stagnation $|\mathbf{v}(\mathbf{x}_i)| +
   |\mathbf{v}(\mathbf{x}_j)| > 0$.
3. **Fictitious nodes $\mathbf{x}_j^i$, directional bounds $Q_{ij}^\pm$, and correction factors
   $\alpha_{ij}$**:
   symmetry $\alpha_{ij} = \alpha_{ji}$, bounds $\alpha_{ij} \in [0, 1]$, and local discrete
   maximum principles for source-modified bar states (`\label{dmpbar}`).

## Main declarations

* `Papers.arxiv_2401_03964.linearEquilibriumState`,
  `Papers.arxiv_2401_03964.linearEquilibriumAffineMap`,
  `Papers.arxiv_2401_03964.linearEquilibrium_pde`:
  exact linear steady-state equilibrium and PDE verification.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.HasNonStagnantVelocity`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.netSource`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.balFlux`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.lumpedConv`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wbBarState`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wbFlux`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.galerkin_lumped_iff_wbGalerkin`:
  balancing fluxes, source-modified bar states and fluxes, and well-balanced Galerkin identity.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.fictNode`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.fictVal`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.boundPlus`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.boundMinus`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.limRatio`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.corrFactor`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wbBarState_le_max_of_eq_max`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.min_le_wbBarState_of_eq_min`:
  fictitious nodal values, directional bounds, correction factors, and bar-state DMPs.

## Source correspondence

Corresponds to `AFC_Source_Terms.tex` (`arXiv:2401.03964v1`):
* Section 4 (`\label{sec:well_balanced}`), `\label{constcoeff}`, `\label{uhatdef}`,
  `\label{balflux}`, `\label{fij}`, `\label{galerkin-wb}`, `\label{fig:fict_node}`,
  `\label{eq:fictuj}`, `\label{dmpbar}` (`\label{eq:dmpbar1}`, `\label{eq:dmpbar2}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_03964

open Bornology Filter Function MeasureTheory Metric Set
open scoped RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Constant-Coefficient Linear Steady-State Equilibrium -/

section LinearEquilibrium

variable {d : ℕ}

/-- Linear steady-state equilibrium `û(x) = f̂ (x ⋅ v̂) / |v̂|^2` (`\label{uhatdef}`). -/
def linearEquilibriumState (vHat : Euc[d]) (fHat : ℝ) (x : Euc[d]) : ℝ :=
  fHat * (inner ℝ x vHat / ‖vHat‖ ^ 2)

/-- `linearEquilibriumState vHat fHat` bundled as an `AffineMap` `ℝ^d →ᵃ[ℝ] ℝ`. -/
def linearEquilibriumAffineMap (vHat : Euc[d]) (fHat : ℝ) : Euc[d] →ᵃ[ℝ] ℝ where
  toFun := linearEquilibriumState vHat fHat
  linear :=
    { toFun := fun w ↦ fHat * (inner ℝ w vHat / ‖vHat‖ ^ 2)
      map_add' := fun w₁ w₂ ↦ by simp only [inner_add_left]; ring
      map_smul' := fun r w ↦ by simp only [real_inner_smul_left, RingHom.id_apply]; ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, linearEquilibriumState, LinearMap.coe_mk, AddHom.coe_mk,
      inner_add_left]
    ring

@[simp, grind =]
theorem coe_linearEquilibriumAffineMap (vHat : Euc[d]) (fHat : ℝ) :
    (linearEquilibriumAffineMap vHat fHat : Euc[d] → ℝ) = linearEquilibriumState vHat fHat :=
  rfl

/-- Exact gradient `∇ û(x) = (f̂ / |v̂|^2) v̂` of the linear steady-state equilibrium. -/
theorem gradient_linearEquilibriumState (vHat : Euc[d]) (fHat : ℝ) (x : Euc[d]) :
    gradient (linearEquilibriumState vHat fHat) x = (fHat / ‖vHat‖ ^ 2) • vHat := by
  let L : Euc[d] →L[ℝ] ℝ := (linearEquilibriumAffineMap vHat fHat).linear.toContinuousLinearMap
  have hL : (L : Euc[d] → ℝ) = linearEquilibriumState vHat fHat := rfl
  have hfderiv : fderiv ℝ (linearEquilibriumState vHat fHat) x = L := by
    rw [← hL, L.fderiv]
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, hfderiv]
  change fHat * (inner ℝ w vHat / ‖vHat‖ ^ 2) = inner ℝ ((fHat / ‖vHat‖ ^ 2) • vHat) w
  rw [real_inner_smul_left, real_inner_comm]
  ring

/-- The linear equilibrium `û` satisfies `-ε Δû + v̂ ⋅ ∇û = f̂` (`Δû = 0`) for any `ε` and
`v̂ ≠ 0`. -/
theorem linearEquilibrium_pde {vHat : Euc[d]} (hv : vHat ≠ 0) (fHat eps : ℝ) (x : Euc[d]) :
    inner ℝ vHat (gradient (linearEquilibriumState vHat fHat) x) -
      eps * LinearMap.trace ℝ Euc[d]
        (fderiv ℝ (gradient (linearEquilibriumState vHat fHat)) x : Euc[d] →ₗ[ℝ] Euc[d]) =
      fHat := by
  have hgrad : gradient (linearEquilibriumState vHat fHat) =
      fun _ ↦ (fHat / ‖vHat‖ ^ 2) • vHat :=
    funext (gradient_linearEquilibriumState vHat fHat)
  rw [hgrad, fderiv_const_apply]
  simp only [ContinuousLinearMap.toLinearMap_zero, map_zero, mul_zero, sub_zero,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖vHat‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  field_simp

end LinearEquilibrium

/-! ### 2. Balancing Fluxes, Fictitious Nodes, and Well-Balanced MCL Scheme -/

namespace P1LagrangeMesh

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {N M : ℕ}

/-- Non-stagnation velocity condition `|v(x_i)| + |v(x_j)| > 0` for all `j ∈ 𝒩_i \ {i}`. -/
def HasNonStagnantVelocity (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) : Prop :=
  ∀ i : Fin N, ∀ j ∈ m.offDiagNbr i, 0 < ‖vel (m.node i)‖ + ‖vel (m.node j)‖

theorem HasNonStagnantVelocity.max_norm_pos {m : P1LagrangeMesh hmesh N M}
    {vel : Euc[d] → Euc[d]} (hvel : m.HasNonStagnantVelocity vel) {i j : Fin N}
    (hij : j ∈ m.offDiagNbr i) :
    0 < max ‖vel (m.node i)‖ ‖vel (m.node j)‖ := by
  have hsum := hvel i j hij
  by_cases hle : ‖vel (m.node i)‖ ≤ ‖vel (m.node j)‖
  · rw [max_eq_right hle]; linarith
  · rw [max_eq_left (le_of_not_ge hle)]; linarith

/-- Net nodal source term `s_i = f(x_i) - c(x_i) u_i`. -/
def netSource (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  data.src (m.node i) - data.reac (m.node i) * u i

/-- Balancing flux `P_{ij}` (`\label{balflux}`):
`P_{ij} = ((s_i + s_j)/4) * ((x_i - x_j) ⋅ (v(x_i) + v(x_j))) / (2 max{|v(x_i)|, |v(x_j)|}^2)`.
-/
def balFlux (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (u : Fin N → ℝ)
    (i j : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ((m.netSource data u i + m.netSource data u j) / 2) *
    (inner ℝ (m.node i - m.node j) (data.vel (m.node i) + data.vel (m.node j)) /
      (2 * (max ‖data.vel (m.node i)‖ ‖data.vel (m.node j)‖) ^ 2))

theorem balFlux_skew (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (u : Fin N → ℝ)
    (i j : Fin N) :
    m.balFlux data u i j = -m.balFlux data u j i := by
  simp only [balFlux]
  have hs : m.netSource data u j + m.netSource data u i =
      m.netSource data u i + m.netSource data u j := add_comm _ _
  have hx : m.node j - m.node i = -(m.node i - m.node j) := (neg_sub _ _).symm
  have hv : data.vel (m.node j) + data.vel (m.node i) =
      data.vel (m.node i) + data.vel (m.node j) := add_comm _ _
  have hm : max ‖data.vel (m.node j)‖ ‖data.vel (m.node i)‖ =
      max ‖data.vel (m.node i)‖ ‖data.vel (m.node j)‖ := max_comm _ _
  rw [hs, hx, hv, hm, inner_neg_left]
  ring

/-- Lumped convective coefficient `a_i^C = ∑_{j ∈ 𝒩_i \ {i}} 2 d_{ij}`. -/
def lumpedConv (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) (δ : ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ m.offDiagNbr i, 2 * m.artDiff vel δ i j

theorem lumpedConv_pos (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) {δ : ℝ}
    (hδ : 0 < δ) (i : Fin M) :
    0 < m.lumpedConv vel δ (m.intIdx i) := by
  refine Finset.sum_pos (fun j hj ↦ ?_) (m.nbr_nonempty_offDiag i)
  linarith [m.artDiff_offDiag_pos vel hδ hj]

/-- Source-modified bar state `ū_{ij}^s = ū_{ij} + α_{ij} P_{ij} + b_i / a_i^C` for interior
nodes `i : Fin M`. -/
def wbBarState (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  m.barState data.vel δ u (m.intIdx i) j +
    α (m.intIdx i) j * m.balFlux data u (m.intIdx i) j +
    m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)

/-- Source-modified target flux
`f_{ij}^s = 2 d_{ij} ((u_i - u_j)/2 - α_{ij} P_{ij}) + a_{ij}^R (u_i - u_j)` (`\label{fij}`). -/
def wbFlux (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i j : Fin N) : ℝ :=
  2 * m.artDiff data.vel δ i j * ((u i - u j) / 2 - α i j * m.balFlux data u i j) +
    m.reacMat data.reac i j * (u i - u j)

theorem wbFlux_skew (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ)
    {α : Fin N → Fin N → ℝ} (hα : ∀ i j, α i j = α j i) (u : Fin N → ℝ) (i j : Fin N) :
    m.wbFlux data δ α u i j = -m.wbFlux data δ α u j i := by
  simp only [wbFlux, m.artDiff_symm data.vel δ i j, m.reacMat_symm data.reac i j,
    hα i j, m.balFlux_skew data u i j]
  ring

/-- Equivalence between the lumped Galerkin equation (`\label{galR}`) and the well-balanced
source-distributed Galerkin form (`\label{galerkin-wb}`):
`a_i^R u_i - ∑_{j ∈ 𝒩_i \ {i}} [2 d_{ij}(ū_{ij}^s - u_i) + f_{ij}^s - a_{ij}^D(u_j - u_i)] = 0`.
-/
theorem galerkin_lumped_iff_wbGalerkin (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) :
    (m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) +
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
          m.reacMat data.reac (m.intIdx i) j) * (u j - u (m.intIdx i)) =
      m.loadVec data.src (m.intIdx i)) ↔
    (m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) -
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarState data δ α u i j - u (m.intIdx i)) +
          m.wbFlux data δ α u (m.intIdx i) j -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i))) = 0) := by
  rw [m.galerkin_lumped_iff_barState data hδ u (m.intIdx i)]
  have haC : m.lumpedConv data.vel δ (m.intIdx i) ≠ 0 :=
    (m.lumpedConv_pos data.vel hδ i).ne'
  have hsum :
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarState data δ α u i j - u (m.intIdx i)) +
          m.wbFlux data δ α u (m.intIdx i) j -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i))) =
      (∑ j ∈ m.offDiagNbr (m.intIdx i),
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.barState data.vel δ u (m.intIdx i) j - u (m.intIdx i)) +
          m.targetFlux data.vel data.reac δ u (m.intIdx i) j -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)))) +
      m.loadVec data.src (m.intIdx i) := by
    have hpt : ∀ j ∈ m.offDiagNbr (m.intIdx i),
        2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.wbBarState data δ α u i j - u (m.intIdx i)) +
          m.wbFlux data δ α u (m.intIdx i) j -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) =
        (2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.barState data.vel δ u (m.intIdx i) j - u (m.intIdx i)) +
          m.targetFlux data.vel data.reac δ u (m.intIdx i) j -
          m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i))) +
        (2 * m.artDiff data.vel δ (m.intIdx i) j) *
          (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) := by
      intro j _
      simp only [wbBarState, wbFlux, targetFlux]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
    change _ + m.lumpedConv data.vel δ (m.intIdx i) *
      (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) = _
    rw [mul_div_cancel₀ _ haC]
  rw [hsum]
  constructor <;> intro h <;> linarith

/-! ### 3. Fictitious Nodes, Directional Bounds, and Correction Factors -/

/-- Fictitious node `x_j^i` placed symmetrically to `x_j` with respect to `x_i`, i.e.,
`(x_j^i + x_j) / 2 = x_i` (`\label{fig:fict_node}`). -/
def fictNode (m : P1LagrangeMesh hmesh N M) (i j : Fin N) : Euc[d] :=
  (2 : ℝ) • m.node i - m.node j

theorem fictNode_midpoint (m : P1LagrangeMesh hmesh N M) (i j : Fin N) :
    (1 / 2 : ℝ) • (m.fictNode i j + m.node j) = m.node i := by
  simp only [fictNode, sub_add_cancel, smul_smul]
  norm_num

/-- Fictitious nodal value `u_j^i = u_i + ∇(u_h|_{K_j^i}) ⋅ (x_i - x_j)` (`\label{eq:fictuj}`). -/
def fictVal (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  @dite _ (m.fictCell i j ∈ mesh) (Classical.dec _)
    (fun hK ↦
      u (m.intIdx i) +
        inner ℝ (gradient (FiniteElement.localPolyRep hK (m.feApprox u) : Euc[d] → ℝ)
          (m.node (m.intIdx i))) (m.node (m.intIdx i) - m.node j))
    (fun _ ↦ 0)

theorem fictVal_of_mem (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ) (i : Fin M) (j : Fin N)
    (hK : m.fictCell i j ∈ mesh) :
    m.fictVal u i j =
      u (m.intIdx i) +
        inner ℝ (gradient (FiniteElement.localPolyRep hK (m.feApprox u) : Euc[d] → ℝ)
          (m.node (m.intIdx i))) (m.node (m.intIdx i) - m.node j) := by
  rw [fictVal]
  split_ifs
  rfl

omit [NeZero d] in
private lemma polyFun_one_eval_add_smul (p : Module.polyFunSubmodule Euc[d] 1)
    (y w : Euc[d]) (t : ℝ) :
    (p : Euc[d] → ℝ) (y + t • w) =
      (p : Euc[d] → ℝ) y + t * inner ℝ (gradient (p : Euc[d] → ℝ) y) w := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equivFun
  obtain ⟨r, hr, hev⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp p.2
  have hcoord : ∀ z : Euc[d], ∀ l : Fin d, e z l = z.ofLp l := fun z l ↦ by
    simp [e]
  have haff : ∀ a b : Euc[d], (p : Euc[d] → ℝ) (a + b) - (p : Euc[d] → ℝ) a =
      (p : Euc[d] → ℝ) b - (p : Euc[d] → ℝ) 0 := by
    intro a b
    simp only [hev, MvPolynomial.eval_eq]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hdeg : s.sum (fun _ k ↦ k) ≤ 1 := by
      have := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hr
      exact le_trans (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum (fun _ k ↦ k)) hs) this
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · obtain ⟨l, hne0⟩ := Finsupp.ne_iff.mp hs0
      have hsl : s l = 1 := by
        have h1 : 1 ≤ s l := Nat.one_le_iff_ne_zero.mpr hne0
        have h2 : s l ≤ s.sum (fun _ k ↦ k) :=
          Finset.single_le_sum (f := fun l ↦ s l) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hne0)
        omega
      have hsupp : s.support = {l} := by
        ext k
        simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hkl
          have hsum_ge : s l + s k ≤ s.sum (fun _ m ↦ m) := by
            rw [Finsupp.sum]
            have hsub : ({l, k} : Finset (Fin d)) ⊆ s.support := by
              intro m hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr ‹_›
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ s m) hsub
              (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hkl)] at hle
          have hk1 : 1 ≤ s k := Nat.one_le_iff_ne_zero.mpr hk
          omega
        · rintro rfl; exact hne0
      simp only [hsupp, Finset.prod_singleton, hsl, pow_one, hcoord, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_zero, Pi.zero_apply]
      ring
  have hhom : ∀ (c : ℝ) (z : Euc[d]),
      (p : Euc[d] → ℝ) (c • z) - (p : Euc[d] → ℝ) 0 =
        c * ((p : Euc[d] → ℝ) z - (p : Euc[d] → ℝ) 0) := by
    intro c z
    simp only [hev, MvPolynomial.eval_eq]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hdeg : s.sum (fun _ k ↦ k) ≤ 1 := by
      have := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hr
      exact le_trans (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum (fun _ k ↦ k)) hs) this
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · obtain ⟨l, hne0⟩ := Finsupp.ne_iff.mp hs0
      have hsl : s l = 1 := by
        have h1 : 1 ≤ s l := Nat.one_le_iff_ne_zero.mpr hne0
        have h2 : s l ≤ s.sum (fun _ k ↦ k) :=
          Finset.single_le_sum (f := fun l ↦ s l) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hne0)
        omega
      have hsupp : s.support = {l} := by
        ext k
        simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hkl
          have hsum_ge : s l + s k ≤ s.sum (fun _ m ↦ m) := by
            rw [Finsupp.sum]
            have hsub : ({l, k} : Finset (Fin d)) ⊆ s.support := by
              intro m hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr ‹_›
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ s m) hsub
              (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hkl)] at hle
          have hk1 : 1 ≤ s k := Nat.one_le_iff_ne_zero.mpr hk
          omega
        · rintro rfl; exact hne0
      simp only [hsupp, Finset.prod_singleton, hsl, pow_one, hcoord, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
      ring
  have hd := (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.2).1 y
  have hline : HasDerivAt (fun s : ℝ ↦ (p : Euc[d] → ℝ) (y + s • w))
      (fderiv ℝ (p : Euc[d] → ℝ) y w) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ y + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have hd0 : HasFDerivAt (p : Euc[d] → ℝ) (fderiv ℝ (p : Euc[d] → ℝ) y) (y + (0 : ℝ) • w) := by
      simpa using hd.hasFDerivAt
    exact hd0.comp_hasDerivAt 0 h1
  have hline2 : HasDerivAt
      (fun s : ℝ ↦ (p : Euc[d] → ℝ) y + s * ((p : Euc[d] → ℝ) w - (p : Euc[d] → ℝ) 0))
      ((p : Euc[d] → ℝ) w - (p : Euc[d] → ℝ) 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      ((p : Euc[d] → ℝ) w - (p : Euc[d] → ℝ) 0)).const_add ((p : Euc[d] → ℝ) y)
  have heq_fn : (fun s : ℝ ↦ (p : Euc[d] → ℝ) (y + s • w)) =
      fun s : ℝ ↦ (p : Euc[d] → ℝ) y + s * ((p : Euc[d] → ℝ) w - (p : Euc[d] → ℝ) 0) := by
    ext s
    have h1 := haff y (s • w)
    have h2 := hhom s w
    linarith
  rw [heq_fn] at hline
  have hderiv_eq := hline.unique hline2
  rw [inner_gradient_left, hderiv_eq]
  have h1 := haff y (t • w)
  have h2 := hhom t w
  linarith

omit [NeZero d] in
/-- Every affine functional `ℝ^d →ᵃ[ℝ] ℝ` belongs to the space of degree-`≤ 1` polynomials. -/
theorem affineMap_mem_polyFunSubmodule_one (p : Euc[d] →ᵃ[ℝ] ℝ) :
    (p : Euc[d] → ℝ) ∈ Module.polyFunSubmodule Euc[d] 1 := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equivFun
  let pMv : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (p 0) + ∑ l : Fin d,
      MvPolynomial.C (p (EuclideanSpace.single l 1) - p 0) * MvPolynomial.X l
  refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr ⟨pMv, ?_, fun x ↦ ?_⟩
  · have hC0 : (MvPolynomial.C (σ := Fin d) (p 0)).totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
    refine Submodule.add_mem _ ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hC0)
      (Submodule.sum_mem _ fun l _ ↦ (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ?_)
    have hdegC : (MvPolynomial.C (σ := Fin d)
        (p (EuclideanSpace.single l 1) - p 0)).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hdegX : (MvPolynomial.X (R := ℝ) l).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X (R := ℝ) l).le
    exact le_trans (MvPolynomial.totalDegree_mul
      (MvPolynomial.C (p (EuclideanSpace.single l 1) - p 0) : MvPolynomial (Fin d) ℝ)
      (MvPolynomial.X l)) (by omega)
  · have hx_decomp : x = ∑ l : Fin d, x.ofLp l • EuclideanSpace.single l (1 : ℝ) := by
      apply PiLp.ext; intro k
      simp [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hlin : p x = p 0 + ∑ l : Fin d, x.ofLp l * (p (EuclideanSpace.single l 1) - p 0) := by
      conv_lhs => rw [hx_decomp]
      have h0 : (∑ l : Fin d, x.ofLp l • EuclideanSpace.single l (1 : ℝ)) =
          (∑ l : Fin d, x.ofLp l • (EuclideanSpace.single l (1 : ℝ) -ᵥ 0)) +ᵥ (0 : Euc[d]) := by
        simp
      rw [h0, AffineMap.map_vadd, map_sum, vadd_eq_add, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, smul_eq_mul, AffineMap.linear_apply_vsub, vsub_eq_sub]
    simp only [pMv, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [hlin]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcoord : e x l = x.ofLp l := by simp [e]
    rw [hcoord, mul_comm]

/-- For any affine nodal vector `u_j = p(x_j)`, the fictitious nodal increment satisfies
`u_j^i - u_i = u_i - u_j`. -/
theorem fictVal_sub_self_of_affine (m : P1LagrangeMesh hmesh N M) (p : Euc[d] →ᵃ[ℝ] ℝ)
    (i : Fin M) {j : Fin N} (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    m.fictVal (fun k ↦ p (m.node k)) i j - p (m.node (m.intIdx i)) =
      p (m.node (m.intIdx i)) - p (m.node j) := by
  have hK : m.fictCell i j ∈ mesh := m.fictCell_mem i j hij
  rw [m.fictVal_of_mem _ i j hK]
  ring_nf
  have hp_mem : (p : Euc[d] → ℝ) ∈ Module.polyFunSubmodule Euc[d] 1 :=
    affineMap_mem_polyFunSubmodule_one p
  have hrep : FiniteElement.localPolyRep hK (m.feApprox fun k ↦ p (m.node k)) =
      ⟨p, hp_mem⟩ := by
    refine FiniteElement.localPolyRep_eq_of_eqOn hK fun y hy ↦ ?_
    rw [m.feApprox_apply]
    exact m.affine_repro p y (hmesh.closedInterior_subset_closure hK hy)
  rw [hrep]
  have heval := polyFun_one_eval_add_smul ⟨p, hp_mem⟩ (m.node (m.intIdx i))
    (m.node (m.intIdx i) - m.node j) (-1)
  have hpt : m.node (m.intIdx i) + (-1 : ℝ) • (m.node (m.intIdx i) - m.node j) = m.node j := by
    module
  rw [hpt] at heval
  linarith

/-- Upper directional bound `Q_{ij}^+` for well-balanced flux limiting. -/
def boundPlus (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ) (u : Fin N → ℝ)
    (i : Fin M) (j : Fin N) : ℝ :=
  max ((m.fictVal u i j - u (m.intIdx i)) / 2)
    (max (u (m.intIdx i)) (u j) - m.barState data.vel δ u (m.intIdx i) j -
      m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i))

/-- Lower directional bound `Q_{ij}^-` for well-balanced flux limiting. -/
def boundMinus (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ) (u : Fin N → ℝ)
    (i : Fin M) (j : Fin N) : ℝ :=
  min ((m.fictVal u i j - u (m.intIdx i)) / 2)
    (min (u (m.intIdx i)) (u j) - m.barState data.vel δ u (m.intIdx i) j -
      m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i))

theorem boundPlus_nonneg_of_load_nonpos (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) {i : Fin M} {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) (hb : m.loadVec data.src (m.intIdx i) ≤ 0) :
    0 ≤ m.boundPlus data δ u i j := by
  have hbar := (m.barState_mem_Icc data.vel hδ u hij).2
  have haC : 0 < m.lumpedConv data.vel δ (m.intIdx i) := m.lumpedConv_pos data.vel hδ i
  have hdiv : m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hb haC.le
  refine le_trans ?_ (le_max_right _ _)
  linarith

theorem boundMinus_nonpos_of_load_nonneg (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) {i : Fin M} {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) (hb : 0 ≤ m.loadVec data.src (m.intIdx i)) :
    m.boundMinus data δ u i j ≤ 0 := by
  have hbar := (m.barState_mem_Icc data.vel hδ u hij).1
  have haC : 0 < m.lumpedConv data.vel δ (m.intIdx i) := m.lumpedConv_pos data.vel hδ i
  have hdiv : 0 ≤ m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) :=
    div_nonneg hb haC.le
  refine le_trans (min_le_right _ _) ?_
  linarith

/-- Directional flux limiter `R_{ij}` (`1` for boundary nodes `i ≥ M`). -/
def limRatio (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ) (u : Fin N → ℝ)
    (i j : Fin N) : ℝ :=
  if hi : i.1 < M then
    let iM : Fin M := ⟨i.1, hi⟩
    let bi := m.loadVec data.src i
    let pij := m.balFlux data u i j
    let qplus := m.boundPlus data δ u iM j
    let qminus := m.boundMinus data δ u iM j
    if bi ≤ 0 ∧ qplus < pij then qplus / pij
    else if 0 ≤ bi ∧ pij < qminus then qminus / pij
    else 1
  else 1

/-- Symmetric correction factor `α_{ij} = min{R_{ij}, R_{ji}}`. -/
def corrFactor (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ) (u : Fin N → ℝ)
    (i j : Fin N) : ℝ :=
  min (m.limRatio data δ u i j) (m.limRatio data δ u j i)

theorem corrFactor_symm (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (δ : ℝ) (u : Fin N → ℝ)
    (i j : Fin N) :
    m.corrFactor data δ u i j = m.corrFactor data δ u j i :=
  min_comm _ _

theorem limRatio_mem_Icc (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ} (hδ : 0 < δ)
    (u : Fin N → ℝ) {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    m.limRatio data δ u i j ∈ Set.Icc 0 1 := by
  simp only [limRatio]
  split_ifs with hi h1 h2
  · have hq : 0 ≤ m.boundPlus data δ u ⟨i.1, hi⟩ j :=
      m.boundPlus_nonneg_of_load_nonpos data hδ u hij h1.1
    have hp : 0 < m.balFlux data u i j := lt_of_le_of_lt hq h1.2
    exact ⟨div_nonneg hq hp.le, (div_le_one hp).mpr h1.2.le⟩
  · have hq : m.boundMinus data δ u ⟨i.1, hi⟩ j ≤ 0 :=
      m.boundMinus_nonpos_of_load_nonneg data hδ u hij h2.1
    have hp : m.balFlux data u i j < 0 := lt_of_lt_of_le h2.2 hq
    exact ⟨div_nonneg_of_nonpos hq hp.le, (div_le_one_of_neg hp).mpr h2.2.le⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem corrFactor_mem_Icc (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ} (hδ : 0 < δ)
    (u : Fin N → ℝ) {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    m.corrFactor data δ u i j ∈ Set.Icc 0 1 := by
  have h1 := m.limRatio_mem_Icc data hδ u hij
  have h2 := m.limRatio_mem_Icc data hδ u (m.offDiagNbr_symm.mp hij)
  exact ⟨le_min h1.1 h2.1, (min_le_left _ _).trans h1.2⟩

private lemma fictVal_le_self_of_eq_max (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ)
    (i : Fin M) {j : Fin N} (hij : j ∈ m.offDiagNbr (m.intIdx i))
    (hmax : u (m.intIdx i) = m.localMax u (m.intIdx i)) :
    m.fictVal u i j ≤ u (m.intIdx i) := by
  let idx := m.intIdx i
  have hK : m.fictCell i j ∈ mesh := m.fictCell_mem i j hij
  obtain ⟨hxi_K, θ, hθ_pos, hray_K⟩ := m.fictCell_ray i j hij
  change m.node idx ∈ (m.fictCell i j).closedInterior at hxi_K
  change m.node idx + θ • (m.node idx - m.node j) ∈ (m.fictCell i j).closedInterior at hray_K
  have hray_cl : m.node idx + θ • (m.node idx - m.node j) ∈ closure Ω :=
    hmesh.closedInterior_subset_closure hK hray_K
  have hfe_ray : (m.feApprox u : Euc[d] → ℝ) (m.node idx + θ • (m.node idx - m.node j)) ≤
      u idx := by
    rw [m.feApprox_apply, hmax]
    calc ∑ k : Fin N, u k * (m.basis k : Euc[d] → ℝ)
          (m.node idx + θ • (m.node idx - m.node j))
        ≤ ∑ k : Fin N, m.localMax u idx * (m.basis k : Euc[d] → ℝ)
            (m.node idx + θ • (m.node idx - m.node j)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hkn : k ∈ m.nbr idx
          · exact mul_le_mul_of_nonneg_right (Finset.le_sup' u hkn)
              (m.basis_nonneg k _ hray_cl)
          · have hk0 : (m.basis k : Euc[d] → ℝ)
                (m.node idx + θ • (m.node idx - m.node j)) = 0 := by
              rcases m.localPolyRep_zero_or_zero_of_notMem_nbr hkn hK with hi0 | hk0
              · exfalso
                have h1 := FiniteElement.eqOn_localPolyRep hK (m.basis idx) hxi_K
                rw [hi0] at h1
                simp only [Submodule.coe_zero, Pi.zero_apply] at h1
                have hnode := m.basis_node idx idx
                simp only [↓reduceIte] at hnode
                linarith
              · rw [FiniteElement.eqOn_localPolyRep hK (m.basis k) hray_K, hk0]
                rfl
            simp [hk0]
      _ = m.localMax u idx * ∑ k : Fin N, (m.basis k : Euc[d] → ℝ)
            (m.node idx + θ • (m.node idx - m.node j)) := by
          rw [← Finset.mul_sum]
      _ = m.localMax u idx := by rw [m.sum_basis _ hray_cl, mul_one]
  have hpoly_ray := polyFun_one_eval_add_smul (FiniteElement.localPolyRep hK (m.feApprox u))
    (m.node idx) (m.node idx - m.node j) θ
  rw [← FiniteElement.eqOn_localPolyRep hK (m.feApprox u) hray_K,
    ← FiniteElement.eqOn_localPolyRep hK (m.feApprox u) hxi_K, m.feApprox_node] at hpoly_ray
  have hgrad_nonpos : inner ℝ (gradient (FiniteElement.localPolyRep hK (m.feApprox u) :
      Euc[d] → ℝ) (m.node idx)) (m.node idx - m.node j) ≤ 0 := by
    nlinarith
  rw [fictVal]
  split_ifs
  linarith

private lemma self_le_fictVal_of_eq_min (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ)
    (i : Fin M) {j : Fin N} (hij : j ∈ m.offDiagNbr (m.intIdx i))
    (hmin : u (m.intIdx i) = m.localMin u (m.intIdx i)) :
    u (m.intIdx i) ≤ m.fictVal u i j := by
  let idx := m.intIdx i
  have hK : m.fictCell i j ∈ mesh := m.fictCell_mem i j hij
  obtain ⟨hxi_K, θ, hθ_pos, hray_K⟩ := m.fictCell_ray i j hij
  change m.node idx ∈ (m.fictCell i j).closedInterior at hxi_K
  change m.node idx + θ • (m.node idx - m.node j) ∈ (m.fictCell i j).closedInterior at hray_K
  have hray_cl : m.node idx + θ • (m.node idx - m.node j) ∈ closure Ω :=
    hmesh.closedInterior_subset_closure hK hray_K
  have hfe_ray : u idx ≤
      (m.feApprox u : Euc[d] → ℝ) (m.node idx + θ • (m.node idx - m.node j)) := by
    rw [m.feApprox_apply, hmin]
    calc m.localMin u idx
        = m.localMin u idx * ∑ k : Fin N, (m.basis k : Euc[d] → ℝ)
            (m.node idx + θ • (m.node idx - m.node j)) := by
          rw [m.sum_basis _ hray_cl, mul_one]
      _ = ∑ k : Fin N, m.localMin u idx * (m.basis k : Euc[d] → ℝ)
            (m.node idx + θ • (m.node idx - m.node j)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin N, u k * (m.basis k : Euc[d] → ℝ)
            (m.node idx + θ • (m.node idx - m.node j)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hkn : k ∈ m.nbr idx
          · exact mul_le_mul_of_nonneg_right (Finset.inf'_le u hkn)
              (m.basis_nonneg k _ hray_cl)
          · have hk0 : (m.basis k : Euc[d] → ℝ)
                (m.node idx + θ • (m.node idx - m.node j)) = 0 := by
              rcases m.localPolyRep_zero_or_zero_of_notMem_nbr hkn hK with hi0 | hk0
              · exfalso
                have h1 := FiniteElement.eqOn_localPolyRep hK (m.basis idx) hxi_K
                rw [hi0] at h1
                simp only [Submodule.coe_zero, Pi.zero_apply] at h1
                have hnode := m.basis_node idx idx
                simp only [↓reduceIte] at hnode
                linarith
              · rw [FiniteElement.eqOn_localPolyRep hK (m.basis k) hray_K, hk0]
                rfl
            simp [hk0]
  have hpoly_ray := polyFun_one_eval_add_smul (FiniteElement.localPolyRep hK (m.feApprox u))
    (m.node idx) (m.node idx - m.node j) θ
  rw [← FiniteElement.eqOn_localPolyRep hK (m.feApprox u) hray_K,
    ← FiniteElement.eqOn_localPolyRep hK (m.feApprox u) hxi_K, m.feApprox_node] at hpoly_ray
  have hgrad_nonneg : 0 ≤ inner ℝ (gradient (FiniteElement.localPolyRep hK (m.feApprox u) :
      Euc[d] → ℝ) (m.node idx)) (m.node idx - m.node j) := by
    nlinarith
  rw [fictVal]
  split_ifs
  linarith

/-- Local bar-state maximum principle (`\label{eq:dmpbar1}`):
if `u_i = u_i^{max}` and `b_i ≤ 0`, then `ū_{ij}^s ≤ max{u_i, u_j}` for all `j ∈ 𝒩_i \ {i}`. -/
theorem wbBarState_le_max_of_eq_max (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i))
    (hmax : u (m.intIdx i) = m.localMax u (m.intIdx i))
    (hb : m.loadVec data.src (m.intIdx i) ≤ 0) :
    m.wbBarState data δ (m.corrFactor data δ u) u i j ≤ max (u (m.intIdx i)) (u j) := by
  have hα := m.corrFactor_mem_Icc data hδ u hij
  have hα_le_R : m.corrFactor data δ u (m.intIdx i) j ≤
      m.limRatio data δ u (m.intIdx i) j := min_le_left _ _
  have hq : 0 ≤ m.boundPlus data δ u i j :=
    m.boundPlus_nonneg_of_load_nonpos data hδ u hij hb
  have hαP : m.corrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j ≤
      m.boundPlus data δ u i j := by
    by_cases hp_gt : m.boundPlus data δ u i j < m.balFlux data u (m.intIdx i) j
    · have hp_pos : 0 < m.balFlux data u (m.intIdx i) j := lt_of_le_of_lt hq hp_gt
      have hR : m.limRatio data δ u (m.intIdx i) j =
          m.boundPlus data δ u i j / m.balFlux data u (m.intIdx i) j := by
        dsimp only [limRatio]
        split_ifs with hi h1 _
        · rfl
        · exfalso; exact h1 ⟨hb, hp_gt⟩
        · exfalso; exact h1 ⟨hb, hp_gt⟩
        · exfalso; exact hi i.2
      calc m.corrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j
          ≤ m.limRatio data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j :=
            mul_le_mul_of_nonneg_right hα_le_R hp_pos.le
        _ = m.boundPlus data δ u i j := by rw [hR, div_mul_cancel₀ _ hp_pos.ne']
    · have hp_le : m.balFlux data u (m.intIdx i) j ≤ m.boundPlus data δ u i j := not_lt.mp hp_gt
      by_cases hp_nonneg : 0 ≤ m.balFlux data u (m.intIdx i) j
      · calc m.corrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j
            ≤ 1 * m.balFlux data u (m.intIdx i) j := mul_le_mul_of_nonneg_right hα.2 hp_nonneg
          _ ≤ m.boundPlus data δ u i j := by linarith
      · have hp_neg : m.balFlux data u (m.intIdx i) j < 0 := not_le.mp hp_nonneg
        exact (mul_nonpos_of_nonneg_of_nonpos hα.1 hp_neg.le).trans hq
  have hfict : (m.fictVal u i j - u (m.intIdx i)) / 2 ≤ 0 := by
    have := m.fictVal_le_self_of_eq_max u i hij hmax
    linarith
  have hbar := (m.barState_mem_Icc data.vel hδ u hij).2
  have haC : 0 < m.lumpedConv data.vel δ (m.intIdx i) := m.lumpedConv_pos data.vel hδ i
  have hdiv : m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hb haC.le
  have hq_eq : m.boundPlus data δ u i j =
      max (u (m.intIdx i)) (u j) - m.barState data.vel δ u (m.intIdx i) j -
        m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) := by
    apply max_eq_right
    linarith
  simp only [wbBarState]
  linarith

/-- Local bar-state minimum principle (`\label{eq:dmpbar2}`):
if `u_i = u_i^{min}` and `b_i ≥ 0`, then `ū_{ij}^s ≥ min{u_i, u_j}` for all `j ∈ 𝒩_i \ {i}`. -/
theorem min_le_wbBarState_of_eq_min (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i))
    (hmin : u (m.intIdx i) = m.localMin u (m.intIdx i))
    (hb : 0 ≤ m.loadVec data.src (m.intIdx i)) :
    min (u (m.intIdx i)) (u j) ≤ m.wbBarState data δ (m.corrFactor data δ u) u i j := by
  have hα := m.corrFactor_mem_Icc data hδ u hij
  have hα_le_R : m.corrFactor data δ u (m.intIdx i) j ≤
      m.limRatio data δ u (m.intIdx i) j := min_le_left _ _
  have hq : m.boundMinus data δ u i j ≤ 0 :=
    m.boundMinus_nonpos_of_load_nonneg data hδ u hij hb
  have hαP : m.boundMinus data δ u i j ≤
      m.corrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j := by
    by_cases hp_lt : m.balFlux data u (m.intIdx i) j < m.boundMinus data δ u i j
    · have hp_neg : m.balFlux data u (m.intIdx i) j < 0 := lt_of_lt_of_le hp_lt hq
      have hR : m.limRatio data δ u (m.intIdx i) j =
          m.boundMinus data δ u i j / m.balFlux data u (m.intIdx i) j := by
        have hnot1 : ¬(m.loadVec data.src (m.intIdx i) ≤ 0 ∧
            m.boundPlus data δ u i j < m.balFlux data u (m.intIdx i) j) := by
          intro h1
          have hqplus := m.boundPlus_nonneg_of_load_nonpos data hδ u hij h1.1
          linarith [h1.2]
        dsimp only [limRatio]
        split_ifs with hi h1 h2
        · exfalso; exact hnot1 h1
        · rfl
        · exfalso; exact h2 ⟨hb, hp_lt⟩
        · exfalso; exact hi i.2
      calc m.boundMinus data δ u i j
          = m.limRatio data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j := by
            rw [hR, div_mul_cancel₀ _ hp_neg.ne]
        _ ≤ m.corrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j :=
            mul_le_mul_of_nonpos_right hα_le_R hp_neg.le
    · have hp_ge : m.boundMinus data δ u i j ≤ m.balFlux data u (m.intIdx i) j := not_lt.mp hp_lt
      by_cases hp_nonpos : m.balFlux data u (m.intIdx i) j ≤ 0
      · calc m.boundMinus data δ u i j
            ≤ 1 * m.balFlux data u (m.intIdx i) j := by linarith
          _ ≤ m.corrFactor data δ u (m.intIdx i) j * m.balFlux data u (m.intIdx i) j :=
              mul_le_mul_of_nonpos_right hα.2 hp_nonpos
      · have hp_pos : 0 < m.balFlux data u (m.intIdx i) j := not_le.mp hp_nonpos
        exact hq.trans (mul_nonneg hα.1 hp_pos.le)
  have hfict : 0 ≤ (m.fictVal u i j - u (m.intIdx i)) / 2 := by
    have := m.self_le_fictVal_of_eq_min u i hij hmin
    linarith
  have hbar := (m.barState_mem_Icc data.vel hδ u hij).1
  have haC : 0 < m.lumpedConv data.vel δ (m.intIdx i) := m.lumpedConv_pos data.vel hδ i
  have hdiv : 0 ≤ m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) :=
    div_nonneg hb haC.le
  have hq_eq : m.boundMinus data δ u i j =
      min (u (m.intIdx i)) (u j) - m.barState data.vel δ u (m.intIdx i) j -
        m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i) := by
    apply min_eq_right
    linarith
  simp only [wbBarState]
  linarith

end P1LagrangeMesh

end Papers.arxiv_2401_03964
