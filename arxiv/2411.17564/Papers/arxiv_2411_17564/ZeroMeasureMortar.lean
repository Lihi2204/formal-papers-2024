module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v1), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_17564.Basic
public import Papers.arxiv_2411_17564.LocalMapping

import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Zero-Measure Degenerate Bands and Staggered Mortar `P^1` Spaces

This module formalizes the geometric and functional setup of zero-measure degenerate bands and
staggered non-conforming mortar `P^1` finite element spaces in Section 3.2 and Appendix B of
`arXiv:2411.17564v1` under standard Lean axioms:

1. **Orthogonal gradient decomposition and interface jump**: `perpGrad`, `tangGrad`,
   `inner_eq_inner_perpGrad_add_inner_tangGrad`, `eq_inner_smul_add_inner_smul_of_orthonormal`,
   `HasOneSidedLimitPlus`, `HasOneSidedLimitMinus`, `oneSidedLimitPlus`, `oneSidedLimitMinus`,
   and `interfaceJumpFun`.
2. **Staggered non-conforming mortar mesh and broken `P^1` space `V_h^Γ`**:
   `mortarExtFacets`, `mortarIntFacets`, `MortarInterfaceMesh`,
   `MortarInterfaceMesh.intNodeIdx`, `BrokenMortarP1Space`,
   `BrokenMortarP1Space.traceMinus`, `BrokenMortarP1Space.tracePlus`,
   `BrokenMortarP1Space.jumpParam`, `BrokenMortarP1Space.jumpAtNode`, endpoint jump vanishing,
   and subinterval piecewise affinity `IsPiecewiseAffineOnPartition`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v1`):
  Section 3.2 (`\label{fig:Band_zero_measure}`, `\eqref{eq:FEM_zero:2}`, `\eqref{eq:FEM_zero}`)
  and Appendix B (`\label{apx:zero_tfem}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Orthogonal Gradient Split (`∇_⊥`, `∇_∥`) and One-Sided Interface Jump (`[f]_x`) -/

section OrthogonalGradientAndJump

/-- Normal component `∇_⊥ g = ⟪g, n_Γ⟫ n_Γ` of a planar vector `g` with respect to `n_Γ`. -/
def perpGrad (n_Γ g : Euc[2]) : Euc[2] := ⟪g, n_Γ⟫ • n_Γ

theorem perpGrad_def (n_Γ g : Euc[2]) : perpGrad n_Γ g = ⟪g, n_Γ⟫ • n_Γ := rfl

/-- Tangential component `∇_∥ g = g - ⟪g, n_Γ⟫ n_Γ` of a planar vector `g` with respect to
`n_Γ`. -/
def tangGrad (n_Γ g : Euc[2]) : Euc[2] := g - ⟪g, n_Γ⟫ • n_Γ

theorem tangGrad_def (n_Γ g : Euc[2]) : tangGrad n_Γ g = g - ⟪g, n_Γ⟫ • n_Γ := rfl

/-- Exact decomposition `∇_⊥ g + ∇_∥ g = g`. -/
theorem perpGrad_add_tangGrad (n_Γ g : Euc[2]) : perpGrad n_Γ g + tangGrad n_Γ g = g := by
  rw [perpGrad_def, tangGrad_def]; exact add_sub_cancel _ _

/-- Orthogonality `⟪∇_⊥ g₁, ∇_∥ g₂⟫ = 0` whenever `‖n_Γ‖ = 1`. -/
theorem inner_perpGrad_tangGrad {n_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (g₁ g₂ : Euc[2]) :
    ⟪perpGrad n_Γ g₁, tangGrad n_Γ g₂⟫ = 0 := by
  rw [perpGrad_def, tangGrad_def, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
    real_inner_comm n_Γ g₂, sub_self, mul_zero]

/-- Orthogonal inner-product splitting:
`⟪g₁, g₂⟫ = ⟪∇_⊥ g₁, ∇_⊥ g₂⟫ + ⟪∇_∥ g₁, ∇_∥ g₂⟫` whenever `‖n_Γ‖ = 1`. -/
theorem inner_eq_inner_perpGrad_add_inner_tangGrad {n_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1)
    (g₁ g₂ : Euc[2]) :
    ⟪g₁, g₂⟫ = ⟪perpGrad n_Γ g₁, perpGrad n_Γ g₂⟫ + ⟪tangGrad n_Γ g₁, tangGrad n_Γ g₂⟫ := by
  have h1 : g₁ = perpGrad n_Γ g₁ + tangGrad n_Γ g₁ := (perpGrad_add_tangGrad n_Γ g₁).symm
  have h2 : g₂ = perpGrad n_Γ g₂ + tangGrad n_Γ g₂ := (perpGrad_add_tangGrad n_Γ g₂).symm
  conv_lhs => rw [h1, h2]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_perpGrad_tangGrad hn g₁ g₂,
    real_inner_comm (perpGrad n_Γ g₂) (tangGrad n_Γ g₁), inner_perpGrad_tangGrad hn g₂ g₁]
  ring

/-- Planar orthonormal-frame expansion `g = ⟪g, n_Γ⟫ n_Γ + ⟪g, t_Γ⟫ t_Γ` in `ℝ^2`. -/
theorem eq_inner_smul_add_inner_smul_of_orthonormal {n_Γ t_Γ : Euc[2]}
    (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1) (hnt : ⟪n_Γ, t_Γ⟫ = 0) (g : Euc[2]) :
    g = ⟪g, n_Γ⟫ • n_Γ + ⟪g, t_Γ⟫ • t_Γ := by
  set w : Euc[2] := g - (⟪g, n_Γ⟫ • n_Γ + ⟪g, t_Γ⟫ • t_Γ)
  have hwn : ⟪w, n_Γ⟫ = 0 := by
    dsimp only [w]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, real_inner_comm n_Γ t_Γ, hnt, mul_zero,
      add_zero, sub_self]
  have hwt : ⟪w, t_Γ⟫ = 0 := by
    dsimp only [w]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ht, one_pow, mul_one, hnt, mul_zero, zero_add, sub_self]
  have hw0 : w = 0 := by
    let a0 := n_Γ.ofLp 0; let a1 := n_Γ.ofLp 1
    let b0 := t_Γ.ofLp 0; let b1 := t_Γ.ofLp 1
    let u0 := w.ofLp 0; let u1 := w.ofLp 1
    have hn2 : a0 ^ 2 + a1 ^ 2 = 1 := by
      have h := real_inner_self_eq_norm_sq n_Γ
      rw [hn, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
      simp only [RCLike.inner_apply, conj_trivial] at h
      dsimp only [a0, a1] at *; nlinarith
    have ht2 : b0 ^ 2 + b1 ^ 2 = 1 := by
      have h := real_inner_self_eq_norm_sq t_Γ
      rw [ht, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
      simp only [RCLike.inner_apply, conj_trivial] at h
      dsimp only [b0, b1] at *; nlinarith
    have hab : a0 * b0 + a1 * b1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hnt
      simp only [RCLike.inner_apply, conj_trivial] at hnt
      dsimp only [a0, a1, b0, b1] at *; linarith
    have hu1 : u0 * a0 + u1 * a1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hwn
      simp only [RCLike.inner_apply, conj_trivial] at hwn
      dsimp only [u0, u1, a0, a1] at *; linarith
    have hu2 : u0 * b0 + u1 * b1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hwt
      simp only [RCLike.inner_apply, conj_trivial] at hwt
      dsimp only [u0, u1, b0, b1] at *; linarith
    have hdet : (a0 * b1 - a1 * b0) ^ 2 = 1 := by
      calc (a0 * b1 - a1 * b0) ^ 2
          = (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) - (a0 * b0 + a1 * b1) ^ 2 := by ring
        _ = 1 * 1 - 0 ^ 2 := by rw [hn2, ht2, hab]
        _ = 1 := by ring
    have hu0_eq : u0 * (a0 * b1 - a1 * b0) = 0 := by linear_combination b1 * hu1 - a1 * hu2
    have hu1_eq : u1 * (a0 * b1 - a1 * b0) = 0 := by linear_combination (-b0) * hu1 + a0 * hu2
    have hdet_ne : a0 * b1 - a1 * b0 ≠ 0 := by
      intro h0; rw [h0] at hdet; norm_num at hdet
    ext c; fin_cases c
    · exact (mul_eq_zero.mp hu0_eq).resolve_right hdet_ne
    · exact (mul_eq_zero.mp hu1_eq).resolve_right hdet_ne
  exact sub_eq_zero.mp hw0

/-- Tangential gradient formula `tangGrad n_Γ g = ⟪g, t_Γ⟫ t_Γ` for a planar orthonormal frame
`(n_Γ, t_Γ)`. -/
theorem tangGrad_eq_inner_smul {n_Γ t_Γ : Euc[2]} (hn : ‖n_Γ‖ = 1) (ht : ‖t_Γ‖ = 1)
    (hnt : ⟪n_Γ, t_Γ⟫ = 0) (g : Euc[2]) :
    tangGrad n_Γ g = ⟪g, t_Γ⟫ • t_Γ := by
  rw [tangGrad_def]
  nth_rw 1 [eq_inner_smul_add_inner_smul_of_orthonormal hn ht hnt g]
  abel

/-- Positive-side directional limit predicate `f^+(x) = lim_{t → 0^+} f(x + t n_Γ) = l`. -/
def HasOneSidedLimitPlus (n_Γ : Euc[2]) (f : Euc[2] → ℝ) (x : Euc[2]) (l : ℝ) : Prop :=
  Filter.Tendsto (fun t : ℝ ↦ f (x + t • n_Γ)) (𝓝[>] (0 : ℝ)) (𝓝 l)

/-- Negative-side directional limit predicate `f^-(x) = lim_{t → 0^-} f(x + t n_Γ) = l`. -/
def HasOneSidedLimitMinus (n_Γ : Euc[2]) (f : Euc[2] → ℝ) (x : Euc[2]) (l : ℝ) : Prop :=
  Filter.Tendsto (fun t : ℝ ↦ f (x + t • n_Γ)) (𝓝[<] (0 : ℝ)) (𝓝 l)

/-- Positive-side trace `f^+(x) = lim_{t → 0^+} f(x + t n_Γ)`. -/
def oneSidedLimitPlus (n_Γ : Euc[2]) (f : Euc[2] → ℝ) (x : Euc[2]) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ f (x + t • n_Γ))

/-- Negative-side trace `f^-(x) = lim_{t → 0^-} f(x + t n_Γ)`. -/
def oneSidedLimitMinus (n_Γ : Euc[2]) (f : Euc[2] → ℝ) (x : Euc[2]) : ℝ :=
  limUnder (𝓝[<] (0 : ℝ)) (fun t : ℝ ↦ f (x + t • n_Γ))

/-- Interface jump `[f]_x = f^-(x) - f^+(x)` across `Γ` oriented by `n_Γ`. -/
def interfaceJumpFun (n_Γ : Euc[2]) (f : Euc[2] → ℝ) (x : Euc[2]) : ℝ :=
  oneSidedLimitMinus n_Γ f x - oneSidedLimitPlus n_Γ f x

theorem interfaceJumpFun_def (n_Γ : Euc[2]) (f : Euc[2] → ℝ) (x : Euc[2]) :
    interfaceJumpFun n_Γ f x = oneSidedLimitMinus n_Γ f x - oneSidedLimitPlus n_Γ f x := rfl

theorem HasOneSidedLimitPlus.oneSidedLimitPlus_eq {n_Γ : Euc[2]} {f : Euc[2] → ℝ} {x : Euc[2]}
    {l : ℝ} (h : HasOneSidedLimitPlus n_Γ f x l) : oneSidedLimitPlus n_Γ f x = l :=
  h.limUnder_eq

theorem HasOneSidedLimitMinus.oneSidedLimitMinus_eq {n_Γ : Euc[2]} {f : Euc[2] → ℝ} {x : Euc[2]}
    {l : ℝ} (h : HasOneSidedLimitMinus n_Γ f x l) : oneSidedLimitMinus n_Γ f x = l :=
  h.limUnder_eq

/-- Piecewise-continuous evaluation of `oneSidedLimitPlus`, `oneSidedLimitMinus`, and
`interfaceJumpFun` from continuous subdomain extensions `v⁻` on `closure Ω⁻` and `v⁺` on
`closure Ω⁺`. -/
theorem interfaceJumpFun_eq_sub_of_piecewise_continuousOn {Ω_minus Ω_plus : Set Euc[2]}
    {n_Γ : Euc[2]} {f v_minus v_plus : Euc[2] → ℝ} {x : Euc[2]}
    (hx_minus : x ∈ closure Ω_minus) (hx_plus : x ∈ closure Ω_plus)
    (hcont_minus : ContinuousOn v_minus (closure Ω_minus))
    (hcont_plus : ContinuousOn v_plus (closure Ω_plus))
    (heq_minus : Set.EqOn f v_minus Ω_minus) (heq_plus : Set.EqOn f v_plus Ω_plus)
    (hray_minus : {t : ℝ | x + t • n_Γ ∈ Ω_minus} ∈ 𝓝[<] (0 : ℝ))
    (hray_plus : {t : ℝ | x + t • n_Γ ∈ Ω_plus} ∈ 𝓝[>] (0 : ℝ)) :
    HasOneSidedLimitPlus n_Γ f x (v_plus x) ∧
    HasOneSidedLimitMinus n_Γ f x (v_minus x) ∧
    interfaceJumpFun n_Γ f x = v_minus x - v_plus x := by
  have hpath : Continuous (fun t : ℝ ↦ x + t • n_Γ) := by fun_prop
  have hpath0 : Tendsto (fun t : ℝ ↦ x + t • n_Γ) (𝓝 (0 : ℝ)) (𝓝 x) := by
    have h := hpath.tendsto (0 : ℝ)
    simpa only [zero_smul, add_zero] using h
  have hp_plus : HasOneSidedLimitPlus n_Γ f x (v_plus x) := by
    have ht_lim : Tendsto (fun t : ℝ ↦ x + t • n_Γ) (𝓝[>] (0 : ℝ))
        (nhdsWithin x (closure Ω_plus)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hpath0.mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset hray_plus fun _ ht ↦ subset_closure ht⟩
    have hv_lim : Tendsto (fun t : ℝ ↦ v_plus (x + t • n_Γ)) (𝓝[>] (0 : ℝ)) (𝓝 (v_plus x)) :=
      (hcont_plus x hx_plus).tendsto.comp ht_lim
    exact hv_lim.congr' (Filter.mem_of_superset hray_plus fun t ht ↦ (heq_plus ht).symm)
  have hp_minus : HasOneSidedLimitMinus n_Γ f x (v_minus x) := by
    have ht_lim : Tendsto (fun t : ℝ ↦ x + t • n_Γ) (𝓝[<] (0 : ℝ))
        (nhdsWithin x (closure Ω_minus)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hpath0.mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset hray_minus fun _ ht ↦ subset_closure ht⟩
    have hv_lim : Tendsto (fun t : ℝ ↦ v_minus (x + t • n_Γ)) (𝓝[<] (0 : ℝ)) (𝓝 (v_minus x)) :=
      (hcont_minus x hx_minus).tendsto.comp ht_lim
    exact hv_lim.congr' (Filter.mem_of_superset hray_minus fun t ht ↦ (heq_minus ht).symm)
  exact ⟨hp_plus, hp_minus, by
    rw [interfaceJumpFun_def, hp_minus.oneSidedLimitMinus_eq, hp_plus.oneSidedLimitPlus_eq]⟩

end OrthogonalGradientAndJump

/-! ### 2. Staggered Non-Conforming Mortar Mesh `𝒯_h^Γ` and Broken `P^1` Space `V_h^Γ` -/

section MortarMeshAndBrokenP1

/-- Exterior boundary facets of `mesh` on subdomain `U` not lying inside the interface `Γ`. -/
def mortarExtFacets (U : Set Euc[2]) (mesh : Finset MeshSimplex[2]) (Γ : Set Euc[2]) :
    Finset (MeshSimplex[2] × Fin 3) :=
  let _ : DecidablePred
      (fun b : MeshSimplex[2] × Fin 3 ↦ ¬ FiniteElement.simplexFace b.1 b.2 ⊆ Γ) :=
    Classical.decPred _
  (FiniteElement.boundaryMeshFacets U mesh).filter
    (fun b ↦ ¬ FiniteElement.simplexFace b.1 b.2 ⊆ Γ)

/-- Interface facets of `mesh` on subdomain `U` lying inside the interface `Γ`. -/
def mortarIntFacets (U : Set Euc[2]) (mesh : Finset MeshSimplex[2]) (Γ : Set Euc[2]) :
    Finset (MeshSimplex[2] × Fin 3) :=
  let _ : DecidablePred
      (fun b : MeshSimplex[2] × Fin 3 ↦ FiniteElement.simplexFace b.1 b.2 ⊆ Γ) :=
    Classical.decPred _
  (FiniteElement.boundaryMeshFacets U mesh).filter
    (fun b ↦ FiniteElement.simplexFace b.1 b.2 ⊆ Γ)

theorem mem_mortarExtFacets_iff {U : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {Γ : Set Euc[2]}
    {b : MeshSimplex[2] × Fin 3} :
    b ∈ mortarExtFacets U mesh Γ ↔
      b ∈ FiniteElement.boundaryMeshFacets U mesh ∧ ¬ FiniteElement.simplexFace b.1 b.2 ⊆ Γ := by
  simp [mortarExtFacets]

theorem mem_mortarIntFacets_iff {U : Set Euc[2]} {mesh : Finset MeshSimplex[2]} {Γ : Set Euc[2]}
    {b : MeshSimplex[2] × Fin 3} :
    b ∈ mortarIntFacets U mesh Γ ↔
      b ∈ FiniteElement.boundaryMeshFacets U mesh ∧ FiniteElement.simplexFace b.1 b.2 ⊆ Γ := by
  simp [mortarIntFacets]

/-- Partition of `boundaryMeshFacets U mesh` into exterior and interface facets along `Γ`. -/
theorem isBoundaryFacetPartition_mortar (U : Set Euc[2]) (mesh : Finset MeshSimplex[2])
    (Γ : Set Euc[2]) :
    FiniteElement.IsBoundaryFacetPartition U mesh
      (mortarExtFacets U mesh Γ) (mortarIntFacets U mesh Γ) where
  subset_dirichlet _ hb := (mem_mortarExtFacets_iff.mp hb).1
  subset_neumann _ hb := (mem_mortarIntFacets_iff.mp hb).1
  disjoint := Finset.disjoint_left.mpr fun _ hb1 hb2 ↦
    (mem_mortarExtFacets_iff.mp hb1).2 (mem_mortarIntFacets_iff.mp hb2).2
  mem_or_mem {b} hb := by
    by_cases hsub : FiniteElement.simplexFace b.1 b.2 ⊆ Γ
    · exact Or.inr (by rw [mem_mortarIntFacets_iff]; exact ⟨hb, hsub⟩)
    · exact Or.inl (by rw [mem_mortarExtFacets_iff]; exact ⟨hb, hsub⟩)

/-- Staggered non-conforming mortar triangulation `𝒯_h^Γ` of a planar domain `Ω` across a straight
zero-measure interface `Γ = [x₀, x_end]` with `N` interior staggered nodes (`N ≥ 1`) and step
`h / 2` (`L = (N + 1) * (h / 2)`). -/
structure MortarInterfaceMesh where
  /-- Ambient bounded open planar domain `Ω ⊂ ℝ^2`. -/
  Ω : Set Euc[2]
  /-- `Ω` is open. -/
  isOpen : IsOpen Ω
  /-- `Ω` is bounded. -/
  isBounded : Bornology.IsBounded Ω
  /-- `Ω` is a regular open set (`interior (closure Ω) = Ω`). -/
  interior_closure : interior (closure Ω) = Ω
  /-- Left interface endpoint `x₀ ∈ ∂Ω`. -/
  x₀ : Euc[2]
  /-- Right interface endpoint `x_{N+1} ∈ ∂Ω`. -/
  x_end : Euc[2]
  /-- `x₀` lies on `frontier Ω`. -/
  x₀_mem_frontier : x₀ ∈ frontier Ω
  /-- `x_end` lies on `frontier Ω`. -/
  x_end_mem_frontier : x_end ∈ frontier Ω
  /-- Positive interface length `L = dist x₀ x_end > 0`. -/
  L_pos : 0 < dist x₀ x_end
  /-- Unit normal `n_Γ` to `Γ` pointing from `Ω⁻` into `Ω⁺`. -/
  n_Γ : Euc[2]
  /-- `n_Γ` is a unit vector. -/
  norm_n_Γ : ‖n_Γ‖ = 1
  /-- `n_Γ` is orthogonal to `x_end - x₀`. -/
  inner_n_Γ_sub : ⟪n_Γ, x_end - x₀⟫ = 0
  /-- Open negative-side subdomain `Ω⁻ = {x ∈ Ω | ⟪x - x₀, n_Γ⟫ < 0}`. -/
  Ω_minus : Set Euc[2]
  /-- Open positive-side subdomain `Ω⁺ = {x ∈ Ω | 0 < ⟪x - x₀, n_Γ⟫}`. -/
  Ω_plus : Set Euc[2]
  /-- Defining formula for `Ω⁻`. -/
  Ω_minus_eq : Ω_minus = {x ∈ Ω | ⟪x - x₀, n_Γ⟫ < 0}
  /-- Defining formula for `Ω⁺`. -/
  Ω_plus_eq : Ω_plus = {x ∈ Ω | 0 < ⟪x - x₀, n_Γ⟫}
  /-- The open interface segment `(x₀, x_end)` lies inside `Ω`. -/
  openSegment_subset : openSegment ℝ x₀ x_end ⊆ Ω
  /-- `Ω \ Γ` decomposes as `Ω⁻ ∪ Ω⁺`. -/
  diff_segment_eq : Ω \ segment ℝ x₀ x_end = Ω_minus ∪ Ω_plus
  /-- `Ω⁻` is preconnected. -/
  isPreconnected_minus : IsPreconnected Ω_minus
  /-- `Ω⁺` is preconnected. -/
  isPreconnected_plus : IsPreconnected Ω_plus
  /-- Conforming triangulation `𝒯_h^-` of `Ω⁻`. -/
  mesh_minus : Finset MeshSimplex[2]
  /-- Conforming triangulation `𝒯_h^+` of `Ω⁺`. -/
  mesh_plus : Finset MeshSimplex[2]
  /-- Conformity certificate for `mesh_minus` on `Ω⁻`. -/
  hmesh_minus : IsConformingSimplicialMesh Ω_minus mesh_minus
  /-- Conformity certificate for `mesh_plus` on `Ω⁺`. -/
  hmesh_plus : IsConformingSimplicialMesh Ω_plus mesh_plus
  /-- Number `N ≥ 1` of interior interface nodes `x_1, …, x_N`. -/
  N : ℕ
  /-- At least one interior staggered node (`1 ≤ N`). -/
  one_le_N : 1 ≤ N
  /-- Macroscopic mesh parameter `h > 0` with `L = (N + 1) * (h / 2)`. -/
  h : ℝ
  /-- `h` is strictly positive. -/
  h_pos : 0 < h
  /-- Relation `dist x₀ x_end = (N + 1) * (h / 2)`. -/
  L_eq : dist x₀ x_end = ((N + 1 : ℕ) : ℝ) * (h / 2)
  /-- Exterior facets of `mesh_minus` lie in `frontier Ω`. -/
  extFacets_minus_subset_frontier :
    ∀ b ∈ mortarExtFacets Ω_minus mesh_minus (segment ℝ x₀ x_end),
      FiniteElement.simplexFace b.1 b.2 ⊆ frontier Ω
  /-- Exterior facets of `mesh_plus` lie in `frontier Ω`. -/
  extFacets_plus_subset_frontier :
    ∀ b ∈ mortarExtFacets Ω_plus mesh_plus (segment ℝ x₀ x_end),
      FiniteElement.simplexFace b.1 b.2 ⊆ frontier Ω
  /-- `x₀` lies on an exterior Dirichlet facet of `mesh_minus`. -/
  x₀_mem_extFacets_minus :
    ∃ b ∈ mortarExtFacets Ω_minus mesh_minus (segment ℝ x₀ x_end),
      x₀ ∈ FiniteElement.simplexFace b.1 b.2
  /-- `x₀` lies on an exterior Dirichlet facet of `mesh_plus`. -/
  x₀_mem_extFacets_plus :
    ∃ b ∈ mortarExtFacets Ω_plus mesh_plus (segment ℝ x₀ x_end),
      x₀ ∈ FiniteElement.simplexFace b.1 b.2
  /-- `x_end` lies on an exterior Dirichlet facet of `mesh_minus`. -/
  x_end_mem_extFacets_minus :
    ∃ b ∈ mortarExtFacets Ω_minus mesh_minus (segment ℝ x₀ x_end),
      x_end ∈ FiniteElement.simplexFace b.1 b.2
  /-- `x_end` lies on an exterior Dirichlet facet of `mesh_plus`. -/
  x_end_mem_extFacets_plus :
    ∃ b ∈ mortarExtFacets Ω_plus mesh_plus (segment ℝ x₀ x_end),
      x_end ∈ FiniteElement.simplexFace b.1 b.2
  /-- Every interface facet of `mesh_minus` is a segment `[x_a, x_c]` of length `≤ h`. -/
  intFacets_minus_edges :
    ∀ b ∈ mortarIntFacets Ω_minus mesh_minus (segment ℝ x₀ x_end),
      ∃ a c : Fin (N + 2), a < c ∧ c.1 ≤ a.1 + 2 ∧
        FiniteElement.simplexFace b.1 b.2 =
          segment ℝ (x₀ + ((a : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) • (x_end - x₀))
            (x₀ + ((c : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) • (x_end - x₀))
  /-- Every interface facet of `mesh_plus` is a segment `[x_a, x_c]` of length `≤ h`. -/
  intFacets_plus_edges :
    ∀ b ∈ mortarIntFacets Ω_plus mesh_plus (segment ℝ x₀ x_end),
      ∃ a c : Fin (N + 2), a < c ∧ c.1 ≤ a.1 + 2 ∧
        FiniteElement.simplexFace b.1 b.2 =
          segment ℝ (x₀ + ((a : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) • (x_end - x₀))
            (x₀ + ((c : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) • (x_end - x₀))
  /-- Interface facets of `mesh_minus` cover `segment ℝ x₀ x_end`. -/
  iUnion_intFacets_minus :
    (⋃ b ∈ mortarIntFacets Ω_minus mesh_minus (segment ℝ x₀ x_end),
      FiniteElement.simplexFace b.1 b.2) = segment ℝ x₀ x_end
  /-- Interface facets of `mesh_plus` cover `segment ℝ x₀ x_end`. -/
  iUnion_intFacets_plus :
    (⋃ b ∈ mortarIntFacets Ω_plus mesh_plus (segment ℝ x₀ x_end),
      FiniteElement.simplexFace b.1 b.2) = segment ℝ x₀ x_end
  /-- Staggered interior-node vertex/midpoint alternation: each `x_i` (`1 ≤ i ≤ N`) is a mesh
  vertex on one side of `Γ` and the midpoint of a length-`h` interface edge on the other side. -/
  staggered_nodes :
    ∀ i : Fin N,
      ((∃ T ∈ mesh_minus, ∃ k : Fin 3,
          T.points k =
            x₀ + (((i.succ : ℕ) : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) • (x_end - x₀)) ∧
        (∃ b ∈ mortarIntFacets Ω_plus mesh_plus (segment ℝ x₀ x_end),
          FiniteElement.simplexFace b.1 b.2 =
            segment ℝ
              (x₀ + (((i.castSucc : ℕ) : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) • (x_end - x₀))
              (x₀ + (((i.succ.succ : ℕ) : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) •
                (x_end - x₀)))) ∨
      ((∃ T ∈ mesh_plus, ∃ k : Fin 3,
          T.points k =
            x₀ + (((i.succ : ℕ) : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) • (x_end - x₀)) ∧
        (∃ b ∈ mortarIntFacets Ω_minus mesh_minus (segment ℝ x₀ x_end),
          FiniteElement.simplexFace b.1 b.2 =
            segment ℝ
              (x₀ + (((i.castSucc : ℕ) : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) • (x_end - x₀))
              (x₀ + (((i.succ.succ : ℕ) : ℝ) * (h / 2) * (dist x₀ x_end)⁻¹) •
                (x_end - x₀))))

namespace MortarInterfaceMesh

variable (M : MortarInterfaceMesh)

/-- Interface length `L = dist x₀ x_end`. -/
def L : ℝ := dist M.x₀ M.x_end

theorem L_def : M.L = dist M.x₀ M.x_end := rfl

/-- Bundled `TopologicalSpace.Opens` domain `⟨M.Ω, M.isOpen⟩`. -/
def openDomain : TopologicalSpace.Opens Euc[2] := ⟨M.Ω, M.isOpen⟩

@[simp, grind =] theorem coe_openDomain : (M.openDomain : Set Euc[2]) = M.Ω := rfl

/-- Straight interface segment `Γ = segment ℝ x₀ x_end`. -/
def gamma : Set Euc[2] := segment ℝ M.x₀ M.x_end

theorem gamma_def : M.gamma = segment ℝ M.x₀ M.x_end := rfl

/-- Unit tangent vector `t_Γ = L⁻¹ • (x_end - x₀)` pointing from `x₀` to `x_end`. -/
def t_Γ : Euc[2] := M.L⁻¹ • (M.x_end - M.x₀)

theorem t_Γ_def : M.t_Γ = M.L⁻¹ • (M.x_end - M.x₀) := rfl

/-- `t_Γ` is a unit vector (`‖t_Γ‖ = 1`). -/
theorem norm_t_Γ : ‖M.t_Γ‖ = 1 := by
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  have hdist : ‖M.x_end - M.x₀‖ = M.L := by rw [← dist_eq_norm, dist_comm, ← M.L_def]
  rw [t_Γ_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), hdist,
    inv_mul_cancel₀ hL.ne']

/-- `n_Γ` and `t_Γ` are orthogonal (`⟪n_Γ, t_Γ⟫ = 0`). -/
theorem inner_n_Γ_t_Γ : ⟪M.n_Γ, M.t_Γ⟫ = 0 := by
  rw [t_Γ_def, real_inner_smul_right, M.inner_n_Γ_sub, mul_zero]

/-- Exterior Dirichlet facets of `mesh_minus`. -/
def extFacetsMinus : Finset (MeshSimplex[2] × Fin 3) :=
  mortarExtFacets M.Ω_minus M.mesh_minus M.gamma

/-- Interface facets of `mesh_minus`. -/
def intFacetsMinus : Finset (MeshSimplex[2] × Fin 3) :=
  mortarIntFacets M.Ω_minus M.mesh_minus M.gamma

/-- Exterior Dirichlet facets of `mesh_plus`. -/
def extFacetsPlus : Finset (MeshSimplex[2] × Fin 3) :=
  mortarExtFacets M.Ω_plus M.mesh_plus M.gamma

/-- Interface facets of `mesh_plus`. -/
def intFacetsPlus : Finset (MeshSimplex[2] × Fin 3) :=
  mortarIntFacets M.Ω_plus M.mesh_plus M.gamma

/-- Interior interface node index `i + 1 : Fin (N + 2)` associated with `i : Fin N`. -/
def intNodeIdx (i : Fin M.N) : Fin (M.N + 2) := i.succ.castSucc

theorem intNodeIdx_def (i : Fin M.N) : M.intNodeIdx i = i.succ.castSucc := rfl

@[simp] theorem val_intNodeIdx (i : Fin M.N) : (M.intNodeIdx i : ℕ) = i.1 + 1 := rfl

/-- Arc-length coordinate `s_i = i * (h / 2)` for `i : Fin (N + 2)`. -/
def nodeParam (i : Fin (M.N + 2)) : ℝ := (i : ℝ) * (M.h / 2)

theorem nodeParam_def (i : Fin (M.N + 2)) : M.nodeParam i = (i : ℝ) * (M.h / 2) := rfl

@[simp] theorem nodeParam_zero : M.nodeParam 0 = 0 := by simp [nodeParam_def]

@[simp] theorem nodeParam_last : M.nodeParam (Fin.last (M.N + 1)) = M.L := by
  rw [nodeParam_def, Fin.val_last, M.L_def, M.L_eq]

/-- Interface partition node `x_i = x₀ + (i * (h / 2)) • t_Γ` for `i : Fin (N + 2)`. -/
def node (i : Fin (M.N + 2)) : Euc[2] := M.x₀ + M.nodeParam i • M.t_Γ

theorem node_def (i : Fin (M.N + 2)) : M.node i = M.x₀ + M.nodeParam i • M.t_Γ := rfl

@[simp] theorem node_zero : M.node 0 = M.x₀ := by simp [node_def]

@[simp] theorem node_last : M.node (Fin.last (M.N + 1)) = M.x_end := by
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  rw [node_def, nodeParam_last, t_Γ_def, smul_smul, mul_inv_cancel₀ hL.ne', one_smul,
    add_sub_cancel]

/-- Disjointness of `Ω⁻` and `Ω⁺`. -/
theorem disjoint_Ω_minus_Ω_plus : Disjoint M.Ω_minus M.Ω_plus :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    rw [M.Ω_minus_eq] at hx1; rw [M.Ω_plus_eq] at hx2; linarith [hx1.2, hx2.2]

theorem Ω_minus_subset : M.Ω_minus ⊆ M.Ω := fun _ hx ↦ (M.Ω_minus_eq ▸ hx).1

theorem Ω_plus_subset : M.Ω_plus ⊆ M.Ω := fun _ hx ↦ (M.Ω_plus_eq ▸ hx).1

/-- `Γ = segment ℝ x₀ x_end` is the isometric image of `[0, L]` under `s ↦ x₀ + s • t_Γ`. -/
theorem gamma_eq_image_Icc :
    M.gamma = (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) '' Set.Icc 0 M.L := by
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  rw [gamma_def, segment_eq_image']
  ext x; simp only [mem_image, mem_Icc]
  refine ⟨fun ⟨t, ht, hxt⟩ ↦ ⟨t * M.L, ⟨mul_nonneg ht.1 hL.le,
    (mul_le_iff_le_one_left hL).mpr ht.2⟩, ?_⟩,
    fun ⟨s, hs, hxs⟩ ↦ ⟨s * M.L⁻¹, ⟨mul_nonneg hs.1 (inv_nonneg.mpr hL.le),
      (mul_inv_le_iff₀ hL).mpr (by simpa using hs.2)⟩, ?_⟩⟩
  · rw [← hxt, t_Γ_def, smul_smul, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
  · rw [← hxs, t_Γ_def, smul_smul, mul_comm]

/-- Every node `M.node i` lies on `M.gamma`. -/
theorem node_mem_gamma (i : Fin (M.N + 2)) : M.node i ∈ M.gamma := by
  have hh2 : 0 ≤ M.h / 2 := (half_pos M.h_pos).le
  rw [gamma_eq_image_Icc]
  refine ⟨M.nodeParam i, ⟨mul_nonneg (Nat.cast_nonneg _) hh2, ?_⟩, rfl⟩
  rw [nodeParam_def, M.L_def, M.L_eq]
  have hi : (i : ℝ) ≤ ((M.N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.2
  exact mul_le_mul_of_nonneg_right hi hh2

/-- Every node `M.node i` lies in `closure M.Ω⁻` and `closure M.Ω⁺`. -/
theorem node_mem_closure_subdomains (i : Fin (M.N + 2)) :
    M.node i ∈ closure M.Ω_minus ∧ M.node i ∈ closure M.Ω_plus := by
  have hg := M.gamma_def ▸ M.node_mem_gamma i
  have h1 : M.node i ∈ ⋃ b ∈ M.intFacetsMinus, FiniteElement.simplexFace b.1 b.2 :=
    M.iUnion_intFacets_minus.symm ▸ hg
  have h2 : M.node i ∈ ⋃ b ∈ M.intFacetsPlus, FiniteElement.simplexFace b.1 b.2 :=
    M.iUnion_intFacets_plus.symm ▸ hg
  rcases mem_iUnion₂.mp h1 with ⟨b1, hb1, hx1⟩
  rcases mem_iUnion₂.mp h2 with ⟨b2, hb2, hx2⟩
  exact ⟨M.hmesh_minus.closedInterior_subset_closure
      ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb1).1).1)
      (FiniteElement.mem_simplexFace_iff.mp hx1).1,
    M.hmesh_plus.closedInterior_subset_closure
      ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb2).1).1)
      (FiniteElement.mem_simplexFace_iff.mp hx2).1⟩

/-- The interface segment `M.gamma` has 2D Lebesgue measure zero. -/
theorem volume_gamma_eq_zero : volume M.gamma = 0 := by
  have hsub : M.gamma ⊆ (fun x : Euc[2] ↦ x + (-M.x₀)) ⁻¹'
      ((ℝ ∙ M.n_Γ)ᗮ : Set Euc[2]) := fun x hx ↦ by
    rw [gamma_eq_image_Icc] at hx
    rcases hx with ⟨s, _, rfl⟩
    change (M.x₀ + s • M.t_Γ) + (-M.x₀) ∈ (ℝ ∙ M.n_Γ)ᗮ
    have hcancel : (M.x₀ + s • M.t_Γ) + (-M.x₀) = s • M.t_Γ := by abel
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hcancel,
      real_inner_smul_left, real_inner_comm M.n_Γ M.t_Γ, M.inner_n_Γ_t_Γ, mul_zero]
  have hproper : (ℝ ∙ M.n_Γ)ᗮ ≠ (⊤ : Submodule ℝ Euc[2]) := fun htop ↦ by
    have hmem : M.n_Γ ∈ (ℝ ∙ M.n_Γ)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq,
      M.norm_n_Γ] at hmem
    norm_num at hmem
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]
  exact Measure.addHaar_submodule volume (ℝ ∙ M.n_Γ)ᗮ hproper

/-- Domain integral decomposition `∫_Ω g = ∫_{Ω⁻} g + ∫_{Ω⁺} g`. -/
theorem setIntegral_Ω_eq_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Euc[2] → F} (hg : IntegrableOn g M.Ω volume) :
    ∫ x in M.Ω, g x = (∫ x in M.Ω_minus, g x) + ∫ x in M.Ω_plus, g x := by
  have hae : (M.Ω \ M.gamma : Set Euc[2]) =ᵐ[volume] M.Ω :=
    MeasureTheory.sdiff_ae_eq_self.mpr
      (measure_mono_null Set.inter_subset_right M.volume_gamma_eq_zero)
  rw [← setIntegral_congr_set hae, M.gamma_def, M.diff_segment_eq]
  exact setIntegral_union M.disjoint_Ω_minus_Ω_plus M.hmesh_plus.isOpen.measurableSet
    (hg.mono_set M.Ω_minus_subset) (hg.mono_set M.Ω_plus_subset)

/-- Every interior interface point `x₀ + s • t_Γ` (`0 < s < L`) has positive-side normal rays in
`Ω⁺` and negative-side normal rays in `Ω⁻`. -/
theorem eventually_mem_subdomains_nhdsWithin {s : ℝ} (hs0 : 0 < s) (hsL : s < M.L) :
    {t : ℝ | (M.x₀ + s • M.t_Γ) + t • M.n_Γ ∈ M.Ω_plus} ∈ 𝓝[>] (0 : ℝ) ∧
    {t : ℝ | (M.x₀ + s • M.t_Γ) + t • M.n_Γ ∈ M.Ω_minus} ∈ 𝓝[<] (0 : ℝ) := by
  have hL : 0 < M.L := M.L_def ▸ M.L_pos
  set x := M.x₀ + s • M.t_Γ
  have hx_open : x ∈ openSegment ℝ M.x₀ M.x_end := by
    rw [openSegment_eq_image']
    refine ⟨s * M.L⁻¹, ⟨mul_pos hs0 (inv_pos.mpr hL),
      (mul_inv_lt_iff₀ hL).mpr (by simpa using hsL)⟩, ?_⟩
    dsimp only [x]; rw [t_Γ_def, smul_smul, mul_comm]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp M.isOpen x (M.openSegment_subset hx_open)
  have hinner_x : ⟪x - M.x₀, M.n_Γ⟫ = 0 := by
    dsimp only [x]
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm M.n_Γ M.t_Γ,
      M.inner_n_Γ_t_Γ, mul_zero]
  have hinner_shift (t : ℝ) : ⟪(x + t • M.n_Γ) - M.x₀, M.n_Γ⟫ = t := by
    rw [add_sub_right_comm, inner_add_left, hinner_x, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, M.norm_n_Γ, one_pow, mul_one]
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ht
    have hxΩ : x + t • M.n_Γ ∈ M.Ω := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, M.norm_n_Γ, mul_one,
        Real.norm_of_nonneg ht.1.le]
      exact ht.2
    rw [M.Ω_plus_eq]; exact ⟨hxΩ, by rw [hinner_shift]; exact ht.1⟩
  · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hr_pos)] with t ht
    have hxΩ : x + t • M.n_Γ ∈ M.Ω := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, M.norm_n_Γ, mul_one,
        Real.norm_of_nonpos ht.2.le]
      linarith [ht.1]
    rw [M.Ω_minus_eq]; exact ⟨hxΩ, by rw [hinner_shift]; exact ht.2⟩

/-- Every sub-segment `[node k.castSucc, node k.succ]` (`k : Fin (N + 1)`) lies inside the
closed interior of a cell of `mesh_minus` and of `mesh_plus`. -/
theorem subsegment_subset_closedInterior_cells (k : Fin (M.N + 1)) :
    (∃ T ∈ M.mesh_minus,
      segment ℝ (M.node k.castSucc) (M.node k.succ) ⊆ T.closedInterior) ∧
    (∃ T ∈ M.mesh_plus,
      segment ℝ (M.node k.castSucc) (M.node k.succ) ⊆ T.closedInterior) := by
  have hh2 : 0 ≤ M.h / 2 := (half_pos M.h_pos).le
  have hmid_mem : M.x₀ + (((k : ℝ) + 1 / 2) * (M.h / 2)) • M.t_Γ ∈ M.gamma := by
    rw [M.gamma_eq_image_Icc]
    refine ⟨((k : ℝ) + 1 / 2) * (M.h / 2), ⟨mul_nonneg (by positivity) hh2, ?_⟩, rfl⟩
    rw [M.L_def, M.L_eq]
    have hk : (k : ℝ) + 1 / 2 ≤ ((M.N + 1 : ℕ) : ℝ) := by
      have hk_lt : (k : ℝ) + 1 ≤ ((M.N + 1 : ℕ) : ℝ) := by exact_mod_cast k.2
      linarith
    exact mul_le_mul_of_nonneg_right hk hh2
  have hnode_seg {a c m : Fin (M.N + 2)} (hac : a < c) (ham : a.1 ≤ m.1) (hmc : m.1 ≤ c.1) :
      M.node m ∈ segment ℝ (M.node a) (M.node c) := by
    rw [segment_eq_image]
    have hac_pos : (0 : ℝ) < (c : ℝ) - (a : ℝ) := by
      have : (a : ℝ) < (c : ℝ) := by exact_mod_cast hac
      linarith
    have ham_r : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
    have hmc_r : (m : ℝ) ≤ (c : ℝ) := by exact_mod_cast hmc
    refine ⟨((m : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)),
      ⟨div_nonneg (by linarith) hac_pos.le, (div_le_one hac_pos).mpr (by linarith)⟩, ?_⟩
    dsimp only
    rw [M.node_def, M.node_def, M.node_def, M.nodeParam_def, M.nodeParam_def, M.nodeParam_def]
    have hsc : ((1 - ((m : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) * ((a : ℝ) * (M.h / 2)) +
        (((m : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) * ((c : ℝ) * (M.h / 2))) =
        (m : ℝ) * (M.h / 2) := by
      field_simp [hac_pos.ne']; ring
    calc (1 - ((m : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) •
            (M.x₀ + ((a : ℝ) * (M.h / 2)) • M.t_Γ) +
          (((m : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) •
            (M.x₀ + ((c : ℝ) * (M.h / 2)) • M.t_Γ)
        = M.x₀ + ((1 - ((m : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) * ((a : ℝ) * (M.h / 2)) +
            (((m : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) * ((c : ℝ) * (M.h / 2))) • M.t_Γ := by
          module
      _ = M.x₀ + ((m : ℝ) * (M.h / 2)) • M.t_Γ := by rw [hsc]
  have hhelper : ∀ {U : Set Euc[2]} {mesh : Finset MeshSimplex[2]},
      (⋃ b ∈ mortarIntFacets U mesh M.gamma, FiniteElement.simplexFace b.1 b.2) = M.gamma →
      (∀ b ∈ mortarIntFacets U mesh M.gamma,
        ∃ a c : Fin (M.N + 2), a < c ∧ c.1 ≤ a.1 + 2 ∧
          FiniteElement.simplexFace b.1 b.2 = segment ℝ (M.node a) (M.node c)) →
      ∃ T ∈ mesh, segment ℝ (M.node k.castSucc) (M.node k.succ) ⊆ T.closedInterior := by
    intro U mesh hcov hedges
    rcases mem_iUnion₂.mp (hcov.symm ▸ hmid_mem) with ⟨b, hb, hx_face⟩
    rcases hedges b hb with ⟨a, c, hac, _, hface⟩
    rw [hface, segment_eq_image] at hx_face
    rcases hx_face with ⟨θ, hθ, hθ_eq⟩
    dsimp only at hθ_eq
    have hlin : (1 - θ) * M.nodeParam a + θ * M.nodeParam c =
        ((k : ℝ) + 1 / 2) * (M.h / 2) := by
      have hin := congrArg (fun v ↦ ⟪v - M.x₀, M.t_Γ⟫) hθ_eq
      have heval (s : ℝ) : ⟪(M.x₀ + s • M.t_Γ) - M.x₀, M.t_Γ⟫ = s := by
        rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, M.norm_t_Γ,
          one_pow, mul_one]
      have hcomb : ((1 - θ) • M.node a + θ • M.node c) - M.x₀ =
          ((1 - θ) * M.nodeParam a + θ * M.nodeParam c) • M.t_Γ := by
        rw [M.node_def, M.node_def]; module
      rw [hcomb, heval, real_inner_smul_left, real_inner_self_eq_norm_sq, M.norm_t_Γ, one_pow,
        mul_one] at hin
      exact hin
    have hbounds : (a : ℝ) ≤ (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 ≤ (c : ℝ) := by
      rw [M.nodeParam_def, M.nodeParam_def] at hlin
      have hdiv : (1 - θ) * (a : ℝ) + θ * (c : ℝ) = (k : ℝ) + 1 / 2 :=
        mul_right_cancel₀ (half_pos M.h_pos).ne' (by linarith)
      have hac_real : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac.le
      constructor <;> nlinarith [hθ.1, hθ.2]
    have hak : a.1 ≤ k.1 := by
      by_contra hlt; push Not at hlt
      have : (k.1 + 1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hlt
      linarith [hbounds.1]
    have hkc : k.1 + 1 ≤ c.1 := by
      by_contra hlt; push Not at hlt
      have : (c : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      linarith [hbounds.2]
    refine ⟨b.1,
      (FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1, ?_⟩
    have hface_sub : segment ℝ (M.node a) (M.node c) ⊆ b.1.closedInterior := by
      rw [← hface]; exact inter_subset_left
    have hconv : Convex ℝ b.1.closedInterior := by
      rw [← b.1.convexHull_eq_closedInterior]; exact convex_convexHull ℝ _
    exact hconv.segment_subset
      (hface_sub (hnode_seg hac (by simpa using hak) (by simpa using Nat.le_of_succ_le hkc)))
      (hface_sub (hnode_seg hac (by simpa using Nat.le_succ_of_le hak) (by simpa using hkc)))
  refine ⟨hhelper (M.gamma_def ▸ M.iUnion_intFacets_minus) (fun b hb ↦ ?_),
    hhelper (M.gamma_def ▸ M.iUnion_intFacets_plus) (fun b hb ↦ ?_)⟩
  · simpa only [gamma_def, node_def, nodeParam_def, t_Γ_def, L_def, smul_smul, mul_assoc] using
      M.intFacets_minus_edges b hb
  · simpa only [gamma_def, node_def, nodeParam_def, t_Γ_def, L_def, smul_smul, mul_assoc] using
      M.intFacets_plus_edges b hb

end MortarInterfaceMesh

/-- Broken `P^1` finite element space `V_h^Γ`: globally continuous `P^1` on `Ω⁻` and on `Ω⁺`,
vanishing on `∂Ω \ Γ`, and allowed to jump across `Γ`. -/
structure BrokenMortarP1Space (M : MortarInterfaceMesh) where
  /-- Negative-side conforming `P^1` component vanishing on exterior Dirichlet facets of `Ω⁻`. -/
  minus : FiniteElement.zeroOnFacetsScalarSubmodule M.hmesh_minus.toConformingMesh 1
    M.extFacetsMinus
  /-- Positive-side conforming `P^1` component vanishing on exterior Dirichlet facets of `Ω⁺`. -/
  plus : FiniteElement.zeroOnFacetsScalarSubmodule M.hmesh_plus.toConformingMesh 1
    M.extFacetsPlus

namespace BrokenMortarP1Space

variable {M : MortarInterfaceMesh}

@[ext] theorem ext {u v : BrokenMortarP1Space M} (h1 : u.minus = v.minus) (h2 : u.plus = v.plus) :
    u = v := by
  cases u; cases v; simp only [mk.injEq]; exact ⟨h1, h2⟩

instance instZero : Zero (BrokenMortarP1Space M) where zero := ⟨0, 0⟩
instance instAdd : Add (BrokenMortarP1Space M) where add u v := ⟨u.minus + v.minus, u.plus + v.plus⟩
instance instNeg : Neg (BrokenMortarP1Space M) where neg u := ⟨-u.minus, -u.plus⟩
instance instSub : Sub (BrokenMortarP1Space M) where sub u v := ⟨u.minus - v.minus, u.plus - v.plus⟩
instance instSMul : SMul ℝ (BrokenMortarP1Space M) where smul c u := ⟨c • u.minus, c • u.plus⟩

@[simp] theorem minus_zero : (0 : BrokenMortarP1Space M).minus = 0 := rfl
@[simp] theorem plus_zero : (0 : BrokenMortarP1Space M).plus = 0 := rfl
@[simp] theorem minus_add (u v : BrokenMortarP1Space M) : (u + v).minus = u.minus + v.minus := rfl
@[simp] theorem plus_add (u v : BrokenMortarP1Space M) : (u + v).plus = u.plus + v.plus := rfl
@[simp] theorem minus_neg (u : BrokenMortarP1Space M) : (-u).minus = -u.minus := rfl
@[simp] theorem plus_neg (u : BrokenMortarP1Space M) : (-u).plus = -u.plus := rfl
@[simp] theorem minus_sub (u v : BrokenMortarP1Space M) : (u - v).minus = u.minus - v.minus := rfl
@[simp] theorem plus_sub (u v : BrokenMortarP1Space M) : (u - v).plus = u.plus - v.plus := rfl
@[simp] theorem minus_smul (c : ℝ) (u : BrokenMortarP1Space M) : (c • u).minus = c • u.minus := rfl
@[simp] theorem plus_smul (c : ℝ) (u : BrokenMortarP1Space M) : (c • u).plus = c • u.plus := rfl

instance instAddCommGroup : AddCommGroup (BrokenMortarP1Space M) where
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)

instance instModule : Module ℝ (BrokenMortarP1Space M) where
  one_smul _ := ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)

/-- Linear equivalence `BrokenMortarP1Space M ≃ₗ[ℝ] V_h^- × V_h^+`. -/
def prodEquiv (M : MortarInterfaceMesh) :
    BrokenMortarP1Space M ≃ₗ[ℝ]
      FiniteElement.zeroOnFacetsScalarSubmodule M.hmesh_minus.toConformingMesh 1
        M.extFacetsMinus ×
      FiniteElement.zeroOnFacetsScalarSubmodule M.hmesh_plus.toConformingMesh 1
        M.extFacetsPlus where
  toFun u := (u.minus, u.plus)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (BrokenMortarP1Space M) :=
  (prodEquiv M).symm.finiteDimensional

/-- Pointwise evaluation of `v_h ∈ V_h^Γ` on `Ω \ Γ` (`v_h^-` on `Ω⁻`, `v_h^+` on `Ω⁺`, `0`
elsewhere). -/
def eval (v_h : BrokenMortarP1Space M) (x : Euc[2]) : ℝ :=
  let _ : Decidable (x ∈ M.Ω_minus) := Classical.dec _
  let _ : Decidable (x ∈ M.Ω_plus) := Classical.dec _
  if x ∈ M.Ω_minus then v_h.minus.1 x
  else if x ∈ M.Ω_plus then v_h.plus.1 x
  else 0

theorem eval_of_mem_Ω_minus (v_h : BrokenMortarP1Space M) {x : Euc[2]} (hx : x ∈ M.Ω_minus) :
    v_h.eval x = v_h.minus.1 x := by
  simp [eval, hx]

theorem eval_of_mem_Ω_plus (v_h : BrokenMortarP1Space M) {x : Euc[2]} (hx : x ∈ M.Ω_plus) :
    v_h.eval x = v_h.plus.1 x := by
  have hnot : x ∉ M.Ω_minus := Set.disjoint_right.mp M.disjoint_Ω_minus_Ω_plus hx
  simp [eval, hnot, hx]

/-- Negative-side trace `v_h^-(x₀ + s t_Γ)` parameterized by arc length `s ∈ [0, L]`. -/
def traceMinus (v_h : BrokenMortarP1Space M) (s : ℝ) : ℝ :=
  v_h.minus.1 (M.x₀ + s • M.t_Γ)

theorem traceMinus_def (v_h : BrokenMortarP1Space M) (s : ℝ) :
    v_h.traceMinus s = v_h.minus.1 (M.x₀ + s • M.t_Γ) := rfl

/-- Positive-side trace `v_h^+(x₀ + s t_Γ)` parameterized by arc length `s ∈ [0, L]`. -/
def tracePlus (v_h : BrokenMortarP1Space M) (s : ℝ) : ℝ :=
  v_h.plus.1 (M.x₀ + s • M.t_Γ)

theorem tracePlus_def (v_h : BrokenMortarP1Space M) (s : ℝ) :
    v_h.tracePlus s = v_h.plus.1 (M.x₀ + s • M.t_Γ) := rfl

/-- Parameterized interface jump `[v_h](x₀ + s t_Γ) = v_h^-(x₀ + s t_Γ) - v_h^+(x₀ + s t_Γ)`. -/
def jumpParam (v_h : BrokenMortarP1Space M) (s : ℝ) : ℝ :=
  v_h.traceMinus s - v_h.tracePlus s

theorem jumpParam_def (v_h : BrokenMortarP1Space M) (s : ℝ) :
    v_h.jumpParam s = v_h.traceMinus s - v_h.tracePlus s := rfl

@[simp] theorem jumpParam_zero_left (s : ℝ) : (0 : BrokenMortarP1Space M).jumpParam s = 0 := by
  simp [jumpParam_def, traceMinus, tracePlus, FiniteElement.ConformingFE.coe_zero]

@[simp] theorem jumpParam_add (u v : BrokenMortarP1Space M) (s : ℝ) :
    (u + v).jumpParam s = u.jumpParam s + v.jumpParam s := by
  simp only [jumpParam_def, traceMinus, tracePlus, minus_add, plus_add, Submodule.coe_add,
    FiniteElement.ConformingFE.coe_add, Pi.add_apply]
  ring

@[simp] theorem jumpParam_sub (u v : BrokenMortarP1Space M) (s : ℝ) :
    (u - v).jumpParam s = u.jumpParam s - v.jumpParam s := by
  simp only [jumpParam_def, traceMinus, tracePlus, minus_sub, plus_sub, Submodule.coe_sub,
    FiniteElement.ConformingFE.coe_sub, Pi.sub_apply]
  ring

@[simp] theorem jumpParam_smul (c : ℝ) (u : BrokenMortarP1Space M) (s : ℝ) :
    (c • u).jumpParam s = c * u.jumpParam s := by
  simp only [jumpParam_def, traceMinus, tracePlus, minus_smul, plus_smul, SetLike.val_smul,
    FiniteElement.ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Nodal jump `[v_h]_{x_i} = v_h^-(x_i) - v_h^+(x_i)` at interface node `x_i`. -/
def jumpAtNode (v_h : BrokenMortarP1Space M) (i : Fin (M.N + 2)) : ℝ :=
  v_h.minus.1 (M.node i) - v_h.plus.1 (M.node i)

theorem jumpAtNode_def (v_h : BrokenMortarP1Space M) (i : Fin (M.N + 2)) :
    v_h.jumpAtNode i = v_h.minus.1 (M.node i) - v_h.plus.1 (M.node i) := rfl

theorem jumpAtNode_eq_jumpParam (v_h : BrokenMortarP1Space M) (i : Fin (M.N + 2)) :
    v_h.jumpAtNode i = v_h.jumpParam (M.nodeParam i) := rfl

@[simp] theorem jumpAtNode_zero_left (i : Fin (M.N + 2)) :
    (0 : BrokenMortarP1Space M).jumpAtNode i = 0 := by
  rw [jumpAtNode_eq_jumpParam, jumpParam_zero_left]

@[simp] theorem jumpAtNode_add (u v : BrokenMortarP1Space M) (i : Fin (M.N + 2)) :
    (u + v).jumpAtNode i = u.jumpAtNode i + v.jumpAtNode i := by
  simp only [jumpAtNode_eq_jumpParam, jumpParam_add]

@[simp] theorem jumpAtNode_sub (u v : BrokenMortarP1Space M) (i : Fin (M.N + 2)) :
    (u - v).jumpAtNode i = u.jumpAtNode i - v.jumpAtNode i := by
  simp only [jumpAtNode_eq_jumpParam, jumpParam_sub]

@[simp] theorem jumpAtNode_smul (c : ℝ) (u : BrokenMortarP1Space M) (i : Fin (M.N + 2)) :
    (c • u).jumpAtNode i = c * u.jumpAtNode i := by
  simp only [jumpAtNode_eq_jumpParam, jumpParam_smul]

/-- Vanishing of `v_h^-` and `v_h^+` at the left endpoint `x₀`. -/
theorem apply_node_zero (v_h : BrokenMortarP1Space M) :
    v_h.minus.1 (M.node 0) = 0 ∧ v_h.plus.1 (M.node 0) = 0 := by
  rw [M.node_zero]
  rcases M.x₀_mem_extFacets_minus with ⟨b1, hb1, hx1⟩
  rcases M.x₀_mem_extFacets_plus with ⟨b2, hb2, hx2⟩
  exact ⟨v_h.minus.2 b1 hb1 M.x₀ hx1, v_h.plus.2 b2 hb2 M.x₀ hx2⟩

/-- Vanishing of `v_h^-` and `v_h^+` at the right endpoint `x_{N+1}`. -/
theorem apply_node_last (v_h : BrokenMortarP1Space M) :
    v_h.minus.1 (M.node (Fin.last (M.N + 1))) = 0 ∧
    v_h.plus.1 (M.node (Fin.last (M.N + 1))) = 0 := by
  rw [M.node_last]
  rcases M.x_end_mem_extFacets_minus with ⟨b1, hb1, hx1⟩
  rcases M.x_end_mem_extFacets_plus with ⟨b2, hb2, hx2⟩
  exact ⟨v_h.minus.2 b1 hb1 M.x_end hx1, v_h.plus.2 b2 hb2 M.x_end hx2⟩

/-- Endpoint jumps vanish: `[v_h]_{x_0} = 0` and `[v_h]_{x_{N+1}} = 0`. -/
@[simp] theorem jumpAtNode_zero (v_h : BrokenMortarP1Space M) : v_h.jumpAtNode 0 = 0 := by
  rw [jumpAtNode_def, (apply_node_zero v_h).1, (apply_node_zero v_h).2, sub_self]

@[simp] theorem jumpAtNode_last (v_h : BrokenMortarP1Space M) :
    v_h.jumpAtNode (Fin.last (M.N + 1)) = 0 := by
  rw [jumpAtNode_def, (apply_node_last v_h).1, (apply_node_last v_h).2, sub_self]

/-- At every interior point `s ∈ (0, L)`, `interfaceJumpFun n_Γ v_h.eval (x₀ + s t_Γ)` equals
`v_h.jumpParam s`. -/
theorem interfaceJumpFun_eval_eq_jumpParam (v_h : BrokenMortarP1Space M) {s : ℝ}
    (hs0 : 0 < s) (hsL : s < M.L) :
    interfaceJumpFun M.n_Γ v_h.eval (M.x₀ + s • M.t_Γ) = v_h.jumpParam s := by
  have hx_seg : M.x₀ + s • M.t_Γ ∈ segment ℝ M.x₀ M.x_end := by
    rw [← M.gamma_def, M.gamma_eq_image_Icc]; exact ⟨s, ⟨hs0.le, hsL.le⟩, rfl⟩
  have h1 : M.x₀ + s • M.t_Γ ∈ closure M.Ω_minus := by
    rcases mem_iUnion₂.mp (M.iUnion_intFacets_minus.symm ▸ hx_seg) with ⟨b, hb, hx⟩
    exact M.hmesh_minus.closedInterior_subset_closure
      ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1)
      (FiniteElement.mem_simplexFace_iff.mp hx).1
  have h2 : M.x₀ + s • M.t_Γ ∈ closure M.Ω_plus := by
    rcases mem_iUnion₂.mp (M.iUnion_intFacets_plus.symm ▸ hx_seg) with ⟨b, hb, hx⟩
    exact M.hmesh_plus.closedInterior_subset_closure
      ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1)
      (FiniteElement.mem_simplexFace_iff.mp hx).1
  obtain ⟨hplus, hminus⟩ := M.eventually_mem_subdomains_nhdsWithin hs0 hsL
  exact (interfaceJumpFun_eq_sub_of_piecewise_continuousOn h1 h2
    v_h.minus.1.continuousOn_closure v_h.plus.1.continuousOn_closure
    (fun _ hx ↦ v_h.eval_of_mem_Ω_minus hx) (fun _ hx ↦ v_h.eval_of_mem_Ω_plus hx)
    hminus hplus).2.2

/-- Continuity of `v_h.jumpParam` on `[0, L]`. -/
theorem continuousOn_jumpParam (v_h : BrokenMortarP1Space M) :
    ContinuousOn v_h.jumpParam (Set.Icc 0 M.L) := by
  have hpath : Continuous (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) := by fun_prop
  have hm : Set.MapsTo (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) (Set.Icc 0 M.L) (closure M.Ω_minus) := by
    intro s hs
    have hx : M.x₀ + s • M.t_Γ ∈ segment ℝ M.x₀ M.x_end := by
      rw [← M.gamma_def, M.gamma_eq_image_Icc]; exact ⟨s, hs, rfl⟩
    rcases mem_iUnion₂.mp (M.iUnion_intFacets_minus.symm ▸ hx) with ⟨b, hb, hxb⟩
    exact M.hmesh_minus.closedInterior_subset_closure
      ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1)
      (FiniteElement.mem_simplexFace_iff.mp hxb).1
  have hp : Set.MapsTo (fun s : ℝ ↦ M.x₀ + s • M.t_Γ) (Set.Icc 0 M.L) (closure M.Ω_plus) := by
    intro s hs
    have hx : M.x₀ + s • M.t_Γ ∈ segment ℝ M.x₀ M.x_end := by
      rw [← M.gamma_def, M.gamma_eq_image_Icc]; exact ⟨s, hs, rfl⟩
    rcases mem_iUnion₂.mp (M.iUnion_intFacets_plus.symm ▸ hx) with ⟨b, hb, hxb⟩
    exact M.hmesh_plus.closedInterior_subset_closure
      ((FiniteElement.mem_boundaryMeshFacets_iff.mp (mem_mortarIntFacets_iff.mp hb).1).1)
      (FiniteElement.mem_simplexFace_iff.mp hxb).1
  exact (v_h.minus.1.continuousOn_closure.comp hpath.continuousOn hm).sub
    (v_h.plus.1.continuousOn_closure.comp hpath.continuousOn hp)

end BrokenMortarP1Space

/-- Predicate stating that `g : ℝ → ℝ` is continuous on `[0, (N + 1) * δ]` and affine on each
subinterval `[k * δ, (k + 1) * δ]` (`k : Fin (N + 1)`). -/
def IsPiecewiseAffineOnPartition (N : ℕ) (δ : ℝ) (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Icc 0 (((N + 1 : ℕ) : ℝ) * δ)) ∧
  ∀ k : Fin (N + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
    g ((k : ℝ) * δ + t * δ) =
      (1 - t) * g ((k : ℝ) * δ) + t * g (((k : ℝ) + 1) * δ)

/-- Every degree-`≤ 1` polynomial function on `ℝ^2` is affine along every line combination
`(1 - t) • x + t • y`. -/
theorem polyFunSubmodule_one_lineMap (q : Module.polyFunSubmodule Euc[2] 1)
    (x y : Euc[2]) (t : ℝ) :
    (q : Euc[2] → ℝ) ((1 - t) • x + t • y) =
      (1 - t) * (q : Euc[2] → ℝ) x + t * (q : Euc[2] → ℝ) y := by
  obtain ⟨r, hr, hqr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp q.2
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  have hfun : (q : Euc[2] → ℝ) = fun z ↦ MvPolynomial.eval z.ofLp r := funext hqr
  rw [hfun]
  have heval_lin : ∀ z : Euc[2],
      MvPolynomial.eval z.ofLp r =
        MvPolynomial.eval 0 r +
          ∑ c : Fin 2, (MvPolynomial.eval (EuclideanSpace.single c 1).ofLp r -
            MvPolynomial.eval 0 r) * z.ofLp c := by
    intro z
    rw [r.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial]
    have hterm (m : Fin 2 →₀ ℕ) (hm : m ∈ r.support) :
        r.coeff m * (m.prod fun n e ↦ z.ofLp n ^ e) =
          r.coeff m * (m.prod fun n e ↦ (0 : Fin 2 → ℝ) n ^ e) +
            ∑ c : Fin 2, (r.coeff m * (m.prod fun n e ↦
              (EuclideanSpace.single c (1 : ℝ)).ofLp n ^ e) -
              r.coeff m * (m.prod fun n e ↦ (0 : Fin 2 → ℝ) n ^ e)) * z.ofLp c := by
      have hm_deg : m.sum (fun _ e ↦ e) ≤ 1 := (Finset.le_sup hm).trans hr
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hex : ∃ c : Fin 2, m = Finsupp.single c 1 := by
          obtain ⟨c, hc⟩ := Finsupp.ne_iff.mp hm0
          have hc_pos : 1 ≤ m c := Nat.pos_of_ne_zero hc
          have hsum_ge : m c ≤ m.sum (fun _ e ↦ e) :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hc)
          have hmc1 : m c = 1 := le_antisymm (hsum_ge.trans hm_deg) hc_pos
          refine ⟨c, Finsupp.ext fun j ↦ ?_⟩
          by_cases hj : j = c
          · subst hj; simp [hmc1]
          · rw [Finsupp.single_eq_of_ne hj]
            by_contra hmj
            have hmj_pos : 1 ≤ m j := Nat.pos_of_ne_zero hmj
            have hpair : m c + m j ≤ m.sum (fun _ e ↦ e) :=
              Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hc) (Finsupp.mem_support_iff.mpr hmj)
                (Ne.symm hj)
            omega
        rcases hex with ⟨c, rfl⟩
        simp only [Finsupp.prod_single_index, pow_zero, pow_one, Pi.zero_apply, mul_zero,
          sub_zero]
        rw [Fin.sum_univ_two]
        fin_cases c <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_sub_distrib]
  dsimp only
  rw [heval_lin ((1 - t) • x + t • y), heval_lin x, heval_lin y]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  ring

/-- Every `v_h : BrokenMortarP1Space M` has `v_h.jumpParam` continuous and piecewise affine on the
interface partition `s_k = k * (h / 2)`. -/
theorem BrokenMortarP1Space.isPiecewiseAffineOnPartition_jumpParam {M : MortarInterfaceMesh}
    (v_h : BrokenMortarP1Space M) :
    IsPiecewiseAffineOnPartition M.N (M.h / 2) v_h.jumpParam := by
  refine ⟨by rw [← M.L_eq, ← M.L_def]; exact v_h.continuousOn_jumpParam, fun k t ht ↦ ?_⟩
  rcases M.subsegment_subset_closedInterior_cells k with ⟨⟨T1, hT1, hsub1⟩, ⟨T2, hT2, hsub2⟩⟩
  let p1 := FiniteElement.localPolyRep hT1 v_h.minus.1.toSubmoduleLM
  let p2 := FiniteElement.localPolyRep hT2 v_h.plus.1.toSubmoduleLM
  have heq1 : Set.EqOn v_h.minus.1 (p1 : Euc[2] → ℝ) T1.closedInterior :=
    FiniteElement.eqOn_localPolyRep hT1 v_h.minus.1.toSubmoduleLM
  have heq2 : Set.EqOn v_h.plus.1 (p2 : Euc[2] → ℝ) T2.closedInterior :=
    FiniteElement.eqOn_localPolyRep hT2 v_h.plus.1.toSubmoduleLM
  have hcomb : M.x₀ + ((k : ℝ) * (M.h / 2) + t * (M.h / 2)) • M.t_Γ =
      (1 - t) • M.node k.castSucc + t • M.node k.succ := by
    rw [M.node_def, M.node_def, M.nodeParam_def, M.nodeParam_def, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    module
  have hpt_seg : M.x₀ + ((k : ℝ) * (M.h / 2) + t * (M.h / 2)) • M.t_Γ ∈
      segment ℝ (M.node k.castSucc) (M.node k.succ) := by
    rw [segment_eq_image]; exact ⟨t, ht, hcomb.symm⟩
  have hnode_cast : M.node k.castSucc = M.x₀ + ((k : ℝ) * (M.h / 2)) • M.t_Γ := by
    rw [M.node_def, M.nodeParam_def, Fin.val_castSucc]
  have hnode_succ : M.node k.succ = M.x₀ + (((k : ℝ) + 1) * (M.h / 2)) • M.t_Γ := by
    rw [M.node_def, M.nodeParam_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hm_mid : v_h.traceMinus ((k : ℝ) * (M.h / 2) + t * (M.h / 2)) =
      (1 - t) * v_h.traceMinus ((k : ℝ) * (M.h / 2)) +
        t * v_h.traceMinus (((k : ℝ) + 1) * (M.h / 2)) := by
    rw [traceMinus, heq1 (hsub1 hpt_seg), hcomb, polyFunSubmodule_one_lineMap p1,
      ← heq1 (hsub1 (left_mem_segment ℝ _ _)), ← heq1 (hsub1 (right_mem_segment ℝ _ _)),
      hnode_cast, hnode_succ]
    rfl
  have hp_mid : v_h.tracePlus ((k : ℝ) * (M.h / 2) + t * (M.h / 2)) =
      (1 - t) * v_h.tracePlus ((k : ℝ) * (M.h / 2)) +
        t * v_h.tracePlus (((k : ℝ) + 1) * (M.h / 2)) := by
    rw [tracePlus, heq2 (hsub2 hpt_seg), hcomb, polyFunSubmodule_one_lineMap p2,
      ← heq2 (hsub2 (left_mem_segment ℝ _ _)), ← heq2 (hsub2 (right_mem_segment ℝ _ _)),
      hnode_cast, hnode_succ]
    rfl
  rw [jumpParam_def, hm_mid, hp_mid]
  simp only [jumpParam_def]; ring

end MortarMeshAndBrokenP1

end Papers.arxiv_2411_17564

end
