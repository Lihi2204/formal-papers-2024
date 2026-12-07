/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan,
   Duong Thi Viet An, "Approximate optimality conditions and sensitivity analysis in nearly
   convex optimization", arXiv:2410.04710v1, https://arxiv.org/abs/2410.04710. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Topology

/-!
# Nearly Convex Sets, Functions, and Approximate Subdifferentials

This module formalizes the core definitions and elementary properties from Section 2 of
arXiv:2410.04710v1 (*Approximate optimality conditions and sensitivity analysis in nearly convex
optimization*): nearly convex subsets, extended-real functions, and set-valued mappings, together
with the $\varepsilon$-subdifferential $\partial_\varepsilon \varphi(\bar x)$, the
$\varepsilon$-normal set $N_\varepsilon(\bar x; \Omega)$, and the $\varepsilon$-coderivative
$D^*_\varepsilon F(\bar x, \bar y)(v)$.

## Main declarations

* `Papers.arxiv_2410_04710.IsNearlyConvex` — a subset `D` lying between a convex set `C` and its
  closure `closure C`.
* `Papers.arxiv_2410_04710.effDom`, `Papers.arxiv_2410_04710.epigraph`,
  `Papers.arxiv_2410_04710.IsNearlyConvexFn` — effective domain, real epigraph, and near
  convexity of extended-real functions `E → EReal`.
* `Papers.arxiv_2410_04710.setDom`, `Papers.arxiv_2410_04710.setGraph`,
  `Papers.arxiv_2410_04710.IsNearlyConvexSetMap` — effective domain, graph, and near convexity
  of set-valued mappings `E → Set F`.
* `Papers.arxiv_2410_04710.epsSubdifferential` — the $\varepsilon$-subdifferential
  $\partial_\varepsilon \varphi(\bar x)$, with closedness, convexity,
  $\partial \varphi(\bar x) = \bigcap_{\varepsilon > 0} \partial_\varepsilon \varphi(\bar x)$, and
  positive scalar homogeneity (`epsSubdifferential_smul_pos`).
* `Papers.arxiv_2410_04710.epsNormalSet`, `Papers.arxiv_2410_04710.epsCoderivative`, and
  `Papers.arxiv_2410_04710.epsSubdifferential_eq_epsCoderivative_epigraph` — the
  $\varepsilon$-normal set, $\varepsilon$-coderivative, and epigraphical coderivative identity.

## Source correspondence

Read against `main.tex` (`arXiv:2410.04710v1`, Section 2):

* Definition 2.1 (lines 117–125): `IsNearlyConvex`, `isNearlyConvex_of_convex`,
  `IsNearlyConvex.convex_of_real`, `IsNearlyConvex.prod`.
* Lines 128–137: `effDom`, `epigraph`, `IsNearlyConvexFn`, `setDom`, `setGraph`,
  `IsProperSetMap`, `IsNearlyConvexSetMap`.
* Definition 2.2 (lines 141–147): `epsSubdifferential`,
  `epsSubdifferential_zero_eq_subdifferential`.
* Definition 2.3 (lines 173–181): `epsNormalSet`,
  `epsNormalSet_eq_epsSubdifferential_erealIndicator`,
  `isNearlyConvexFn_erealIndicator_iff`, `epsNormalSet_zero_eq_normalCone`.
* Definition 2.4 & Proposition 2.1 (lines 183–219): `epsCoderivative`, `epigraphMap`,
  `epsSubdifferential_eq_epsCoderivative_epigraph`.
* Proposition 2.2 (closedness, convexity, and $\varepsilon \downarrow 0$ intersection parts,
  lines 249–290): `isClosed_epsSubdifferential`, `convex_epsSubdifferential`,
  `subdifferential_eq_iInter_epsSubdifferential`.
* Proposition 2.3 (lines 292–306): `epsSubdifferential_smul_pos`.
-/

public section

noncomputable section

open Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2410_04710

/-! ### Nearly convex sets -/

section NearlyConvexSet

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- A subset `D` of a real topological vector space is *nearly convex* if there exists a convex
set `C` such that `C ⊆ D` and `D ⊆ closure C`. -/
def IsNearlyConvex (D : Set E) : Prop :=
  ∃ C : Set E, Convex ℝ C ∧ C ⊆ D ∧ D ⊆ closure C

/-- Defining characterization of `IsNearlyConvex D`. -/
theorem isNearlyConvex_iff {D : Set E} :
    IsNearlyConvex D ↔ ∃ C : Set E, Convex ℝ C ∧ C ⊆ D ∧ D ⊆ closure C :=
  Iff.rfl

/-- Every convex set is nearly convex. -/
theorem isNearlyConvex_of_convex {D : Set E} (hD : Convex ℝ D) : IsNearlyConvex D :=
  ⟨D, hD, Subset.rfl, subset_closure⟩

/-- The empty set is nearly convex. -/
@[simp]
theorem isNearlyConvex_empty : IsNearlyConvex (∅ : Set E) :=
  isNearlyConvex_of_convex convex_empty

/-- The whole space is nearly convex. -/
@[simp]
theorem isNearlyConvex_univ : IsNearlyConvex (univ : Set E) :=
  isNearlyConvex_of_convex convex_univ

omit [AddCommGroup E] [Module ℝ E] in
/-- A set sandwiched between `C` and `closure C` has the same closure as `C`. -/
theorem closure_eq_of_subset_closure {D C : Set E} (hCD : C ⊆ D) (hDC : D ⊆ closure C) :
    closure D = closure C :=
  subset_antisymm (closure_minimal hDC isClosed_closure) (closure_mono hCD)

/-- The closure of a nearly convex set is convex. -/
theorem IsNearlyConvex.convex_closure {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] [IsTopologicalAddGroup E'] [ContinuousConstSMul ℝ E']
    {D : Set E'} (hD : IsNearlyConvex D) : Convex ℝ (closure D) := by
  obtain ⟨C, hC, hCD, hDC⟩ := hD
  rw [closure_eq_of_subset_closure hCD hDC]
  exact hC.closure

/-- Any nearly convex subset of `ℝ` is convex. -/
theorem IsNearlyConvex.convex_of_real {D : Set ℝ} (hD : IsNearlyConvex D) : Convex ℝ D := by
  obtain ⟨C, hC, hCD, hDC⟩ := hD
  refine OrdConnected.convex ⟨fun x hx y hy z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hxz
  · exact hx
  rcases eq_or_lt_of_le hz.2 with rfl | hzy
  · exact hy
  obtain ⟨x', hx'C, hxx'⟩ := Metric.mem_closure_iff.1 (hDC hx) ((z - x) / 2) (by linarith)
  obtain ⟨y', hy'C, hyy'⟩ := Metric.mem_closure_iff.1 (hDC hy) ((y - z) / 2) (by linarith)
  rw [Real.dist_eq, abs_lt] at hxx' hyy'
  have hzIcc : z ∈ Icc x' y' := ⟨by linarith, by linarith⟩
  exact hCD (hC.ordConnected.out hx'C hy'C hzIcc)

/-- The Cartesian product of two nearly convex sets is nearly convex. -/
theorem IsNearlyConvex.prod {D₁ : Set E} {D₂ : Set F}
    (h₁ : IsNearlyConvex D₁) (h₂ : IsNearlyConvex D₂) : IsNearlyConvex (D₁ ×ˢ D₂) := by
  obtain ⟨C₁, hC₁, hC₁D, hDC₁⟩ := h₁
  obtain ⟨C₂, hC₂, hC₂D, hDC₂⟩ := h₂
  refine ⟨C₁ ×ˢ C₂, hC₁.prod hC₂, prod_mono hC₁D hC₂D, ?_⟩
  rw [closure_prod_eq]
  exact prod_mono hDC₁ hDC₂

/-- The image of a nearly convex set under a continuous linear map is nearly convex. -/
theorem IsNearlyConvex.continuousLinear_image {D : Set E} (hD : IsNearlyConvex D)
    (L : E →L[ℝ] F) : IsNearlyConvex (L '' D) := by
  obtain ⟨C, hC, hCD, hDC⟩ := hD
  refine ⟨L '' C, hC.linear_image L.toLinearMap, image_mono hCD, ?_⟩
  exact (image_mono hDC).trans (image_closure_subset_closure_image L.continuous)

/-- Transport of near convexity between `E × F` and `WithLp 2 (E × F)`. -/
theorem isNearlyConvex_withLp_prod_iff {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {S : Set (E' × F')} :
    IsNearlyConvex (WithLp.toLp 2 '' S) ↔ IsNearlyConvex S := by
  let L : (E' × F') ≃ₗ[ℝ] WithLp 2 (E' × F') := (WithLp.linearEquiv 2 ℝ (E' × F')).symm
  refine ⟨fun ⟨C, hC, hCS, hSC⟩ ↦ ?_, fun ⟨C, hC, hCS, hSC⟩ ↦ ?_⟩
  · refine ⟨L.symm '' C, hC.linear_image L.symm.toLinearMap, ?_, ?_⟩
    · rintro x ⟨y, hyC, rfl⟩
      obtain ⟨z, hzS, hzy⟩ := hCS hyC
      have hzeq : z = L.symm y := by
        have : (WithLp.toLp 2 z : WithLp 2 (E' × F')) = WithLp.toLp 2 (L.symm y) := by
          simpa [L] using hzy
        exact WithLp.toLp_injective 2 this
      rwa [← hzeq]
    · intro x hxS
      have hxC : WithLp.toLp 2 x ∈ closure C := hSC (mem_image_of_mem _ hxS)
      have hcont : Continuous (WithLp.ofLp : WithLp 2 (E' × F') → E' × F') := by fun_prop
      have hmem : WithLp.ofLp (WithLp.toLp 2 x) ∈ WithLp.ofLp '' closure C :=
        mem_image_of_mem _ hxC
      have hcl := image_closure_subset_closure_image hcont hmem
      have hLsymm : (⇑L.symm : WithLp 2 (E' × F') → E' × F') = WithLp.ofLp := rfl
      rw [hLsymm]
      simpa using hcl
  · refine ⟨L '' C, hC.linear_image L.toLinearMap, image_mono hCS, ?_⟩
    have hL : (⇑L : E' × F' → WithLp 2 (E' × F')) = WithLp.toLp 2 := rfl
    have hcont : Continuous (WithLp.toLp 2 : E' × F' → WithLp 2 (E' × F')) := by fun_prop
    rw [hL]
    exact (image_mono hSC).trans (image_closure_subset_closure_image hcont)

end NearlyConvexSet

/-! ### Effective domain, epigraph, and nearly convex functions and set-valued mappings -/

section FunctionAndSetMap

variable {E F : Type*}

/-- The *effective domain* `{x | φ x ≠ ⊤}` of an extended-real function `φ : E → EReal`. -/
def effDom (φ : E → EReal) : Set E := {x | φ x ≠ ⊤}

/-- Defining membership in `effDom φ`. -/
@[simp]
theorem mem_effDom_iff {φ : E → EReal} {x : E} : x ∈ effDom φ ↔ φ x ≠ ⊤ := Iff.rfl

/-- `effDom φ` agrees with `{x | φ x < ⊤}`. -/
theorem effDom_eq_setOf_lt_top (φ : E → EReal) : effDom φ = {x | φ x < ⊤} := by
  ext x
  simp [lt_top_iff_ne_top]

/-- The *real epigraph* `{(x, α) ∈ E × ℝ | φ x ≤ α}` of `φ : E → EReal`. -/
def epigraph (φ : E → EReal) : Set (E × ℝ) := {p | φ p.1 ≤ (p.2 : EReal)}

/-- Defining membership in `epigraph φ`. -/
@[simp]
theorem mem_epigraph_iff {φ : E → EReal} {p : E × ℝ} :
    p ∈ epigraph φ ↔ φ p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- A function `φ : E → EReal` is *nearly convex* if its real epigraph is nearly convex. -/
def IsNearlyConvexFn [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (φ : E → EReal) : Prop :=
  IsNearlyConvex (epigraph φ)

/-- Defining characterization of `IsNearlyConvexFn φ`. -/
theorem isNearlyConvexFn_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {φ : E → EReal} :
    IsNearlyConvexFn φ ↔ IsNearlyConvex (epigraph φ) :=
  Iff.rfl

/-- A convex real epigraph makes `φ` nearly convex. -/
theorem isNearlyConvexFn_of_convex_epigraph [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {φ : E → EReal} (hφ : Convex ℝ (epigraph φ)) : IsNearlyConvexFn φ :=
  isNearlyConvex_of_convex hφ

/-- The *effective domain* `{x | (G x).Nonempty}` of a set-valued mapping `G : E → Set F`. -/
def setDom (G : E → Set F) : Set E := {x | (G x).Nonempty}

/-- Defining membership in `setDom G`. -/
@[simp]
theorem mem_setDom_iff {G : E → Set F} {x : E} : x ∈ setDom G ↔ (G x).Nonempty := Iff.rfl

/-- The *graph* `{(x, y) ∈ E × F | y ∈ G x}` of a set-valued mapping `G : E → Set F`. -/
def setGraph (G : E → Set F) : Set (E × F) := {p | p.2 ∈ G p.1}

/-- Defining membership in `setGraph G`. -/
@[simp]
theorem mem_setGraph_iff {G : E → Set F} {p : E × F} : p ∈ setGraph G ↔ p.2 ∈ G p.1 := Iff.rfl

/-- A set-valued mapping `G : E → Set F` is *proper* if its domain is nonempty. -/
def IsProperSetMap (G : E → Set F) : Prop := (setDom G).Nonempty

/-- Defining characterization of `IsProperSetMap G`. -/
theorem isProperSetMap_iff {G : E → Set F} : IsProperSetMap G ↔ (setDom G).Nonempty := by
  dsimp [IsProperSetMap]
  rfl

/-- A set-valued mapping `G : E → Set F` is *nearly convex* if its graph is nearly convex. -/
def IsNearlyConvexSetMap [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (G : E → Set F) : Prop :=
  IsNearlyConvex (setGraph G)

/-- Defining characterization of `IsNearlyConvexSetMap G`. -/
theorem isNearlyConvexSetMap_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {G : E → Set F} :
    IsNearlyConvexSetMap G ↔ IsNearlyConvex (setGraph G) :=
  Iff.rfl

/-- Pointwise Minkowski sum of two set-valued mappings `(F₁ + F₂)(x) = F₁(x) + F₂(x)`. -/
def setMapAdd [Add F] (F₁ F₂ : E → Set F) (x : E) : Set F := F₁ x + F₂ x

/-- Defining membership in `setMapAdd F₁ F₂ x`. -/
@[simp]
theorem mem_setMapAdd_iff [Add F] {F₁ F₂ : E → Set F} {x : E} {y : F} :
    y ∈ setMapAdd F₁ F₂ x ↔ ∃ y₁ ∈ F₁ x, ∃ y₂ ∈ F₂ x, y₁ + y₂ = y :=
  Set.mem_add

/-- Pointwise intersection of a family of set-valued mappings. -/
def setMapInter {ι : Type*} (Fᵢ : ι → E → Set F) (x : E) : Set F := ⋂ i, Fᵢ i x

/-- Pointwise evaluation of `setMapInter Fᵢ`. -/
theorem setMapInter_apply {ι : Type*} (Fᵢ : ι → E → Set F) (x : E) :
    setMapInter Fᵢ x = ⋂ i, Fᵢ i x := by
  dsimp [setMapInter]

/-- Defining membership in `setMapInter Fᵢ x`. -/
@[simp]
theorem mem_setMapInter_iff {ι : Type*} {Fᵢ : ι → E → Set F} {x : E} {y : F} :
    y ∈ setMapInter Fᵢ x ↔ ∀ i, y ∈ Fᵢ i x := by
  simp [setMapInter]

/-- The graph of a pointwise intersection of set-valued mappings is the intersection of their
graphs. -/
theorem setGraph_setMapInter {ι : Type*} (Fᵢ : ι → E → Set F) :
    setGraph (setMapInter Fᵢ) = ⋂ i, setGraph (Fᵢ i) := by
  ext p
  simp [setGraph, setMapInter]

end FunctionAndSetMap

/-! ### The $\varepsilon$-subdifferential, $\varepsilon$-normal set, and $\varepsilon$-coderivative
-/

section EpsSubdifferential

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **$\varepsilon$-subdifferential** $\partial_\varepsilon \varphi(\bar x)$ of
`φ : E → EReal` at `x₀`: the set of `ξ : E` such that `φ x₀` is finite and
`φ x₀ + (inner ℝ ξ (x - x₀) - ε) ≤ φ x` for all `x : E`. -/
def epsSubdifferential (φ : E → EReal) (ε : ℝ) (x₀ : E) : Set E :=
  {ξ | φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧ ∀ x : E, φ x₀ + ((inner ℝ ξ (x - x₀) - ε : ℝ) : EReal) ≤ φ x}

/-- Defining membership in `epsSubdifferential φ ε x₀`. -/
@[simp]
theorem mem_epsSubdifferential_iff {φ : E → EReal} {ε : ℝ} {x₀ ξ : E} :
    ξ ∈ epsSubdifferential φ ε x₀ ↔
      φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧ ∀ x : E, φ x₀ + ((inner ℝ ξ (x - x₀) - ε : ℝ) : EReal) ≤ φ x :=
  Iff.rfl

/-- Difference form of membership in `epsSubdifferential φ ε x₀` when `φ x₀` is finite. -/
theorem mem_epsSubdifferential_iff_sub_le {φ : E → EReal} {ε : ℝ} {x₀ : E}
    (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤) {ξ : E} :
    ξ ∈ epsSubdifferential φ ε x₀ ↔
      ∀ x : E, ((inner ℝ ξ (x - x₀) - ε : ℝ) : EReal) ≤ φ x - φ x₀ := by
  rw [mem_epsSubdifferential_iff]
  refine ⟨fun ⟨_, _, h⟩ x ↦ ?_, fun h ↦ ⟨hbot, htop, fun x ↦ ?_⟩⟩
  · have hx := h x
    rw [← EReal.coe_toReal htop hbot] at hx ⊢
    cases hφx : φ x with
    | bot =>
      rw [hφx, le_bot_iff, EReal.add_eq_bot_iff] at hx
      exact (hx.elim (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)).elim
    | coe r =>
      rw [hφx, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    | top => simp
  · have hx := h x
    rw [← EReal.coe_toReal htop hbot] at hx ⊢
    cases hφx : φ x with
    | bot =>
      rw [hφx, EReal.bot_sub, le_bot_iff] at hx
      exact (EReal.coe_ne_bot _ hx).elim
    | coe r =>
      rw [hφx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hx
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    | top => simp

/-- If `ξ ∈ epsSubdifferential φ ε x₀`, then `φ x ≠ ⊥` for every `x : E`. -/
theorem apply_ne_bot_of_mem_epsSubdifferential {φ : E → EReal} {ε : ℝ} {x₀ ξ : E}
    (h : ξ ∈ epsSubdifferential φ ε x₀) (x : E) : φ x ≠ ⊥ := by
  intro hx
  have h1 := h.2.2 x
  rw [hx, le_bot_iff, EReal.add_eq_bot_iff] at h1
  exact h1.elim h.1 (EReal.coe_ne_bot _)

/-- For `ε = 0`, `epsSubdifferential φ 0 x₀` coincides with
`TauCeti.subdifferential (innerₗ E) φ x₀`. -/
theorem epsSubdifferential_zero_eq_subdifferential (φ : E → EReal) (x₀ : E) :
    epsSubdifferential φ 0 x₀ = TauCeti.subdifferential (innerₗ E) φ x₀ := by
  ext ξ
  simp only [mem_epsSubdifferential_iff, sub_zero, TauCeti.mem_subdifferential_iff,
    innerₗ_apply_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [real_inner_comm]

/-- Monotonicity of `epsSubdifferential` with respect to `ε`. -/
theorem epsSubdifferential_mono {φ : E → EReal} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x₀ : E) :
    epsSubdifferential φ ε₁ x₀ ⊆ epsSubdifferential φ ε₂ x₀ := by
  rintro ξ ⟨hbot, htop, h⟩
  refine ⟨hbot, htop, fun x ↦ ?_⟩
  refine (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (sub_le_sub_left hε _))).trans (h x)

/-- For every `ε : ℝ`, `epsSubdifferential φ ε x₀` is closed. -/
theorem isClosed_epsSubdifferential (φ : E → EReal) (ε : ℝ) (x₀ : E) :
    IsClosed (epsSubdifferential φ ε x₀) := by
  by_cases hfin : φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤
  · have heq : epsSubdifferential φ ε x₀ =
        ⋂ x : E, {ξ | φ x₀ + ((inner ℝ ξ (x - x₀) - ε : ℝ) : EReal) ≤ φ x} := by
      ext ξ
      simp [hfin.1, hfin.2]
    rw [heq]
    refine isClosed_iInter fun x ↦ ?_
    cases hφx : φ x with
    | top => simp
    | bot =>
      have hemp : {ξ | φ x₀ + ((inner ℝ ξ (x - x₀) - ε : ℝ) : EReal) ≤ ⊥} = ∅ := by
        ext ξ
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, bot_lt_iff_ne_bot,
          ne_eq, EReal.add_eq_bot_iff, hfin.1, EReal.coe_ne_bot, or_self, not_false_eq_true]
      rw [hemp]
      exact isClosed_empty
    | coe r =>
      set r₀ := (φ x₀).toReal
      have hr₀ : (r₀ : EReal) = φ x₀ := EReal.coe_toReal hfin.2 hfin.1
      have hsub : {ξ | φ x₀ + ((inner ℝ ξ (x - x₀) - ε : ℝ) : EReal) ≤ (r : EReal)} =
          {ξ | r₀ + (inner ℝ ξ (x - x₀) - ε) ≤ r} := by
        ext ξ
        simp only [mem_ofPred_eq, ← hr₀, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [hsub]
      exact isClosed_le (by fun_prop) continuous_const
  · have hemp : epsSubdifferential φ ε x₀ = ∅ := by
      ext ξ
      simp only [mem_epsSubdifferential_iff, mem_empty_iff_false, iff_false]
      tauto
    rw [hemp]
    exact isClosed_empty

/-- For every `ε : ℝ`, `epsSubdifferential φ ε x₀` is convex. -/
theorem convex_epsSubdifferential (φ : E → EReal) (ε : ℝ) (x₀ : E) :
    Convex ℝ (epsSubdifferential φ ε x₀) := by
  rintro ξ₁ ⟨hbot, htop, h₁⟩ ξ₂ ⟨_, _, h₂⟩ a b ha hb hab
  refine ⟨hbot, htop, fun x ↦ ?_⟩
  have hinner : inner ℝ (a • ξ₁ + b • ξ₂) (x - x₀) - ε =
      a * (inner ℝ ξ₁ (x - x₀) - ε) + b * (inner ℝ ξ₂ (x - x₀) - ε) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    calc a * inner ℝ ξ₁ (x - x₀) + b * inner ℝ ξ₂ (x - x₀) - ε
        = a * inner ℝ ξ₁ (x - x₀) + b * inner ℝ ξ₂ (x - x₀) - (a + b) * ε := by rw [hab, one_mul]
      _ = a * (inner ℝ ξ₁ (x - x₀) - ε) + b * (inner ℝ ξ₂ (x - x₀) - ε) := by ring
  have h1x := h₁ x
  have h2x := h₂ x
  rcases eq_or_ne (φ x) ⊤ with hxt | hxt
  · simp [hxt]
  have hxb : φ x ≠ ⊥ := apply_ne_bot_of_mem_epsSubdifferential ⟨hbot, htop, h₁⟩ x
  set r₀ := (φ x₀).toReal
  set rx := (φ x).toReal
  have hr₀ : (r₀ : EReal) = φ x₀ := EReal.coe_toReal htop hbot
  have hrx : (rx : EReal) = φ x := EReal.coe_toReal hxt hxb
  rw [← hr₀, ← hrx, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1x h2x ⊢
  rw [hinner]
  have h1' : a * r₀ + a * (inner ℝ ξ₁ (x - x₀) - ε) ≤ a * rx := by nlinarith
  have h2' : b * r₀ + b * (inner ℝ ξ₂ (x - x₀) - ε) ≤ b * rx := by nlinarith
  have hsum : (a + b) * r₀ = r₀ := by rw [hab, one_mul]
  have hsumr : (a + b) * rx = rx := by rw [hab, one_mul]
  linarith

/-- The exact subdifferential equals the intersection of all $\varepsilon$-subdifferentials for
$\varepsilon > 0$. -/
theorem subdifferential_eq_iInter_epsSubdifferential (φ : E → EReal) (x₀ : E) :
    TauCeti.subdifferential (innerₗ E) φ x₀ = ⋂ ε > 0, epsSubdifferential φ ε x₀ := by
  rw [← epsSubdifferential_zero_eq_subdifferential]
  apply subset_antisymm
  · exact subset_iInter₂ fun ε hε ↦ epsSubdifferential_mono hε.le x₀
  · rintro ξ hξ
    rw [mem_iInter₂] at hξ
    by_cases hfin : φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤
    · refine ⟨hfin.1, hfin.2, fun x ↦ ?_⟩
      rcases eq_or_ne (φ x) ⊤ with hxt | hxt
      · simp [hxt]
      have h1 := hξ 1 zero_lt_one
      have hxb : φ x ≠ ⊥ := apply_ne_bot_of_mem_epsSubdifferential h1 x
      rw [← EReal.coe_toReal hfin.2 hfin.1, ← EReal.coe_toReal hxt hxb, ← EReal.coe_add,
        EReal.coe_le_coe_iff, sub_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hεx := (hξ ε hε).2.2 x
      rw [← EReal.coe_toReal hfin.2 hfin.1, ← EReal.coe_toReal hxt hxb, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hεx
      linarith
    · have h1 := hξ 1 zero_lt_one
      exact (hfin ⟨h1.1, h1.2.1⟩).elim

/-- Positive scalar multiplication rule for the $\varepsilon$-subdifferential (Proposition 2.3):
$\partial_\varepsilon(\lambda \varphi)(\bar x) =
\lambda \partial_{\varepsilon / \lambda} \varphi(\bar x)$
for $\lambda > 0$ and $\bar x \in \mathrm{dom} \varphi$. -/
theorem epsSubdifferential_smul_pos {φ : E → EReal} {ε lam : ℝ} (hlam : 0 < lam)
    {x₀ : E} (hx₀ : x₀ ∈ effDom φ) :
    epsSubdifferential (fun x ↦ (lam : EReal) * φ x) ε x₀ =
      lam • epsSubdifferential φ (ε / lam) x₀ := by
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hlam.ne']
  simp only [mem_epsSubdifferential_iff]
  have hbot_iff : (lam : EReal) * φ x₀ ≠ ⊥ ↔ φ x₀ ≠ ⊥ := by
    cases h : φ x₀ with
    | bot => simp [EReal.coe_mul_bot_of_pos hlam]
    | coe r => simp [← EReal.coe_mul]
    | top => simp [EReal.coe_mul_top_of_pos hlam]
  have htop_iff : (lam : EReal) * φ x₀ ≠ ⊤ ↔ φ x₀ ≠ ⊤ := by
    cases h : φ x₀ with
    | bot => simp [EReal.coe_mul_bot_of_pos hlam]
    | coe r => simp [← EReal.coe_mul]
    | top => simp [EReal.coe_mul_top_of_pos hlam]
  rw [hbot_iff, htop_iff]
  refine and_congr_right fun hbot ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hinner : inner ℝ (lam⁻¹ • ξ) (x - x₀) - ε / lam = (inner ℝ ξ (x - x₀) - ε) / lam := by
    rw [inner_smul_left, RCLike.conj_to_real]
    ring
  set r₀ := (φ x₀).toReal
  have hr₀ : (r₀ : EReal) = φ x₀ := EReal.coe_toReal hx₀ hbot
  rw [hinner, ← hr₀, ← EReal.coe_mul]
  cases hφx : φ x with
  | top => simp [EReal.coe_mul_top_of_pos hlam]
  | bot =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_mul_bot_of_pos hlam]
    simp only [le_bot_iff, EReal.coe_ne_bot]
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    have hdiv : lam * ((inner ℝ ξ (x - x₀) - ε) / lam) = inner ℝ ξ (x - x₀) - ε :=
      mul_div_cancel₀ _ hlam.ne'
    constructor
    · intro h
      have hmul : lam * (r₀ + (inner ℝ ξ (x - x₀) - ε) / lam) ≤ lam * r := by linarith
      exact le_of_mul_le_mul_left hmul hlam
    · intro h
      have hmul : lam * (r₀ + (inner ℝ ξ (x - x₀) - ε) / lam) ≤ lam * r :=
        mul_le_mul_of_nonneg_left h hlam.le
      linarith

/-- The **$\varepsilon$-normal set** $N_\varepsilon(\bar x; \Omega)$ to $\Omega$ at $\bar x$. -/
def epsNormalSet (Ω : Set E) (ε : ℝ) (x₀ : E) : Set E :=
  {ξ | x₀ ∈ Ω ∧ ∀ x ∈ Ω, inner ℝ ξ (x - x₀) ≤ ε}

/-- Defining membership in `epsNormalSet Ω ε x₀`. -/
@[simp]
theorem mem_epsNormalSet_iff {Ω : Set E} {ε : ℝ} {x₀ ξ : E} :
    ξ ∈ epsNormalSet Ω ε x₀ ↔ x₀ ∈ Ω ∧ ∀ x ∈ Ω, inner ℝ ξ (x - x₀) ≤ ε :=
  Iff.rfl

/-- $N_\varepsilon(\bar x; \Omega) = \partial_\varepsilon \delta_\Omega(\bar x)$. -/
theorem epsNormalSet_eq_epsSubdifferential_erealIndicator (Ω : Set E) (ε : ℝ) (x₀ : E) :
    epsNormalSet Ω ε x₀ = epsSubdifferential (TauCeti.erealIndicator Ω) ε x₀ := by
  ext ξ
  simp only [mem_epsNormalSet_iff, mem_epsSubdifferential_iff, TauCeti.erealIndicator_ne_bot,
    ne_eq, TauCeti.erealIndicator_eq_top_iff, not_not]
  refine ⟨fun ⟨hx₀, h⟩ ↦ ⟨not_false, hx₀, fun x ↦ ?_⟩, fun ⟨_, hx₀, h⟩ ↦ ⟨hx₀, fun x hx ↦ ?_⟩⟩
  · rw [TauCeti.erealIndicator_of_mem hx₀, zero_add]
    by_cases hx : x ∈ Ω
    · rw [TauCeti.erealIndicator_of_mem hx, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith [h x hx]
    · simp [hx]
  · have h1 := h x
    rw [TauCeti.erealIndicator_of_mem hx₀, zero_add, TauCeti.erealIndicator_of_mem hx,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
    linarith

/-- For `ε = 0`, `epsNormalSet Ω 0 x₀` coincides with `Optimization.normalCone Ω x₀`. -/
theorem epsNormalSet_zero_eq_normalCone (Ω : Set E) (x₀ : E) :
    epsNormalSet Ω 0 x₀ = Optimization.normalCone Ω x₀ := by
  ext ξ
  simp [epsNormalSet, Optimization.normalCone_def]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The real epigraph of `TauCeti.erealIndicator Ω` is `Ω ×ˢ Ici 0`. -/
theorem epigraph_erealIndicator_eq (Ω : Set E) :
    epigraph (TauCeti.erealIndicator Ω) = Ω ×ˢ Ici (0 : ℝ) := by
  ext ⟨x, α⟩
  simp only [mem_epigraph_iff, mem_prod, mem_Ici]
  by_cases hx : x ∈ Ω
  · simp [hx, ← EReal.coe_zero]
  · simp [hx]

/-- The indicator function $\delta_\Omega$ is nearly convex if and only if $\Omega$ is nearly
convex. -/
theorem isNearlyConvexFn_erealIndicator_iff (Ω : Set E) :
    IsNearlyConvexFn (TauCeti.erealIndicator Ω) ↔ IsNearlyConvex Ω := by
  rw [IsNearlyConvexFn, epigraph_erealIndicator_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h.prod (isNearlyConvex_of_convex (convex_Ici (0 : ℝ)))⟩
  have h1 := h.continuousLinear_image (ContinuousLinearMap.fst ℝ E ℝ)
  have himg : (ContinuousLinearMap.fst ℝ E ℝ) '' (Ω ×ˢ Ici (0 : ℝ)) = Ω := by
    ext x
    simp only [mem_image, ContinuousLinearMap.coe_fst', mem_prod, mem_Ici, Prod.exists]
    exact ⟨fun ⟨a, b, ⟨ha, _⟩, hab⟩ ↦ hab ▸ ha, fun hx ↦ ⟨x, 0, ⟨hx, le_rfl⟩, rfl⟩⟩
  rwa [himg] at h1

/-- The **$\varepsilon$-coderivative** $D^*_\varepsilon F(\bar x, \bar y)(v)$ of a set-valued
mapping $F : E \to \mathrm{Set} F$ at $(\bar x, \bar y)$ in direction $v$. -/
def epsCoderivative (G : E → Set F) (ε : ℝ) (x₀ : E) (y₀ : F) (v : F) : Set E :=
  {u | WithLp.toLp 2 (u, -v) ∈
    epsNormalSet (WithLp.toLp 2 '' setGraph G) ε (WithLp.toLp 2 (x₀, y₀))}

/-- Explicit inner-product characterization of `epsCoderivative`. -/
theorem mem_epsCoderivative_iff {G : E → Set F} {ε : ℝ} {x₀ : E} {y₀ v : F} {u : E} :
    u ∈ epsCoderivative G ε x₀ y₀ v ↔
      y₀ ∈ G x₀ ∧ ∀ x y, y ∈ G x → inner ℝ u (x - x₀) - inner ℝ v (y - y₀) ≤ ε := by
  simp only [epsCoderivative, mem_ofPred_eq, mem_epsNormalSet_iff, mem_image,
    WithLp.toLp.injEq, Prod.exists, mem_setGraph_iff]
  refine ⟨fun ⟨⟨a, b, hab, h1⟩, h2⟩ ↦ ?_, fun ⟨hy₀, h⟩ ↦ ?_⟩
  · cases h1
    refine ⟨hab, fun x y hy ↦ ?_⟩
    have hxy := h2 (WithLp.toLp 2 (x, y)) ⟨x, y, hy, rfl⟩
    rw [← WithLp.toLp_sub, WithLp.prod_inner_apply] at hxy
    simp only [Prod.fst_sub, Prod.snd_sub, inner_neg_left] at hxy
    linarith
  · refine ⟨⟨x₀, y₀, hy₀, rfl⟩, ?_⟩
    rintro _ ⟨x, y, hy, rfl⟩
    rw [← WithLp.toLp_sub, WithLp.prod_inner_apply]
    simp only [Prod.fst_sub, Prod.snd_sub, inner_neg_left]
    linarith [h x y hy]

/-- The epigraphical set-valued mapping
$E_\varphi(x) = \{\lambda \in \mathbb{R} \mid \varphi(x) \le \lambda\}$. -/
def epigraphMap (φ : E → EReal) (x : E) : Set ℝ := {lam | φ x ≤ (lam : EReal)}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Defining membership in `epigraphMap φ x`. -/
@[simp]
theorem mem_epigraphMap_iff {φ : E → EReal} {x : E} {lam : ℝ} :
    lam ∈ epigraphMap φ x ↔ φ x ≤ (lam : EReal) := by
  dsimp [epigraphMap]
  rfl

/-- Proposition 2.1: For a function `φ : E → EReal` finite at `x₀` and `ε ≥ 0`,
$\partial_\varepsilon \varphi(\bar x) = D^*_\varepsilon E_\varphi(\bar x, \varphi(\bar x))(1)$. -/
theorem epsSubdifferential_eq_epsCoderivative_epigraph {φ : E → EReal} {x₀ : E}
    (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤) (ε : ℝ) :
    epsSubdifferential φ ε x₀ = epsCoderivative (epigraphMap φ) ε x₀ (φ x₀).toReal 1 := by
  ext u
  rw [mem_epsSubdifferential_iff, mem_epsCoderivative_iff]
  simp only [epigraphMap, mem_ofPred_eq, EReal.coe_toReal htop hbot, le_rfl, true_and,
    RCLike.inner_apply, conj_trivial]
  constructor
  · intro h x lam hlam
    have hx := h.2.2 x
    rw [← EReal.coe_toReal htop hbot] at hx
    rcases eq_or_ne (φ x) ⊤ with hxt | hxt
    · simp [hxt] at hlam
    have hxb : φ x ≠ ⊥ := apply_ne_bot_of_mem_epsSubdifferential h x
    rw [← EReal.coe_toReal hxt hxb, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    rw [← EReal.coe_toReal hxt hxb, EReal.coe_le_coe_iff] at hlam
    linarith
  · intro h
    refine ⟨hbot, htop, fun x ↦ ?_⟩
    rw [← EReal.coe_toReal htop hbot]
    rcases eq_or_ne (φ x) ⊤ with hxt | hxt
    · simp [hxt]
    rcases eq_or_ne (φ x) ⊥ with hxb | hxb
    · have hneg := h x (-((|inner ℝ u (x - x₀) + (φ x₀).toReal - ε| + 1))) (by simp [hxb])
      simp only [mul_one] at hneg
      have hle : -(inner ℝ u (x - x₀) + (φ x₀).toReal - ε) ≤
          |inner ℝ u (x - x₀) + (φ x₀).toReal - ε| := neg_le_abs _
      exfalso
      linarith
    rw [← EReal.coe_toReal hxt hxb, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hx := h x (φ x).toReal (EReal.le_coe_toReal hxt)
    linarith

end EpsSubdifferential

end Papers.arxiv_2410_04710
