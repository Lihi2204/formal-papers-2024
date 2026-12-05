module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Kangkang Deng, Hui Zhang, "A
   cut-and-project perspective for linearized Bregman iterations", arXiv:2404.09776,
   https://arxiv.org/abs/2404.09776, DOI: https://doi.org/10.1093/imanum/drag022. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09776.ConvexBregman
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Bilevel Formulation, Cutting Halfspaces, and Primal–Dual Projection

Section 3.1–3.2 foundations for `arXiv:2404.09776`: bilevel problem `\eqref{innopt}`–
`\eqref{BilevelOpt}`, cutting halfspaces `\eqref{halfsp}` via Baillon–Haddad, primal–dual
reformulation `\eqref{P0}`–`\eqref{D00}` and KKT condition `\eqref{KKT}`, dual minimizer
existence, Theorem `\ref{theo:projection}` (`\eqref{Bproj}`–`\eqref{Bproj0}`), and erratum repair.
All declarations live in `namespace Papers.arxiv_2404_09776` using only standard Lean axioms.

## Main declarations

- **Sec. 3.1–3.2 (Part 1)**: `optSet`, `optVal`, `IsBilevelSol`, `existsUnique_bilevelSol`,
  `bilevelSol`, `cuttingHalfSpace`, `dualBeta`, `baillon_haddad_of_isGradientLipschitz`,
  `optSet_subset_cuttingHalfSpace`, `notMem_cuttingHalfSpace_self`.
- **Sec. 3.2 (Part 2–3)**: `dualObj`, `IsDualSol`, `IsKKTSol`, `weak_duality_cuttingHalfSpace`,
  `convexOn_dualObj`, `hasDerivAt_dualObj`, `isDualSol_iff_deriv_eq_zero`, `exists_dualMin_Ioi`,
  `strong_duality_of_isDualSol`, `isBregmanProj_and_isDualSol_iff_isKKTSol`, `div_le_of_isDualSol`,
  `bregmanProj_cuttingHalfSpace_eq_of_isDualSol`,
  `eq_bregmanProj_cuttingHalfSpace_of_mem_hyperplane`, `theo_projection`,
  `exists_dualSol_not_mem_Ioc_div`.

## Source correspondence (`N-LBreI.tex`, Sec. 3 `\label{sec:alg}`)

- Subsec. 3.1 (L289–313): `optSet`, `optVal`, `IsBilevelSol`, `bilevelSol`.
- Subsec. 3.2 (L321–419): `cuttingHalfSpace`, `dualBeta`, `optSet_subset_cuttingHalfSpace`,
  `dualObj`, `IsDualSol`, `IsKKTSol`, `exists_dualMin_Ioi`.
- Theorem `\ref{theo:projection}` (L420–466): `bregmanProj_cuttingHalfSpace_eq_of_isDualSol`,
  `eq_bregmanProj_cuttingHalfSpace_of_mem_hyperplane`, `theo_projection`.

## Formalization Notes

- In `N-LBreI.tex` (`\eqref{eqinn2}` L440, `\ref{theo:projection}` L424/L444/L465), `(1 / μ)`-
  Lipschitzness of `∇ω*` yields `⟪tHat • ∇f(x), ∇ω*(x*) - ∇ω*(x* - tHat • ∇f(x))⟫ ≤`
  `(1 / μ) * ‖tHat • ∇f(x)‖^2` (not `≥`), so dual solutions satisfy `μ / L ≤ tHat`
  (`Set.Ici (μ / L)`), not `Set.Ioc 0 (μ / L)` (`exists_dualSol_not_mem_Ioc_div`). Both
  `\eqref{Bproj}` and `\eqref{Bproj0}` remain valid (with `\eqref{Bproj0}` for all `tTilde > 0`).
-/

public section

open Filter Set Topology
open TauCeti (HasLipschitzGrad baillon_haddad_of_convexOn_of_quad_upper_bound)
open VariationalAnalysis (InGamma0 IsCoercive IsProperPotential)
open scoped InnerProductSpace

namespace Papers.arxiv_2404_09776

/-! ### Section 3.1: Bilevel Optimization Formulation -/

section BilevelFormulation

/-- Inner-level optimal set `optSet f = {x | IsMinOn f Set.univ x}` (`\eqref{innopt}`). -/
@[expose] def optSet {E : Type*} (f : E → ℝ) : Set E := {x : E | IsMinOn f Set.univ x}

/-- Definitional unfolding of `optSet`. -/
theorem optSet_def {E : Type*} (f : E → ℝ) : optSet f = {x : E | IsMinOn f Set.univ x} := rfl

/-- Membership characterization of `optSet` via `IsMinOn`. -/
theorem mem_optSet_iff_isMinOn {E : Type*} {f : E → ℝ} {x : E} :
    x ∈ optSet f ↔ IsMinOn f Set.univ x := Iff.rfl

/-- Pointwise optimality characterization for `optSet`. -/
@[simp, grind =]
theorem mem_optSet_iff {E : Type*} {f : E → ℝ} {x : E} : x ∈ optSet f ↔ ∀ y : E, f x ≤ f y :=
  ⟨fun hx y ↦ hx (mem_univ y), fun hx y _ ↦ hx y⟩

/-- Optimal objective value `sInf (f '' Set.univ)` of the inner-level problem. -/
@[expose] noncomputable def optVal {E : Type*} (f : E → ℝ) : ℝ := sInf (f '' Set.univ)

/-- Definitional unfolding of `optVal`. -/
theorem optVal_def {E : Type*} (f : E → ℝ) : optVal f = sInf (f '' Set.univ) := rfl

/-- Every global minimizer attains `optVal f`. -/
theorem optVal_eq_of_mem_optSet {E : Type*} {f : E → ℝ} {x : E} (hx : x ∈ optSet f) :
    optVal f = f x :=
  le_antisymm
    (csInf_le ⟨f x, fun _ ⟨y, _, hy⟩ ↦ hy ▸ mem_optSet_iff.mp hx y⟩ ⟨x, mem_univ x, rfl⟩)
    (le_csInf ⟨f x, x, mem_univ x, rfl⟩ fun _ ⟨y, _, hy⟩ ↦ hy ▸ mem_optSet_iff.mp hx y)

/-- Whenever `optSet f` is nonempty, `optVal f ≤ f y` for all `y`. -/
theorem optVal_le_of_nonempty {E : Type*} {f : E → ℝ} (hne : (optSet f).Nonempty) (y : E) :
    optVal f ≤ f y :=
  let ⟨_, hx⟩ := hne; (optVal_eq_of_mem_optSet hx).symm ▸ mem_optSet_iff.mp hx y

/-- Nonnegativity of `f y - optVal f` whenever `optSet f` is nonempty. -/
theorem sub_optVal_nonneg_of_nonempty {E : Type*} {f : E → ℝ} (hne : (optSet f).Nonempty)
    (y : E) : 0 ≤ f y - optVal f := sub_nonneg.mpr (optVal_le_of_nonempty hne y)

/-- The optimal set `optSet f` is closed for any continuous `f`. -/
theorem isClosed_optSet {E : Type*} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f) :
    IsClosed (optSet f) := by
  rw [show optSet f = ⋂ y : E, {x : E | f x ≤ f y} by ext x; simp]
  exact isClosed_iInter fun y ↦ isClosed_le hf continuous_const

/-- The optimal set `optSet f` is convex for any globally convex `f`. -/
theorem convex_optSet {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Convex ℝ (optSet f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_optSet_iff] at hx hy ⊢; intro z
  have hconv := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left (hx z) ha, mul_le_mul_of_nonneg_left (hy z) hb,
    show a * f z + b * f z = f z by rw [← add_mul, hab, one_mul]]

/-- First-order optimality: for convex `f` differentiable at `x`, `x ∈ optSet f ↔ ∇f(x) = 0`. -/
theorem mem_optSet_iff_gradient_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : E} (hd : DifferentiableAt ℝ f x) : x ∈ optSet f ↔ gradient f x = 0 := by
  constructor
  · intro hx
    have hloc : IsLocalMin f x := Filter.Eventually.of_forall fun y ↦ mem_optSet_iff.mp hx y
    have hval := congr_arg (fun L : E →L[ℝ] ℝ ↦ L (gradient f x))
      (hloc.hasFDerivAt_eq_zero hd.hasGradientAt.hasFDerivAt)
    rw [InnerProductSpace.toDual_apply_apply, zero_apply] at hval
    exact inner_self_eq_zero.mp hval
  · intro h0
    refine mem_optSet_iff.mpr fun y ↦ ?_
    have htan := hf.add_inner_le_of_hasFDerivAt hd.hasGradientAt.hasFDerivAt y
    rwa [h0, inner_zero_left, add_zero] at htan

/-- Gradient-vanishing characterization of `optSet f` for convex `L`-gradient-Lipschitz `f`. -/
theorem mem_optSet_iff_gradient_eq_zero_of_isGradientLipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hL : IsGradientLipschitz L f) (x : E) :
    x ∈ optSet f ↔ gradient f x = 0 :=
  mem_optSet_iff_gradient_eq_zero hf (hL.hasLipschitzGrad.hasFDerivAt x).differentiableAt

/-- Solution predicate for the bilevel optimization problem `\eqref{BilevelOpt}`. -/
@[expose] def IsBilevelSol {E : Type*} (ω f : E → ℝ) (xBar : E) : Prop :=
  xBar ∈ optSet f ∧ IsMinOn ω (optSet f) xBar

/-- Definitional unfolding of `IsBilevelSol`. -/
theorem isBilevelSol_def {E : Type*} (ω f : E → ℝ) (xBar : E) :
    IsBilevelSol ω f xBar = (xBar ∈ optSet f ∧ IsMinOn ω (optSet f) xBar) := rfl

/-- Characterization of `IsBilevelSol`. -/
@[simp, grind =]
theorem isBilevelSol_iff {E : Type*} {ω f : E → ℝ} {xBar : E} :
    IsBilevelSol ω f xBar ↔ xBar ∈ optSet f ∧ ∀ y ∈ optSet f, ω xBar ≤ ω y := Iff.rfl

/-- Every bilevel solution lies in `optSet f`. -/
theorem IsBilevelSol.mem_optSet {E : Type*} {ω f : E → ℝ} {xBar : E}
    (h : IsBilevelSol ω f xBar) : xBar ∈ optSet f := h.1

/-- Every bilevel solution minimizes `ω` on `optSet f`. -/
theorem IsBilevelSol.isMinOn {E : Type*} {ω f : E → ℝ} {xBar : E}
    (h : IsBilevelSol ω f xBar) : IsMinOn ω (optSet f) xBar := h.2

/-- Existence and uniqueness of the bilevel solution `\bar{x}` to `\eqref{BilevelOpt}`. -/
theorem existsUnique_bilevelSol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hne : (optSet f).Nonempty) : ∃! xBar : E, IsBilevelSol ω f xBar := by
  have hf_cont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  let x₀ : E := gradient (fenchelConj ω) 0
  obtain ⟨xBar, hxBar, huniq⟩ := existsUnique_bregmanProj hμ hω hne (isClosed_optSet hf_cont)
    (convex_optSet hf) (mem_bregmanSubdiff_gradient_fenchelConj hμ hω 0)
  have hequiv (z : E) : IsBregmanProj ω (optSet f) x₀ 0 z ↔ IsBilevelSol ω f z := by
    rw [isBregmanProj_iff, isBilevelSol_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    simp only [bregmanDist_apply, inner_zero_left, sub_zero]; constructor <;> intro h <;> linarith
  exact ⟨xBar, (hequiv xBar).mp hxBar, fun z hz ↦ huniq z ((hequiv z).mpr hz)⟩

/-- Unique bilevel solution $\bar{x}$ of `\eqref{BilevelOpt}`. -/
@[expose] noncomputable def bilevelSol {E : Type*} [Nonempty E] (ω f : E → ℝ) : E :=
  Classical.epsilon (IsBilevelSol ω f)

/-- Definitional unfolding of `bilevelSol`. -/
theorem bilevelSol_def {E : Type*} [Nonempty E] (ω f : E → ℝ) :
    bilevelSol ω f = Classical.epsilon (IsBilevelSol ω f) := rfl

/-- Specification theorem: `bilevelSol ω f` satisfies `IsBilevelSol ω f`. -/
theorem bilevelSol_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hne : (optSet f).Nonempty) : IsBilevelSol ω f (bilevelSol ω f) :=
  let ⟨xBar, hxBar, _⟩ := existsUnique_bilevelSol hμ hω hf hne; Classical.epsilon_spec ⟨xBar, hxBar⟩

/-- Membership `bilevelSol ω f ∈ optSet f`. -/
theorem bilevelSol_mem_optSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hne : (optSet f).Nonempty) : bilevelSol ω f ∈ optSet f :=
  (bilevelSol_spec hμ hω hf hne).1

/-- Outer-level minimality of `bilevelSol ω f` on `optSet f`. -/
theorem bilevelSol_isMinOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hne : (optSet f).Nonempty) : IsMinOn ω (optSet f) (bilevelSol ω f) :=
  (bilevelSol_spec hμ hω hf hne).2

/-- Uniqueness characterization `xBar = bilevelSol ω f ↔ IsBilevelSol ω f xBar`. -/
theorem eq_bilevelSol_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hf : ConvexOn ℝ Set.univ f)
    (hne : (optSet f).Nonempty) {xBar : E} : xBar = bilevelSol ω f ↔ IsBilevelSol ω f xBar :=
  ⟨fun h ↦ h ▸ bilevelSol_spec hμ hω hf hne, fun hx ↦
    let ⟨_, _, huniq⟩ := existsUnique_bilevelSol hμ hω hf hne
    (huniq xBar hx).trans (huniq (bilevelSol ω f) (bilevelSol_spec hμ hω hf hne)).symm⟩

end BilevelFormulation

/-! ### Section 3.2 (Part 1): Cutting Halfspaces and Baillon–Haddad Separation -/

section CuttingHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Cutting halfspace `H_z = {x | (1 / L) * ‖∇f(z)‖^2 ≤ ⟪∇f(z), z - x⟫}` at `z`. -/
@[expose] noncomputable def cuttingHalfSpace (L : ℝ) (f : E → ℝ) (z : E) : Set E :=
  {x : E | 1 / L * ‖gradient f z‖ ^ 2 ≤ ⟪gradient f z, z - x⟫_ℝ}

/-- Definitional unfolding of `cuttingHalfSpace`. -/
theorem cuttingHalfSpace_def (L : ℝ) (f : E → ℝ) (z : E) :
    cuttingHalfSpace L f z = {x : E | 1 / L * ‖gradient f z‖ ^ 2 ≤ ⟪gradient f z, z - x⟫_ℝ} :=
  rfl

/-- Membership characterization for `cuttingHalfSpace`. -/
@[simp, grind =]
theorem mem_cuttingHalfSpace_iff {L : ℝ} {f : E → ℝ} {z x : E} :
    x ∈ cuttingHalfSpace L f z ↔ 1 / L * ‖gradient f z‖ ^ 2 ≤ ⟪gradient f z, z - x⟫_ℝ :=
  Iff.rfl

/-- Halfspace threshold `β = ⟪∇f(x), x⟫ - (1 / L) * ‖∇f(x)‖^2` in `\eqref{halfsp}`. -/
@[expose] noncomputable def dualBeta (L : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ⟪gradient f x, x⟫_ℝ - 1 / L * ‖gradient f x‖ ^ 2

/-- Definitional unfolding of `dualBeta`. -/
theorem dualBeta_def (L : ℝ) (f : E → ℝ) (x : E) :
    dualBeta L f x = ⟪gradient f x, x⟫_ℝ - 1 / L * ‖gradient f x‖ ^ 2 := rfl

/-- Evaluation formula for `dualBeta`. -/
@[simp, grind =]
theorem dualBeta_apply (L : ℝ) (f : E → ℝ) (x : E) :
    dualBeta L f x = ⟪gradient f x, x⟫_ℝ - 1 / L * ‖gradient f x‖ ^ 2 := rfl

/-- Equivalence `\eqref{halfsp}`: `x ∈ cuttingHalfSpace L f z ↔ ⟪∇f(z), x⟫ ≤ dualBeta L f z`. -/
theorem mem_cuttingHalfSpace_iff_inner_le_dualBeta {L : ℝ} {f : E → ℝ} {z x : E} :
    x ∈ cuttingHalfSpace L f z ↔ ⟪gradient f z, x⟫_ℝ ≤ dualBeta L f z := by
  rw [mem_cuttingHalfSpace_iff, dualBeta_apply, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Every cutting halfspace `cuttingHalfSpace L f z` is closed. -/
theorem isClosed_cuttingHalfSpace (L : ℝ) (f : E → ℝ) (z : E) :
    IsClosed (cuttingHalfSpace L f z) :=
  isClosed_le continuous_const (continuous_const.inner (continuous_const.sub continuous_id))

/-- Every cutting halfspace `cuttingHalfSpace L f z` is convex. -/
theorem convex_cuttingHalfSpace (L : ℝ) (f : E → ℝ) (z : E) :
    Convex ℝ (cuttingHalfSpace L f z) := by
  intro x hx y hy a b ha hb hab
  rw [mem_cuttingHalfSpace_iff_inner_le_dualBeta] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    show a * dualBeta L f z + b * dualBeta L f z = dualBeta L f z by rw [← add_mul, hab, one_mul]]

/-- The gradient step `z - (1 / L) • ∇f(z)` lies in `cuttingHalfSpace L f z`. -/
theorem grad_step_mem_cuttingHalfSpace (L : ℝ) (f : E → ℝ) (z : E) :
    z - (1 / L) • gradient f z ∈ cuttingHalfSpace L f z := by
  rw [mem_cuttingHalfSpace_iff, sub_sub_cancel, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Every cutting halfspace `cuttingHalfSpace L f z` is nonempty. -/
theorem nonempty_cuttingHalfSpace (L : ℝ) (f : E → ℝ) (z : E) :
    (cuttingHalfSpace L f z).Nonempty :=
  ⟨z - (1 / L) • gradient f z, grad_step_mem_cuttingHalfSpace L f z⟩

/-- Strict separation: when `0 < L` and `∇f(z) ≠ 0`, `z ∉ cuttingHalfSpace L f z`. -/
theorem notMem_cuttingHalfSpace_self {L : ℝ} {f : E → ℝ} {z : E} (hL : 0 < L)
    (hgrad : gradient f z ≠ 0) : z ∉ cuttingHalfSpace L f z := fun hz ↦ by
  rw [mem_cuttingHalfSpace_iff, sub_self, inner_zero_right] at hz
  linarith [mul_pos (one_div_pos.mpr hL) (sq_pos_of_pos (norm_pos_iff.mpr hgrad))]

/-- **Baillon–Haddad cocoercivity** for convex `L`-gradient-Lipschitz `f`. -/
theorem baillon_haddad_of_isGradientLipschitz {L : ℝ} {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hL : IsGradientLipschitz L f) (u v : E) :
    ‖gradient f u - gradient f v‖ ^ 2 ≤ L * ⟪gradient f u - gradient f v, u - v⟫_ℝ :=
  baillon_haddad_of_convexOn_of_quad_upper_bound hL.pos hf hL.hasLipschitzGrad.hasFDerivAt
    hL.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq u v

/-- **Halfspace containment**: `optSet f ⊆ cuttingHalfSpace L f z` for every `z : E`. -/
theorem optSet_subset_cuttingHalfSpace {L : ℝ} {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hL : IsGradientLipschitz L f) (z : E) :
    optSet f ⊆ cuttingHalfSpace L f z := fun xHat hxHat ↦ by
  rw [mem_cuttingHalfSpace_iff]
  have hx0 := (mem_optSet_iff_gradient_eq_zero_of_isGradientLipschitz hf hL xHat).mp hxHat
  have hbh := baillon_haddad_of_isGradientLipschitz hf hL z xHat
  rw [hx0, sub_zero] at hbh
  have hmul := mul_le_mul_of_nonneg_left hbh (one_div_nonneg.mpr hL.pos.le)
  rwa [← mul_assoc, one_div_mul_cancel hL.pos.ne', one_mul] at hmul

end CuttingHalfSpace

/-! ### Section 3.2 (Part 2): Primal–Dual Problem, Dual Objective, and KKT Conditions -/

section PrimalDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Dual objective `g(t) = ω*(x* - t • ∇f(x)) + t * dualBeta L f x` (`\eqref{D0}`). -/
@[expose] noncomputable def dualObj (ω : E → ℝ) (L : ℝ) (f : E → ℝ) (x xStar : E)
    (t : ℝ) : ℝ :=
  fenchelConj ω (xStar - t • gradient f x) + t * dualBeta L f x

/-- Definitional unfolding of `dualObj`. -/
theorem dualObj_def (ω : E → ℝ) (L : ℝ) (f : E → ℝ) (x xStar : E) (t : ℝ) :
    dualObj ω L f x xStar t = fenchelConj ω (xStar - t • gradient f x) + t * dualBeta L f x :=
  rfl

/-- Evaluation formula for `dualObj`. -/
@[simp, grind =]
theorem dualObj_apply (ω : E → ℝ) (L : ℝ) (f : E → ℝ) (x xStar : E) (t : ℝ) :
    dualObj ω L f x xStar t = fenchelConj ω (xStar - t • gradient f x) + t * dualBeta L f x :=
  rfl

/-- Dual solution predicate for `\eqref{D00}`: `0 < tHat` and `IsMinOn ... (Ioi 0) tHat`. -/
@[expose] def IsDualSol (ω : E → ℝ) (L : ℝ) (f : E → ℝ) (x xStar : E) (tHat : ℝ) : Prop :=
  0 < tHat ∧ IsMinOn (dualObj ω L f x xStar) (Set.Ioi 0) tHat

/-- Definitional unfolding of `IsDualSol`. -/
theorem isDualSol_def (ω : E → ℝ) (L : ℝ) (f : E → ℝ) (x xStar : E) (tHat : ℝ) :
    IsDualSol ω L f x xStar tHat =
      (0 < tHat ∧ IsMinOn (dualObj ω L f x xStar) (Set.Ioi 0) tHat) := rfl

/-- Characterization of `IsDualSol`. -/
@[simp, grind =]
theorem isDualSol_iff {ω : E → ℝ} {L : ℝ} {f : E → ℝ} {x xStar : E} {tHat : ℝ} :
    IsDualSol ω L f x xStar tHat ↔
      0 < tHat ∧ IsMinOn (dualObj ω L f x xStar) (Set.Ioi 0) tHat := Iff.rfl

/-- Positivity of any dual solution `tHat`. -/
theorem IsDualSol.pos {ω : E → ℝ} {L : ℝ} {f : E → ℝ} {x xStar : E} {tHat : ℝ}
    (h : IsDualSol ω L f x xStar tHat) : 0 < tHat := h.1

/-- Optimality of a dual solution on `Set.Ioi 0`. -/
theorem IsDualSol.isMinOn {ω : E → ℝ} {L : ℝ} {f : E → ℝ} {x xStar : E} {tHat : ℝ}
    (h : IsDualSol ω L f x xStar tHat) : IsMinOn (dualObj ω L f x xStar) (Set.Ioi 0) tHat := h.2

/-- Reformulation `\eqref{P0}`: Bregman projection onto `cuttingHalfSpace L f x` is equivalent to
minimizing `y ↦ ω y - ⟪xStar, y⟫` over `cuttingHalfSpace L f x`. -/
theorem isBregmanProj_cuttingHalfSpace_iff_isMinOn_sub_inner (ω : E → ℝ) (L : ℝ) (f : E → ℝ)
    (x xStar z : E) :
    IsBregmanProj ω (cuttingHalfSpace L f x) x xStar z ↔
      z ∈ cuttingHalfSpace L f x ∧
        IsMinOn (fun y : E ↦ ω y - ⟪xStar, y⟫_ℝ) (cuttingHalfSpace L f x) z := by
  rw [isBregmanProj_iff]; refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  change bregmanDist ω xStar z x ≤ bregmanDist ω xStar y x ↔
    ω z - ⟪xStar, z⟫_ℝ ≤ ω y - ⟪xStar, y⟫_ℝ
  simp only [bregmanDist_apply, inner_sub_right]; constructor <;> intro h <;> linarith

section FiniteDimDualAnalysis

variable [FiniteDimensional ℝ E]

private lemma inner_le_add_fenchelConj {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (y uStar : E) :
    ⟪y, uStar⟫_ℝ ≤ ω y + fenchelConj ω uStar := by
  let u : E := gradient (fenchelConj ω) uStar
  have hu : uStar ∈ bregmanSubdiff ω u := mem_bregmanSubdiff_gradient_fenchelConj hμ hω uStar
  have hfy : ω u + fenchelConj ω uStar = ⟪u, uStar⟫_ℝ :=
    ((fenchelYoung_tfae_of_strongConvexOn hμ hω u uStar).out 1 2).mpr hu
  have hsub := mem_bregmanSubdiff_iff.mp hu y
  have hc1 : ⟪uStar, y⟫_ℝ = ⟪y, uStar⟫_ℝ := real_inner_comm _ _
  have hc2 : ⟪uStar, u⟫_ℝ = ⟪u, uStar⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_right, hc1, hc2] at hsub; linarith

/-- **Weak duality** between `\eqref{P0}` and `\eqref{D0}`: for `y ∈ cuttingHalfSpace L f x` and
`0 ≤ t`, `-dualObj ω L f x xStar t ≤ ω y - ⟪xStar, y⟫`. -/
theorem weak_duality_cuttingHalfSpace {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) (x xStar : E) {y : E}
    (hy : y ∈ cuttingHalfSpace L f x) {t : ℝ} (ht : 0 ≤ t) :
    -dualObj ω L f x xStar t ≤ ω y - ⟪xStar, y⟫_ℝ := by
  have hfy := inner_le_add_fenchelConj hμ hω y (xStar - t • gradient f x)
  have hc1 : ⟪y, xStar⟫_ℝ = ⟪xStar, y⟫_ℝ := real_inner_comm _ _
  have hc2 : ⟪y, gradient f x⟫_ℝ = ⟪gradient f x, y⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_right, real_inner_smul_right, hc1, hc2] at hfy
  have hmul := mul_le_mul_of_nonneg_left (mem_cuttingHalfSpace_iff_inner_le_dualBeta.mp hy) ht
  rw [dualObj_apply]; linarith

/-- Global convexity of `dualObj ω L f x xStar` on `Set.univ`. -/
theorem convexOn_dualObj {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) (x xStar : E) :
    ConvexOn ℝ Set.univ (dualObj ω L f x xStar) := by
  have hconv := convexOn_fenchelConj_of_strongConvexOn hμ hω
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : xStar - (a * t₁ + b * t₂) • gradient f x =
      a • (xStar - t₁ • gradient f x) + b • (xStar - t₂ • gradient f x) := by
    conv_lhs => rw [← one_smul ℝ xStar, ← hab, add_smul, add_smul]
    rw [smul_sub, smul_sub, smul_smul, smul_smul]; abel
  have hc := hconv.2 (mem_univ (xStar - t₁ • gradient f x))
    (mem_univ (xStar - t₂ • gradient f x)) ha hb hab
  simp only [dualObj_apply, smul_eq_mul] at hc ⊢; rw [hcomb]; linarith

/-- Derivative formula for `dualObj`:
`g'(t) = -⟪∇f(x), ∇ω*(x* - t • ∇f(x))⟫ + dualBeta L f x`. -/
theorem hasDerivAt_dualObj {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) (x xStar : E) (t : ℝ) :
    HasDerivAt (dualObj ω L f x xStar)
      (-⟪gradient f x, gradient (fenchelConj ω) (xStar - t • gradient f x)⟫_ℝ +
        dualBeta L f x) t := by
  have hconj := isGradientLipschitz_fenchelConj_of_strongConvexOn hμ hω
  have hpath : HasDerivAt (fun s : ℝ ↦ xStar - s • gradient f x) (-gradient f x) t := by
    simpa using (hasDerivAt_const t xStar).fun_sub ((hasDerivAt_id t).smul_const (gradient f x))
  have hcomp : HasDerivAt (fun s : ℝ ↦ fenchelConj ω (xStar - s • gradient f x))
      (-⟪gradient f x, gradient (fenchelConj ω) (xStar - t • gradient f x)⟫_ℝ) t := by
    have hd := (hconj.hasLipschitzGrad.hasFDerivAt (xStar - t • gradient f x)).comp_hasDerivAt
      t hpath
    rwa [innerSL_apply_apply, inner_neg_right, real_inner_comm] at hd
  have hlin : HasDerivAt (fun s : ℝ ↦ s * dualBeta L f x) (dualBeta L f x) t := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (dualBeta L f x)
  convert hcomp.fun_add hlin; exact dualObj_apply ω L f x xStar _

/-- Global differentiability of `dualObj`. -/
theorem differentiable_dualObj {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) (x xStar : E) :
    Differentiable ℝ (dualObj ω L f x xStar) :=
  fun t ↦ (hasDerivAt_dualObj hμ hω L f x xStar t).differentiableAt

/-- Global continuity of `dualObj`. -/
theorem continuous_dualObj {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) (x xStar : E) :
    Continuous (dualObj ω L f x xStar) :=
  (differentiable_dualObj hμ hω L f x xStar).continuous

/-- Derivative of `dualObj` at `t = 0`: when `x* ∈ ∂ω(x)`, `g'(0) = -(1 / L * ‖∇f(x)‖^2)`. -/
theorem hasDerivAt_dualObj_zero {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) :
    HasDerivAt (dualObj ω L f x xStar) (-(1 / L * ‖gradient f x‖ ^ 2)) 0 := by
  have hd := hasDerivAt_dualObj hμ hω L f x xStar 0
  simp only [zero_smul, sub_zero] at hd
  rw [← eq_gradient_fenchelConj_of_mem_bregmanSubdiff hμ hω hx, dualBeta_apply] at hd
  convert hd using 1; ring

/-- Global unconstrained optimality of `dualObj` is characterized by vanishing derivative. -/
theorem isMinOn_univ_dualObj_iff_deriv_eq_zero {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) (x xStar : E) (tHat : ℝ) :
    IsMinOn (dualObj ω L f x xStar) Set.univ tHat ↔
      ⟪gradient f x, gradient (fenchelConj ω) (xStar - tHat • gradient f x)⟫_ℝ =
        dualBeta L f x := by
  have hconv := convexOn_dualObj hμ hω L f x xStar
  have hd := hasDerivAt_dualObj hμ hω L f x xStar tHat
  constructor
  · intro hmin
    have hloc : IsLocalMin (dualObj ω L f x xStar) tHat := Filter.Eventually.of_forall fun s ↦
      (hmin (mem_univ s) : dualObj ω L f x xStar tHat ≤ dualObj ω L f x xStar s)
    linarith [hloc.hasDerivAt_eq_zero hd]
  · intro heq s _
    change dualObj ω L f x xStar tHat ≤ dualObj ω L f x xStar s
    rcases lt_trichotomy tHat s with hts | rfl | hst
    · have hslope : 0 ≤ slope (dualObj ω L f x xStar) tHat s := by
        linarith [hconv.le_slope_of_hasDerivAt (mem_univ tHat) (mem_univ s) hts hd]
      rw [slope_def_field, div_nonneg_iff] at hslope
      exact hslope.elim (fun h ↦ by linarith) (fun h ↦ by linarith)
    · exact le_rfl
    · have hslope : slope (dualObj ω L f x xStar) s tHat ≤ 0 := by
        linarith [hconv.slope_le_of_hasDerivAt (mem_univ s) (mem_univ tHat) hst hd]
      rw [slope_def_field, div_nonpos_iff] at hslope
      exact hslope.elim (fun h ↦ by linarith) (fun h ↦ by linarith)

/-- Characterization of `IsDualSol`: `tHat` minimizes `dualObj` on `Ioi 0` (with `0 < tHat`) iff
`0 < tHat` and the KKT inner-product equation holds. -/
theorem isDualSol_iff_deriv_eq_zero {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) (x xStar : E) (tHat : ℝ) :
    IsDualSol ω L f x xStar tHat ↔
      0 < tHat ∧
        ⟪gradient f x, gradient (fenchelConj ω) (xStar - tHat • gradient f x)⟫_ℝ =
          dualBeta L f x := by
  constructor
  · rintro ⟨htPos, hmin⟩
    have hloc : IsLocalMin (dualObj ω L f x xStar) tHat :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds htPos) fun s hs ↦ hmin hs
    exact ⟨htPos, by linarith [hloc.hasDerivAt_eq_zero (hasDerivAt_dualObj hμ hω L f x xStar tHat)]⟩
  · rintro ⟨htPos, heq⟩
    exact ⟨htPos, fun s _ ↦
      ((isMinOn_univ_dualObj_iff_deriv_eq_zero hμ hω L f x xStar tHat).mpr heq) (mem_univ s)⟩

/-- Every `IsDualSol` on `Ioi 0` is a global unconstrained minimizer of `dualObj` on `ℝ`. -/
theorem IsDualSol.isMinOn_univ {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {x xStar : E} {tHat : ℝ}
    (h : IsDualSol ω L f x xStar tHat) : IsMinOn (dualObj ω L f x xStar) Set.univ tHat :=
  (isMinOn_univ_dualObj_iff_deriv_eq_zero hμ hω L f x xStar tHat).mpr
    ((isDualSol_iff_deriv_eq_zero hμ hω L f x xStar tHat).mp h).2

/-- **Existence of an exact dual minimizer** on `Ioi 0`: under `0 < μ`, `StrongConvexOn univ μ ω`,
`0 < L`, `x* ∈ ∂ω(x)`, and `∇f(x) ≠ 0`, `dualObj ω L f x x*` attains a minimizer `tHat > 0`. -/
theorem exists_dualMin_Ioi {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) (hgrad : gradient f x ≠ 0) :
    ∃ tHat : ℝ, IsDualSol ω L f x xStar tHat := by
  classical
  let g : ℝ → ℝ := dualObj ω L f x xStar
  let a : E := gradient f x
  let c : ℝ := 1 / L * ‖a‖ ^ 2
  have hc_pos : 0 < c := mul_pos (one_div_pos.mpr hL) (sq_pos_of_pos (norm_pos_iff.mpr hgrad))
  let z₀ : E := x - (2 / L) • a; let d : ℝ := ⟪z₀, xStar⟫_ℝ - ω z₀
  have hlin_lb (t : ℝ) : c * t + d ≤ g t := by
    have hfy := inner_le_add_fenchelConj hμ hω z₀ (xStar - t • a)
    have hcomm : ⟪z₀, a⟫_ℝ = ⟪a, z₀⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right, real_inner_smul_right, hcomm] at hfy
    have hbeta : dualBeta L f x - ⟪a, z₀⟫_ℝ = c := by
      dsimp only [z₀, c, a]
      rw [dualBeta_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    dsimp only [g, d]; rw [dualObj_apply]
    linarith [show t * dualBeta L f x - t * ⟪a, z₀⟫_ℝ = c * t by rw [← mul_sub, hbeta, mul_comm]]
  let φ : ℝ → EReal := fun t ↦ if t ∈ Ici (0 : ℝ) then (g t : EReal) else ⊤
  have hφ_mem {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : φ t = (g t : EReal) :=
    ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hφ_nmem {t : ℝ} (ht : t ∉ Ici (0 : ℝ)) : φ t = ⊤ :=
    ite_eq_right_iff.mpr fun h ↦ absurd h ht
  have hne_bot : ∀ t : ℝ, φ t ≠ ⊥ := fun t ↦ by
    by_cases ht : t ∈ Ici (0 : ℝ) <;> [rw [hφ_mem ht]; rw [hφ_nmem ht]] <;>
      first | exact EReal.coe_ne_bot _ | exact top_ne_bot
  have hproper : IsProperPotential φ :=
    ⟨hne_bot, ⟨0, by rw [hφ_mem (by simp : (0 : ℝ) ∈ Ici 0)]; exact EReal.coe_ne_top _⟩⟩
  have hlsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro r
    induction r with
    | top => convert isClosed_univ; ext t; simp
    | bot => convert isClosed_empty; ext t; simp [hne_bot t]
    | coe q =>
      have hpre : φ ⁻¹' Iic (q : EReal) = Ici (0 : ℝ) ∩ {t : ℝ | g t ≤ q} := by
        ext t; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
        by_cases ht : t ∈ Ici (0 : ℝ)
        · rw [hφ_mem ht, EReal.coe_le_coe_iff]; exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩
        · rw [hφ_nmem ht]; simp [ht]
      rw [hpre]
      exact isClosed_Ici.inter (isClosed_le (continuous_dualObj hμ hω L f x xStar) continuous_const)
  have hepi : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp
      ((convexOn_dualObj hμ hω L f x xStar).subset (subset_univ _) (convex_Ici 0))
  have hcoer : IsCoercive φ := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M
    refine ⟨max ((M - d) / c) 0, fun t ht ↦ ?_⟩
    by_cases ht0 : t ∈ Ici (0 : ℝ)
    · have hle : (M - d) / c ≤ t := (le_max_left _ _).trans ((Real.norm_of_nonneg ht0) ▸ ht)
      rw [hφ_mem ht0, EReal.coe_le_coe_iff]
      exact (show M ≤ c * t + d by linarith [(div_le_iff₀ hc_pos).mp hle]).trans (hlin_lb t)
    · rw [hφ_nmem ht0]; exact le_top
  obtain ⟨tHat, htHat_min⟩ := InGamma0.exists_isMinOn_of_isCoercive ⟨hproper, hlsc, hepi⟩ hcoer
  have htHat_mem : tHat ∈ Ici (0 : ℝ) := by
    by_contra hnot; have hle : φ tHat ≤ φ 0 := htHat_min (mem_univ 0)
    rw [hφ_nmem hnot, hφ_mem (by simp : (0 : ℝ) ∈ Ici 0)] at hle
    exact (EReal.coe_ne_top _) (top_le_iff.mp hle)
  have htHat_Ici : IsMinOn g (Ici (0 : ℝ)) tHat := fun t ht ↦ by
    change g tHat ≤ g t
    rw [← EReal.coe_le_coe_iff, ← hφ_mem htHat_mem, ← hφ_mem ht]; exact htHat_min (mem_univ t)
  have htHat_ne : tHat ≠ 0 := by
    intro h0; subst h0
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivAt_dualObj_zero hμ hω L f hx).hasDerivWithinAt
    have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope g 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field, sub_zero]
      exact div_nonneg (sub_nonneg.mpr (htHat_Ici (le_of_lt ht))) (le_of_lt ht)
    linarith [ge_of_tendsto hslope hnonneg]
  exact ⟨tHat, lt_of_le_of_ne htHat_mem (Ne.symm htHat_ne), fun t ht ↦ htHat_Ici (le_of_lt ht)⟩

/-- **Strong duality** at an exact dual solution `tHat`: for `z = ∇ω*(x* - tHat • ∇f(x))`,
`ω z - ⟪x*, z⟫ = -dualObj ω L f x x* tHat`. -/
theorem strong_duality_of_isDualSol {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {x xStar : E} {tHat : ℝ}
    (htHat : IsDualSol ω L f x xStar tHat) :
    let z : E := gradient (fenchelConj ω) (xStar - tHat • gradient f x)
    ω z - ⟪xStar, z⟫_ℝ = -dualObj ω L f x xStar tHat := by
  intro z
  have hkkt := ((isDualSol_iff_deriv_eq_zero hμ hω L f x xStar tHat).mp htHat).2
  have hz_sub := mem_bregmanSubdiff_gradient_fenchelConj hμ hω (xStar - tHat • gradient f x)
  have hfy : ω z + fenchelConj ω (xStar - tHat • gradient f x) =
      ⟪z, xStar - tHat • gradient f x⟫_ℝ :=
    ((fenchelYoung_tfae_of_strongConvexOn hμ hω z
      (xStar - tHat • gradient f x)).out 1 2).mpr hz_sub
  have hc1 : ⟪z, xStar⟫_ℝ = ⟪xStar, z⟫_ℝ := real_inner_comm _ _
  have hc2 : ⟪z, gradient f x⟫_ℝ = ⟪gradient f x, z⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_right, real_inner_smul_right, hc1, hc2] at hfy
  change ⟪gradient f x, z⟫_ℝ = dualBeta L f x at hkkt
  rw [hkkt] at hfy; rw [dualObj_apply]; linarith

end FiniteDimDualAnalysis

end PrimalDual

/-! ### Section 3.2 (Part 3): KKT Characterization and Theorem `theo:projection` -/

section ProjectionTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- KKT optimality predicate `\eqref{KKT}` for `(z, tHat)`. -/
@[expose] noncomputable def IsKKTSol (ω : E → ℝ) (L : ℝ) (f : E → ℝ) (x xStar z : E)
    (tHat : ℝ) : Prop :=
  z = gradient (fenchelConj ω) (xStar - tHat • gradient f x) ∧
    ⟪gradient f x, z⟫_ℝ = dualBeta L f x ∧ 0 < tHat

/-- Definitional unfolding of `IsKKTSol`. -/
theorem isKKTSol_def (ω : E → ℝ) (L : ℝ) (f : E → ℝ) (x xStar z : E) (tHat : ℝ) :
    IsKKTSol ω L f x xStar z tHat =
      (z = gradient (fenchelConj ω) (xStar - tHat • gradient f x) ∧
        ⟪gradient f x, z⟫_ℝ = dualBeta L f x ∧ 0 < tHat) := rfl

/-- Characterization of `IsKKTSol`. -/
@[simp, grind =]
theorem isKKTSol_iff {ω : E → ℝ} {L : ℝ} {f : E → ℝ} {x xStar z : E} {tHat : ℝ} :
    IsKKTSol ω L f x xStar z tHat ↔
      z = gradient (fenchelConj ω) (xStar - tHat • gradient f x) ∧
        ⟪gradient f x, z⟫_ℝ = dualBeta L f x ∧ 0 < tHat := Iff.rfl

section FiniteDimProjection

variable [FiniteDimensional ℝ E]

/-- Equivalence between `\eqref{KKT}` and `z = ∇ω*(x* - tHat • ∇f(x))` paired with `IsDualSol`. -/
theorem isKKTSol_iff_eq_and_isDualSol {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {x xStar z : E} {tHat : ℝ} :
    IsKKTSol ω L f x xStar z tHat ↔
      z = gradient (fenchelConj ω) (xStar - tHat • gradient f x) ∧
        IsDualSol ω L f x xStar tHat := by
  rw [isKKTSol_iff, isDualSol_iff_deriv_eq_zero hμ hω L f x xStar tHat]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h1 ▸ h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h1.symm ▸ h3, h2⟩⟩

private lemma eq_bregmanProj_cuttingHalfSpace_iff {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {x xStar z : E}
    (hx : xStar ∈ bregmanSubdiff ω x) :
    z = bregmanProj ω (cuttingHalfSpace L f x) x xStar ↔
      IsBregmanProj ω (cuttingHalfSpace L f x) x xStar z :=
  eq_bregmanProj_iff hμ hω (nonempty_cuttingHalfSpace L f x)
    (isClosed_cuttingHalfSpace L f x) (convex_cuttingHalfSpace L f x) hx

/-- Projection formula `\eqref{Bproj}` from any `IsDualSol` (without needing `∇f(x) ≠ 0` or
`0 < L`). -/
theorem bregmanProj_cuttingHalfSpace_eq_of_isDualSol_aux {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) {tHat : ℝ} (htHat : IsDualSol ω L f x xStar tHat) :
    bregmanProj ω (cuttingHalfSpace L f x) x xStar =
      gradient (fenchelConj ω) (xStar - tHat • gradient f x) := by
  let zStar : E := xStar - tHat • gradient f x
  let z : E := gradient (fenchelConj ω) zStar
  obtain ⟨htPos, hderiv⟩ := (isDualSol_iff_deriv_eq_zero hμ hω L f x xStar tHat).mp htHat
  have hz_mem : z ∈ cuttingHalfSpace L f x :=
    mem_cuttingHalfSpace_iff_inner_le_dualBeta.mpr hderiv.le
  have hvi : ∀ y ∈ cuttingHalfSpace L f x, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ := fun y hy ↦ by
    have hy_le := mem_cuttingHalfSpace_iff_inner_le_dualBeta.mp hy
    rw [show zStar - xStar = -(tHat • gradient f x) by dsimp only [zStar]; abel,
      inner_neg_left, real_inner_smul_left, inner_sub_right]
    have hmul := mul_nonneg htPos.le (show 0 ≤ ⟪gradient f x, z⟫_ℝ - ⟪gradient f x, y⟫_ℝ by
      change ⟪gradient f x, z⟫_ℝ = dualBeta L f x at hderiv; linarith)
    linarith
  have hproj : IsBregmanProj ω (cuttingHalfSpace L f x) x xStar z :=
    (isBregmanProj_iff_exists_variational hμ hω (convex_cuttingHalfSpace L f x) hx hz_mem).mpr
      ⟨zStar, mem_bregmanSubdiff_gradient_fenchelConj hμ hω zStar, hvi⟩
  exact ((eq_bregmanProj_cuttingHalfSpace_iff hμ hω hx).mpr hproj).symm

/-- **KKT equivalence**: `(IsBregmanProj ... z ∧ IsDualSol ... tHat) ↔ IsKKTSol ... z tHat`. -/
theorem isBregmanProj_and_isDualSol_iff_isKKTSol {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {L : ℝ} {f : E → ℝ} {x xStar z : E}
    (hx : xStar ∈ bregmanSubdiff ω x) {tHat : ℝ} :
    (IsBregmanProj ω (cuttingHalfSpace L f x) x xStar z ∧ IsDualSol ω L f x xStar tHat) ↔
      IsKKTSol ω L f x xStar z tHat := by
  rw [isKKTSol_iff_eq_and_isDualSol hμ hω]
  refine ⟨fun ⟨hz, ht⟩ ↦ ⟨((eq_bregmanProj_cuttingHalfSpace_iff hμ hω hx).mpr hz).trans
    (bregmanProj_cuttingHalfSpace_eq_of_isDualSol_aux hμ hω hx ht), ht⟩, fun ⟨h, ht⟩ ↦
    ⟨h.symm ▸ (eq_bregmanProj_cuttingHalfSpace_iff hμ hω hx).mp
      (bregmanProj_cuttingHalfSpace_eq_of_isDualSol_aux hμ hω hx ht).symm, ht⟩⟩

/-- **Sharp step-size lower bound** (repairing `\eqref{eqinn2}` and `\ref{theo:projection}`):
any dual solution `tHat` satisfies `μ / L ≤ tHat` (`tHat ∈ Set.Ici (μ / L)`). -/
theorem div_le_of_isDualSol {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) (hgrad : gradient f x ≠ 0) {tHat : ℝ}
    (htHat : IsDualSol ω L f x xStar tHat) : tHat ∈ Set.Ici (μ / L) := by
  obtain ⟨htPos, hderiv⟩ := (isDualSol_iff_deriv_eq_zero hμ hω L f x xStar tHat).mp htHat
  have hmul_eq : ⟪tHat • gradient f x, gradient (fenchelConj ω) xStar -
      gradient (fenchelConj ω) (xStar - tHat • gradient f x)⟫_ℝ =
      tHat * (1 / L * ‖gradient f x‖ ^ 2) := by
    rw [real_inner_smul_left, inner_sub_right,
      ← eq_gradient_fenchelConj_of_mem_bregmanSubdiff hμ hω hx, hderiv, dualBeta_apply]; ring
  have hlip := (isGradientLipschitz_fenchelConj_of_strongConvexOn hμ hω).hasLipschitzGrad.lipschitz
    xStar (xStar - tHat • gradient f x)
  rw [sub_sub_cancel] at hlip
  have hbound : ⟪tHat • gradient f x, gradient (fenchelConj ω) xStar -
      gradient (fenchelConj ω) (xStar - tHat • gradient f x)⟫_ℝ ≤
      1 / μ * ‖tHat • gradient f x‖ ^ 2 := by
    have hcs := real_inner_le_norm (tHat • gradient f x)
      (gradient (fenchelConj ω) xStar - gradient (fenchelConj ω) (xStar - tHat • gradient f x))
    have hmul := mul_le_mul_of_nonneg_left hlip (norm_nonneg (tHat • gradient f x))
    linarith [show ‖tHat • gradient f x‖ * (1 / μ * ‖tHat • gradient f x‖) =
      1 / μ * ‖tHat • gradient f x‖ ^ 2 by ring]
  rw [hmul_eq, norm_smul, Real.norm_of_nonneg htPos.le, mul_pow] at hbound
  have hgrad_pos : 0 < ‖gradient f x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hcancel : tHat * (1 / L) ≤ 1 / μ * tHat ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hbound (inv_pos.mpr hgrad_pos).le,
      inv_mul_cancel₀ hgrad_pos.ne']
  have hdiv : 1 / L ≤ 1 / μ * tHat := by
    nlinarith [mul_le_mul_of_nonneg_right hcancel (inv_pos.mpr htPos).le,
      inv_mul_cancel₀ htPos.ne']
  have hμne : μ ≠ 0 := hμ.ne'; have hLne : L ≠ 0 := hL.ne'
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv hL.le) hμ.le
  exact (div_le_iff₀ hL).mpr (by
    linarith [show μ * (1 / L * L) = μ by field_simp,
      show μ * (1 / μ * tHat * L) = tHat * L by field_simp])

/-- **Theorem `\ref{theo:projection}` (Part 1, `\eqref{Bproj}` with repaired step-size bound)**:
if `tHat` is a dual solution, `bregmanProj` gives `∇ω*(x* - tHat • ∇f(x))` and `μ / L ≤ tHat`. -/
theorem bregmanProj_cuttingHalfSpace_eq_of_isDualSol {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) (hgrad : gradient f x ≠ 0) {tHat : ℝ}
    (htHat : IsDualSol ω L f x xStar tHat) :
    bregmanProj ω (cuttingHalfSpace L f x) x xStar =
        gradient (fenchelConj ω) (xStar - tHat • gradient f x) ∧ tHat ∈ Set.Ici (μ / L) :=
  ⟨bregmanProj_cuttingHalfSpace_eq_of_isDualSol_aux hμ hω hx htHat,
    div_le_of_isDualSol hμ hω hL hx hgrad htHat⟩

/-- **Theorem `\ref{theo:projection}` (Part 2, general `0 < tTilde` form of `\eqref{Bproj0}`)**:
when `∇ω*(x* - tTilde • ∇f(x))` (`0 < tTilde`) hits the hyperplane, it is `bregmanProj` + dual. -/
theorem eq_bregmanProj_cuttingHalfSpace_of_mem_hyperplane_of_pos {μ : ℝ} {ω : E → ℝ}
    (hμ : 0 < μ) (hω : StrongConvexOn Set.univ μ ω) (L : ℝ) (f : E → ℝ) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) {tTilde : ℝ} (htPos : 0 < tTilde)
    (hmem : gradient (fenchelConj ω) (xStar - tTilde • gradient f x) ∈
      {y : E | ⟪gradient f x, x - y⟫_ℝ = 1 / L * ‖gradient f x‖ ^ 2}) :
    gradient (fenchelConj ω) (xStar - tTilde • gradient f x) =
        bregmanProj ω (cuttingHalfSpace L f x) x xStar ∧ IsDualSol ω L f x xStar tTilde := by
  have hinner_eq : ⟪gradient f x, gradient (fenchelConj ω) (xStar - tTilde • gradient f x)⟫_ℝ =
      dualBeta L f x := by
    have hm : ⟪gradient f x, x - gradient (fenchelConj ω) (xStar - tTilde • gradient f x)⟫_ℝ =
        1 / L * ‖gradient f x‖ ^ 2 := hmem
    rw [inner_sub_right] at hm; rw [dualBeta_apply]; linarith
  have hdual : IsDualSol ω L f x xStar tTilde :=
    (isDualSol_iff_deriv_eq_zero hμ hω L f x xStar tTilde).mpr ⟨htPos, hinner_eq⟩
  exact ⟨(bregmanProj_cuttingHalfSpace_eq_of_isDualSol_aux hμ hω hx hdual).symm, hdual⟩

/-- **Theorem `\ref{theo:projection}` (Part 2, `\eqref{Bproj0}` on `Ioc 0 (μ / L)`)**: hyperplane
membership yields the `bregmanProj` formula, `IsDualSol`, and `tTilde = μ / L`. -/
theorem eq_bregmanProj_cuttingHalfSpace_of_mem_hyperplane {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) (hgrad : gradient f x ≠ 0) {tTilde : ℝ}
    (htIoc : tTilde ∈ Set.Ioc 0 (μ / L))
    (hmem : gradient (fenchelConj ω) (xStar - tTilde • gradient f x) ∈
      {y : E | ⟪gradient f x, x - y⟫_ℝ = 1 / L * ‖gradient f x‖ ^ 2}) :
    gradient (fenchelConj ω) (xStar - tTilde • gradient f x) =
        bregmanProj ω (cuttingHalfSpace L f x) x xStar ∧
      IsDualSol ω L f x xStar tTilde ∧ tTilde = μ / L := by
  obtain ⟨hproj, hdual⟩ :=
    eq_bregmanProj_cuttingHalfSpace_of_mem_hyperplane_of_pos hμ hω L f hx htIoc.1 hmem
  exact ⟨hproj, hdual, le_antisymm htIoc.2 (div_le_of_isDualSol hμ hω hL hx hgrad hdual)⟩

/-- **Theorem `\ref{theo:projection}`** (packaged): existence of a dual solution, `\eqref{Bproj}`
with repaired step-size bound `μ / L ≤ tHat`, and hyperplane sufficiency `\eqref{Bproj0}`. -/
theorem theo_projection {μ L : ℝ} {ω f : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (hL : 0 < L) {x xStar : E}
    (hx : xStar ∈ bregmanSubdiff ω x) (hgrad : gradient f x ≠ 0) :
    (∃ tHat : ℝ, IsDualSol ω L f x xStar tHat) ∧
      (∀ tHat : ℝ, IsDualSol ω L f x xStar tHat →
        bregmanProj ω (cuttingHalfSpace L f x) x xStar =
          gradient (fenchelConj ω) (xStar - tHat • gradient f x) ∧ tHat ∈ Set.Ici (μ / L)) ∧
      (∀ tTilde : ℝ, tTilde ∈ Set.Ioc 0 (μ / L) →
        gradient (fenchelConj ω) (xStar - tTilde • gradient f x) ∈
          {y : E | ⟪gradient f x, x - y⟫_ℝ = 1 / L * ‖gradient f x‖ ^ 2} →
        gradient (fenchelConj ω) (xStar - tTilde • gradient f x) =
          bregmanProj ω (cuttingHalfSpace L f x) x xStar ∧ IsDualSol ω L f x xStar tTilde) :=
  ⟨exists_dualMin_Ioi hμ hω hL hx hgrad,
    fun _ htHat ↦ bregmanProj_cuttingHalfSpace_eq_of_isDualSol hμ hω hL hx hgrad htHat,
    fun _ htIoc hmem ↦ let h :=
      eq_bregmanProj_cuttingHalfSpace_of_mem_hyperplane hμ hω hL hx hgrad htIoc hmem; ⟨h.1, h.2.1⟩⟩

end FiniteDimProjection

end ProjectionTheorem

/-! ### Counterexample to `tHat ∈ (0, μ / L]` in Theorem `theo:projection` -/

section ProjectionErratumCounterexample

/-- **Sharp counterexample to `tHat ∈ (0, μ / L]` in Theorem `\ref{theo:projection}`**:
for `ω(u) = u^2 / 2 + u^4 / 4` (`μ = 1`), `f(u) = u^2 / 2` (`L = 1`), `x = 1`, `x* = 2`, the
unique dual solution is `tHat = 2 ∉ (0, 1]`. -/
theorem exists_dualSol_not_mem_Ioc_div :
    let ω : ℝ → ℝ := fun u ↦ u ^ 2 / 2 + u ^ 4 / 4
    let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let μ : ℝ := 1
    let L : ℝ := 1
    let x : ℝ := 1
    let xStar : ℝ := 2
    0 < μ ∧ StrongConvexOn Set.univ μ ω ∧ (∀ μ' : ℝ, μ < μ' → ¬ StrongConvexOn Set.univ μ' ω) ∧
      ConvexOn ℝ Set.univ f ∧ IsGradientLipschitz L f ∧
      (∀ L' : ℝ, L' < L → ¬ IsGradientLipschitz L' f) ∧ (optSet f).Nonempty ∧
      xStar ∈ bregmanSubdiff ω x ∧ gradient f x ≠ 0 ∧
      ∃ tHat : ℝ, IsDualSol ω L f x xStar tHat ∧ tHat ∉ Set.Ioc 0 (μ / L) ∧
        (∀ t : ℝ, IsDualSol ω L f x xStar t → t = tHat) := by
  intro ω f μ L x xStar
  have hω_sc : StrongConvexOn Set.univ μ ω := by
    rw [strongConvexOn_iff_convex, show (fun u : ℝ ↦ ω u - μ / 2 * ‖u‖ ^ 2) = fun u ↦ u ^ 4 / 4
      by ext u; simp [ω, μ]; ring]
    refine Monotone.convexOn_univ_of_deriv
      (fun u ↦ ((hasDerivAt_pow 4 u).div_const 4).differentiableAt) ?_
    rw [show deriv (fun u : ℝ ↦ u ^ 4 / 4) = fun u : ℝ ↦ u ^ 3 from funext fun u ↦ (by
      convert (hasDerivAt_pow 4 u).div_const 4 using 1; ring : HasDerivAt _ (u ^ 3) u).deriv]
    exact (Odd.strictMono_pow (by decide : Odd 3)).monotone
  have hω_sharp : ∀ μ' : ℝ, μ < μ' → ¬ StrongConvexOn Set.univ μ' ω := fun μ' hμ' hsc ↦ by
    let ε : ℝ := Real.sqrt ((μ' - 1) / 4)
    have hε_sq : ε ^ 2 = (μ' - 1) / 4 := Real.sq_sqrt (by linarith)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by linarith)
    have hconv := hsc.2 (mem_univ ε) (mem_univ (-ε)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, Real.norm_eq_abs] at hconv
    rw [show (1 / 2 : ℝ) * ε + 1 / 2 * -ε = 0 by ring, show ω 0 = 0 by simp [ω],
      show |ε - -ε| = 2 * ε by rw [show ε - -ε = 2 * ε by ring, abs_of_pos (by linarith)],
      show ω (-ε) = ω ε by simp [ω]; ring] at hconv
    have hbound : 1 / 2 * ω ε + 1 / 2 * ω ε - 1 / 2 * (1 / 2) * (μ' / 2 * (2 * ε) ^ 2) =
        ε ^ 2 * ((1 - μ') / 2 + ε ^ 2 / 4) := by dsimp only [ω]; ring
    rw [hbound, hε_sq] at hconv; nlinarith [sq_pos_of_pos hε_pos]
  have hf_eq : f = fun u : ℝ ↦ ‖u‖ ^ 2 / 2 := by ext u; simp [f]
  have hf_hd (u : ℝ) : HasDerivAt f u u := by
    convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
  have hf_grad : gradient f = id := funext fun u ↦ (hasGradientAt_iff_hasFDerivAt.mpr
    ((hf_hd u).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]))).gradient
  have hf_conv : ConvexOn ℝ Set.univ f := Monotone.convexOn_univ_of_deriv
    (fun u ↦ (hf_hd u).differentiableAt)
    (by rw [show deriv f = id from funext fun u ↦ (hf_hd u).deriv]; exact monotone_id)
  have hf_lip : IsGradientLipschitz L f := by
    rw [isGradientLipschitz_iff, hf_grad, hf_eq]
    exact ⟨zero_lt_one, TauCeti.hasLipschitzGrad_half_norm_sq⟩
  have hf_sharp : ∀ L' : ℝ, L' < L → ¬ IsGradientLipschitz L' f := fun L' hL' hlip ↦ by
    rw [isGradientLipschitz_iff, hf_grad, hf_eq] at hlip
    exact TauCeti.not_hasLipschitzGrad_half_norm_sq_of_lt hL' hlip.2
  have hf_ne : (optSet f).Nonempty :=
    ⟨0, mem_optSet_iff.mpr fun y ↦ by dsimp only [f]; norm_num; positivity⟩
  have hx_sub : xStar ∈ bregmanSubdiff ω x := by
    rw [mem_bregmanSubdiff_iff]; intro v
    simp only [ω, x, xStar, RCLike.inner_apply, conj_trivial]
    linarith [show v ^ 2 / 2 + v ^ 4 / 4 - (1 ^ 2 / 2 + 1 ^ 4 / 4 + (v - 1) * 2) =
        1 / 4 * (v - 1) ^ 2 * ((v + 1) ^ 2 + 4) by ring,
      show (0 : ℝ) ≤ 1 / 4 * (v - 1) ^ 2 * ((v + 1) ^ 2 + 4) by positivity]
  have hgrad_ne : gradient f x ≠ 0 := by rw [hf_grad]; simp [x]
  have h0_sub : (0 : ℝ) ∈ bregmanSubdiff ω 0 :=
    mem_bregmanSubdiff_iff.mpr fun v ↦ by dsimp only [ω]; norm_num; positivity
  have hfc0 : fenchelConj ω 0 = 0 := by
    have hfy := ((fenchelYoung_tfae_of_strongConvexOn zero_lt_one hω_sc 0 0).out 1 2).mpr h0_sub
    linarith [show ω 0 = 0 by simp [ω], show ⟪(0 : ℝ), 0⟫_ℝ = 0 by simp]
  have hfc_nn (y : ℝ) : 0 ≤ fenchelConj ω y := by
    have hu := mem_bregmanSubdiff_gradient_fenchelConj zero_lt_one hω_sc y
    have hfy := ((fenchelYoung_tfae_of_strongConvexOn zero_lt_one hω_sc _ y).out 1 2).mpr hu
    have hsub := mem_bregmanSubdiff_iff.mp hu 0
    simp only [RCLike.inner_apply, conj_trivial, zero_sub] at hsub hfy
    linarith [show ω 0 = 0 by simp [ω]]
  have hbeta : dualBeta L f x = 0 := by rw [dualBeta_apply, hf_grad]; simp [L, x]
  have hdual2 : IsDualSol ω L f x xStar 2 := ⟨by norm_num, fun t _ ↦ by
    change dualObj ω L f x xStar 2 ≤ dualObj ω L f x xStar t
    rw [dualObj_apply, dualObj_apply, hbeta, hf_grad]
    simp only [mul_zero, add_zero, id_eq, x, xStar, smul_eq_mul, mul_one, sub_self, hfc0]
    exact hfc_nn (xStar - t)⟩
  refine ⟨zero_lt_one, hω_sc, hω_sharp, hf_conv, hf_lip, hf_sharp, hf_ne, hx_sub, hgrad_ne,
    2, hdual2, by simp [μ, L], fun t ht ↦ ?_⟩
  have hderiv := ((isDualSol_iff_deriv_eq_zero zero_lt_one hω_sc L f x xStar t).mp ht).2
  rw [hf_grad, id_eq, hbeta] at hderiv
  simp only [x, xStar, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial] at hderiv
  have hmem0 := mem_bregmanSubdiff_gradient_fenchelConj zero_lt_one hω_sc (2 - t)
  rw [hderiv] at hmem0
  have hd_ω0 : HasDerivAt ω 0 0 := by
    convert ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).fun_add
      ((hasDerivAt_pow 4 (0 : ℝ)).div_const 4) using 1; norm_num
  have hgrad_ω0 : gradient ω 0 = 0 := (hasGradientAt_iff_hasFDerivAt.mpr
    (hd_ω0.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp))).gradient
  have hsing := bregmanSubdiff_eq_singleton_gradient
    (UniformConvexOn.convexOn hω_sc (fun _ ↦ by positivity)) hd_ω0.differentiableAt
  rw [hsing, hgrad_ω0, mem_singleton_iff] at hmem0; linarith

end ProjectionErratumCounterexample

end Papers.arxiv_2404_09776
