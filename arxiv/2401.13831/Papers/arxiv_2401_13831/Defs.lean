module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Simone Sagratella,
   Valerio Giuseppe Sasso, Vladimir Shikhman, "Scalarization via utility functions in
   multi-objective optimization", arXiv:2401.13831, https://arxiv.org/abs/2401.13831. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions for Utility-Function Scalarization in Multi-Objective Optimization

Core orthant sets, disagreement-level constraint sets, Slater points, extended-real utility
domains, barrier properties, utility monotonicity notions, concavity, and pseudoconcavity for
Lampariello–Sagratella–Sasso–Shikhman (`arXiv:2401.13831`).

## Main declarations

- Orthants: `Papers.arxiv_2401_13831.nonnegOrthant`, `Papers.arxiv_2401_13831.posOrthant`,
  with topological interior and boundary characterizations.
- Disagreement system: `Papers.arxiv_2401_13831.disagFeasibleSet`,
  `Papers.arxiv_2401_13831.SatisfiesDisagSlater`,
  `Papers.arxiv_2401_13831.IsSlaterPoint`,
  `Papers.arxiv_2401_13831.slaterOpenSet`, `Papers.arxiv_2401_13831.slaterSet`.
- Utility scalarization: `Papers.arxiv_2401_13831.effDom`,
  `Papers.arxiv_2401_13831.HasNonnegOrthantDom`,
  `Papers.arxiv_2401_13831.ContinuousOnDom`, `Papers.arxiv_2401_13831.scalarObj`,
  `Papers.arxiv_2401_13831.IsScalarOpt`, `Papers.arxiv_2401_13831.IsBarrierUtility`.
- Monotonicity and generalized concavity: `Papers.arxiv_2401_13831.IsUtilityMonoOn`,
  `Papers.arxiv_2401_13831.IsUtilityWeaklyStrictMonoOn`,
  `Papers.arxiv_2401_13831.IsUtilityStrictMonoOn`,
  `Papers.arxiv_2401_13831.IsConcaveUtility`,
  `Papers.arxiv_2401_13831.IsStrictConcaveUtilityOn`,
  `Papers.arxiv_2401_13831.IsPseudoconcaveRealOn`, including the equivalence with
  differentiable pseudoconcavity and the continuity-quasiconcavity implication.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 2, lines 150–381):
  orthants $\mathbb{R}^m_+$, $\mathbb{R}^m_{++}$, disagreement system `\eqref{eq:ineq}`,
  Slater condition, scalarized problem `\eqref{eq:sobjutil1}`,
  monotonicity definitions, and pseudoconcavity.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology

/-! ### Nonnegative and positive orthants -/

section Orthants

variable (ι : Type*)

/-- The nonnegative orthant `ℝ^ι_+ = {y : ι → ℝ | ∀ j, 0 ≤ y j}`. -/
def nonnegOrthant : Set (ι → ℝ) := {y | ∀ j, 0 ≤ y j}

/-- Definitional equality for `nonnegOrthant`. -/
theorem nonnegOrthant_def : nonnegOrthant ι = {y : ι → ℝ | ∀ j, 0 ≤ y j} := (rfl)

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {ι : Type*} {y : ι → ℝ} :
    y ∈ nonnegOrthant ι ↔ ∀ j, 0 ≤ y j := Iff.rfl

/-- The strictly positive orthant `ℝ^ι_{++} = {y : ι → ℝ | ∀ j, 0 < y j}`. -/
def posOrthant : Set (ι → ℝ) := {y | ∀ j, 0 < y j}

/-- Definitional equality for `posOrthant`. -/
theorem posOrthant_def : posOrthant ι = {y : ι → ℝ | ∀ j, 0 < y j} := (rfl)

/-- Membership characterization for `posOrthant`. -/
@[simp, grind =]
theorem mem_posOrthant_iff {ι : Type*} {y : ι → ℝ} :
    y ∈ posOrthant ι ↔ ∀ j, 0 < y j := Iff.rfl

/-- Every point of `posOrthant ι` belongs to `nonnegOrthant ι`. -/
theorem posOrthant_subset_nonnegOrthant : posOrthant ι ⊆ nonnegOrthant ι :=
  fun _ hy j ↦ (hy j).le

/-- `nonnegOrthant ι` is convex. -/
theorem convex_nonnegOrthant : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ j
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- `posOrthant ι` is convex. -/
theorem convex_posOrthant : Convex ℝ (posOrthant ι) := by
  intro x hx y hy a b ha hb hab j
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy j
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx j)) (mul_nonneg hb (hy j).le)

/-- `nonnegOrthant ι` is closed in the product topology. -/
theorem isClosed_nonnegOrthant : IsClosed (nonnegOrthant ι) := by
  have h : nonnegOrthant ι = ⋂ j : ι, {y : ι → ℝ | 0 ≤ y j} := by ext y; simp
  rw [h]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)

/-- On finite index types `ι`, `posOrthant ι` is open. -/
theorem isOpen_posOrthant {ι : Type*} [Finite ι] : IsOpen (posOrthant ι) := by
  have h : posOrthant ι = ⋂ j : ι, {y : ι → ℝ | 0 < y j} := by ext y; simp
  rw [h]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)

/-- On finite index types `ι`, the topological interior of `nonnegOrthant ι` is `posOrthant ι`. -/
theorem interior_nonnegOrthant_eq {ι : Type*} [Finite ι] :
    interior (nonnegOrthant ι) = posOrthant ι := by
  refine subset_antisymm ?_ (interior_maximal (posOrthant_subset_nonnegOrthant ι) isOpen_posOrthant)
  intro y hy j
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_interior.mp hy
  rw [isOpen_pi_iff] at hU_open
  obtain ⟨I, t, ht, ht_sub⟩ := hU_open y hyU
  classical
  by_cases hj : j ∈ I
  · have ht_nhds : t j ∈ 𝓝 (y j) := (ht j hj).1.mem_nhds (ht j hj).2
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht_nhds
    let z : ι → ℝ := Function.update y j (y j - ε / 2)
    have hz_mem : z ∈ Set.pi (I : Set ι) t := by
      intro k hk
      by_cases hkj : k = j
      · subst hkj; simp only [z, Function.update_self]
        exact hball (Metric.mem_ball.mpr
          (by rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε), hε]))
      · simpa [z, hkj] using (ht k hk).2
    have hz_nn : z ∈ nonnegOrthant ι := hU_sub (ht_sub hz_mem)
    have h0 := hz_nn j
    simp only [z, Function.update_self] at h0
    linarith
  · let z : ι → ℝ := Function.update y j (-1)
    have hz_mem : z ∈ Set.pi (I : Set ι) t := by
      intro k hk
      have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
      simpa [z, hkj] using (ht k hk).2
    have hz_nn : z ∈ nonnegOrthant ι := hU_sub (ht_sub hz_mem)
    have h0 := hz_nn j
    simp only [z, Function.update_self] at h0
    linarith

/-- On finite index types `ι`, the topological frontier of `nonnegOrthant ι` is
`nonnegOrthant ι \ posOrthant ι`. -/
theorem frontier_nonnegOrthant_eq {ι : Type*} [Finite ι] :
    frontier (nonnegOrthant ι) = nonnegOrthant ι \ posOrthant ι := by
  rw [frontier_eq_closure_inter_closure, (isClosed_nonnegOrthant ι).closure_eq,
    closure_compl, interior_nonnegOrthant_eq]
  rfl

end Orthants

/-! ### Disagreement-level constraints and Slater condition -/

section DisagreementSystem

variable {E ι : Type*}

/-- Disagreement-constrained feasible set `F = {x ∈ K | ∀ j, f x j ≤ a j}`, backed by
`TauCeti.ineqFeasibleSet`. -/
def disagFeasibleSet (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) : Set E :=
  TauCeti.ineqFeasibleSet K (fun j x ↦ f x j - a j)

/-- Definitional equality for `disagFeasibleSet`. -/
theorem disagFeasibleSet_def (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    disagFeasibleSet K f a = TauCeti.ineqFeasibleSet K (fun j x ↦ f x j - a j) := (rfl)

/-- Membership characterization for `disagFeasibleSet`. -/
@[simp, grind =]
theorem mem_disagFeasibleSet_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {x : E} :
    x ∈ disagFeasibleSet K f a ↔ x ∈ K ∧ ∀ j, f x j ≤ a j := by
  simp only [disagFeasibleSet, TauCeti.mem_ineqFeasibleSet_iff, sub_nonpos]

/-- `disagFeasibleSet K f a` is contained in `K`. -/
theorem disagFeasibleSet_subset {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} :
    disagFeasibleSet K f a ⊆ K := by
  intro _ hx
  exact (mem_disagFeasibleSet_iff.mp hx).1

/-- Membership in `disagFeasibleSet K f a` is equivalent to `x ∈ K` and
`a - f x ∈ nonnegOrthant ι`. -/
theorem mem_disagFeasibleSet_iff_nonnegOrthant {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {x : E} :
    x ∈ disagFeasibleSet K f a ↔ x ∈ K ∧ a - f x ∈ nonnegOrthant ι := by
  simp only [mem_disagFeasibleSet_iff, mem_nonnegOrthant_iff, Pi.sub_apply, sub_nonneg]

/-- `disagFeasibleSet K f a` is convex when `K` is convex and each `f · j` is convex on `K`. -/
theorem convex_disagFeasibleSet [AddCommMonoid E] [Module ℝ E] {K : Set E} {f : E → ι → ℝ}
    {a : ι → ℝ} (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) :
    Convex ℝ (disagFeasibleSet K f a) :=
  TauCeti.convex_ineqFeasibleSet hK fun j ↦ (hf j).sub (concaveOn_const (a j) hK)

/-- `disagFeasibleSet K f a` is closed when `K` is closed and each `f · j` is continuous on `K`. -/
theorem isClosed_disagFeasibleSet [TopologicalSpace E] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    (hK : IsClosed K) (hf : ∀ j, ContinuousOn (fun x ↦ f x j) K) :
    IsClosed (disagFeasibleSet K f a) := by
  have heq : disagFeasibleSet K f a = K ∩ ⋂ j : ι, (K ∩ {x : E | f x j ≤ a j}) := by
    ext x
    simp only [mem_disagFeasibleSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨hxK, hfa⟩ ↦ ⟨hxK, fun j ↦ ⟨hxK, hfa j⟩⟩, fun ⟨hxK, h⟩ ↦ ⟨hxK, fun j ↦ (h j).2⟩⟩
  rw [heq]
  exact hK.inter (isClosed_iInter fun j ↦
    (hf j).preimage_isClosed_of_isClosed hK isClosed_Iic)

/-- Slater condition for the disagreement inequality system `\eqref{eq:ineq}`, backed by
`TauCeti.HasSlaterCondition`. -/
def SatisfiesDisagSlater (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) : Prop :=
  TauCeti.HasSlaterCondition K (fun j x ↦ f x j - a j)

/-- Definitional equality for `SatisfiesDisagSlater`. -/
theorem satisfiesDisagSlater_def (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    SatisfiesDisagSlater K f a = TauCeti.HasSlaterCondition K (fun j x ↦ f x j - a j) := (rfl)

/-- Characterization of `SatisfiesDisagSlater`. -/
@[simp, grind =]
theorem satisfiesDisagSlater_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} :
    SatisfiesDisagSlater K f a ↔ ∃ xBar ∈ K, ∀ j, f xBar j < a j := by
  simp only [SatisfiesDisagSlater, TauCeti.hasSlaterCondition_iff, sub_neg]

/-- Predicate expressing that `x` is a Slater point for the disagreement system
`\eqref{eq:ineq}`. -/
def IsSlaterPoint (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) (x : E) : Prop :=
  x ∈ K ∧ ∀ j, f x j < a j

/-- Definitional equality for `IsSlaterPoint`. -/
theorem isSlaterPoint_def (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) (x : E) :
    IsSlaterPoint K f a x = (x ∈ K ∧ ∀ j, f x j < a j) := (rfl)

/-- Membership characterization for `IsSlaterPoint`. -/
@[simp, grind =]
theorem isSlaterPoint_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {x : E} :
    IsSlaterPoint K f a x ↔ x ∈ K ∧ ∀ j, f x j < a j := Iff.rfl

/-- Characterization of `IsSlaterPoint` via `posOrthant ι`. -/
theorem isSlaterPoint_iff_posOrthant {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {x : E} :
    IsSlaterPoint K f a x ↔ x ∈ K ∧ a - f x ∈ posOrthant ι := by
  simp only [isSlaterPoint_iff, mem_posOrthant_iff, Pi.sub_apply, sub_pos]

/-- Every Slater point belongs to `disagFeasibleSet K f a`. -/
theorem IsSlaterPoint.mem_disagFeasibleSet {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {x : E}
    (hx : IsSlaterPoint K f a x) : x ∈ disagFeasibleSet K f a := by
  obtain ⟨hxK, hfx⟩ := isSlaterPoint_iff.mp hx
  exact mem_disagFeasibleSet_iff.mpr ⟨hxK, fun j ↦ (hfx j).le⟩

/-- The open Slater set `{x : E | ∀ j, f x j < a j}` in the ambient decision space. -/
def slaterOpenSet (f : E → ι → ℝ) (a : ι → ℝ) : Set E := {x | ∀ j, f x j < a j}

/-- Definitional equality for `slaterOpenSet`. -/
theorem slaterOpenSet_def (f : E → ι → ℝ) (a : ι → ℝ) :
    slaterOpenSet f a = {x : E | ∀ j, f x j < a j} := (rfl)

/-- Membership characterization for `slaterOpenSet`. -/
@[simp, grind =]
theorem mem_slaterOpenSet_iff {f : E → ι → ℝ} {a : ι → ℝ} {x : E} :
    x ∈ slaterOpenSet f a ↔ ∀ j, f x j < a j := Iff.rfl

/-- `slaterOpenSet f a` is open when `ι` is finite and each `f · j` is continuous. -/
theorem isOpen_slaterOpenSet [TopologicalSpace E] [Finite ι] {f : E → ι → ℝ} {a : ι → ℝ}
    (hf : ∀ j, Continuous (fun x ↦ f x j)) : IsOpen (slaterOpenSet f a) := by
  have heq : slaterOpenSet f a = ⋂ j : ι, {x : E | f x j < a j} := by ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (hf j) continuous_const

/-- `slaterOpenSet f a` is convex when each `f · j` is convex on `Set.univ`. -/
theorem convex_slaterOpenSet [AddCommMonoid E] [Module ℝ E] {f : E → ι → ℝ} {a : ι → ℝ}
    (hf : ∀ j, ConvexOn ℝ univ (fun x ↦ f x j)) : Convex ℝ (slaterOpenSet f a) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum j
  have hfj := (hf j).2 (mem_univ x) (mem_univ y) hc₁ hc₂ hsum
  simp only [smul_eq_mul] at hfj
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
  · rw [zero_add] at hsum; subst hsum; simpa using hy j
  · have h1 : c₁ * f x j < c₁ * a j := mul_lt_mul_of_pos_left (hx j) hc₁'
    have h2 : c₂ * f y j ≤ c₂ * a j := mul_le_mul_of_nonneg_left (hy j).le hc₂
    have h3 : c₁ * a j + c₂ * a j = a j := by linear_combination a j * hsum
    linarith

/-- The set of Slater points inside `K`, `{x ∈ K | ∀ j, f x j < a j}`. -/
def slaterSet (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) : Set E :=
  {x | IsSlaterPoint K f a x}

/-- Definitional equality for `slaterSet`. -/
theorem slaterSet_def (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    slaterSet K f a = {x | IsSlaterPoint K f a x} := (rfl)

/-- Membership characterization for `slaterSet`. -/
@[simp, grind =]
theorem mem_slaterSet_iff {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {x : E} :
    x ∈ slaterSet K f a ↔ IsSlaterPoint K f a x := Iff.rfl

/-- `slaterSet K f a` is convex when `K` is convex and each `f · j` is convex on `K`. -/
theorem convex_slaterSet [AddCommMonoid E] [Module ℝ E] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ}
    (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) :
    Convex ℝ (slaterSet K f a) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  refine ⟨hK hx.1 hy.1 hc₁ hc₂ hsum, fun j ↦ ?_⟩
  have hfj := (hf j).2 hx.1 hy.1 hc₁ hc₂ hsum
  simp only [smul_eq_mul] at hfj
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
  · rw [zero_add] at hsum; subst hsum; simpa using hy.2 j
  · have h1 : c₁ * f x j < c₁ * a j := mul_lt_mul_of_pos_left (hx.2 j) hc₁'
    have h2 : c₂ * f y j ≤ c₂ * a j := mul_le_mul_of_nonneg_left (hy.2 j).le hc₂
    have h3 : c₁ * a j + c₂ * a j = a j := by linear_combination a j * hsum
    linarith

end DisagreementSystem

/-! ### Extended-real utilities, scalarized objective, and barrier property -/

section UtilityDefs

variable {E ι : Type*}

/-- Effective domain `{y | u y ≠ ⊥}` (i.e., `{y | ⊥ < u y}`) of an extended-real utility function
`u : X → EReal`. -/
def effDom {X : Type*} (u : X → EReal) : Set X := {y | u y ≠ ⊥}

/-- Definitional equality for `effDom`. -/
theorem effDom_def {X : Type*} (u : X → EReal) : effDom u = {y | u y ≠ ⊥} := (rfl)

/-- Membership characterization for `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {X : Type*} {u : X → EReal} {y : X} : y ∈ effDom u ↔ u y ≠ ⊥ := Iff.rfl

/-- Predicate expressing that `u : (ι → ℝ) → EReal` never takes `+∞` and has effective domain
`nonnegOrthant ι`. -/
def HasNonnegOrthantDom (u : (ι → ℝ) → EReal) : Prop :=
  (∀ y, u y ≠ ⊤) ∧ effDom u = nonnegOrthant ι

/-- Definitional equality for `HasNonnegOrthantDom`. -/
theorem hasNonnegOrthantDom_def (u : (ι → ℝ) → EReal) :
    HasNonnegOrthantDom u = ((∀ y, u y ≠ ⊤) ∧ effDom u = nonnegOrthant ι) := (rfl)

/-- Logical characterization of `HasNonnegOrthantDom`. -/
@[simp, grind =]
theorem hasNonnegOrthantDom_iff {u : (ι → ℝ) → EReal} :
    HasNonnegOrthantDom u ↔ (∀ y, u y ≠ ⊤) ∧ effDom u = nonnegOrthant ι := Iff.rfl

/-- Under `HasNonnegOrthantDom u`, `u y` is finite (`((u y).toReal : EReal) = u y`) whenever
`y ∈ nonnegOrthant ι`, and `u y = ⊥` otherwise. -/
theorem HasNonnegOrthantDom.coe_toReal {u : (ι → ℝ) → EReal} (hu : HasNonnegOrthantDom u)
    {y : ι → ℝ} (hy : y ∈ nonnegOrthant ι) : ((u y).toReal : EReal) = u y := by
  obtain ⟨htop, hdom⟩ := hasNonnegOrthantDom_iff.mp hu
  exact EReal.coe_toReal (htop y) (by simpa [← hdom] using hy)

/-- Under `HasNonnegOrthantDom u`, `u y = ⊥` outside `nonnegOrthant ι`. -/
theorem HasNonnegOrthantDom.eq_bot_of_notMem {u : (ι → ℝ) → EReal} (hu : HasNonnegOrthantDom u)
    {y : ι → ℝ} (hy : y ∉ nonnegOrthant ι) : u y = ⊥ := by
  by_contra hne
  exact hy ((hasNonnegOrthantDom_iff.mp hu).2 ▸ hne)

/-- Continuity of the real values of `u : (ι → ℝ) → EReal` on its effective domain. -/
def ContinuousOnDom [TopologicalSpace E] (u : E → EReal) : Prop :=
  ContinuousOn (fun y ↦ (u y).toReal) (effDom u)

/-- Definitional equality for `ContinuousOnDom`. -/
theorem continuousOnDom_def [TopologicalSpace E] (u : E → EReal) :
    ContinuousOnDom u = ContinuousOn (fun y ↦ (u y).toReal) (effDom u) := (rfl)

/-- The scalarized utility objective `h x = u (a - f x)`. -/
def scalarObj (u : (ι → ℝ) → EReal) (a : ι → ℝ) (f : E → ι → ℝ) (x : E) : EReal :=
  u (a - f x)

/-- Definitional equality for `scalarObj`. -/
theorem scalarObj_def (u : (ι → ℝ) → EReal) (a : ι → ℝ) (f : E → ι → ℝ) (x : E) :
    scalarObj u a f x = u (a - f x) := (rfl)

/-- Evaluation lemma for `scalarObj`. -/
@[simp, grind =]
theorem scalarObj_apply (u : (ι → ℝ) → EReal) (a : ι → ℝ) (f : E → ι → ℝ) (x : E) :
    scalarObj u a f x = u (a - f x) := (rfl)

/-- Under `HasNonnegOrthantDom u`, `effDom (scalarObj u a f)` intersected with `K` equals
`disagFeasibleSet K f a`. -/
theorem HasNonnegOrthantDom.inter_effDom_scalarObj_eq {u : (ι → ℝ) → EReal}
    (hu : HasNonnegOrthantDom u) (K : Set E) (f : E → ι → ℝ) (a : ι → ℝ) :
    K ∩ effDom (scalarObj u a f) = disagFeasibleSet K f a := by
  ext x
  simp only [mem_inter_iff, mem_effDom_iff, scalarObj_apply, mem_disagFeasibleSet_iff_nonnegOrthant]
  exact and_congr_right fun _ ↦ by rw [← mem_effDom_iff, (hasNonnegOrthantDom_iff.mp hu).2]

/-- `xStar` solves the maximization problem `max_{x ∈ K} h x`. -/
def IsScalarOpt (K : Set E) (h : E → EReal) (xStar : E) : Prop :=
  xStar ∈ K ∧ ∀ x ∈ K, h x ≤ h xStar

/-- Definitional equality for `IsScalarOpt`. -/
theorem isScalarOpt_def (K : Set E) (h : E → EReal) (xStar : E) :
    IsScalarOpt K h xStar = (xStar ∈ K ∧ ∀ x ∈ K, h x ≤ h xStar) := (rfl)

/-- Logical characterization of `IsScalarOpt`. -/
@[simp, grind =]
theorem isScalarOpt_iff {K : Set E} {h : E → EReal} {xStar : E} :
    IsScalarOpt K h xStar ↔ xStar ∈ K ∧ ∀ x ∈ K, h x ≤ h xStar := Iff.rfl

/-- Feasibility projection for `IsScalarOpt`. -/
theorem IsScalarOpt.mem {K : Set E} {h : E → EReal} {xStar : E} (hopt : IsScalarOpt K h xStar) :
    xStar ∈ K := (isScalarOpt_iff.mp hopt).1

/-- Optimality projection for `IsScalarOpt`. -/
theorem IsScalarOpt.le {K : Set E} {h : E → EReal} {xStar : E} (hopt : IsScalarOpt K h xStar)
    {x : E} (hx : x ∈ K) : h x ≤ h xStar := (isScalarOpt_iff.mp hopt).2 x hx

/-- Barrier property: `u` has domain `ℝ^ι_+`, equals `(uBar : EReal)` on
`ℝ^ι_+ \ ℝ^ι_{++}`, and is strictly greater than `(uBar : EReal)` on `ℝ^ι_{++}`. -/
def IsBarrierUtility (u : (ι → ℝ) → EReal) (uBar : ℝ) : Prop :=
  HasNonnegOrthantDom u ∧
    (∀ y ∈ nonnegOrthant ι \ posOrthant ι, u y = (uBar : EReal)) ∧
    (∀ y ∈ posOrthant ι, (uBar : EReal) < u y)

/-- Definitional equality for `IsBarrierUtility`. -/
theorem isBarrierUtility_def (u : (ι → ℝ) → EReal) (uBar : ℝ) :
    IsBarrierUtility u uBar =
      (HasNonnegOrthantDom u ∧
        (∀ y ∈ nonnegOrthant ι \ posOrthant ι, u y = (uBar : EReal)) ∧
        (∀ y ∈ posOrthant ι, (uBar : EReal) < u y)) := (rfl)

/-- Logical characterization of `IsBarrierUtility`. -/
@[simp, grind =]
theorem isBarrierUtility_iff {u : (ι → ℝ) → EReal} {uBar : ℝ} :
    IsBarrierUtility u uBar ↔
      HasNonnegOrthantDom u ∧
        (∀ y ∈ nonnegOrthant ι \ posOrthant ι, u y = (uBar : EReal)) ∧
        (∀ y ∈ posOrthant ι, (uBar : EReal) < u y) := Iff.rfl

end UtilityDefs

/-! ### Monotonicity, concavity, and pseudoconcavity of utilities -/

section MonotonicityAndConcavity

variable {ι : Type*}

/-- Monotonicity of `u : (ι → ℝ) → EReal` on `S`: `u y ≤ u (y + δ)` for all `y ∈ S` and
`δ ∈ nonnegOrthant ι` with `y + δ ∈ S`. -/
def IsUtilityMonoOn (u : (ι → ℝ) → EReal) (S : Set (ι → ℝ)) : Prop :=
  ∀ y ∈ S, ∀ δ ∈ nonnegOrthant ι, y + δ ∈ S → u y ≤ u (y + δ)

/-- Definitional equality for `IsUtilityMonoOn`. -/
theorem isUtilityMonoOn_def (u : (ι → ℝ) → EReal) (S : Set (ι → ℝ)) :
    IsUtilityMonoOn u S =
      (∀ y ∈ S, ∀ δ ∈ nonnegOrthant ι, y + δ ∈ S → u y ≤ u (y + δ)) := (rfl)

/-- Characterization of `IsUtilityMonoOn`. -/
@[simp, grind =]
theorem isUtilityMonoOn_iff {u : (ι → ℝ) → EReal} {S : Set (ι → ℝ)} :
    IsUtilityMonoOn u S ↔ ∀ y ∈ S, ∀ δ ∈ nonnegOrthant ι, y + δ ∈ S → u y ≤ u (y + δ) :=
  Iff.rfl

/-- Weakly strict monotonicity of `u : (ι → ℝ) → EReal` on `S`: `u y < u (y + δ)` for all `y ∈ S`
and `δ ∈ posOrthant ι` with `y + δ ∈ S`. -/
def IsUtilityWeaklyStrictMonoOn (u : (ι → ℝ) → EReal) (S : Set (ι → ℝ)) : Prop :=
  ∀ y ∈ S, ∀ δ ∈ posOrthant ι, y + δ ∈ S → u y < u (y + δ)

/-- Definitional equality for `IsUtilityWeaklyStrictMonoOn`. -/
theorem isUtilityWeaklyStrictMonoOn_def (u : (ι → ℝ) → EReal) (S : Set (ι → ℝ)) :
    IsUtilityWeaklyStrictMonoOn u S =
      (∀ y ∈ S, ∀ δ ∈ posOrthant ι, y + δ ∈ S → u y < u (y + δ)) := (rfl)

/-- Characterization of `IsUtilityWeaklyStrictMonoOn`. -/
@[simp, grind =]
theorem isUtilityWeaklyStrictMonoOn_iff {u : (ι → ℝ) → EReal} {S : Set (ι → ℝ)} :
    IsUtilityWeaklyStrictMonoOn u S ↔
      ∀ y ∈ S, ∀ δ ∈ posOrthant ι, y + δ ∈ S → u y < u (y + δ) := Iff.rfl

/-- Strict monotonicity of `u : (ι → ℝ) → EReal` on `S`: `u y < u (y + δ)` for all `y ∈ S` and
nonzero `δ ∈ nonnegOrthant ι` with `y + δ ∈ S`. -/
def IsUtilityStrictMonoOn (u : (ι → ℝ) → EReal) (S : Set (ι → ℝ)) : Prop :=
  ∀ y ∈ S, ∀ δ ∈ nonnegOrthant ι \ ({0} : Set (ι → ℝ)), y + δ ∈ S → u y < u (y + δ)

/-- Definitional equality for `IsUtilityStrictMonoOn`. -/
theorem isUtilityStrictMonoOn_def (u : (ι → ℝ) → EReal) (S : Set (ι → ℝ)) :
    IsUtilityStrictMonoOn u S =
      (∀ y ∈ S, ∀ δ ∈ nonnegOrthant ι \ ({0} : Set (ι → ℝ)), y + δ ∈ S → u y < u (y + δ)) :=
  (rfl)

/-- Characterization of `IsUtilityStrictMonoOn`. -/
@[simp, grind =]
theorem isUtilityStrictMonoOn_iff {u : (ι → ℝ) → EReal} {S : Set (ι → ℝ)} :
    IsUtilityStrictMonoOn u S ↔
      ∀ y ∈ S, ∀ δ ∈ nonnegOrthant ι \ ({0} : Set (ι → ℝ)), y + δ ∈ S → u y < u (y + δ) :=
  Iff.rfl

/-- Strict monotonicity on `S` implies weakly strict monotonicity on `S` when `Nonempty ι`. -/
theorem IsUtilityStrictMonoOn.weaklyStrict [Nonempty ι] {u : (ι → ℝ) → EReal} {S : Set (ι → ℝ)}
    (hu : IsUtilityStrictMonoOn u S) : IsUtilityWeaklyStrictMonoOn u S := by
  intro y hy δ hδ hyd
  have hne : δ ≠ 0 := by
    intro h0
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    have hj := hδ j₀
    rw [h0, Pi.zero_apply] at hj
    exact lt_irrefl _ hj
  exact hu y hy δ ⟨posOrthant_subset_nonnegOrthant ι hδ, hne⟩ hyd

/-- Weakly strict monotonicity on `nonnegOrthant ι` implies monotonicity on `nonnegOrthant ι`
under `HasNonnegOrthantDom u` and `ContinuousOnDom u`. -/
theorem IsUtilityWeaklyStrictMonoOn.mono_of_continuousOn {u : (ι → ℝ) → EReal}
    (hu_dom : HasNonnegOrthantDom u) (hu_cont : ContinuousOnDom u)
    (hu_w : IsUtilityWeaklyStrictMonoOn u (nonnegOrthant ι)) :
    IsUtilityMonoOn u (nonnegOrthant ι) := by
  intro y hy δ hδ hyd
  have hcont_r : ContinuousOn (fun z ↦ (u z).toReal) (nonnegOrthant ι) := by
    simpa [continuousOnDom_def, (hasNonnegOrthantDom_iff.mp hu_dom).2] using hu_cont
  let ones : ι → ℝ := fun _ ↦ 1
  have hlim : Tendsto (fun t : ℝ ↦ (u (y + δ + t • ones)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (u (y + δ)).toReal) := by
    have hmap : Tendsto (fun t : ℝ ↦ y + δ + t • ones)
        (𝓝[>] (0 : ℝ)) (𝓝[nonnegOrthant ι] (y + δ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun t ht j ↦ ?_)⟩
      · have hc : Continuous (fun t : ℝ ↦ y + δ + t • ones) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
        exact add_nonneg (hyd j) (le_of_lt ht)
    exact (hcont_r (y + δ) hyd).tendsto.comp hmap
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (u y).toReal ≤ (u (y + δ + t • ones)).toReal := by
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hpos_step : δ + t • ones ∈ posOrthant ι := fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
      exact add_pos_of_nonneg_of_pos (hδ j) ht
    have hmem : y + (δ + t • ones) ∈ nonnegOrthant ι := fun j ↦
      add_nonneg (hy j) (hpos_step j).le
    have hlt := hu_w y hy (δ + t • ones) hpos_step hmem
    rw [← hu_dom.coe_toReal hy, ← hu_dom.coe_toReal hmem, EReal.coe_lt_coe_iff] at hlt
    simpa [add_assoc] using hlt.le
  have hle_real : (u y).toReal ≤ (u (y + δ)).toReal := ge_of_tendsto hlim hle_ev
  rw [← hu_dom.coe_toReal hy, ← hu_dom.coe_toReal hyd, EReal.coe_le_coe_iff]
  exact hle_real

/-- Strict monotonicity on `S` implies monotonicity on `S`. -/
theorem IsUtilityStrictMonoOn.mono {u : (ι → ℝ) → EReal} {S : Set (ι → ℝ)}
    (hu : IsUtilityStrictMonoOn u S) : IsUtilityMonoOn u S := by
  intro y hy δ hδ hyd
  by_cases h0 : δ = 0
  · subst h0; simp
  · exact (hu y hy δ ⟨hδ, h0⟩ hyd).le

/-- Concavity of an extended-real function `u : X → EReal` (never taking `+∞`): `effDom u` is
convex and `(u ·).toReal` is `ConcaveOn ℝ (effDom u)`. -/
def IsConcaveUtility {X : Type*} [AddCommMonoid X] [Module ℝ X] (u : X → EReal) : Prop :=
  (∀ y, u y ≠ ⊤) ∧ ConcaveOn ℝ (effDom u) (fun y ↦ (u y).toReal)

/-- Definitional equality for `IsConcaveUtility`. -/
theorem isConcaveUtility_def {X : Type*} [AddCommMonoid X] [Module ℝ X] (u : X → EReal) :
    IsConcaveUtility u = ((∀ y, u y ≠ ⊤) ∧ ConcaveOn ℝ (effDom u) (fun y ↦ (u y).toReal)) := (rfl)

/-- Characterization of `IsConcaveUtility`. -/
@[simp, grind =]
theorem isConcaveUtility_iff {X : Type*} [AddCommMonoid X] [Module ℝ X] {u : X → EReal} :
    IsConcaveUtility u ↔ (∀ y, u y ≠ ⊤) ∧ ConcaveOn ℝ (effDom u) (fun y ↦ (u y).toReal) :=
  Iff.rfl

/-- Strict concavity of `u : X → EReal` on a subset `S ⊆ effDom u`. -/
def IsStrictConcaveUtilityOn {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u : X → EReal) (S : Set X) : Prop :=
  (∀ y, u y ≠ ⊤) ∧ S ⊆ effDom u ∧ StrictConcaveOn ℝ S (fun y ↦ (u y).toReal)

/-- Definitional equality for `IsStrictConcaveUtilityOn`. -/
theorem isStrictConcaveUtilityOn_def {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u : X → EReal) (S : Set X) :
    IsStrictConcaveUtilityOn u S =
      ((∀ y, u y ≠ ⊤) ∧ S ⊆ effDom u ∧ StrictConcaveOn ℝ S (fun y ↦ (u y).toReal)) := (rfl)

/-- Characterization of `IsStrictConcaveUtilityOn`. -/
@[simp, grind =]
theorem isStrictConcaveUtilityOn_iff {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {u : X → EReal} {S : Set X} :
    IsStrictConcaveUtilityOn u S ↔
      (∀ y, u y ≠ ⊤) ∧ S ⊆ effDom u ∧ StrictConcaveOn ℝ S (fun y ↦ (u y).toReal) := Iff.rfl

/-- Quantitative pseudoconcavity of a real-valued function `φ : E → ℝ` on a convex set `S`:
whenever `φ y < φ x` with `x, y ∈ S`, there exists `b > 0` such that
`φ y + t * (1 - t) * b ≤ φ ((1 - t) • x + t • y)` for all `t ∈ (0, 1)`. -/
def IsPseudoconcaveRealOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Set E) (φ : E → ℝ) : Prop :=
  Convex ℝ S ∧ ∀ x ∈ S, ∀ y ∈ S, φ y < φ x →
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t < 1 → φ y + t * (1 - t) * b ≤ φ ((1 - t) • x + t • y)

/-- Definitional equality for `IsPseudoconcaveRealOn`. -/
theorem isPseudoconcaveRealOn_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Set E) (φ : E → ℝ) :
    IsPseudoconcaveRealOn S φ =
      (Convex ℝ S ∧ ∀ x ∈ S, ∀ y ∈ S, φ y < φ x →
        ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t < 1 →
          φ y + t * (1 - t) * b ≤ φ ((1 - t) • x + t • y)) := (rfl)

/-- Characterization of `IsPseudoconcaveRealOn`. -/
@[simp, grind =]
theorem isPseudoconcaveRealOn_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {φ : E → ℝ} :
    IsPseudoconcaveRealOn S φ ↔
      Convex ℝ S ∧ ∀ x ∈ S, ∀ y ∈ S, φ y < φ x →
        ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t < 1 →
          φ y + t * (1 - t) * b ≤ φ ((1 - t) • x + t • y) := Iff.rfl

/-- Every concave function on `S` is `IsPseudoconcaveRealOn S`. -/
theorem ConcaveOn.isPseudoconcaveRealOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ S φ) : IsPseudoconcaveRealOn S φ := by
  refine ⟨hφ.1, fun x hx y hy hlt ↦ ⟨φ x - φ y, sub_pos.mpr hlt, fun t ht0 ht1 ↦ ?_⟩⟩
  have hle := hφ.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hle
  have ht1_le : t * (1 - t) ≤ 1 - t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right ht1_le (sub_pos.mpr hlt).le]

/-- Under `IsPseudoconcaveRealOn S φ`, differentiability on `S` yields the directional derivative
criterion `φ y < φ x → 0 < fderiv ℝ φ y (x - y)` (equivalently `fderiv ℝ φ y (x - y) ≤ 0 →
φ x ≤ φ y`). -/
theorem IsPseudoconcaveRealOn.fderiv_pos_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {φ : E → ℝ} (hφ : IsPseudoconcaveRealOn S φ) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hdiff : DifferentiableAt ℝ φ y) (hlt : φ y < φ x) : 0 < fderiv ℝ φ y (x - y) := by
  obtain ⟨b, hb, hstep⟩ := (isPseudoconcaveRealOn_iff.mp hφ).2 x hx y hy hlt
  let g : ℝ → E := fun s ↦ y + s • (x - y)
  let ψ : ℝ → ℝ := fun s ↦ φ (g s)
  have hline : HasDerivAt g (x - y) 0 := by
    simpa [g] using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
  have hg0 : g 0 = y := by simp [g]
  have hdiff0 : HasFDerivAt φ (fderiv ℝ φ y) (g 0) := by rw [hg0]; exact hdiff.hasFDerivAt
  have hψ : HasDerivAt ψ (fderiv ℝ φ y (x - y)) 0 := by
    have hcomp := hdiff0.comp_hasDerivAt (0 : ℝ) hline
    exact hcomp
  have htend : Tendsto (fun s : ℝ ↦ (ψ s - ψ 0) / s) (𝓝[>] 0) (𝓝 (fderiv ℝ φ y (x - y))) := by
    have hlim : Tendsto (slope ψ 0) (𝓝[>] 0) (𝓝 (fderiv ℝ φ y (x - y))) :=
      (hasDerivAt_iff_tendsto_slope.mp hψ).mono_left
        (nhdsWithin_mono 0 fun _ hs ↦ ne_of_gt (mem_Ioi.mp hs))
    refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
    simp [slope_def_field]
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] 0, (1 - s) * b ≤ (ψ s - ψ 0) / s := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have ht0 : 0 < 1 - s := sub_pos.mpr hs.2
    have ht1 : 1 - s < 1 := by linarith [hs.1]
    have hpt : (1 - (1 - s)) • x + (1 - s) • y = g s := by
      dsimp [g]; rw [sub_sub_cancel]; module
    have hval := hstep (1 - s) ht0 ht1
    rw [hpt] at hval
    have hdiff_val : (1 - s) * s * b ≤ ψ s - ψ 0 := by
      have h0 : ψ 0 = φ y := by simp [ψ, g]
      have hs' : ψ s = φ (g s) := rfl
      linarith
    rw [le_div_iff₀ hs.1]
    linarith
  have hlim_b : Tendsto (fun s : ℝ ↦ (1 - s) * b) (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous (fun s : ℝ ↦ (1 - s) * b) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hb.trans_le (le_of_tendsto_of_tendsto hlim_b htend hbound)

/-- Contrapositive first-order optimality criterion for `IsPseudoconcaveRealOn`: if
`fderiv ℝ φ y (x - y) ≤ 0`, then `φ x ≤ φ y`. -/
theorem IsPseudoconcaveRealOn.le_of_fderiv_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {φ : E → ℝ} (hφ : IsPseudoconcaveRealOn S φ) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) (hdiff : DifferentiableAt ℝ φ y) (hfd : fderiv ℝ φ y (x - y) ≤ 0) :
    φ x ≤ φ y := by
  by_contra hlt
  exact not_lt_of_ge hfd (hφ.fderiv_pos_of_lt hx hy hdiff (not_le.mp hlt))

/-- Differentiable characterization of `IsPseudoconcaveRealOn` on convex sets where `φ` is
everywhere differentiable along `S`: `IsPseudoconcaveRealOn S φ` holds iff
`Convex ℝ S ∧ ∀ x ∈ S, ∀ y ∈ S, φ y < φ x → 0 < fderiv ℝ φ y (x - y)`. -/
theorem isPseudoconcaveRealOn_iff_fderiv_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {φ : E → ℝ} (hdiff : ∀ z ∈ S, DifferentiableAt ℝ φ z) :
    IsPseudoconcaveRealOn S φ ↔
      Convex ℝ S ∧ ∀ x ∈ S, ∀ y ∈ S, φ y < φ x → 0 < fderiv ℝ φ y (x - y) := by
  refine ⟨fun h ↦ ⟨(isPseudoconcaveRealOn_iff.mp h).1,
    fun x hx y hy hlt ↦ h.fderiv_pos_of_lt hx hy (hdiff y hy) hlt⟩, ?_⟩
  rintro ⟨hS, hderiv⟩
  refine isPseudoconcaveRealOn_iff.mpr ⟨hS, fun x hx y hy hlt ↦ ?_⟩
  let g : ℝ → E := fun s ↦ y + s • (x - y)
  let ψ : ℝ → ℝ := fun s ↦ φ (g s)
  have hg_mem : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ S := fun s hs ↦ by
    have heq : g s = (1 - s) • y + s • x := by dsimp [g]; module
    rw [heq]
    exact hS hy hx (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (x - y) s := fun s ↦ by
    simpa [g] using ((hasDerivAt_id s).smul_const (x - y)).const_add y
  have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (fderiv ℝ φ (g s) (x - y)) s := fun s hs ↦
    (hdiff (g s) (hg_mem s hs)).hasFDerivAt.comp_hasDerivAt s (hg_deriv s)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := fun s hs ↦
    (hψ_deriv s hs).continuousAt.continuousWithinAt
  have hψ0_pos : 0 < fderiv ℝ φ y (x - y) := hderiv x hx y hy hlt
  have hgt : ∀ s ∈ Ioc (0 : ℝ) 1, ψ 0 < ψ s := by
    intro s hs
    by_contra hle; push Not at hle
    have hs_lt : s < 1 := lt_of_le_of_ne hs.2 fun h1 ↦ by
      rw [h1] at hle; simp [ψ, g] at hle; linarith
    have ht0_ex : ∃ t₀ ∈ Ioo (0 : ℝ) s, ψ 0 < ψ t₀ := by
      have htend : Tendsto (fun t : ℝ ↦ (ψ t - ψ 0) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ φ y (x - y))) := by
        have h0 := hψ_deriv 0 (left_mem_Icc.mpr zero_le_one)
        simp only [g, zero_smul, add_zero] at h0
        have hlim : Tendsto (slope ψ 0) (𝓝[>] 0) (𝓝 (fderiv ℝ φ y (x - y))) :=
          (hasDerivAt_iff_tendsto_slope.mp h0).mono_left
            (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
        refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
        simp [slope_def_field]
      have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (ψ t - ψ 0) / t := htend (Ioi_mem_nhds hψ0_pos)
      have hinter : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (ψ t - ψ 0) / t ∧ t ∈ Ioo 0 s :=
        hpos_ev.and (Ioo_mem_nhdsGT hs.1)
      obtain ⟨t₀, hval, ht₀_lt⟩ := hinter.exists
      exact ⟨t₀, ht₀_lt, by have := (lt_div_iff₀ ht₀_lt.1).mp (by simpa using hval); linarith⟩
    obtain ⟨t₀, ht₀, hψt₀⟩ := ht0_ex
    obtain ⟨tStar, htStar_mem, htStar_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨s, ht₀.2.le, hs_lt.le⟩ (hψ_cont.mono (Icc_subset_Icc ht₀.1.le le_rfl))
    have htStar_le_s : ψ tStar ≤ ψ s := htStar_min ⟨ht₀.2.le, hs_lt.le⟩
    have htStar_lt_t₀ : ψ tStar < ψ t₀ := htStar_le_s.trans_lt (hle.trans_lt hψt₀)
    have htStar_lt_one : ψ tStar < ψ 1 := by
      refine htStar_le_s.trans_lt (hle.trans_lt ?_)
      simpa [ψ, g] using hlt
    have htStar_ne_t₀ : tStar ≠ t₀ := fun h ↦ by
      rw [h] at htStar_lt_t₀; exact lt_irrefl _ htStar_lt_t₀
    have htStar_ne_one : tStar ≠ 1 := fun h ↦ by
      rw [h] at htStar_lt_one; exact lt_irrefl _ htStar_lt_one
    have htStar_Ioo : tStar ∈ Ioo t₀ 1 :=
      ⟨lt_of_le_of_ne htStar_mem.1 htStar_ne_t₀.symm, lt_of_le_of_ne htStar_mem.2 htStar_ne_one⟩
    have hlocMin : IsLocalMin ψ tStar :=
      (htStar_min.isLocalMin (Icc_mem_nhds htStar_Ioo.1 htStar_Ioo.2))
    have hd0 : fderiv ℝ φ (g tStar) (x - y) = 0 :=
      (hψ_deriv tStar ⟨ht₀.1.le.trans htStar_mem.1, htStar_mem.2⟩).deriv ▸
        hlocMin.deriv_eq_zero
    have hg_lt : φ (g tStar) < φ x := by
      have : ψ tStar < ψ 1 := htStar_lt_one
      simpa [ψ, g] using this
    have hpos_star : 0 < fderiv ℝ φ (g tStar) (x - g tStar) :=
      hderiv x hx (g tStar) (hg_mem tStar ⟨ht₀.1.le.trans htStar_mem.1, htStar_mem.2⟩) hg_lt
    have heq_dir : x - g tStar = (1 - tStar) • (x - y) := by dsimp [g]; module
    rw [heq_dir, map_smul, smul_eq_mul, hd0, mul_zero] at hpos_star
    exact lt_irrefl 0 hpos_star
  let q : ℝ → ℝ := fun s ↦ if s = 0 then fderiv ℝ φ y (x - y) else (ψ s - ψ 0) / s
  have hq_cont : ContinuousOn q (Icc 0 1) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have htend : Tendsto q (𝓝[>] 0) (𝓝 (q 0)) := by
        have h0 := hψ_deriv 0 (left_mem_Icc.mpr zero_le_one)
        simp only [g, zero_smul, add_zero] at h0
        have hlim : Tendsto (slope ψ 0) (𝓝[>] 0) (𝓝 (q 0)) := by
          have hq0 : q 0 = fderiv ℝ φ y (x - y) := by simp [q]
          rw [hq0]
          exact (hasDerivAt_iff_tendsto_slope.mp h0).mono_left
            (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
        refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
        simp [q, ne_of_gt ht, slope_def_field]
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
      refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hε
      · exact hball ht_pos hdist
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hratio : ContinuousAt (fun t : ℝ ↦ (ψ t - ψ 0) / t) s :=
        ((hψ_deriv s hs).continuousAt.sub continuousAt_const).div continuousAt_id hs0
      have heq : q =ᶠ[𝓝 s] fun t : ℝ ↦ (ψ t - ψ 0) / t := by
        filter_upwards [Ioi_mem_nhds hs_pos] with t ht
        simp [q, ne_of_gt ht]
      exact (hratio.congr heq.symm).continuousWithinAt
  have hq_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < q s := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simpa [q] using hψ0_pos
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      simpa [q, hs0] using div_pos (sub_pos.mpr (hgt s ⟨hs_pos, hs.2⟩)) hs_pos
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hq_cont
  refine ⟨q m, hq_pos m hm_mem, fun t ht0 ht1 ↦ ?_⟩
  have hs_mem : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht1.le, by linarith⟩
  have hs_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hm_le : q m ≤ q (1 - t) := hm_min hs_mem
  have hq_eq : q (1 - t) = (ψ (1 - t) - ψ 0) / (1 - t) := by simp [q, hs_pos.ne']
  rw [hq_eq, le_div_iff₀ hs_pos] at hm_le
  have hpt : (1 - t) • x + t • y = g (1 - t) := by dsimp [g]; module
  have hψ0 : ψ 0 = φ y := by simp [ψ, g]
  have hψ1t : ψ (1 - t) = φ ((1 - t) • x + t • y) := by rw [hpt]
  rw [hψ0, hψ1t] at hm_le
  have hqm : 0 < q m := hq_pos m hm_mem
  have hmul : t * (1 - t) * q m ≤ q m * (1 - t) := by
    calc t * (1 - t) * q m = t * (q m * (1 - t)) := by ring
      _ ≤ 1 * (q m * (1 - t)) := mul_le_mul_of_nonneg_right ht1.le (mul_nonneg hqm.le hs_pos.le)
      _ = q m * (1 - t) := one_mul _
  linarith

/-- A continuous function satisfying `IsPseudoconcaveRealOn S φ` is `QuasiconcaveOn ℝ S φ`. -/
theorem IsPseudoconcaveRealOn.quasiconcaveOn_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {φ : E → ℝ} (hφ : IsPseudoconcaveRealOn S φ)
    (hcont : ContinuousOn φ S) : QuasiconcaveOn ℝ S φ := by
  obtain ⟨hS, hpseudo⟩ := isPseudoconcaveRealOn_iff.mp hφ
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simp
    · let z := a • x + b • y
      have hz_mem : z ∈ S := hS hx hy ha hb hab
      have ha_lt1 : 0 < 1 - a := by linarith
      have hb_lt1 : 0 < 1 - b := by linarith
      rcases lt_trichotomy (φ x) (φ y) with hxy | hxy | hyx
      · obtain ⟨c, hc, hstep⟩ := hpseudo y hy x hx hxy
        have hstep_b := hstep a ha' (by linarith)
        have hz_eq : (1 - a) • y + a • x = z := by
          dsimp [z]; rw [show (1 - a : ℝ) = b by linarith, add_comm]
        rw [hz_eq] at hstep_b
        have hmin : min (φ x) (φ y) = φ x := min_eq_left hxy.le
        have hpos : 0 < a * (1 - a) * c := by positivity
        linarith
      · by_contra hlt; push Not at hlt
        have hz_lt : φ z < φ y := by linarith [lt_min_iff.mp hlt]
        let γ : ℝ → E := fun t ↦ (1 - t) • z + t • y
        have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
          hS hz_mem hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
        have hγ_cont : ContinuousOn (fun t ↦ φ (γ t)) (Icc 0 1) := by
          refine hcont.comp ?_ hγ_mem
          exact (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).continuousOn
        have hmid_val : (φ z + φ y) / 2 ∈ Icc (φ (γ 0)) (φ (γ 1)) := by
          simp only [γ, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add]
          exact ⟨by linarith, by linarith⟩
        obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc zero_le_one hγ_cont hmid_val
        have ht₁_pos : 0 < t₁ := by
          by_contra ht₁0; have : t₁ = 0 := le_antisymm (not_lt.mp ht₁0) ht₁_mem.1
          subst this; simp [γ] at ht₁_eq; linarith
        have ht₁_lt1 : t₁ < 1 := by
          by_contra ht₁1; have : t₁ = 1 := le_antisymm ht₁_mem.2 (not_lt.mp ht₁1)
          subst this; simp [γ] at ht₁_eq; linarith
        let w := γ t₁
        have hw_mem : w ∈ S := hγ_mem t₁ ht₁_mem
        have hw_lt : φ w < φ x := by dsimp [w]; linarith
        have hz_lt_w : φ z < φ w := by dsimp [w]; linarith
        let d : ℝ := b + t₁ * a
        have hd_pos : 0 < d := by positivity
        let r : ℝ := b / d
        have hr0 : 0 < r := div_pos hb' hd_pos
        have hr1 : r < 1 := (div_lt_one hd_pos).mpr (by dsimp [d]; nlinarith)
        have hz_comb : (1 - r) • x + r • w = z := by
          have hd_eq : d = b + t₁ * a := rfl
          have hr_sub : 1 - r = (t₁ * a) / d := by dsimp [r]; rw [hd_eq]; field_simp; ring
          have ha_eq : (t₁ * a) / d + (b / d) * ((1 - t₁) * a) = a := by
            have hnum : t₁ + b * (1 - t₁) = d := by rw [hd_eq]; linear_combination -t₁ * hab
            calc (t₁ * a) / d + (b / d) * ((1 - t₁) * a)
                = ((t₁ + b * (1 - t₁)) * a) / d := by ring
              _ = (d * a) / d := by rw [hnum]
              _ = a := mul_div_cancel_left₀ a hd_pos.ne'
          have hb_eq : (b / d) * ((1 - t₁) * b + t₁) = b := by
            have hba : (1 - t₁) * b + t₁ = d := by rw [hd_eq]; linear_combination -t₁ * hab
            rw [hba, div_mul_cancel₀ b hd_pos.ne']
          calc (1 - r) • x + r • w
              = ((t₁ * a) / d) • x + (b / d) • ((1 - t₁) • (a • x + b • y) + t₁ • y) := by
                rw [hr_sub]
            _ = ((t₁ * a) / d + (b / d) * ((1 - t₁) * a)) • x +
                  ((b / d) * ((1 - t₁) * b + t₁)) • y := by module
            _ = z := by rw [ha_eq, hb_eq]
        obtain ⟨c, hc, hstep⟩ := hpseudo x hx w hw_mem hw_lt
        have hstep_r := hstep r hr0 hr1
        rw [hz_comb] at hstep_r
        have hr_lt1 : 0 < 1 - r := sub_pos.mpr hr1
        have hpos : 0 < r * (1 - r) * c := by positivity
        linarith
      · obtain ⟨c, hc, hstep⟩ := hpseudo x hx y hy hyx
        have hstep_b := hstep b hb' (by linarith)
        have hz_eq : (1 - b) • x + b • y = z := by
          dsimp [z]; rw [show (1 - b : ℝ) = a by linarith]
        rw [hz_eq] at hstep_b
        have hmin : min (φ x) (φ y) = φ y := min_eq_right hyx.le
        have hpos : 0 < b * (1 - b) * c := by positivity
        linarith

end MonotonicityAndConcavity

end Papers.arxiv_2401_13831
