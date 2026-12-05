module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Supports, Averaging Functionals, Regularity, and Unisolvence

Foundational support carriers, averaging functionals, and regularity/unisolvence predicates for
univariate nodal, segmental (histopolation), and combined nodal-segmental polynomial interpolation
on `[-1, 1]`, formalizing the setup of Ludovico Bruni Bruno and Wolfgang Erb, *The Fekete problem
in segmental polynomial interpolation* (`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.Support`: a support `[\alpha, \beta] \subseteq [-1, 1]`, unifying
  single nodes (`\alpha = \beta`, `Support.IsNode`) and non-degenerate segments (`\alpha < \beta`,
  `Support.IsSegment`), with normalized average `Support.avg` and unnormalized integral
  `Support.rawIntegral`.
* `Papers.arxiv_2403_09378.nodeSupports`, `Papers.arxiv_2403_09378.concatSupports`: canonical
  nodal and concatenated support families.
* `Papers.arxiv_2403_09378.IsPureNodal`, `Papers.arxiv_2403_09378.IsPureSegmental`,
  `Papers.arxiv_2403_09378.IsMixedSupport`, `Papers.arxiv_2403_09378.IsRegular`,
  `Papers.arxiv_2403_09378.IsUnisolvent`: classes `(A1)`–`(A3)`, regular support configurations,
  and polynomial unisolvence on `Polynomial.degreeLE ℝ (r - 1 : ℕ)`.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Support classes `(A1)`–`(A3)` and endpoint limits (`\label{prop:allshrinking}`,
  `main.tex:258-278`): `Support`, `Support.avg`, `Support.rawIntegral`, `Support.tendsto_avg`,
  `IsPureNodal`, `IsPureSegmental`, `IsMixedSupport`.
* Regularity and polynomial unisolvence (`\label{def:unisolvence}`, `main.tex:302-309`):
  `IsRegular`, `IsUnisolvent`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378

/-! ### 1. Supports on `[-1, 1]` and Averaging Functionals -/

/-- A support `a = [\alpha, \beta] \subseteq [-1, 1]` for univariate nodal-segmental polynomial
interpolation: single nodes correspond to `\alpha = \beta` (`|a| = 0`), while proper segments
correspond to `\alpha < \beta` (`|a| > 0`). -/
@[ext]
structure Support where
  /-- Left endpoint `\alpha` of the support `[\alpha, \beta]`. -/
  left : ℝ
  /-- Right endpoint `\beta` of the support `[\alpha, \beta]`. -/
  right : ℝ
  /-- Lower bound `-1 ≤ left`. -/
  neg_one_le_left : -1 ≤ left
  /-- Endpoint order `left ≤ right`. -/
  left_le_right : left ≤ right
  /-- Upper bound `right ≤ 1`. -/
  right_le_one : right ≤ 1

/-- Left endpoint of `a : Support` lies in `[-1, 1]`. -/
theorem Support.left_mem_Icc (a : Support) : a.left ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨a.neg_one_le_left, a.left_le_right.trans a.right_le_one⟩

/-- Right endpoint of `a : Support` lies in `[-1, 1]`. -/
theorem Support.right_mem_Icc (a : Support) : a.right ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨a.neg_one_le_left.trans a.left_le_right, a.right_le_one⟩

/-- Underlying closed interval `[\alpha, \beta] \subseteq \mathbb{R}` of a support. -/
def Support.toSet (a : Support) : Set ℝ := Set.Icc a.left a.right

theorem Support.toSet_def (a : Support) : a.toSet = Set.Icc a.left a.right := by rfl

@[simp]
theorem Support.mem_toSet_iff (a : Support) {x : ℝ} :
    x ∈ a.toSet ↔ a.left ≤ x ∧ x ≤ a.right := by rfl

/-- Every support interval is contained in `[-1, 1]`. -/
theorem Support.toSet_subset_Icc (a : Support) : a.toSet ⊆ Set.Icc (-1 : ℝ) 1 :=
  fun _ hx ↦ ⟨a.neg_one_le_left.trans hx.1, hx.2.trans a.right_le_one⟩

/-- Open interior `(\alpha, \beta)` of a support (empty when `a` is a single node). -/
def Support.interiorSet (a : Support) : Set ℝ := Set.Ioo a.left a.right

theorem Support.interiorSet_def (a : Support) : a.interiorSet = Set.Ioo a.left a.right := by rfl

@[simp]
theorem Support.mem_interiorSet_iff (a : Support) {x : ℝ} :
    x ∈ a.interiorSet ↔ a.left < x ∧ x < a.right := by rfl

/-- Euclidean length `|a| = \beta - \alpha \ge 0` of a support. -/
def Support.length (a : Support) : ℝ := a.right - a.left

theorem Support.length_def (a : Support) : a.length = a.right - a.left := by rfl

/-- Support length is nonnegative. -/
theorem Support.length_nonneg (a : Support) : 0 ≤ a.length :=
  sub_nonneg.mpr a.left_le_right

/-- Support length on `[-1, 1]` is at most `2`. -/
theorem Support.length_le_two (a : Support) : a.length ≤ 2 := by
  have h1 := a.neg_one_le_left
  have h2 := a.right_le_one
  rw [Support.length]
  linarith

/-- Predicate asserting that `a : Support` is a single node (`\alpha = \beta`, i.e. `|a| = 0`). -/
def Support.IsNode (a : Support) : Prop := a.left = a.right

theorem Support.isNode_def (a : Support) : a.IsNode = (a.left = a.right) := by rfl

@[simp]
theorem Support.isNode_iff (a : Support) : a.IsNode ↔ a.left = a.right := by rfl

/-- A support is a node if and only if its length vanishes. -/
theorem Support.isNode_iff_length_eq_zero (a : Support) : a.IsNode ↔ a.length = 0 := by
  rw [Support.isNode_iff, Support.length, sub_eq_zero, eq_comm]

/-- Predicate asserting that `a : Support` is a proper segment (`\alpha < \beta`, `|a| > 0`). -/
def Support.IsSegment (a : Support) : Prop := a.left < a.right

theorem Support.isSegment_def (a : Support) : a.IsSegment = (a.left < a.right) := by rfl

@[simp]
theorem Support.isSegment_iff (a : Support) : a.IsSegment ↔ a.left < a.right := by rfl

/-- A support is a proper segment if and only if its length is strictly positive. -/
theorem Support.isSegment_iff_length_pos (a : Support) : a.IsSegment ↔ 0 < a.length := by
  rw [Support.isSegment_iff, Support.length, sub_pos]

/-- Every support is either a single node or a proper segment. -/
theorem Support.isNode_or_isSegment (a : Support) : a.IsNode ∨ a.IsSegment :=
  eq_or_lt_of_le a.left_le_right

/-- No support is simultaneously a node and a proper segment. -/
theorem Support.not_isNode_and_isSegment (a : Support) : ¬ (a.IsNode ∧ a.IsSegment) :=
  fun ⟨h1, h2⟩ ↦ h2.ne h1

/-- Two proper segments overlap at most in their endpoints if and only if their open interiors
are disjoint. -/
theorem Support.disjoint_interiorSet_iff (a b : Support) (ha : a.IsSegment) (hb : b.IsSegment) :
    Disjoint a.interiorSet b.interiorSet ↔
      (a.right ≤ b.left ∨ b.right ≤ a.left) := by
  rw [Support.isSegment_iff] at ha hb
  constructor
  · intro h
    by_contra! hlt
    have hm : max a.left b.left < min a.right b.right :=
      max_lt (lt_min ha hlt.2) (lt_min hlt.1 hb)
    obtain ⟨z, hz1, hz2⟩ := exists_between hm
    exact Set.disjoint_left.mp h
      ⟨lt_of_le_of_lt (le_max_left _ _) hz1, lt_of_lt_of_le hz2 (min_le_left _ _)⟩
      ⟨lt_of_le_of_lt (le_max_right _ _) hz1, lt_of_lt_of_le hz2 (min_le_right _ _)⟩
  · intro h
    rw [Set.disjoint_left]
    rintro x ⟨hax1, hax2⟩ ⟨hbx1, hbx2⟩
    rcases h with hab | hba <;> linarith

/-- Two proper segments have intersection contained in their shared endpoints if and only if their
open interiors are disjoint. -/
theorem Support.inter_toSet_subset_endpoints_iff (a b : Support) (ha : a.IsSegment)
    (hb : b.IsSegment) :
    a.toSet ∩ b.toSet ⊆ {a.left, a.right} ∩ {b.left, b.right} ↔
      Disjoint a.interiorSet b.interiorSet := by
  rw [a.disjoint_interiorSet_iff b ha hb]
  rw [Support.isSegment_iff] at ha hb
  constructor
  · intro hsub
    by_contra! hlt
    have hm : max a.left b.left < min a.right b.right :=
      max_lt (lt_min ha hlt.2) (lt_min hlt.1 hb)
    obtain ⟨z, hz1, hz2⟩ := exists_between hm
    have hz_in : z ∈ a.toSet ∩ b.toSet :=
      ⟨⟨(le_max_left _ _).trans hz1.le, hz2.le.trans (min_le_left _ _)⟩,
       ⟨(le_max_right _ _).trans hz1.le, hz2.le.trans (min_le_right _ _)⟩⟩
    have hz_end := (hsub hz_in).1
    rcases hz_end with rfl | rfl
    · exact not_lt_of_ge (le_max_left a.left b.left) hz1
    · exact not_lt_of_ge (min_le_left a.right b.right) hz2
  · rintro (hab | hba) x ⟨⟨hax1, hax2⟩, ⟨hbx1, hbx2⟩⟩
    · have hx1 : x = a.right := le_antisymm hax2 (hab.trans hbx1)
      have hx2 : x = b.left := le_antisymm (hax2.trans hab) hbx1
      exact ⟨Or.inr hx1, Or.inl hx2⟩
    · have hx1 : x = a.left := le_antisymm (hbx2.trans hba) hax1
      have hx2 : x = b.right := le_antisymm hbx2 (hba.trans hax1)
      exact ⟨Or.inl hx1, Or.inr hx2⟩

/-- Point support `[\xi, \xi]` associated with a node `\xi \in [-1, 1]`. -/
def Support.node (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) : Support :=
  ⟨ξ, ξ, hξ.1, le_refl ξ, hξ.2⟩

theorem Support.node_def (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    Support.node ξ hξ = ⟨ξ, ξ, hξ.1, le_refl ξ, hξ.2⟩ := by rfl

@[simp]
theorem Support.node_left (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    (Support.node ξ hξ).left = ξ := by rfl

@[simp]
theorem Support.node_right (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    (Support.node ξ hξ).right = ξ := by rfl

@[simp]
theorem Support.node_length (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    (Support.node ξ hξ).length = 0 := by
  rw [Support.length_def, Support.node_left, Support.node_right, sub_self]

theorem Support.isNode_node (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    (Support.node ξ hξ).IsNode := by
  rw [Support.isNode_iff, Support.node_left, Support.node_right]

/-- Segment constructor from endpoints `-1 ≤ α ≤ β ≤ 1`. -/
def Support.seg (α β : ℝ) (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) : Support :=
  ⟨α, β, hα, hαβ, hβ⟩

theorem Support.seg_def (α β : ℝ) (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Support.seg α β hα hαβ hβ = ⟨α, β, hα, hαβ, hβ⟩ := by rfl

@[simp]
theorem Support.seg_left (α β : ℝ) (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    (Support.seg α β hα hαβ hβ).left = α := by rfl

@[simp]
theorem Support.seg_right (α β : ℝ) (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    (Support.seg α β hα hαβ hβ).right = β := by rfl

@[simp]
theorem Support.seg_length (α β : ℝ) (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    (Support.seg α β hα hαβ hβ).length = β - α := by rfl

/-- Normalized average functional `\frac{1}{|a|} \int_a f(x)\, \mathrm{d}x` on
`C(Set.Icc (-1 : ℝ) 1, ℝ)`, unified continuously across nodes (`f(\alpha)`) and segments via
`\int_0^1 f((1 - t)\alpha + t\beta)\, \mathrm{d}t`. -/
def Support.avg (a : Support) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    f (Set.projIcc (-1) 1 (by norm_num) ((1 - t) * a.left + t * a.right))

theorem Support.avg_def (a : Support) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    a.avg f = ∫ t in (0 : ℝ)..1,
      f (Set.projIcc (-1) 1 (by norm_num) ((1 - t) * a.left + t * a.right)) := by rfl

/-- Unnormalized integral `\int_{\alpha}^{\beta} f(x)\, \mathrm{d}x` of `f` over a support `a`
(vanishing when `a` is a single node). -/
def Support.rawIntegral (a : Support) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ℝ :=
  ∫ x in a.left..a.right, f (Set.projIcc (-1) 1 (by norm_num) x)

theorem Support.rawIntegral_def (a : Support) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    a.rawIntegral f = ∫ x in a.left..a.right, f (Set.projIcc (-1) 1 (by norm_num) x) := by rfl

private lemma continuous_comp_projIcc (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Continuous (fun x : ℝ ↦ f (Set.projIcc (-1) 1 (by norm_num) x)) :=
  f.continuous.comp continuous_projIcc

/-- On a node support `\alpha = \beta`, `Support.avg` evaluates `f` at the node. -/
theorem Support.avg_of_isNode {a : Support} (ha : a.IsNode) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    a.avg f = f ⟨a.left, a.left_mem_Icc⟩ := by
  have heq_rl : a.right = a.left := ((a.isNode_iff).mp ha).symm
  rw [Support.avg, heq_rl]
  have hconst : ∀ t : ℝ,
      f (Set.projIcc (-1) 1 (by norm_num) ((1 - t) * a.left + t * a.left)) =
        f ⟨a.left, a.left_mem_Icc⟩ := fun t ↦ by
    have hring : (1 - t) * a.left + t * a.left = a.left := by ring
    rw [hring, Set.projIcc_of_mem _ a.left_mem_Icc]
  simp_rw [hconst, intervalIntegral.integral_const]
  simp

@[simp]
theorem Support.avg_node (ξ : ℝ) (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (Support.node ξ hξ).avg f = f ⟨ξ, hξ⟩ :=
  Support.avg_of_isNode (Support.isNode_node ξ hξ) f

/-- Unnormalized integral equals `|a| * a.avg f` for every support `a` (both nodes and segments). -/
theorem Support.rawIntegral_eq_length_mul_avg (a : Support) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    a.rawIntegral f = a.length * a.avg f := by
  rcases a.isNode_or_isSegment with ha | ha
  · rw [Support.rawIntegral, (a.isNode_iff).mp ha, intervalIntegral.integral_same,
      (a.isNode_iff_length_eq_zero).mp ha, zero_mul]
  · rw [Support.isSegment_iff] at ha
    have hlen : a.length ≠ 0 := sub_ne_zero.mpr ha.ne'
    rw [Support.avg]
    have hsub : ∀ t : ℝ, (1 - t) * a.left + t * a.right = a.length * t + a.left :=
      fun t ↦ by rw [Support.length]; ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_comp_mul_add
      (fun x ↦ f (Set.projIcc (-1) 1 (by norm_num) x)) hlen]
    have h0 : a.length * 0 + a.left = a.left := by ring
    have h1 : a.length * 1 + a.left = a.right := by rw [Support.length]; ring
    rw [h0, h1, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlen, one_mul, Support.rawIntegral]

/-- On a proper segment `a` (`\alpha < \beta`), `a.avg f = |a|⁻¹ * \int_\alpha^\beta f`. -/
theorem Support.avg_of_isSegment {a : Support} (ha : a.IsSegment)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    a.avg f = a.length⁻¹ * a.rawIntegral f := by
  have hlen : a.length ≠ 0 := ((a.isSegment_iff_length_pos).mp ha).ne'
  rw [a.rawIntegral_eq_length_mul_avg f, inv_mul_cancel_left₀ hlen]

/-- Polynomial integral formula for `Support.rawIntegral`. -/
@[simp]
theorem Support.rawIntegral_poly (a : Support) (p : ℝ[X]) :
    a.rawIntegral (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      ∫ x in a.left..a.right, p.eval x := by
  rw [Support.rawIntegral]
  refine intervalIntegral.integral_congr ?_
  intro x hx
  dsimp only
  rw [Set.uIcc_of_le a.left_le_right] at hx
  have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := a.toSet_subset_Icc hx
  rw [Set.projIcc_of_mem _ hx']
  simp

/-- Polynomial average formula on a proper segment. -/
theorem Support.avg_poly_of_isSegment {a : Support} (ha : a.IsSegment) (p : ℝ[X]) :
    a.avg (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      a.length⁻¹ * ∫ x in a.left..a.right, p.eval x := by
  rw [a.avg_of_isSegment ha, a.rawIntegral_poly]

@[simp]
theorem Support.avg_zero (a : Support) : a.avg 0 = 0 := by
  simp [Support.avg]

@[simp]
theorem Support.avg_const (a : Support) (c : ℝ) :
    a.avg (ContinuousMap.const (Set.Icc (-1 : ℝ) 1) c) = c := by
  simp [Support.avg]

@[simp]
theorem Support.avg_one (a : Support) : a.avg 1 = 1 :=
  a.avg_const 1

private lemma continuous_avg_integrand (a : Support) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Continuous (fun t : ℝ ↦
      f (Set.projIcc (-1) 1 (by norm_num) ((1 - t) * a.left + t * a.right))) :=
  (continuous_comp_projIcc f).comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

theorem Support.avg_add (a : Support) (f g : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    a.avg (f + g) = a.avg f + a.avg g := by
  rw [Support.avg, Support.avg, Support.avg]
  exact intervalIntegral.integral_add
    ((continuous_avg_integrand a f).intervalIntegrable 0 1)
    ((continuous_avg_integrand a g).intervalIntegrable 0 1)

theorem Support.avg_smul (a : Support) (c : ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    a.avg (c • f) = c * a.avg f := by
  simp only [Support.avg, ContinuousMap.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul]

theorem Support.avg_sub (a : Support) (f g : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    a.avg (f - g) = a.avg f - a.avg g := by
  rw [sub_eq_add_neg, a.avg_add, show -g = (-1 : ℝ) • g by ext; simp, a.avg_smul]
  ring

theorem Support.avg_finsetSum {ι : Type*} (a : Support) (s : Finset ι)
    (f : ι → C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    a.avg (∑ i ∈ s, f i) = ∑ i ∈ s, a.avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, a.avg_add, ih, Finset.sum_insert hjs]

/-- Mean-value / contractivity bound `|a.avg f| ≤ ‖f‖` on `C([-1, 1], ℝ)`. -/
theorem Support.abs_avg_le_norm (a : Support) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    |a.avg f| ≤ ‖f‖ := by
  let g : ℝ → ℝ := fun t ↦
    f (Set.projIcc (-1) 1 (by norm_num) ((1 - t) * a.left + t * a.right))
  rw [Support.avg, ← Real.norm_eq_abs]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := (0 : ℝ))
    (b := 1) (C := ‖f‖) fun t _ ↦
      ContinuousMap.norm_coe_le_norm f
        (Set.projIcc (-1) 1 (by norm_num) ((1 - t) * a.left + t * a.right))
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hint
  exact hint

/-- Continuity of the average functional as endpoints `(a_n.left, a_n.right)` converge to
`(a.left, a.right)`. -/
theorem Support.tendsto_avg {ι : Type*} {l : Filter ι} {an : ι → Support} {a : Support}
    (hleft : Filter.Tendsto (fun n ↦ (an n).left) l (nhds a.left))
    (hright : Filter.Tendsto (fun n ↦ (an n).right) l (nhds a.right))
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Filter.Tendsto (fun n ↦ (an n).avg f) l (nhds (a.avg f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  have evL := (Metric.tendsto_nhds.mp hleft) (δ / 2) (half_pos hδ)
  have evR := (Metric.tendsto_nhds.mp hright) (δ / 2) (half_pos hδ)
  filter_upwards [evL, evR] with n hnL hnR
  rw [Real.dist_eq] at hnL hnR ⊢
  let gn : ℝ → ℝ := fun t ↦
    f (Set.projIcc (-1) 1 (by norm_num) ((1 - t) * (an n).left + t * (an n).right))
  let g0 : ℝ → ℝ := fun t ↦
    f (Set.projIcc (-1) 1 (by norm_num) ((1 - t) * a.left + t * a.right))
  have hsub : (an n).avg f - a.avg f = ∫ t in (0 : ℝ)..1, (gn t - g0 t) :=
    (intervalIntegral.integral_sub
      ((continuous_avg_integrand (an n) f).intervalIntegrable 0 1)
      ((continuous_avg_integrand a f).intervalIntegrable 0 1)).symm
  rw [hsub, ← Real.norm_eq_abs]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖gn t - g0 t‖ ≤ ε / 2 := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rcases ht with ⟨ht0, ht1⟩
    have ht0' : 0 ≤ t := ht0.le
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    let un := Set.projIcc (-1) 1 (by norm_num) ((1 - t) * (an n).left + t * (an n).right)
    let u0 := Set.projIcc (-1) 1 (by norm_num) ((1 - t) * a.left + t * a.right)
    have hun_mem : (1 - t) * (an n).left + t * (an n).right ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 := (an n).neg_one_le_left; have h2 := (an n).left_le_right
      have h3 := (an n).right_le_one
      exact ⟨by nlinarith, by nlinarith⟩
    have hu0_mem : (1 - t) * a.left + t * a.right ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 := a.neg_one_le_left; have h2 := a.left_le_right; have h3 := a.right_le_one
      exact ⟨by nlinarith, by nlinarith⟩
    have hun_val : (un : ℝ) = (1 - t) * (an n).left + t * (an n).right :=
      congrArg Subtype.val (Set.projIcc_of_mem _ hun_mem)
    have hu0_val : (u0 : ℝ) = (1 - t) * a.left + t * a.right :=
      congrArg Subtype.val (Set.projIcc_of_mem _ hu0_mem)
    have hdu : dist un u0 < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, hun_val, hu0_val]
      have hlin_eq : ((1 - t) * (an n).left + t * (an n).right) -
          ((1 - t) * a.left + t * a.right) =
          (1 - t) * ((an n).left - a.left) + t * ((an n).right - a.right) := by ring
      rw [hlin_eq]
      calc |(1 - t) * ((an n).left - a.left) + t * ((an n).right - a.right)|
          ≤ |(1 - t) * ((an n).left - a.left)| + |t * ((an n).right - a.right)| := abs_add_le _ _
        _ = (1 - t) * |(an n).left - a.left| + t * |(an n).right - a.right| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0']
        _ ≤ (1 - t) * (δ / 2) + t * (δ / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hnL.le h1t)
              (mul_le_mul_of_nonneg_left hnR.le ht0')
        _ = δ / 2 := by ring
        _ < δ := half_lt_self hδ
    have hfu := hdist hdu
    rw [Real.dist_eq] at hfu
    rw [Real.norm_eq_abs]
    exact hfu.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t ↦ gn t - g0 t)
    (a := (0 : ℝ)) (b := 1) (C := ε / 2) hpt
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hint
  exact lt_of_le_of_lt hint (half_lt_self hε)

/-! ### 2. Canonical Support Families and Regularity / Unisolvence -/

/-- Family of `r` pure node supports associated with `\xi : \mathrm{Fin}\, r \to [-1, 1]`. -/
def nodeSupports {r : ℕ} (ξ : Fin r → ℝ) (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) :
    Fin r → Support :=
  fun i ↦ Support.node (ξ i) (hξ i)

theorem nodeSupports_def {r : ℕ} (ξ : Fin r → ℝ) (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) :
    nodeSupports ξ hξ = fun i ↦ Support.node (ξ i) (hξ i) := by rfl

@[simp]
theorem nodeSupports_apply {r : ℕ} (ξ : Fin r → ℝ) (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1)
    (i : Fin r) :
    nodeSupports ξ hξ i = Support.node (ξ i) (hξ i) := by rfl

/-- Family of `r` concatenated supports `s_i = [\xi_i, \xi_{i+1}]` built from a monotone tuple
`-1 ≤ ξ_0 ≤ ξ_1 ≤ … ≤ ξ_r ≤ 1` (allowing collapsed endpoint nodes as in the normalized Fekete
problem). -/
def concatSupports {r : ℕ} (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ) : Fin r → Support :=
  fun i ↦ Support.seg (ξ i.castSucc) (ξ i.succ) (hmem i.castSucc).1
    (hmono (Fin.castSucc_le_succ i)) (hmem i.succ).2

theorem concatSupports_def {r : ℕ} (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ) :
    concatSupports ξ hmem hmono = fun i ↦
      Support.seg (ξ i.castSucc) (ξ i.succ) (hmem i.castSucc).1
        (hmono (Fin.castSucc_le_succ i)) (hmem i.succ).2 := by rfl

@[simp]
theorem concatSupports_left {r : ℕ} (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ) (i : Fin r) :
    (concatSupports ξ hmem hmono i).left = ξ i.castSucc := by rfl

@[simp]
theorem concatSupports_right {r : ℕ} (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ) (i : Fin r) :
    (concatSupports ξ hmem hmono i).right = ξ i.succ := by rfl

@[simp]
theorem concatSupports_length {r : ℕ} (ξ : Fin (r + 1) → ℝ)
    (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) (i : Fin r) :
    (concatSupports ξ hmem hmono i).length = ξ i.succ - ξ i.castSucc := by rfl

/-- Class `(A1)`: pure nodal interpolation where every support has length `0`. -/
def IsPureNodal {r : ℕ} (A : Fin r → Support) : Prop :=
  ∀ i, (A i).IsNode

theorem isPureNodal_def {r : ℕ} (A : Fin r → Support) :
    IsPureNodal A = ∀ i, (A i).IsNode := by rfl

@[simp]
theorem isPureNodal_iff {r : ℕ} (A : Fin r → Support) :
    IsPureNodal A ↔ ∀ i, (A i).IsNode := by rfl

/-- Class `(A2)`: pure segmental interpolation where every support has strictly positive length. -/
def IsPureSegmental {r : ℕ} (A : Fin r → Support) : Prop :=
  ∀ i, (A i).IsSegment

theorem isPureSegmental_def {r : ℕ} (A : Fin r → Support) :
    IsPureSegmental A = ∀ i, (A i).IsSegment := by rfl

@[simp]
theorem isPureSegmental_iff {r : ℕ} (A : Fin r → Support) :
    IsPureSegmental A ↔ ∀ i, (A i).IsSegment := by rfl

/-- Class `(A3)`: genuinely mixed nodal-segmental interpolation containing at least one node and
at least one proper segment. -/
def IsMixedSupport {r : ℕ} (A : Fin r → Support) : Prop :=
  (∃ i, (A i).IsNode) ∧ (∃ i, (A i).IsSegment)

theorem isMixedSupport_def {r : ℕ} (A : Fin r → Support) :
    IsMixedSupport A = ((∃ i, (A i).IsNode) ∧ (∃ i, (A i).IsSegment)) := by rfl

@[simp]
theorem isMixedSupport_iff {r : ℕ} (A : Fin r → Support) :
    IsMixedSupport A ↔ (∃ i, (A i).IsNode) ∧ (∃ i, (A i).IsSegment) := by rfl

/-- Exhaustive trichotomy into `(A1)`, `(A2)`, or `(A3)` for any support family. -/
theorem isPureNodal_or_isPureSegmental_or_isMixedSupport {r : ℕ} (A : Fin r → Support) :
    IsPureNodal A ∨ IsPureSegmental A ∨ IsMixedSupport A := by
  by_cases hN : ∀ i, (A i).IsNode
  · exact Or.inl hN
  · push Not at hN
    obtain ⟨i₀, hi₀⟩ := hN
    have hseg₀ : (A i₀).IsSegment := ((A i₀).isNode_or_isSegment).resolve_left hi₀
    by_cases hS : ∀ i, (A i).IsSegment
    · exact Or.inr (Or.inl hS)
    · push Not at hS
      obtain ⟨j₀, hj₀⟩ := hS
      have hnod₀ : (A j₀).IsNode := ((A j₀).isNode_or_isSegment).resolve_right hj₀
      exact Or.inr (Or.inr ⟨⟨j₀, hnod₀⟩, ⟨i₀, hseg₀⟩⟩)

/-- Regularity of a support family `A = \mathcal{X} \cup \mathcal{S}`:
(i) nodes in `\mathcal{X}` are pairwise distinct;
(ii) segments in `\mathcal{S}` overlap at most in their endpoints (disjoint open interiors);
(iii) nodes in `\mathcal{X}` do not lie in the open interior of any segment in `\mathcal{S}`. -/
def IsRegular {r : ℕ} (A : Fin r → Support) : Prop :=
  (∀ ⦃i j : Fin r⦄, (A i).IsNode → (A j).IsNode → i ≠ j → (A i).left ≠ (A j).left) ∧
  (∀ ⦃i j : Fin r⦄, (A i).IsSegment → (A j).IsSegment → i ≠ j →
    Disjoint (A i).interiorSet (A j).interiorSet) ∧
  (∀ ⦃i j : Fin r⦄, (A i).IsNode → (A j).IsSegment → (A i).left ∉ (A j).interiorSet)

theorem isRegular_def {r : ℕ} (A : Fin r → Support) :
    IsRegular A =
      ((∀ ⦃i j : Fin r⦄, (A i).IsNode → (A j).IsNode → i ≠ j → (A i).left ≠ (A j).left) ∧
       (∀ ⦃i j : Fin r⦄, (A i).IsSegment → (A j).IsSegment → i ≠ j →
         Disjoint (A i).interiorSet (A j).interiorSet) ∧
       (∀ ⦃i j : Fin r⦄, (A i).IsNode → (A j).IsSegment → (A i).left ∉ (A j).interiorSet)) := by
  rfl

@[simp]
theorem isRegular_iff {r : ℕ} (A : Fin r → Support) :
    IsRegular A ↔
      (∀ ⦃i j : Fin r⦄, (A i).IsNode → (A j).IsNode → i ≠ j → (A i).left ≠ (A j).left) ∧
      (∀ ⦃i j : Fin r⦄, (A i).IsSegment → (A j).IsSegment → i ≠ j →
        Disjoint (A i).interiorSet (A j).interiorSet) ∧
      (∀ ⦃i j : Fin r⦄, (A i).IsNode → (A j).IsSegment → (A i).left ∉ (A j).interiorSet) := by rfl

/-- Pure nodal supports are regular if and only if the nodes are pairwise distinct. -/
theorem isRegular_nodeSupports_iff {r : ℕ} {ξ : Fin r → ℝ}
    (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) :
    IsRegular (nodeSupports ξ hξ) ↔ Function.Injective ξ := by
  constructor
  · intro h i j hij
    by_contra hne
    exact h.1 (by simp) (by simp) hne (by simpa using hij)
  · intro hinj
    refine ⟨fun i j _ _ hne hij ↦ hne (hinj (by simpa using hij)), ?_, ?_⟩
    · intro i _ hi
      exact False.elim ((Support.not_isNode_and_isSegment _) ⟨by simp, hi⟩)
    · intro _ j _ hj
      exact False.elim ((Support.not_isNode_and_isSegment _) ⟨by simp, hj⟩)

/-- Strictly increasing endpoints give a regular pure-segmental family of concatenated segments. -/
theorem isRegular_concatSupports_of_strictMono {r : ℕ} {ξ : Fin (r + 1) → ℝ}
    (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hstrict : StrictMono ξ) :
    IsPureSegmental (concatSupports ξ hmem hstrict.monotone) ∧
      IsRegular (concatSupports ξ hmem hstrict.monotone) := by
  have hseg : IsPureSegmental (concatSupports ξ hmem hstrict.monotone) := fun i ↦ by
    rw [Support.isSegment_iff, concatSupports_left, concatSupports_right]
    exact hstrict i.castSucc_lt_succ
  refine ⟨hseg, ⟨?_, ?_, ?_⟩⟩
  · intro i _ hi
    exact False.elim ((Support.not_isNode_and_isSegment _) ⟨hi, hseg i⟩)
  · intro i j hi hj hij
    rw [(concatSupports ξ hmem hstrict.monotone i).disjoint_interiorSet_iff _ hi hj]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (hstrict.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
    · exact Or.inr (hstrict.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
  · intro i _ hi
    exact False.elim ((Support.not_isNode_and_isSegment _) ⟨hi, hseg i⟩)

/-- Unisolvence of `A : Fin r → Support` with respect to `Polynomial.degreeLE ℝ (r - 1 : ℕ)`: the
only polynomial of degree at most `r - 1` whose normalized averages vanish on all `r` supports is
the zero polynomial. -/
def IsUnisolvent {r : ℕ} (A : Fin r → Support) : Prop :=
  ∀ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
    (∀ i : Fin r, (A i).avg (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0) → p = 0

theorem isUnisolvent_def {r : ℕ} (A : Fin r → Support) :
    IsUnisolvent A = (∀ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
      (∀ i : Fin r, (A i).avg (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0) → p = 0) := by rfl

@[simp]
theorem isUnisolvent_iff {r : ℕ} (A : Fin r → Support) :
    IsUnisolvent A ↔ ∀ p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ),
      (∀ i : Fin r, (A i).avg (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0) → p = 0 := by rfl

end Papers.arxiv_2403_09378
