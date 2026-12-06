module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkursun-Ozcan,
   Svetlana Gorokhova, "Collective order boundedness of sets of operators between ordered vector
   spaces", arXiv:2410.17030 (v1), https://arxiv.org/abs/2410.17030v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Directed

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Collective Order Convergence and Collectively Qualified Operator Classes

This module formalizes the foundational notions of order convergence, relative uniform
(`ru`-)convergence, collective order and `ru`-convergence to zero, Archimedean ordered real
vector spaces, and collectively qualified sets of linear operators between ordered vector spaces
and ordered normed spaces from `arXiv:2410.17030v1`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsDownwardNetToZero`, `IsDownwardNetToZero.nonneg`, `IsDownwardNetToZero.le_zero_of_forall_le`,
  `IsDownwardNetToZero.add`, `IsDownwardNetToZero.pi_sum`: downward nets decreasing to `0`
  (`g_β ↓ 0`) and closure under binary and finite product sums.
- `OrderConverges`, `RuConverges`, `CollOrderConvergesZero`, `CollRuConvergesZero`,
  `orderConverges_iff_collOrderConvergesZero_punit`, `ruConverges_iff_collRuConvergesZero_punit`,
  `CollOrderConvergesZero.eventually_mem_sub_cone`, `CollRuConvergesZero.eventually_mem_sub_cone`:
  individual and collective order and relative uniform convergence of nets.
- `IsArchimedeanOrderedSpace`, `isArchimedeanOrderedSpace_iff_isDownwardNetToZero`,
  `IsArchimedeanOrderedSpace.of_isClosed_nonneg`: Archimedean ordered real vector spaces, the
  characterization `(n + 1)⁻¹ • b ↓ 0` for `0 ≤ b`, and Archimedeanness of ordered topological
  vector spaces with a closed positive cone.
- `IsCollOrderBounded`, `IsCollOrderContinuous`, `IsCollRuContinuous`,
  `IsCollAlmostOrderBounded`, `IsCollOrderToNormBounded`: the five collectively qualified
  operator classes `L_ob`, `L_oc`, `L_ruc`, `L_aob`, and `L_onb`, together with `.mono` subset
  monotonicity and `.apply_any_universe` universe-invariance lemmas.
- `isCollOrderBounded_iff_forall_nonneg`, `IsCollOrderBounded.exists_Icc_neg_self`,
  `isCollOrderToNormBounded_iff_forall_nonneg`, `IsCollOrderBounded.isCollAlmostOrderBounded`:
  generating-cone characterizations and inclusion `L_ob ⊆ L_aob`.
- `IsOrderBoundedOp`, `IsOrderContinuousOp`, `IsRuContinuousOp`, `IsOrderToNormBoundedOp` and
  their singleton characterizations `*_iff_isColl*_singleton`.

## Source correspondence

- `Section 1` (`arXiv:2410.17030v1`, lines 76–120): `IsDownwardNetToZero`, `OrderConverges`,
  `RuConverges`, `CollOrderConvergesZero`, `CollRuConvergesZero`,
  `orderConverges_iff_collOrderConvergesZero_punit`, `ruConverges_iff_collRuConvergesZero_punit`,
  `CollOrderConvergesZero.eventually_mem_sub_cone`, `CollRuConvergesZero.eventually_mem_sub_cone`,
  `IsArchimedeanOrderedSpace`.
- `Definition 1.1` (`arXiv:2410.17030v1`, lines 121–151): `IsCollOrderBounded`,
  `IsCollOrderContinuous`, `IsCollRuContinuous`, `IsCollAlmostOrderBounded`,
  `IsCollOrderToNormBounded`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators

universe u v

namespace Papers.arxiv_2410_17030

/-! ### Downward Nets to Zero -/

section DownwardNet

/-- Product of two directed preorders is directed. -/
scoped instance instIsDirectedOrderProd {B₁ B₂ : Type*} [Preorder B₁] [Preorder B₂]
    [IsDirectedOrder B₁] [IsDirectedOrder B₂] : IsDirectedOrder (B₁ × B₂) where
  directed a b := by
    obtain ⟨c₁, ha₁, hb₁⟩ := exists_ge_ge a.1 b.1
    obtain ⟨c₂, ha₂, hb₂⟩ := exists_ge_ge a.2 b.2
    exact ⟨(c₁, c₂), ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩

/-- Indexed product of directed preorders is directed. -/
scoped instance instIsDirectedOrderPi {ι : Type*} {B : ι → Type*} [∀ i, Preorder (B i)]
    [∀ i, IsDirectedOrder (B i)] : IsDirectedOrder (∀ i, B i) where
  directed a b := by
    choose c hac hbc using fun i ↦ exists_ge_ge (a i) (b i)
    exact ⟨c, hac, hbc⟩

/-- A net `g : B → X` indexed by a preorder `B` in a partially ordered space with zero decreases
to `0` (`g_β ↓ 0`) if `g` is antitone and `0` is the greatest lower bound of its range. -/
@[expose, nolint defsWithUnderscore]
def IsDownwardNetToZero {B X : Type*} [Preorder B] [PartialOrder X] [Zero X] (g : B → X) :
    Prop :=
  Antitone g ∧ IsGLB (Set.range g) 0

theorem isDownwardNetToZero_def {B X : Type*} [Preorder B] [PartialOrder X] [Zero X] (g : B → X) :
    IsDownwardNetToZero g = (Antitone g ∧ IsGLB (Set.range g) 0) := by
  simp [IsDownwardNetToZero]

@[simp, grind =]
theorem isDownwardNetToZero_iff {B X : Type*} [Preorder B] [PartialOrder X] [Zero X] (g : B → X) :
    IsDownwardNetToZero g ↔ Antitone g ∧ IsGLB (Set.range g) 0 := by
  simp [IsDownwardNetToZero]

theorem IsDownwardNetToZero.antitone {B X : Type*} [Preorder B] [PartialOrder X] [Zero X]
    {g : B → X} (hg : IsDownwardNetToZero g) : Antitone g := hg.1

theorem IsDownwardNetToZero.isGLB {B X : Type*} [Preorder B] [PartialOrder X] [Zero X]
    {g : B → X} (hg : IsDownwardNetToZero g) : IsGLB (Set.range g) 0 :=
  hg.2

/-- Every value of a downward net decreasing to `0` is nonnegative. -/
theorem IsDownwardNetToZero.nonneg {B X : Type*} [Preorder B] [PartialOrder X] [Zero X]
    {g : B → X} (hg : IsDownwardNetToZero g) (β : B) : 0 ≤ g β :=
  hg.2.1 ⟨β, rfl⟩

/-- If `z ≤ g β` for every index `β` of a downward net `g` decreasing to `0`, then `z ≤ 0`. -/
theorem IsDownwardNetToZero.le_zero_of_forall_le {B X : Type*} [Preorder B] [PartialOrder X]
    [Zero X] {g : B → X} (hg : IsDownwardNetToZero g) {z : X} (hz : ∀ β : B, z ≤ g β) : z ≤ 0 :=
  hg.2.2 (by rintro _ ⟨β, rfl⟩; exact hz β)

/-- The pairwise sum of two downward nets decreasing to `0` on the product preorder decreases
to `0`. -/
theorem IsDownwardNetToZero.add {B₁ B₂ X : Type*} [Preorder B₁] [Preorder B₂]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] {g₁ : B₁ → X} {g₂ : B₂ → X}
    (hg₁ : IsDownwardNetToZero g₁) (hg₂ : IsDownwardNetToZero g₂) :
    IsDownwardNetToZero (fun p : B₁ × B₂ ↦ g₁ p.1 + g₂ p.2) := by
  refine ⟨fun p q hpq ↦ add_le_add (hg₁.1 hpq.1) (hg₂.1 hpq.2), ⟨?_, ?_⟩⟩
  · rintro _ ⟨⟨β₁, β₂⟩, rfl⟩
    exact add_nonneg (hg₁.nonneg β₁) (hg₂.nonneg β₂)
  · intro z hz
    refine hg₂.le_zero_of_forall_le fun β₂ ↦ ?_
    exact sub_nonpos.mp (hg₁.le_zero_of_forall_le fun β₁ ↦
      sub_le_iff_le_add.mpr (hz ⟨(β₁, β₂), rfl⟩))

/-- A finite sum of downward nets decreasing to `0` indexed by the product of `n` preorders
decreases to `0`. -/
theorem IsDownwardNetToZero.pi_sum {n : ℕ} {B : Fin n → Type*} [∀ i, Preorder (B i)]
    {X : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    {g : ∀ i : Fin n, B i → X} (hg : ∀ i : Fin n, IsDownwardNetToZero (g i)) :
    IsDownwardNetToZero (fun β : ∀ i : Fin n, B i ↦ ∑ i : Fin n, g i (β i)) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ ↦ le_rfl, ⟨?_, ?_⟩⟩
    · rintro _ ⟨_, rfl⟩; simp
    · intro z hz; exact hz ⟨fun i ↦ Fin.elim0 i, by simp⟩
  | succ m ih =>
    have hsum := (hg 0).add (ih fun j ↦ hg j.succ)
    refine ⟨fun β₁ β₂ hβ ↦ Finset.sum_le_sum fun i _ ↦ (hg i).1 (hβ i), ⟨?_, ?_⟩⟩
    · rintro _ ⟨β, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ (hg i).nonneg (β i)
    · intro z hz
      refine hsum.le_zero_of_forall_le fun ⟨β₀, γ⟩ ↦ ?_
      have hβeq : g 0 β₀ + ∑ j : Fin m, g j.succ (γ j) =
          ∑ i : Fin (m + 1), g i (Fin.cases β₀ γ i) := by
        rw [Fin.sum_univ_succ]; rfl
      rw [hβeq]
      exact hz ⟨Fin.cases β₀ γ, rfl⟩

end DownwardNet

/-! ### Order Convergence and Relative Uniform Convergence -/

section Convergence

/-- A net `x : A → X` *order converges* to `x₀ : X` if there exists a downward net `g : B → X`
indexed by a nonempty directed preorder `B` decreasing to `0` that eventually sandwiches `x α - x₀`
within `[-g β, g β]`. -/
@[expose, nolint defsWithUnderscore]
def OrderConverges {A : Type*} {X : Type u} [Preorder A] [AddCommGroup X] [PartialOrder X]
    (x : A → X) (x₀ : X) : Prop :=
  ∃ (B : Type u) (_ : Preorder B) (_ : Nonempty B) (_ : IsDirectedOrder B) (g : B → X),
    IsDownwardNetToZero g ∧ ∀ β : B, ∃ α₀ : A, ∀ α ≥ α₀, -g β ≤ x α - x₀ ∧ x α - x₀ ≤ g β

theorem orderConverges_def {A : Type*} {X : Type u} [Preorder A] [AddCommGroup X] [PartialOrder X]
    (x : A → X) (x₀ : X) :
    OrderConverges x x₀ =
      (∃ (B : Type u) (_ : Preorder B) (_ : Nonempty B) (_ : IsDirectedOrder B) (g : B → X),
        IsDownwardNetToZero g ∧ ∀ β : B, ∃ α₀ : A, ∀ α ≥ α₀, -g β ≤ x α - x₀ ∧ x α - x₀ ≤ g β) := by
  simp [OrderConverges]

@[simp, grind =]
theorem orderConverges_iff {A : Type*} {X : Type u} [Preorder A] [AddCommGroup X] [PartialOrder X]
    (x : A → X) (x₀ : X) :
    OrderConverges x x₀ ↔
      ∃ (B : Type u) (_ : Preorder B) (_ : Nonempty B) (_ : IsDirectedOrder B) (g : B → X),
        IsDownwardNetToZero g ∧ ∀ β : B, ∃ α₀ : A, ∀ α ≥ α₀, -g β ≤ x α - x₀ ∧ x α - x₀ ≤ g β := by
  simp [OrderConverges]

/-- A net `x : A → X` *relative uniform converges* (`ru`-converges) to `x₀ : X` if there exist
`0 ≤ u` in `X` and a monotone sequence `α : ℕ → A` such that `x a - x₀` lies in
`[-(n + 1)⁻¹ • u, (n + 1)⁻¹ • u]` for all `a ≥ α n`. -/
@[expose, nolint defsWithUnderscore]
def RuConverges {A X : Type*} [Preorder A] [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (x : A → X) (x₀ : X) : Prop :=
  ∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
    ∀ n : ℕ, ∀ a ≥ α n,
      -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x a - x₀ ∧ x a - x₀ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u

theorem ruConverges_def {A X : Type*} [Preorder A] [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (x : A → X) (x₀ : X) :
    RuConverges x x₀ =
      (∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
        ∀ n : ℕ, ∀ a ≥ α n,
          -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x a - x₀ ∧ x a - x₀ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u) := by
  simp [RuConverges]

@[simp, grind =]
theorem ruConverges_iff {A X : Type*} [Preorder A] [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (x : A → X) (x₀ : X) :
    RuConverges x x₀ ↔
      ∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
        ∀ n : ℕ, ∀ a ≥ α n,
          -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x a - x₀ ∧ x a - x₀ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := by
  simp [RuConverges]

/-- A family of nets `ℱ : B₀ → A → X` *collectively order converges to `0`* if a single downward
net `g : B → X` indexed by a nonempty directed preorder `B` decreasing to `0` bounds `ℱ b α`
uniformly in `b : B₀` for `α ≥ α₀(β)`. -/
@[expose, nolint defsWithUnderscore]
def CollOrderConvergesZero {B₀ A : Type*} {X : Type u} [Preorder A] [AddCommGroup X]
    [PartialOrder X] (ℱ : B₀ → A → X) : Prop :=
  ∃ (B : Type u) (_ : Preorder B) (_ : Nonempty B) (_ : IsDirectedOrder B) (g : B → X),
    IsDownwardNetToZero g ∧ ∀ β : B, ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B₀, -g β ≤ ℱ b α ∧ ℱ b α ≤ g β

theorem collOrderConvergesZero_def {B₀ A : Type*} {X : Type u} [Preorder A] [AddCommGroup X]
    [PartialOrder X] (ℱ : B₀ → A → X) :
    CollOrderConvergesZero ℱ =
      (∃ (B : Type u) (_ : Preorder B) (_ : Nonempty B) (_ : IsDirectedOrder B) (g : B → X),
        IsDownwardNetToZero g ∧
          ∀ β : B, ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B₀, -g β ≤ ℱ b α ∧ ℱ b α ≤ g β) := by
  simp [CollOrderConvergesZero]

@[simp, grind =]
theorem collOrderConvergesZero_iff {B₀ A : Type*} {X : Type u} [Preorder A] [AddCommGroup X]
    [PartialOrder X] (ℱ : B₀ → A → X) :
    CollOrderConvergesZero ℱ ↔
      ∃ (B : Type u) (_ : Preorder B) (_ : Nonempty B) (_ : IsDirectedOrder B) (g : B → X),
        IsDownwardNetToZero g ∧
          ∀ β : B, ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B₀, -g β ≤ ℱ b α ∧ ℱ b α ≤ g β := by
  simp [CollOrderConvergesZero]

/-- A family of nets `ℱ : B₀ → A → X` *collectively `ru`-converges to `0`* if there exist `0 ≤ u`
and a monotone sequence `α : ℕ → A` bounding `ℱ b a` uniformly in `b : B₀` by `(n + 1)⁻¹ • u`
for `a ≥ α n`. -/
@[expose, nolint defsWithUnderscore]
def CollRuConvergesZero {B₀ A X : Type*} [Preorder A] [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] (ℱ : B₀ → A → X) : Prop :=
  ∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
    ∀ n : ℕ, ∀ a ≥ α n, ∀ b : B₀,
      -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ ℱ b a ∧ ℱ b a ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u

theorem collRuConvergesZero_def {B₀ A X : Type*} [Preorder A] [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] (ℱ : B₀ → A → X) :
    CollRuConvergesZero ℱ =
      (∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
        ∀ n : ℕ, ∀ a ≥ α n, ∀ b : B₀,
          -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ ℱ b a ∧ ℱ b a ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u) := by
  simp [CollRuConvergesZero]

@[simp, grind =]
theorem collRuConvergesZero_iff {B₀ A X : Type*} [Preorder A] [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] (ℱ : B₀ → A → X) :
    CollRuConvergesZero ℱ ↔
      ∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
        ∀ n : ℕ, ∀ a ≥ α n, ∀ b : B₀,
          -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ ℱ b a ∧ ℱ b a ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := by
  simp [CollRuConvergesZero]

/-- Order convergence `x_α → x₀` is equivalent to collective order convergence to `0` of the
singleton family `{(x_α - x₀)}`. -/
theorem orderConverges_iff_collOrderConvergesZero_punit {A : Type*} {X : Type u} [Preorder A]
    [AddCommGroup X] [PartialOrder X] (x : A → X) (x₀ : X) :
    OrderConverges x x₀ ↔ CollOrderConvergesZero (fun (_ : PUnit) (α : A) ↦ x α - x₀) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hpre, hne, hdir, g, hg, h⟩
    refine ⟨B, hpre, hne, hdir, g, hg, fun β ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := h β
    exact ⟨α₀, fun α hα _ ↦ hα₀ α hα⟩
  · rintro ⟨B, hpre, hne, hdir, g, hg, h⟩
    refine ⟨B, hpre, hne, hdir, g, hg, fun β ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := h β
    exact ⟨α₀, fun α hα ↦ hα₀ α hα PUnit.unit⟩

/-- Relative uniform convergence `x_α →^{ru} x₀` is equivalent to collective `ru`-convergence to
`0` of the singleton family `{(x_α - x₀)}`. -/
theorem ruConverges_iff_collRuConvergesZero_punit {A X : Type*} [Preorder A]
    [AddCommGroup X] [PartialOrder X] [Module ℝ X] (x : A → X) (x₀ : X) :
    RuConverges x x₀ ↔ CollRuConvergesZero (fun (_ : PUnit) (α : A) ↦ x α - x₀) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, α, hα, h⟩
    exact ⟨u, hu, α, hα, fun n a ha _ ↦ h n a ha⟩
  · rintro ⟨u, hu, α, hα, h⟩
    exact ⟨u, hu, α, hα, fun n a ha ↦ h n a ha PUnit.unit⟩

/-- If a family of nets collectively order converges to `0`, then each net eventually lies in
`X_+ - X_+`. -/
theorem CollOrderConvergesZero.eventually_mem_sub_cone {B₀ A : Type*} {X : Type u} [Preorder A]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    {ℱ : B₀ → A → X} (h : CollOrderConvergesZero ℱ) :
    ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B₀, ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ ℱ b α = y - z := by
  obtain ⟨B, _, hne, _, g, hg, hconv⟩ := h
  obtain ⟨β₀⟩ := hne
  obtain ⟨α₀, hα₀⟩ := hconv β₀
  refine ⟨α₀, fun α hα b ↦ ?_⟩
  have hle := hα₀ α hα b
  refine ⟨ℱ b α + g β₀, g β₀, ?_, hg.nonneg β₀, (add_sub_cancel_right (ℱ b α) (g β₀)).symm⟩
  have hpos := add_le_add_left hle.1 (g β₀)
  simpa only [neg_add_cancel] using hpos

/-- If a family of nets collectively `ru`-converges to `0`, then each net eventually lies in
`X_+ - X_+`. -/
theorem CollRuConvergesZero.eventually_mem_sub_cone {B₀ A X : Type*} [Preorder A]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X]
    [PosSMulMono ℝ X] {ℱ : B₀ → A → X} (h : CollRuConvergesZero ℱ) :
    ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B₀, ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ ℱ b α = y - z := by
  obtain ⟨u, hu, α, _, hconv⟩ := h
  refine ⟨α 0, fun a ha b ↦ ?_⟩
  have hle := hconv 0 a ha b
  have hu1 : 0 ≤ (((0 + 1 : ℕ) : ℝ)⁻¹) • u := smul_nonneg (by positivity) hu
  refine ⟨ℱ b a + (((0 + 1 : ℕ) : ℝ)⁻¹) • u, (((0 + 1 : ℕ) : ℝ)⁻¹) • u, ?_, hu1,
    (add_sub_cancel_right _ _).symm⟩
  have hpos := add_le_add_left hle.1 ((((0 + 1 : ℕ) : ℝ)⁻¹) • u)
  simpa only [neg_add_cancel] using hpos

end Convergence

/-! ### Archimedean Ordered Real Vector Spaces -/

section Archimedean

/-- An ordered real vector space `X` is *Archimedean* if `0 ≤ y` and `(n : ℝ) • x ≤ y` for all
`n : ℕ` imply `x ≤ 0`. -/
@[expose, nolint defsWithUnderscore]
def IsArchimedeanOrderedSpace (X : Type*) [AddCommGroup X] [PartialOrder X] [Module ℝ X] :
    Prop :=
  ∀ x y : X, 0 ≤ y → (∀ n : ℕ, (n : ℝ) • x ≤ y) → x ≤ 0

theorem isArchimedeanOrderedSpace_def (X : Type*) [AddCommGroup X] [PartialOrder X] [Module ℝ X] :
    IsArchimedeanOrderedSpace X =
      (∀ x y : X, 0 ≤ y → (∀ n : ℕ, (n : ℝ) • x ≤ y) → x ≤ 0) := by
  simp [IsArchimedeanOrderedSpace]

@[simp, grind =]
theorem isArchimedeanOrderedSpace_iff (X : Type*) [AddCommGroup X] [PartialOrder X] [Module ℝ X] :
    IsArchimedeanOrderedSpace X ↔
      ∀ x y : X, 0 ≤ y → (∀ n : ℕ, (n : ℝ) • x ≤ y) → x ≤ 0 := by
  simp [IsArchimedeanOrderedSpace]

/-- An ordered real vector space is Archimedean if and only if `((n + 1)⁻¹ • b)_{n : ℕ}`
decreases to `0` for every `0 ≤ b`. -/
theorem isArchimedeanOrderedSpace_iff_isDownwardNetToZero (X : Type*) [AddCommGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] :
    IsArchimedeanOrderedSpace X ↔
      ∀ b : X, 0 ≤ b → IsDownwardNetToZero (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • b) := by
  have hanti : ∀ b : X, 0 ≤ b → Antitone (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • b) := by
    intro b hb m n hmn
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hle : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_anti₀ hpos hle
    have hdiff : 0 ≤ (((m + 1 : ℕ) : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) • b :=
      smul_nonneg (sub_nonneg.mpr hinv) hb
    rw [sub_smul] at hdiff
    exact sub_nonneg.mp hdiff
  have hlow : ∀ b : X, 0 ≤ b →
      (0 : X) ∈ lowerBounds (Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • b)) := by
    rintro b hb _ ⟨n, rfl⟩
    exact smul_nonneg (by positivity) hb
  refine ⟨fun harch b hb ↦ ⟨hanti b hb, hlow b hb, fun z hz ↦ ?_⟩, fun hnet x y hy hn ↦ ?_⟩
  · refine harch z b hb fun n ↦ ?_
    cases n with
    | zero =>
      rw [Nat.cast_zero, zero_smul]
      exact hb
    | succ k =>
      have hk : z ≤ ((k + 1 : ℕ) : ℝ)⁻¹ • b := hz ⟨k, rfl⟩
      have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      calc ((k + 1 : ℕ) : ℝ) • z
          ≤ ((k + 1 : ℕ) : ℝ) • (((k + 1 : ℕ) : ℝ)⁻¹ • b) := smul_le_smul_of_nonneg_left hk hpos
        _ = b := smul_inv_smul₀ (by positivity) b
  · refine (hnet y hy).le_zero_of_forall_le fun k ↦ ?_
    have hk : ((k + 1 : ℕ) : ℝ) • x ≤ y := hn (k + 1)
    have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
    calc x = ((k + 1 : ℕ) : ℝ)⁻¹ • (((k + 1 : ℕ) : ℝ) • x) :=
          (inv_smul_smul₀ (by positivity) x).symm
      _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ • y := smul_le_smul_of_nonneg_left hk hpos

/-- Every ordered topological real vector space with a closed positive cone is Archimedean. -/
theorem IsArchimedeanOrderedSpace.of_isClosed_nonneg {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [IsTopologicalAddGroup X] [Module ℝ X] [ContinuousSMul ℝ X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) : IsArchimedeanOrderedSpace X := by
  intro x y hy hn
  have hmem : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ • y - x ∈ {z : X | 0 ≤ z} := fun n ↦ by
    change 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • y - x
    refine sub_nonneg.mpr ?_
    have hk : ((n + 1 : ℕ) : ℝ) • x ≤ y := hn (n + 1)
    have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    calc x = ((n + 1 : ℕ) : ℝ)⁻¹ • (((n + 1 : ℕ) : ℝ) • x) :=
          (inv_smul_smul₀ (by positivity) x).symm
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • y := smul_le_smul_of_nonneg_left hk hpos
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • y - x) atTop (𝓝 (-x)) := by
    have h1 := (hinv_lim.smul_const y).sub_const x
    rw [zero_smul, zero_sub] at h1
    exact h1
  exact neg_nonneg.mp (hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem))

end Archimedean

/-! ### Collectively Qualified Operator Classes and Single-Operator Analogues -/

section OperatorClasses

/-- A set `𝒯` of linear operators from `X` to `Y` is *collectively order bounded* (`L_ob`) if for
every order interval `[a, b]` in `X` there exists an order interval `[u, v]` in `Y` containing
`𝒯[a, b]`. -/
@[expose, nolint defsWithUnderscore]
def IsCollOrderBounded {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ a b : X, ∃ u v : Y, ∀ T ∈ 𝒯, ∀ x ∈ Set.Icc a b, T x ∈ Set.Icc u v

theorem isCollOrderBounded_def {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderBounded 𝒯 =
      (∀ a b : X, ∃ u v : Y, ∀ T ∈ 𝒯, ∀ x ∈ Set.Icc a b, T x ∈ Set.Icc u v) := by
  simp [IsCollOrderBounded]

@[simp, grind =]
theorem isCollOrderBounded_iff {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderBounded 𝒯 ↔
      ∀ a b : X, ∃ u v : Y, ∀ T ∈ 𝒯, ∀ x ∈ Set.Icc a b, T x ∈ Set.Icc u v := by
  simp [IsCollOrderBounded]

/-- A set `𝒯` of linear operators from `X` to `Y` is *collectively order continuous* (`L_oc`) if
`𝒯 x_α` collectively order converges to `0` whenever `x_α` order converges to `0`. -/
@[expose, nolint defsWithUnderscore]
def IsCollOrderContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
    OrderConverges x 0 → CollOrderConvergesZero (fun (T : 𝒯) (α : A) ↦ T.1 (x α))

theorem isCollOrderContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderContinuous 𝒯 =
      (∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
        OrderConverges x 0 → CollOrderConvergesZero (fun (T : 𝒯) (α : A) ↦ T.1 (x α))) := by
  simp [IsCollOrderContinuous]

@[simp, grind =]
theorem isCollOrderContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderContinuous 𝒯 ↔
      ∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
        OrderConverges x 0 → CollOrderConvergesZero (fun (T : 𝒯) (α : A) ↦ T.1 (x α)) := by
  simp [IsCollOrderContinuous]

/-- A set `𝒯` of linear operators from `X` to `Y` is *collectively `ru`-continuous* (`L_ruc`) if
`𝒯 x_α` collectively `ru`-converges to `0` whenever `x_α` `ru`-converges to `0`. -/
@[expose, nolint defsWithUnderscore]
def IsCollRuContinuous {X : Type u} {Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
    RuConverges x 0 → CollRuConvergesZero (fun (T : 𝒯) (α : A) ↦ T.1 (x α))

theorem isCollRuContinuous_def {X : Type u} {Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollRuContinuous 𝒯 =
      (∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
        RuConverges x 0 → CollRuConvergesZero (fun (T : 𝒯) (α : A) ↦ T.1 (x α))) := by
  simp [IsCollRuContinuous]

@[simp, grind =]
theorem isCollRuContinuous_iff {X : Type u} {Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollRuContinuous 𝒯 ↔
      ∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
        RuConverges x 0 → CollRuConvergesZero (fun (T : 𝒯) (α : A) ↦ T.1 (x α)) := by
  simp [IsCollRuContinuous]

/-- A set `𝒯` of linear operators from an ordered vector space `X` to an ordered seminormed
space `Y` is *collectively almost order bounded* (`L_aob`) if for every `[a, b] ⊆ X` and `ε > 0`
there exists `[u, v] ⊆ Y` such that `𝒯[a, b] ⊆ [u, v] + ε B_Y`. -/
@[expose, nolint defsWithUnderscore]
def IsCollAlmostOrderBounded {X Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ a b : X, ∀ ε : ℝ, 0 < ε → ∃ u v : Y,
    ∀ T ∈ 𝒯, ∀ x ∈ Set.Icc a b,
      ∃ y ∈ Set.Icc u v, ∃ z ∈ Metric.closedBall (0 : Y) 1, T x = y + ε • z

theorem isCollAlmostOrderBounded_def {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollAlmostOrderBounded 𝒯 =
      (∀ a b : X, ∀ ε : ℝ, 0 < ε → ∃ u v : Y,
        ∀ T ∈ 𝒯, ∀ x ∈ Set.Icc a b,
          ∃ y ∈ Set.Icc u v, ∃ z ∈ Metric.closedBall (0 : Y) 1, T x = y + ε • z) := by
  simp [IsCollAlmostOrderBounded]

@[simp, grind =]
theorem isCollAlmostOrderBounded_iff {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollAlmostOrderBounded 𝒯 ↔
      ∀ a b : X, ∀ ε : ℝ, 0 < ε → ∃ u v : Y,
        ∀ T ∈ 𝒯, ∀ x ∈ Set.Icc a b,
          ∃ y ∈ Set.Icc u v, ∃ z ∈ Metric.closedBall (0 : Y) 1, T x = y + ε • z := by
  simp [IsCollAlmostOrderBounded]

/-- A set `𝒯` of linear operators from an ordered vector space `X` to a seminormed space `Y` is
*collectively order to norm bounded* (`L_onb`) if `𝒯[a, b]` is norm bounded for every order
interval `[a, b]` in `X`. -/
@[expose, nolint defsWithUnderscore]
def IsCollOrderToNormBounded {X Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ a b : X, Bornology.IsBounded (⋃ T ∈ 𝒯, T '' Set.Icc a b)

theorem isCollOrderToNormBounded_def {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderToNormBounded 𝒯 =
      (∀ a b : X, Bornology.IsBounded (⋃ T ∈ 𝒯, T '' Set.Icc a b)) := by
  simp [IsCollOrderToNormBounded]

@[simp, grind =]
theorem isCollOrderToNormBounded_iff {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderToNormBounded 𝒯 ↔
      ∀ a b : X, Bornology.IsBounded (⋃ T ∈ 𝒯, T '' Set.Icc a b) := by
  simp [IsCollOrderToNormBounded]

/-- Every collectively order bounded set of operators is collectively almost order bounded. -/
theorem IsCollOrderBounded.isCollAlmostOrderBounded {X Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h : IsCollOrderBounded 𝒯) : IsCollAlmostOrderBounded 𝒯 := by
  intro a b ε _
  obtain ⟨u, v, huv⟩ := h a b
  exact ⟨u, v, fun T hT x hx ↦ ⟨T x, huv T hT x hx, 0, Metric.mem_closedBall_self zero_le_one,
    by simp⟩⟩

/-- When `X` has a generating cone, collective order boundedness reduces to bounding `𝒯[0, b]`
for all `0 ≤ b`. -/
theorem isCollOrderBounded_iff_forall_nonneg {X Y : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] (hgen : IsGeneratingCone X) (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderBounded 𝒯 ↔
      ∀ b : X, 0 ≤ b → ∃ u v : Y, ∀ T ∈ 𝒯, ∀ x ∈ Set.Icc 0 b, T x ∈ Set.Icc u v := by
  refine ⟨fun h b _ ↦ h 0 b, fun h a b ↦ ?_⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := hgen (b - a)
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := hgen a
  obtain ⟨u₀, v₀, huv₀⟩ := h p hp
  obtain ⟨u₁, v₁, huv₁⟩ := h a₁ ha₁
  obtain ⟨u₂, v₂, huv₂⟩ := h a₂ ha₂
  refine ⟨u₀ + u₁ - v₂, v₀ + v₁ - u₂, fun T hT x hx ↦ ?_⟩
  have hxa : x - a ∈ Set.Icc 0 p := by
    refine ⟨sub_nonneg.mpr hx.1, ?_⟩
    calc x - a ≤ b - a := sub_le_sub_right hx.2 a
      _ = p - q := hpq
      _ ≤ p := sub_le_self p hq
  have ha₁_mem : a₁ ∈ Set.Icc 0 a₁ := ⟨ha₁, le_rfl⟩
  have ha₂_mem : a₂ ∈ Set.Icc 0 a₂ := ⟨ha₂, le_rfl⟩
  have h0 := huv₀ T hT (x - a) hxa
  have h1 := huv₁ T hT a₁ ha₁_mem
  have h2 := huv₂ T hT a₂ ha₂_mem
  have hTx : T x = T (x - a) + T a₁ - T a₂ := by
    rw [← map_add, ← map_sub]
    congr 1
    calc x = (x - a) + a := (sub_add_cancel x a).symm
      _ = (x - a) + (a₁ - a₂) := by rw [ha]
      _ = x - a + a₁ - a₂ := (add_sub_assoc _ _ _).symm
  rw [hTx]
  exact ⟨sub_le_sub (add_le_add h0.1 h1.1) h2.2, sub_le_sub (add_le_add h0.2 h1.2) h2.1⟩

/-- When `X` has a generating cone and `Y` has a generating cone, collective order boundedness
gives symmetric order intervals `[-w, w]` (`0 ≤ w`) over symmetric intervals `[-u, u]`. -/
theorem IsCollOrderBounded.exists_Icc_neg_self {X Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    (hgenY : IsGeneratingCone Y) {𝒯 : Set (X →ₗ[ℝ] Y)} (h : IsCollOrderBounded 𝒯)
    (u : X) : ∃ w : Y, 0 ≤ w ∧ ∀ T ∈ 𝒯, ∀ x ∈ Set.Icc (-u) u, T x ∈ Set.Icc (-w) w := by
  obtain ⟨y₁, y₂, hy⟩ := h (-u) u
  obtain ⟨p₁, q₁, hp₁, hq₁, hy₁⟩ := hgenY y₁
  obtain ⟨p₂, q₂, hp₂, hq₂, hy₂⟩ := hgenY y₂
  let w : Y := p₁ + q₁ + p₂ + q₂
  have hw : 0 ≤ w := add_nonneg (add_nonneg (add_nonneg hp₁ hq₁) hp₂) hq₂
  refine ⟨w, hw, fun T hT x hx ↦ ?_⟩
  have hTx := hy T hT x hx
  have hlow : -w ≤ y₁ := by
    have hq₁_le : q₁ ≤ w := by
      calc q₁ = 0 + q₁ + 0 + 0 := by simp
        _ ≤ p₁ + q₁ + p₂ + q₂ := add_le_add (add_le_add (add_le_add hp₁ le_rfl) hp₂) hq₂
    calc -w ≤ -q₁ := neg_le_neg hq₁_le
      _ ≤ p₁ - q₁ := by
        rw [sub_eq_add_neg]
        exact le_add_of_nonneg_left hp₁
      _ = y₁ := hy₁.symm
  have hhigh : y₂ ≤ w := by
    calc y₂ = p₂ - q₂ := hy₂
      _ ≤ p₂ := sub_le_self p₂ hq₂
      _ = 0 + 0 + p₂ + 0 := by simp
      _ ≤ p₁ + q₁ + p₂ + q₂ := add_le_add (add_le_add (add_le_add hp₁ hq₁) le_rfl) hq₂
  exact ⟨hlow.trans hTx.1, hTx.2.trans hhigh⟩

/-- When `X` has a generating cone, collective order to norm boundedness reduces to norm
boundedness of `𝒯[0, b]` for all `0 ≤ b`. -/
theorem isCollOrderToNormBounded_iff_forall_nonneg {X Y : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hgen : IsGeneratingCone X) (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderToNormBounded 𝒯 ↔
      ∀ b : X, 0 ≤ b → Bornology.IsBounded (⋃ T ∈ 𝒯, T '' Set.Icc 0 b) := by
  refine ⟨fun h b _ ↦ h 0 b, fun h a b ↦ ?_⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := hgen (b - a)
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := hgen a
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp (h p hp)
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp (h a₁ ha₁)
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp (h a₂ ha₂)
  refine isBounded_iff_forall_norm_le.mpr ⟨C₀ + C₁ + C₂, fun y hy ↦ ?_⟩
  simp only [Set.mem_iUnion, Set.mem_image] at hy
  obtain ⟨T, hT, x, hx, rfl⟩ := hy
  have hxa : x - a ∈ Set.Icc 0 p := by
    refine ⟨sub_nonneg.mpr hx.1, ?_⟩
    calc x - a ≤ b - a := sub_le_sub_right hx.2 a
      _ = p - q := hpq
      _ ≤ p := sub_le_self p hq
  have hmem : ∀ {z w : X}, z ∈ Set.Icc 0 w → T z ∈ ⋃ S ∈ 𝒯, S '' Set.Icc 0 w := fun hz ↦
    Set.mem_biUnion hT ⟨_, hz, rfl⟩
  have h0 : ‖T (x - a)‖ ≤ C₀ := hC₀ _ (hmem hxa)
  have h1 : ‖T a₁‖ ≤ C₁ := hC₁ _ (hmem ⟨ha₁, le_rfl⟩)
  have h2 : ‖T a₂‖ ≤ C₂ := hC₂ _ (hmem ⟨ha₂, le_rfl⟩)
  have hTx : T x = T (x - a) + T a₁ - T a₂ := by
    rw [← map_add, ← map_sub]
    congr 1
    calc x = (x - a) + a := (sub_add_cancel x a).symm
      _ = (x - a) + (a₁ - a₂) := by rw [ha]
      _ = x - a + a₁ - a₂ := (add_sub_assoc _ _ _).symm
  rw [hTx]
  calc ‖T (x - a) + T a₁ - T a₂‖ ≤ ‖T (x - a) + T a₁‖ + ‖T a₂‖ := norm_sub_le _ _
    _ ≤ ‖T (x - a)‖ + ‖T a₁‖ + ‖T a₂‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ C₀ + C₁ + C₂ := add_le_add (add_le_add h0 h1) h2

/-! #### Single-Operator Predicates and Singleton Equivalences -/

/-- A linear operator `T : X →ₗ[ℝ] Y` is *order bounded* if it maps every order interval `[a, b]`
in `X` into some order interval `[u, v]` in `Y`. -/
@[expose, nolint defsWithUnderscore]
def IsOrderBoundedOp {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ a b : X, ∃ u v : Y, ∀ x ∈ Set.Icc a b, T x ∈ Set.Icc u v

theorem isOrderBoundedOp_def {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsOrderBoundedOp T = (∀ a b : X, ∃ u v : Y, ∀ x ∈ Set.Icc a b, T x ∈ Set.Icc u v) := by
  simp [IsOrderBoundedOp]

@[simp, grind =]
theorem isOrderBoundedOp_iff {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsOrderBoundedOp T ↔ ∀ a b : X, ∃ u v : Y, ∀ x ∈ Set.Icc a b, T x ∈ Set.Icc u v := by
  simp [IsOrderBoundedOp]

theorem isOrderBoundedOp_iff_isCollOrderBounded_singleton {X Y : Type*} [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]
    (T : X →ₗ[ℝ] Y) :
    IsOrderBoundedOp T ↔ IsCollOrderBounded ({T} : Set (X →ₗ[ℝ] Y)) := by
  simp [IsOrderBoundedOp, IsCollOrderBounded]

/-- A linear operator `T : X →ₗ[ℝ] Y` is *order continuous* if `T (x α)` order converges to `0`
whenever `x` order converges to `0`. -/
@[expose, nolint defsWithUnderscore]
def IsOrderContinuousOp {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
    OrderConverges x 0 → OrderConverges (fun α : A ↦ T (x α)) 0

theorem isOrderContinuousOp_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsOrderContinuousOp T =
      (∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
        OrderConverges x 0 → OrderConverges (fun α : A ↦ T (x α)) 0) := by
  simp [IsOrderContinuousOp]

@[simp, grind =]
theorem isOrderContinuousOp_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsOrderContinuousOp T ↔
      ∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
        OrderConverges x 0 → OrderConverges (fun α : A ↦ T (x α)) 0 := by
  simp [IsOrderContinuousOp]

theorem isOrderContinuousOp_iff_isCollOrderContinuous_singleton {X : Type u} {Y : Type v}
    [AddCommGroup X] [PartialOrder X] [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]
    (T : X →ₗ[ℝ] Y) :
    IsOrderContinuousOp T ↔ IsCollOrderContinuous ({T} : Set (X →ₗ[ℝ] Y)) := by
  refine ⟨fun h A _ _ _ x hx ↦ ?_, fun h A _ _ _ x hx ↦ ?_⟩
  · obtain ⟨B, hpre, hne, hdir, g, hg, hconv⟩ := h A x hx
    refine ⟨B, hpre, hne, hdir, g, hg, fun β ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hconv β
    refine ⟨α₀, fun α hα ⟨S, hS⟩ ↦ ?_⟩
    obtain rfl := Set.mem_singleton_iff.mp hS
    simpa only [sub_zero] using hα₀ α hα
  · obtain ⟨B, hpre, hne, hdir, g, hg, hconv⟩ := h A x hx
    refine ⟨B, hpre, hne, hdir, g, hg, fun β ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hconv β
    exact ⟨α₀, fun α hα ↦ by simpa only [sub_zero] using hα₀ α hα ⟨T, Set.mem_singleton T⟩⟩

/-- A linear operator `T : X →ₗ[ℝ] Y` is *relative uniform continuous* (`ru`-continuous) if
`T (x α)` `ru`-converges to `0` whenever `x` `ru`-converges to `0`. -/
@[expose, nolint defsWithUnderscore]
def IsRuContinuousOp {X : Type u} {Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
    RuConverges x 0 → RuConverges (fun α : A ↦ T (x α)) 0

theorem isRuContinuousOp_def {X : Type u} {Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsRuContinuousOp T =
      (∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
        RuConverges x 0 → RuConverges (fun α : A ↦ T (x α)) 0) := by
  simp [IsRuContinuousOp]

@[simp, grind =]
theorem isRuContinuousOp_iff {X : Type u} {Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsRuContinuousOp T ↔
      ∀ (A : Type u) [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X),
        RuConverges x 0 → RuConverges (fun α : A ↦ T (x α)) 0 := by
  simp [IsRuContinuousOp]

theorem isRuContinuousOp_iff_isCollRuContinuous_singleton {X : Type u} {Y : Type*}
    [AddCommGroup X] [PartialOrder X] [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]
    (T : X →ₗ[ℝ] Y) :
    IsRuContinuousOp T ↔ IsCollRuContinuous ({T} : Set (X →ₗ[ℝ] Y)) := by
  refine ⟨fun h A _ _ _ x hx ↦ ?_, fun h A _ _ _ x hx ↦ ?_⟩
  · obtain ⟨u, hu, α, hα, hconv⟩ := h A x hx
    refine ⟨u, hu, α, hα, fun n a ha ⟨S, hS⟩ ↦ ?_⟩
    obtain rfl := Set.mem_singleton_iff.mp hS
    simpa only [sub_zero] using hconv n a ha
  · obtain ⟨u, hu, α, hα, hconv⟩ := h A x hx
    refine ⟨u, hu, α, hα, fun n a ha ↦ ?_⟩
    simpa only [sub_zero] using hconv n a ha ⟨T, Set.mem_singleton T⟩

/-- A linear operator `T : X →ₗ[ℝ] Y` from an ordered vector space to a seminormed space is
*order to norm bounded* if `T '' [a, b]` is norm bounded for every order interval `[a, b]`. -/
@[expose, nolint defsWithUnderscore]
def IsOrderToNormBoundedOp {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ a b : X, Bornology.IsBounded (T '' Set.Icc a b)

theorem isOrderToNormBoundedOp_def {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsOrderToNormBoundedOp T = (∀ a b : X, Bornology.IsBounded (T '' Set.Icc a b)) := by
  simp [IsOrderToNormBoundedOp]

@[simp, grind =]
theorem isOrderToNormBoundedOp_iff {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsOrderToNormBoundedOp T ↔ ∀ a b : X, Bornology.IsBounded (T '' Set.Icc a b) := by
  simp [IsOrderToNormBoundedOp]

theorem isOrderToNormBoundedOp_iff_isCollOrderToNormBounded_singleton {X Y : Type*}
    [AddCommGroup X] [PartialOrder X] [Module ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →ₗ[ℝ] Y) :
    IsOrderToNormBoundedOp T ↔ IsCollOrderToNormBounded ({T} : Set (X →ₗ[ℝ] Y)) := by
  simp [IsOrderToNormBoundedOp, IsCollOrderToNormBounded]

/-- Subset monotonicity of `IsCollOrderBounded`. -/
theorem IsCollOrderBounded.mono {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {𝒯₁ 𝒯₂ : Set (X →ₗ[ℝ] Y)}
    (hsub : 𝒯₁ ⊆ 𝒯₂) (h : IsCollOrderBounded 𝒯₂) : IsCollOrderBounded 𝒯₁ := fun a b ↦ by
  obtain ⟨u, v, huv⟩ := h a b
  exact ⟨u, v, fun T hT x hx ↦ huv T (hsub hT) x hx⟩

/-- Subset monotonicity of `IsCollOrderContinuous`. -/
theorem IsCollOrderContinuous.mono {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {𝒯₁ 𝒯₂ : Set (X →ₗ[ℝ] Y)}
    (hsub : 𝒯₁ ⊆ 𝒯₂) (h : IsCollOrderContinuous 𝒯₂) : IsCollOrderContinuous 𝒯₁ :=
  fun A _ _ _ x hx ↦ by
    obtain ⟨B, hpre, hne, hdir, g, hg, hconv⟩ := h A x hx
    refine ⟨B, hpre, hne, hdir, g, hg, fun β ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hconv β
    exact ⟨α₀, fun α hα ⟨T, hT⟩ ↦ hα₀ α hα ⟨T, hsub hT⟩⟩

/-- Subset monotonicity of `IsCollRuContinuous`. -/
theorem IsCollRuContinuous.mono {X : Type u} {Y : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {𝒯₁ 𝒯₂ : Set (X →ₗ[ℝ] Y)}
    (hsub : 𝒯₁ ⊆ 𝒯₂) (h : IsCollRuContinuous 𝒯₂) : IsCollRuContinuous 𝒯₁ :=
  fun A _ _ _ x hx ↦ by
    obtain ⟨u, hu, α, hα, hconv⟩ := h A x hx
    exact ⟨u, hu, α, hα, fun n a ha ⟨T, hT⟩ ↦ hconv n a ha ⟨T, hsub hT⟩⟩

/-- Subset monotonicity of `IsCollAlmostOrderBounded`. -/
theorem IsCollAlmostOrderBounded.mono {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y] {𝒯₁ 𝒯₂ : Set (X →ₗ[ℝ] Y)}
    (hsub : 𝒯₁ ⊆ 𝒯₂) (h : IsCollAlmostOrderBounded 𝒯₂) : IsCollAlmostOrderBounded 𝒯₁ :=
  fun a b ε hε ↦ by
    obtain ⟨u, v, huv⟩ := h a b ε hε
    exact ⟨u, v, fun T hT x hx ↦ huv T (hsub hT) x hx⟩

/-- Subset monotonicity of `IsCollOrderToNormBounded`. -/
theorem IsCollOrderToNormBounded.mono {X Y : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒯₁ 𝒯₂ : Set (X →ₗ[ℝ] Y)}
    (hsub : 𝒯₁ ⊆ 𝒯₂) (h : IsCollOrderToNormBounded 𝒯₂) : IsCollOrderToNormBounded 𝒯₁ :=
  fun a b ↦ (h a b).subset (Set.biUnion_subset_biUnion_left hsub)

/-- Universe-invariance of collective order continuity: `IsCollOrderContinuous 𝒯` applies to nets
indexed by a preorder `A` in any universe. -/
theorem IsCollOrderContinuous.apply_any_universe {X : Type u} {Y : Type v} {A : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Preorder A]
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollOrderContinuous 𝒯) {x : A → X} (hx : OrderConverges x 0) :
    CollOrderConvergesZero (fun (T : 𝒯) (α : A) ↦ T.1 (x α)) := by
  obtain ⟨B, hpreB, hneB, hdirB, g, hg, hconv⟩ := hx
  let _ : Preorder B := hpreB
  have _ : Nonempty B := hneB
  have _ : IsDirectedOrder B := hdirB
  let A' : Type u := { p : B × X // -g p.1 ≤ p.2 ∧ p.2 ≤ g p.1 }
  let preA' : Preorder A' := Preorder.lift (fun p : A' ↦ p.1.1)
  have neA' : Nonempty A' :=
    let ⟨β₀⟩ := hneB
    ⟨⟨(β₀, 0), neg_nonpos.mpr (hg.nonneg β₀), hg.nonneg β₀⟩⟩
  have dirA' : @IsDirectedOrder A' preA'.toLE :=
    { directed := fun p q ↦ by
        obtain ⟨β, h1, h2⟩ := exists_ge_ge p.1.1 q.1.1
        exact ⟨⟨(β, 0), neg_nonpos.mpr (hg.nonneg β), hg.nonneg β⟩, h1, h2⟩ }
  have hy_conv : @OrderConverges A' X preA' _ _ (fun p : A' ↦ p.1.2) 0 := by
    refine ⟨B, hpreB, hneB, hdirB, g, hg, fun β ↦ ?_⟩
    refine ⟨⟨(β, 0), neg_nonpos.mpr (hg.nonneg β), hg.nonneg β⟩, fun p hp ↦ ?_⟩
    have hgle : g p.1.1 ≤ g β := hg.antitone hp
    rw [sub_zero]
    exact ⟨(neg_le_neg hgle).trans p.2.1, p.2.2.trans hgle⟩
  obtain ⟨C, hpreC, hneC, hdirC, h, hh, hTconv⟩ :=
    @h𝒯 A' preA' neA' dirA' (fun p : A' ↦ p.1.2) hy_conv
  refine ⟨C, hpreC, hneC, hdirC, h, hh, fun γ ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := hTconv γ
  obtain ⟨α₀, hα₀⟩ := hconv p₀.1.1
  refine ⟨α₀, fun α hα T ↦ ?_⟩
  have hxα : -g p₀.1.1 ≤ x α ∧ x α ≤ g p₀.1.1 := by simpa only [sub_zero] using hα₀ α hα
  exact hp₀ ⟨(p₀.1.1, x α), hxα⟩ (le_refl p₀.1.1) T

/-- Universe-invariance of collective `ru`-continuity: `IsCollRuContinuous 𝒯` applies to nets
indexed by a preorder `A` in any universe. -/
theorem IsCollRuContinuous.apply_any_universe {X : Type u} {Y : Type*} {A : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Preorder A]
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollRuContinuous 𝒯) {x : A → X} (hx : RuConverges x 0) :
    CollRuConvergesZero (fun (T : 𝒯) (α : A) ↦ T.1 (x α)) := by
  obtain ⟨u, hu, α, hα_mono, hconv⟩ := hx
  let A' : Type u :=
    { p : ULift.{u} ℕ × X //
        -(((p.1.down + 1 : ℕ) : ℝ)⁻¹ • u) ≤ p.2 ∧ p.2 ≤ ((p.1.down + 1 : ℕ) : ℝ)⁻¹ • u }
  let preA' : Preorder A' := Preorder.lift (fun p : A' ↦ p.1.1.down)
  have hzero : ∀ n : ℕ, -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ (0 : X) ∧
      (0 : X) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := fun n ↦
    ⟨neg_nonpos.mpr (smul_nonneg (by positivity) hu), smul_nonneg (by positivity) hu⟩
  have neA' : Nonempty A' := ⟨⟨(ULift.up 0, 0), hzero 0⟩⟩
  have dirA' : @IsDirectedOrder A' preA'.toLE :=
    { directed := fun p q ↦
        ⟨⟨(ULift.up (max p.1.1.down q.1.1.down), 0), hzero _⟩,
          le_max_left p.1.1.down q.1.1.down, le_max_right p.1.1.down q.1.1.down⟩ }
  have hy_conv : @RuConverges A' X preA' _ _ _ (fun p : A' ↦ p.1.2) 0 := by
    refine ⟨u, hu, fun n ↦ ⟨(ULift.up n, 0), hzero n⟩, fun m n hmn ↦ hmn, fun n p hp ↦ ?_⟩
    have hinv : ((p.1.1.down + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hp)
    have hule : ((p.1.1.down + 1 : ℕ) : ℝ)⁻¹ • u ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := by
      have hdiff : 0 ≤ (((n + 1 : ℕ) : ℝ)⁻¹ - ((p.1.1.down + 1 : ℕ) : ℝ)⁻¹) • u :=
        smul_nonneg (sub_nonneg.mpr hinv) hu
      rw [sub_smul] at hdiff
      exact sub_nonneg.mp hdiff
    rw [sub_zero]
    exact ⟨(neg_le_neg hule).trans p.2.1, p.2.2.trans hule⟩
  obtain ⟨v, hv, pseq, hpseq_mono, hTconv⟩ :=
    @h𝒯 A' preA' neA' dirA' (fun p : A' ↦ p.1.2) hy_conv
  refine ⟨v, hv, fun n ↦ α (pseq n).1.1.down, fun m n hmn ↦ hα_mono (hpseq_mono hmn),
    fun n a ha T ↦ ?_⟩
  have hxa : -((((pseq n).1.1.down + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x a ∧
      x a ≤ (((pseq n).1.1.down + 1 : ℕ) : ℝ)⁻¹ • u := by
    simpa only [sub_zero] using hconv (pseq n).1.1.down a ha
  exact hTconv n ⟨(ULift.up (pseq n).1.1.down, x a), hxa⟩ (le_refl (pseq n).1.1.down) T

end OperatorClasses

end Papers.arxiv_2410_17030

end
