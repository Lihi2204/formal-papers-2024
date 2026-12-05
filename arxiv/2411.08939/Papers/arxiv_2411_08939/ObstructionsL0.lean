module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.Compact

/-!
# Ramified Subshifts and Obstructions to Membership in `L^0`

This module formalizes Section 3.1 of Juliette Favereau and Mathieu Hoyrup, *Local generation of
tilings: the even bicolor Wang tilesets* (`arXiv:2411.08939v1`), developing `r`-grafting,
`(r, v)`-ramifications, linearly independent lattice vectors in `ℤ^2`, ramified subshifts,
subshift-monotonicity for Wang tilesets, incompatibility with strong irreducibility, invariance of
ramification under weak conjugacies, the main dynamical obstruction showing that no ramified weakly
mixing `ℤ^2`-subshift belongs to `L^0`, and a counterexample demonstrating that finite pattern
support `F` is required in the definition of ramification, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08939.CanRGraft`, `canRGraft_iff`, `CanRGraft.mono_radius`: `r`-grafting of
  an `F`-pattern into a configuration `x` at position `p ∈ ℤ^2`.
* `Papers.arxiv_2411_08939.patternAt`, `IsRamification`, `IsRamificationUnrestricted`,
  `IsRamification.anti_radius`: pattern extraction and finite-support versus unrestricted-support
  `(r, v)`-ramifications.
* `Papers.arxiv_2411_08939.AreIndependentVecs`, `areIndependentVecs_iff_det_ne_zero`,
  `IsRamified`, `IsRamifiedUnrestricted`, `isRamified_of_seq`: `ℤ`-linear independence of vectors
  in `ℤ^2`, ramified subshifts, and the sequence criterion.
* `Papers.arxiv_2411_08939.isRamified_wangSubshift_of_subset`,
  `isRamified_wangSubshift_of_seq_subset`: persistence of ramification across intermediate Wang
  tilesets `R ⊆ S ⊆ T`.
* `Papers.arxiv_2411_08939.not_isStronglyIrreducible_of_isRamified`,
  `not_isStronglyIrreducible_of_isRamifiedUnrestricted`,
  `IsRamified.of_isSubshiftWeaklyConjugate`: failure of strong irreducibility for ramified
  subshifts and invariance under weak conjugacy.
* `Papers.arxiv_2411_08939.not_inL0_of_isRamified_of_isWeaklyMixing`: every ramified weakly
  mixing `ℤ^2`-subshift over a finite discrete alphabet lies outside `L^0`.
* `Papers.arxiv_2411_08939.rowGatedSubshift`, `rowGatedSubshift_inL0`,
  `rowGatedSubshift_isWeaklyMixing`, `rowGatedSubshift_isRamifiedUnrestricted`,
  `exists_inL0_isWeaklyMixing_isRamifiedUnrestricted`: a weakly mixing `ℤ^2`-subshift in `L^0` that
  is ramified when infinite pattern domains `F ⊆ ℤ^2` are permitted.

## Source correspondence

* `arXiv:2411.08939v1` (`content2.tex`, Section 3.1, lines 147–176):
  - Definition 3.1 (`CanRGraft`).
  - Definitions 3.2–3.3 and lines 159–163 (`patternAt`, `IsRamification`, `AreIndependentVecs`,
    `IsRamified`, `IsRamification.anti_radius`, `isRamified_of_seq`).
  - Remark 3.1 (`isRamified_wangSubshift_of_subset`, `isRamified_wangSubshift_of_seq_subset`).
  - Line 170 (`not_isStronglyIrreducible_of_isRamified`).
  - Theorem 3.1 (`not_inL0_of_isRamified_of_isWeaklyMixing`).

## Formalization Notes

* In `arXiv:2411.08939v1` (`content2.tex`, Section 3.1, Definition 3.2, line 156), a ramification
  is stated with `F ⊆ ℤ^2` without explicitly restricting `F` to be finite (whereas all
  applications in the paper use the singleton `F = {(0, 0)}`, matching the finite-domain convention
  of `[FH24]`). If infinite subsets `F ⊆ ℤ^2` are allowed (`IsRamifiedUnrestricted`), Theorem 3.1
  no longer holds: `rowGatedSubshift` belongs to `L^0` and is weakly mixing, yet satisfies
  `IsRamifiedUnrestricted` using the infinite vertical axis `F = {q ∈ ℤ^2 | q_0 = 0}`
  (`exists_inL0_isWeaklyMixing_isRamifiedUnrestricted`). Formalizing `IsRamification` with
  `F : Finset (Zd 2)` restores Theorem 3.1 unconditionally
  (`not_inL0_of_isRamified_of_isWeaklyMixing`).
-/

@[expose] public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

/-! ### Grafting, ramifications, independent vectors, and ramified subshifts -/

/-- A pattern `π : F → α` can be `r`-grafted into a configuration `x` at position `p ∈ ℤ^2` in a
`ℤ^2`-subshift `X` if there exists `y ∈ X` agreeing with `x` outside `Nei(p + F, r)` such that `π`
appears at position `p` in `y`. -/
def CanRGraft {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2)) {F : Set (Zd 2)}
    (π : F → α) (x : Zd 2 → α) (r : ℕ) (p : Zd 2) : Prop :=
  ∃ y ∈ X, (∀ q ∉ zdNeighborhood (shiftSet p F) r, y q = x q) ∧ AppearsAt π p y

/-- Definitional expansion of `CanRGraft`. -/
theorem canRGraft_def {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2)) {F : Set (Zd 2)}
    (π : F → α) (x : Zd 2 → α) (r : ℕ) (p : Zd 2) :
    CanRGraft X π x r p =
      (∃ y ∈ X, (∀ q ∉ zdNeighborhood (shiftSet p F) r, y q = x q) ∧ AppearsAt π p y) := rfl

/-- Characterization of `CanRGraft X π x r p`. -/
@[simp, grind =] theorem canRGraft_iff {α : Type*} [TopologicalSpace α] {X : Subshift α (Zd 2)}
    {F : Set (Zd 2)} {π : F → α} {x : Zd 2 → α} {r : ℕ} {p : Zd 2} :
    CanRGraft X π x r p ↔
      ∃ y ∈ X, (∀ q ∉ zdNeighborhood (shiftSet p F) r, y q = x q) ∧ AppearsAt π p y := Iff.rfl

/-- Monotonicity of `CanRGraft` with respect to the grafting radius `r`. -/
theorem CanRGraft.mono_radius {α : Type*} [TopologicalSpace α] {X : Subshift α (Zd 2)}
    {F : Set (Zd 2)} {π : F → α} {x : Zd 2 → α} {r s : ℕ} {p : Zd 2}
    (h : CanRGraft X π x r p) (hrs : r ≤ s) : CanRGraft X π x s p := by
  rcases h with ⟨y, hy, hout, happ⟩
  exact ⟨y, hy, fun q hq ↦ hout q fun hqr ↦ hq (zdNeighborhood_mono Subset.rfl hrs hqr), happ⟩

/-- Monotonicity of `CanRGraft` under inclusion of ambient subshifts. -/
theorem CanRGraft.mono_subshift {α : Type*} [TopologicalSpace α] {X Y : Subshift α (Zd 2)}
    {F : Set (Zd 2)} {π : F → α} {x : Zd 2 → α} {r : ℕ} {p : Zd 2}
    (hXY : (X : Set (Zd 2 → α)) ⊆ (Y : Set (Zd 2 → α))) (h : CanRGraft X π x r p) :
    CanRGraft Y π x r p := by
  rcases h with ⟨y, hy, hout, happ⟩; exact ⟨y, hXY hy, hout, happ⟩

/-- The `F`-pattern appearing at position `p ∈ ℤ^2` in a configuration `x : Zd 2 → α`. -/
def patternAt {α : Type*} (F : Set (Zd 2)) (x : Zd 2 → α) (p : Zd 2) : F → α :=
  fun q ↦ x (p + q.1)

/-- Definitional expansion of `patternAt`. -/
theorem patternAt_def {α : Type*} (F : Set (Zd 2)) (x : Zd 2 → α) (p : Zd 2) :
    patternAt F x p = fun q ↦ x (p + q.1) := rfl

/-- Coordinate evaluation of `patternAt F x p`. -/
@[simp, grind =] theorem patternAt_apply {α : Type*} (F : Set (Zd 2)) (x : Zd 2 → α) (p : Zd 2)
    (q : F) : patternAt F x p q = x (p + q.1) := rfl

/-- For every `p ∈ ℤ^2`, `patternAt F x p` appears at `p` in `x`. -/
theorem appearsAt_patternAt_self {α : Type*} (F : Set (Zd 2)) (x : Zd 2 → α) (p : Zd 2) :
    AppearsAt (patternAt F x p) p x := fun _ ↦ rfl

/-- Finite-domain `(r, v)`-ramification in a `ℤ^2`-subshift `X`: a valid configuration `x ∈ X`
together with `u ∈ ℤ^2` and a finite pattern support `F : Finset (Zd 2)` such that for all
`lam, mu ∈ ℤ` with `0 < mu`, the `F`-pattern at `mu • u + lam • v` in `x` cannot be `r`-grafted
into `x` at `lam • v`. -/
def IsRamification {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2)) (x : Zd 2 → α)
    (r : ℕ) (v : Zd 2) : Prop :=
  x ∈ X ∧ ∃ (u : Zd 2) (F : Finset (Zd 2)), ∀ (lam mu : ℤ), 0 < mu →
    ¬ CanRGraft X (patternAt (F : Set (Zd 2)) x (mu • u + lam • v)) x r (lam • v)

/-- Definitional expansion of `IsRamification`. -/
theorem isRamification_def {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2))
    (x : Zd 2 → α) (r : ℕ) (v : Zd 2) :
    IsRamification X x r v =
      (x ∈ X ∧ ∃ (u : Zd 2) (F : Finset (Zd 2)), ∀ (lam mu : ℤ), 0 < mu →
        ¬ CanRGraft X (patternAt (F : Set (Zd 2)) x (mu • u + lam • v)) x r (lam • v)) := rfl

/-- Characterization of `IsRamification X x r v`. -/
@[simp, grind =] theorem isRamification_iff {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} {x : Zd 2 → α} {r : ℕ} {v : Zd 2} :
    IsRamification X x r v ↔
      x ∈ X ∧ ∃ (u : Zd 2) (F : Finset (Zd 2)), ∀ (lam mu : ℤ), 0 < mu →
        ¬ CanRGraft X (patternAt (F : Set (Zd 2)) x (mu • u + lam • v)) x r (lam • v) := Iff.rfl

/-- Unrestricted-domain `(r, v)`-ramification in a `ℤ^2`-subshift `X`, allowing arbitrary subsets
`F : Set (Zd 2)` as pattern supports. -/
def IsRamificationUnrestricted {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2))
    (x : Zd 2 → α) (r : ℕ) (v : Zd 2) : Prop :=
  x ∈ X ∧ ∃ (u : Zd 2) (F : Set (Zd 2)), ∀ (lam mu : ℤ), 0 < mu →
    ¬ CanRGraft X (patternAt F x (mu • u + lam • v)) x r (lam • v)

/-- Definitional expansion of `IsRamificationUnrestricted`. -/
theorem isRamificationUnrestricted_def {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2))
    (x : Zd 2 → α) (r : ℕ) (v : Zd 2) :
    IsRamificationUnrestricted X x r v =
      (x ∈ X ∧ ∃ (u : Zd 2) (F : Set (Zd 2)), ∀ (lam mu : ℤ), 0 < mu →
        ¬ CanRGraft X (patternAt F x (mu • u + lam • v)) x r (lam • v)) := rfl

/-- Characterization of `IsRamificationUnrestricted X x r v`. -/
@[simp, grind =] theorem isRamificationUnrestricted_iff {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} {x : Zd 2 → α} {r : ℕ} {v : Zd 2} :
    IsRamificationUnrestricted X x r v ↔
      x ∈ X ∧ ∃ (u : Zd 2) (F : Set (Zd 2)), ∀ (lam mu : ℤ), 0 < mu →
        ¬ CanRGraft X (patternAt F x (mu • u + lam • v)) x r (lam • v) := Iff.rfl

/-- Every finite-domain `(r, v)`-ramification is an unrestricted-domain `(r, v)`-ramification. -/
theorem IsRamification.isRamificationUnrestricted {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} {x : Zd 2 → α} {r : ℕ} {v : Zd 2} (h : IsRamification X x r v) :
    IsRamificationUnrestricted X x r v := by
  rcases h with ⟨hx, u, F, hng⟩; exact ⟨hx, u, (F : Set (Zd 2)), hng⟩

/-- Antitonicity of `IsRamification` in the radius: if `r ≤ r'`, every `(r', v)`-ramification is
also an `(r, v)`-ramification. -/
theorem IsRamification.anti_radius {α : Type*} [TopologicalSpace α] {X : Subshift α (Zd 2)}
    {x : Zd 2 → α} {r r' : ℕ} {v : Zd 2} (h : IsRamification X x r' v) (hr : r ≤ r') :
    IsRamification X x r v := by
  rcases h with ⟨hx, u, F, hng⟩
  exact ⟨hx, u, F, fun lam mu hmu hg ↦ hng lam mu hmu (hg.mono_radius hr)⟩

/-- Antitonicity of `IsRamificationUnrestricted` in the radius. -/
theorem IsRamificationUnrestricted.anti_radius {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} {x : Zd 2 → α} {r r' : ℕ} {v : Zd 2}
    (h : IsRamificationUnrestricted X x r' v) (hr : r ≤ r') :
    IsRamificationUnrestricted X x r v := by
  rcases h with ⟨hx, u, F, hng⟩
  exact ⟨hx, u, F, fun lam mu hmu hg ↦ hng lam mu hmu (hg.mono_radius hr)⟩

/-- Two vectors `v₁, v₂ ∈ ℤ^2` are linearly independent over `ℤ` if `a • v₁ + b • v₂ = 0` implies
`a = 0` and `b = 0`. -/
def AreIndependentVecs (v₁ v₂ : Zd 2) : Prop :=
  ∀ a b : ℤ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0

/-- Definitional expansion of `AreIndependentVecs`. -/
theorem areIndependentVecs_def (v₁ v₂ : Zd 2) :
    AreIndependentVecs v₁ v₂ = (∀ a b : ℤ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) := rfl

/-- Characterization of `AreIndependentVecs v₁ v₂`. -/
@[simp, grind =] theorem areIndependentVecs_iff {v₁ v₂ : Zd 2} :
    AreIndependentVecs v₁ v₂ ↔ ∀ a b : ℤ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := Iff.rfl

/-- Symmetry of `AreIndependentVecs`. -/
theorem AreIndependentVecs.symm {v₁ v₂ : Zd 2} (h : AreIndependentVecs v₁ v₂) :
    AreIndependentVecs v₂ v₁ := fun a b hab ↦ (h b a (by rw [add_comm]; exact hab)).symm

/-- Any vector independent of another vector in `ℤ^2` is nonzero. -/
theorem AreIndependentVecs.ne_zero_left {v₁ v₂ : Zd 2} (h : AreIndependentVecs v₁ v₂) :
    v₁ ≠ 0 := fun hv₁ ↦ by have := h 1 0 (by simp [hv₁]); omega

/-- The second vector in an independent pair in `ℤ^2` is nonzero. -/
theorem AreIndependentVecs.ne_zero_right {v₁ v₂ : Zd 2} (h : AreIndependentVecs v₁ v₂) :
    v₂ ≠ 0 := h.symm.ne_zero_left

/-- Independent vectors in `ℤ^2` are distinct. -/
theorem AreIndependentVecs.ne {v₁ v₂ : Zd 2} (h : AreIndependentVecs v₁ v₂) :
    v₁ ≠ v₂ := fun heq ↦ by
  have := h 1 (-1) (by subst heq; ext i; change 1 * v₁ i + -1 * v₁ i = 0; ring); omega

/-- Characterization of `AreIndependentVecs v₁ v₂` via non-vanishing of the `2 × 2` determinant
`v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0`. -/
theorem areIndependentVecs_iff_det_ne_zero {v₁ v₂ : Zd 2} :
    AreIndependentVecs v₁ v₂ ↔ v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
  refine ⟨fun h hdet ↦ ?_, fun hdet a b hab ↦ ?_⟩
  · by_cases hv₁0 : v₁ 0 = 0
    · by_cases hv₁1 : v₁ 1 = 0
      · exact h.ne_zero_left (by rw [← eta_vec2 v₁, hv₁0, hv₁1, vec2_zero])
      · have hrel : v₂ 1 • v₁ + (-v₁ 1) • v₂ = 0 := by
          ext i; fin_cases i
          · change v₂ 1 * v₁ 0 + -v₁ 1 * v₂ 0 = 0; linarith
          · change v₂ 1 * v₁ 1 + -v₁ 1 * v₂ 1 = 0; ring
        have := (h (v₂ 1) (-v₁ 1) hrel).2; omega
    · have hrel : v₂ 0 • v₁ + (-v₁ 0) • v₂ = 0 := by
        ext i; fin_cases i
        · change v₂ 0 * v₁ 0 + -v₁ 0 * v₂ 0 = 0; ring
        · change v₂ 0 * v₁ 1 + -v₁ 0 * v₂ 1 = 0; linarith
      have := (h (v₂ 0) (-v₁ 0) hrel).2; omega
  · have h0 : a * v₁ 0 + b * v₂ 0 = 0 := congrFun hab 0
    have h1 : a * v₁ 1 + b * v₂ 1 = 0 := congrFun hab 1
    have ha : a * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by
      have := congrArg (· * v₂ 1) h0; have := congrArg (· * v₂ 0) h1; linarith
    have hb : b * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by
      have := congrArg (v₁ 0 * ·) h1; have := congrArg (v₁ 1 * ·) h0; linarith
    exact ⟨(mul_eq_zero.mp ha).resolve_right hdet, (mul_eq_zero.mp hb).resolve_right hdet⟩

private theorem cramer_zd2 (v₁ v₂ u : Zd 2) :
    (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) • u =
      (u 0 * v₂ 1 - u 1 * v₂ 0) • v₁ + (v₁ 0 * u 1 - v₁ 1 * u 0) • v₂ := by
  rw [← eta_vec2 u, ← eta_vec2 v₁, ← eta_vec2 v₂]
  ext i; fin_cases i <;> simp <;> ring

/-- A `ℤ^2`-subshift `X` is ramified if for every radius `r ∈ ℕ` there exists an infinite set `V`
of pairwise independent vectors in `ℤ^2` such that `X` admits an `(r, v)`-ramification for every
`v ∈ V`. -/
def IsRamified {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2)) : Prop :=
  ∀ r : ℕ, ∃ V : Set (Zd 2), V.Infinite ∧ V.Pairwise AreIndependentVecs ∧
    ∀ v ∈ V, ∃ x, IsRamification X x r v

/-- Definitional expansion of `IsRamified`. -/
theorem isRamified_def {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2)) :
    IsRamified X = (∀ r : ℕ, ∃ V : Set (Zd 2), V.Infinite ∧ V.Pairwise AreIndependentVecs ∧
      ∀ v ∈ V, ∃ x, IsRamification X x r v) := rfl

/-- Characterization of `IsRamified X`. -/
@[simp, grind =] theorem isRamified_iff {α : Type*} [TopologicalSpace α] {X : Subshift α (Zd 2)} :
    IsRamified X ↔ ∀ r : ℕ, ∃ V : Set (Zd 2), V.Infinite ∧ V.Pairwise AreIndependentVecs ∧
      ∀ v ∈ V, ∃ x, IsRamification X x r v := Iff.rfl

/-- Unrestricted-domain variant of `IsRamified`, allowing infinite pattern supports `F ⊆ ℤ^2`. -/
def IsRamifiedUnrestricted {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2)) : Prop :=
  ∀ r : ℕ, ∃ V : Set (Zd 2), V.Infinite ∧ V.Pairwise AreIndependentVecs ∧
    ∀ v ∈ V, ∃ x, IsRamificationUnrestricted X x r v

/-- Definitional expansion of `IsRamifiedUnrestricted`. -/
theorem isRamifiedUnrestricted_def {α : Type*} [TopologicalSpace α] (X : Subshift α (Zd 2)) :
    IsRamifiedUnrestricted X =
      (∀ r : ℕ, ∃ V : Set (Zd 2), V.Infinite ∧ V.Pairwise AreIndependentVecs ∧
        ∀ v ∈ V, ∃ x, IsRamificationUnrestricted X x r v) := rfl

/-- Characterization of `IsRamifiedUnrestricted X`. -/
@[simp, grind =] theorem isRamifiedUnrestricted_iff {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} :
    IsRamifiedUnrestricted X ↔
      ∀ r : ℕ, ∃ V : Set (Zd 2), V.Infinite ∧ V.Pairwise AreIndependentVecs ∧
        ∀ v ∈ V, ∃ x, IsRamificationUnrestricted X x r v := Iff.rfl

/-- Every ramified subshift satisfies `IsRamifiedUnrestricted`. -/
theorem IsRamified.isRamifiedUnrestricted {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} (h : IsRamified X) : IsRamifiedUnrestricted X := fun r ↦ by
  rcases h r with ⟨V, hVinf, hVpw, hVram⟩
  exact ⟨V, hVinf, hVpw, fun v hv ↦ (hVram v hv).imp fun _ hx ↦ hx.isRamificationUnrestricted⟩

private theorem exists_infinite_pairwise_of_seq {P : ℕ → Zd 2 → Prop}
    (hanti : ∀ {r r' v}, P r' v → r ≤ r' → P r v)
    (v : ℕ → Zd 2) (hind : Pairwise fun i j ↦ AreIndependentVecs (v i) (v j))
    (hP : ∀ r : ℕ, P r (v r)) (r : ℕ) :
    ∃ V : Set (Zd 2), V.Infinite ∧ V.Pairwise AreIndependentVecs ∧ ∀ w ∈ V, P r w := by
  have hv_inj : Function.Injective v := fun i j hij ↦ by_contra fun hne ↦ (hind hne).ne hij
  refine ⟨range fun k : ℕ ↦ v (r + k),
    infinite_range_of_injective fun k₁ k₂ h ↦ Nat.add_left_cancel (hv_inj h), ?_, ?_⟩
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne; exact hind fun hk ↦ hne (congrArg v hk)
  · rintro _ ⟨k, rfl⟩; exact hanti (hP (r + k)) (Nat.le_add_right r k)

/-- Sequence criterion for `IsRamified`: to show `X` is ramified, it suffices to exhibit a sequence
`v : ℕ → Zd 2` of pairwise independent vectors such that `X` admits an `(r, v r)`-ramification for
each `r ∈ ℕ`. -/
theorem isRamified_of_seq {α : Type*} [TopologicalSpace α] {X : Subshift α (Zd 2)}
    (v : ℕ → Zd 2) (hind : Pairwise fun i j ↦ AreIndependentVecs (v i) (v j))
    (hram : ∀ r : ℕ, ∃ x, IsRamification X x r (v r)) : IsRamified X :=
  exists_infinite_pairwise_of_seq (fun ⟨x, hx⟩ hr ↦ ⟨x, hx.anti_radius hr⟩) v hind hram

/-- Sequence criterion for `IsRamifiedUnrestricted`. -/
theorem isRamifiedUnrestricted_of_seq {α : Type*} [TopologicalSpace α] {X : Subshift α (Zd 2)}
    (v : ℕ → Zd 2) (hind : Pairwise fun i j ↦ AreIndependentVecs (v i) (v j))
    (hram : ∀ r : ℕ, ∃ x, IsRamificationUnrestricted X x r (v r)) :
    IsRamifiedUnrestricted X :=
  exists_infinite_pairwise_of_seq (fun ⟨x, hx⟩ hr ↦ ⟨x, hx.anti_radius hr⟩) v hind hram

/-! ### Subshift monotonicity, failure of strong irreducibility, and weak-conjugacy invariance -/

/-- If `R ⊆ S ⊆ T` are Wang tilesets and `wangSubshift T` admits ramifications for all radii using
configurations from `wangSubshift R`, then `wangSubshift S` is ramified. -/
theorem isRamified_wangSubshift_of_subset {C : Type*} {R S T : Set (WangTile C)}
    (hRS : R ⊆ S) (hST : S ⊆ T)
    (hram : ∀ r : ℕ, ∃ V : Set (Zd 2), V.Infinite ∧ V.Pairwise AreIndependentVecs ∧
      ∀ v ∈ V, ∃ x ∈ wangSubshift R, IsRamification (wangSubshift T) x r v) :
    IsRamified (wangSubshift S) := fun r ↦ by
  rcases hram r with ⟨V, hVinf, hVpw, hV⟩
  refine ⟨V, hVinf, hVpw, fun v hv ↦ ?_⟩
  rcases hV v hv with ⟨x, hxR, _, u, F, hng⟩
  exact ⟨x, wangSubshift_mono hRS hxR, u, F,
    fun lam mu hmu hg ↦ hng lam mu hmu (hg.mono_subshift (wangSubshift_mono hST))⟩

/-- Sequence form of `isRamified_wangSubshift_of_subset` for intermediate Wang tilesets
`R ⊆ S ⊆ T`. -/
theorem isRamified_wangSubshift_of_seq_subset {C : Type*} {R S T : Set (WangTile C)}
    (hRS : R ⊆ S) (hST : S ⊆ T) (v : ℕ → Zd 2)
    (hind : Pairwise fun i j ↦ AreIndependentVecs (v i) (v j))
    (hram : ∀ r : ℕ, ∃ x ∈ wangSubshift R, IsRamification (wangSubshift T) x r (v r)) :
    IsRamified (wangSubshift S) :=
  isRamified_of_seq v hind fun r ↦ by
    rcases hram r with ⟨x, hxR, _, u, F, hng⟩
    exact ⟨x, wangSubshift_mono hRS hxR, u, F,
      fun lam mu hmu hg ↦ hng lam mu hmu (hg.mono_subshift (wangSubshift_mono hST))⟩

/-- Every subshift satisfying `IsRamifiedUnrestricted` has at least two distinct configurations. -/
theorem IsRamifiedUnrestricted.nontrivial {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} (h : IsRamifiedUnrestricted X) : Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  rcases h 0 with ⟨V, hVinf, _, hVram⟩
  rcases hVinf.nonempty with ⟨v, hv⟩
  rcases hVram v hv with ⟨x, hx, u, F, hng⟩
  have hconst : ∀ p : Zd 2, x p = x 0 := fun p ↦ by
    have heq : (⟨shift p x, X.mapsTo p hx⟩ : X) = ⟨x, hx⟩ := Subsingleton.elim _ _
    simpa [shift_apply] using congrFun (congrArg Subtype.val heq) 0
  refine hng 0 1 (by omega) ⟨x, hx, fun _ _ ↦ rfl, fun q ↦ ?_⟩
  simp only [patternAt_apply, hconst]

/-- Every ramified subshift has at least two distinct configurations. -/
theorem IsRamified.nontrivial {α : Type*} [TopologicalSpace α] {X : Subshift α (Zd 2)}
    (h : IsRamified X) : Nontrivial X := h.isRamifiedUnrestricted.nontrivial

/-- No subshift satisfying `IsRamifiedUnrestricted` is strongly irreducible. -/
theorem not_isStronglyIrreducible_of_isRamifiedUnrestricted {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} (hram : IsRamifiedUnrestricted X) : ¬ IsStronglyIrreducible X := by
  rintro ⟨n, hn⟩
  rcases hram n with ⟨V, hVinf, _, hVram⟩
  rcases hVinf.nonempty with ⟨v, hv⟩
  rcases hVram v hv with ⟨x, hx, u, F, hng⟩
  have hdisj : Disjoint F (zdNeighborhood F n)ᶜ :=
    Set.disjoint_left.mpr fun p hpF hpC ↦ hpC (subset_zdNeighborhood F n hpF)
  have hdist : HasMinSetDist F (zdNeighborhood F n)ᶜ n := fun p hpF q hqC ↦ by
    have hnot : ¬ zdDist q p ≤ n := fun hqp ↦ hqC ⟨p, hpF, hqp⟩
    rw [zdDist_comm]; omega
  obtain ⟨y, hyX, hyF, hyC⟩ := (hn F (zdNeighborhood F n)ᶜ hdisj hdist).2
    (patternAt F x u) (fun q ↦ x q.1)
    ⟨shift u x, X.mapsTo u hx, fun _ ↦ rfl⟩ ⟨x, hx, fun _ ↦ rfl⟩
  refine hng 0 1 (by omega) ⟨y, hyX, fun q hq ↦ ?_, fun q ↦ ?_⟩
  · rw [zero_zsmul, shiftSet_zero] at hq; exact hyC ⟨q, hq⟩
  · simpa [one_zsmul, zero_zsmul] using hyF q

/-- No ramified `ℤ^2`-subshift is strongly irreducible. -/
theorem not_isStronglyIrreducible_of_isRamified {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} (hram : IsRamified X) : ¬ IsStronglyIrreducible X :=
  not_isStronglyIrreducible_of_isRamifiedUnrestricted hram.isRamifiedUnrestricted

private theorem addMonoidHom_zd2_lipschitz (ψ : Zd 2 →+ Zd 2) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ p q : Zd 2, zdDist (ψ p) (ψ q) ≤ zdDist p q * C := by
  let c₀ : ℕ := zdDist (ψ (vec2 1 0)) 0
  let c₁ : ℕ := zdDist (ψ (vec2 0 1)) 0
  let C : ℕ := c₀ + c₁ + 1
  refine ⟨C, by omega, fun p q ↦ ?_⟩
  have hdecomp : p - q = (p 0 - q 0) • vec2 1 0 + (p 1 - q 1) • vec2 0 1 := by
    ext i; fin_cases i <;> simp
  have hψ : ψ p - ψ q = (p 0 - q 0) • ψ (vec2 1 0) + (p 1 - q 1) • ψ (vec2 0 1) := by
    rw [← map_sub, hdecomp, map_add, map_zsmul, map_zsmul]
  rw [zdDist_le_iff]; intro j
  have hb0 : ((ψ (vec2 1 0)) j).natAbs ≤ c₀ := by
    simpa using natAbs_sub_le_zdDist (ψ (vec2 1 0)) 0 j
  have hb1 : ((ψ (vec2 0 1)) j).natAbs ≤ c₁ := by
    simpa using natAbs_sub_le_zdDist (ψ (vec2 0 1)) 0 j
  have hval : ψ p j - ψ q j = (p 0 - q 0) * (ψ (vec2 1 0)) j + (p 1 - q 1) * (ψ (vec2 0 1)) j :=
    congrFun hψ j
  have htri := Int.natAbs_add_le ((p 0 - q 0) * (ψ (vec2 1 0)) j)
    ((p 1 - q 1) * (ψ (vec2 0 1)) j)
  rw [← hval, Int.natAbs_mul, Int.natAbs_mul] at htri
  have hmul0 := Nat.mul_le_mul (natAbs_sub_le_zdDist p q 0) hb0
  have hmul1 := Nat.mul_le_mul (natAbs_sub_le_zdDist p q 1) hb1
  have hsum : zdDist p q * c₀ + zdDist p q * c₁ ≤ zdDist p q * C := by dsimp [C]; nlinarith
  omega

private theorem IsRamified.reindex {α : Type*} [TopologicalSpace α] {X : Subshift α (Zd 2)}
    (hX : IsRamified X) (φ : Zd 2 ≃+ Zd 2) : IsRamified (reindexSubshift φ X) := by
  classical
  obtain ⟨C, _, hC⟩ := addMonoidHom_zd2_lipschitz φ.toAddMonoidHom
  intro r
  rcases hX (r * C) with ⟨V, hVinf, hVpw, hVram⟩
  refine ⟨φ.symm '' V, hVinf.image φ.symm.injective.injOn, ?_, ?_⟩
  · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hne a b hab
    refine hVpw hv₁ hv₂ (fun heq ↦ hne (congrArg φ.symm heq)) a b ?_
    simpa [map_add, map_zsmul] using congrArg φ hab
  · rintro _ ⟨v, hv, rfl⟩
    rcases hVram v hv with ⟨x, hx, u, F, hng⟩
    have hz : x ∘ φ ∈ reindexSubshift φ X := by
      change (x ∘ φ) ∘ φ.symm ∈ X
      have heq : (x ∘ φ) ∘ φ.symm = x := funext fun q ↦ congrArg x (φ.apply_symm_apply q)
      rw [heq]; exact hx
    refine ⟨x ∘ φ, hz, φ.symm u, F.image φ.symm, fun lam mu hmu hg ↦ hng lam mu hmu ?_⟩
    rcases hg with ⟨y', hy', hout', happ'⟩
    refine ⟨y' ∘ φ.symm, hy', fun p hp ↦ ?_, fun q ↦ ?_⟩
    · have hp' : φ.symm p ∉
          zdNeighborhood (shiftSet (lam • φ.symm v) (↑(F.image φ.symm) : Set (Zd 2))) r := by
        rintro ⟨s', hs', hdist'⟩
        have hs_mem : s' - lam • φ.symm v ∈ F.image φ.symm :=
          Finset.mem_coe.mp (mem_shiftSet_iff.mp hs')
        rcases Finset.mem_image.mp hs_mem with ⟨q₀, hq₀F, hq₀_eq⟩
        have hφs : φ s' = lam • v + q₀ := by
          have h1 := congrArg φ hq₀_eq
          rw [φ.apply_symm_apply, map_sub, map_zsmul, φ.apply_symm_apply] at h1
          exact eq_add_of_sub_eq' h1.symm
        refine hp ⟨lam • v + q₀, ?_, ?_⟩
        · rw [mem_shiftSet_iff, add_sub_cancel_left]; exact Finset.mem_coe.mpr hq₀F
        · have hlip := hC (φ.symm p) s'
          simp only [AddEquiv.coe_toAddMonoidHom, φ.apply_symm_apply, hφs] at hlip
          exact hlip.trans (Nat.mul_le_mul_right C hdist')
      simpa [Function.comp_apply, φ.apply_symm_apply] using hout' (φ.symm p) hp'
    · have hmem : φ.symm q.1 ∈ (↑(F.image φ.symm) : Set (Zd 2)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp q.2))
      have hval := happ' ⟨φ.symm q.1, hmem⟩
      have harg1 : φ.symm (lam • v + q.1) = lam • φ.symm v + φ.symm q.1 := by
        rw [map_add, map_zsmul]
      have harg2 : φ ((mu • φ.symm u + lam • φ.symm v) + φ.symm q.1) =
          (mu • u + lam • v) + q.1 := by simp [map_add, map_zsmul]
      simp only [Function.comp_apply, patternAt_apply] at hval ⊢
      rw [harg1, hval, harg2]

private theorem add_mem_finsetNeighborhood {F : Finset (Zd 2)} {W : ℕ} {q w : Zd 2}
    (hq : q ∈ F) (hw : zdDist w 0 ≤ W) : q + w ∈ finsetNeighborhood F W :=
  mem_finsetNeighborhood_iff.mpr ⟨q, hq, by
    have heq : zdDist (q + w) q = zdDist w 0 := by simpa using zdDist_add_left q w 0
    exact heq ▸ hw⟩

private theorem notMem_zdNeighborhood_finsetNeighborhood {F : Finset (Zd 2)} {r W : ℕ}
    {c p w : Zd 2} (hp : p ∉ zdNeighborhood (shiftSet c (F : Set (Zd 2))) (r + 2 * W))
    (hw : zdDist w 0 ≤ W) :
    p + w ∉ zdNeighborhood (shiftSet c (finsetNeighborhood F W : Set (Zd 2))) r := by
  rintro ⟨s, hs, hdps⟩
  rcases mem_finsetNeighborhood_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hs)) with
    ⟨q₀, hq₀F, hd_sq⟩
  have hdpw : zdDist p (p + w) ≤ W := by
    have heq : zdDist p (p + w) = zdDist 0 w := by simpa using zdDist_add_left p 0 w
    rw [heq, zdDist_comm]; exact hw
  have hds : zdDist s (c + q₀) ≤ W := by
    have heq : zdDist (s - c) q₀ = zdDist s (c + q₀) := by
      simpa [sub_eq_add_neg, add_comm] using zdDist_add_left (-c) s (c + q₀)
    exact heq ▸ hd_sq
  have htr1 := zdDist_triangle p (p + w) (c + q₀)
  have htr2 := zdDist_triangle (p + w) s (c + q₀)
  refine hp ⟨c + q₀, ?_, by omega⟩
  rw [mem_shiftSet_iff, add_sub_cancel_left]; exact Finset.mem_coe.mpr hq₀F

/-- If `Y` factors onto `X` over finite discrete alphabets and `X` is ramified, then `Y` is
ramified. -/
theorem IsRamified.of_isFactorMap_target {α₁ α₂ : Type*}
    [TopologicalSpace α₁] [DiscreteTopology α₁]
    [TopologicalSpace α₂] [DiscreteTopology α₂] [Finite α₂]
    {X : Subshift α₁ (Zd 2)} {Y : Subshift α₂ (Zd 2)} {g : Y → X}
    (hX : IsRamified X) (hg : Y.IsFactorMap X g) : IsRamified Y := by
  have _ : Nonempty X := hX.nontrivial.to_nonempty
  have _ : Nonempty α₁ := ⟨(Classical.arbitrary X).1 0⟩
  obtain ⟨U, loc, hloc⟩ := (Subshift.isMorphism_iff_exists_slidingBlockCode Y X g).mp hg.1
  let W : ℕ := U.sup fun w ↦ zdDist w 0
  have hU_le : ∀ w ∈ U, zdDist w 0 ≤ W := fun w hw ↦ Finset.le_sup (f := fun u ↦ zdDist u 0) hw
  intro r
  rcases hX (r + 2 * W) with ⟨V, hVinf, hVpw, hVram⟩
  refine ⟨V, hVinf, hVpw, fun v hv ↦ ?_⟩
  rcases hVram v hv with ⟨x, hx, u, F, hng⟩
  obtain ⟨y₀, hy₀_eq⟩ := hg.2 ⟨x, hx⟩
  have hx_eq : (g y₀).1 = x := congrArg Subtype.val hy₀_eq
  let F_Y : Finset (Zd 2) := finsetNeighborhood F W
  refine ⟨y₀.1, y₀.2, u, F_Y, fun lam mu hmu hgy ↦ hng lam mu hmu ?_⟩
  rcases hgy with ⟨y, hy, hout, happ⟩
  refine ⟨(g ⟨y, hy⟩).1, (g ⟨y, hy⟩).2, fun p hp ↦ ?_, fun q ↦ ?_⟩
  · rw [hloc ⟨y, hy⟩, ← hx_eq, hloc y₀]
    exact slidingBlockCode_apply_congr loc fun w hw ↦
      hout (p + w) (notMem_zdNeighborhood_finsetNeighborhood hp (hU_le w hw))
  · rw [hloc ⟨y, hy⟩, patternAt_apply, ← hx_eq, hloc y₀, slidingBlockCode_apply,
      slidingBlockCode_apply]
    exact congrArg loc (funext fun w ↦ by
      have hqw := add_mem_finsetNeighborhood (Finset.mem_coe.mp q.2) (hU_le w.1 w.2)
      simpa [patternAt_apply, add_assoc] using happ ⟨q.1 + w.1, Finset.mem_coe.mpr hqw⟩)

/-- Ramification is invariant under weak conjugacy between `ℤ^2`-subshifts over finite discrete
alphabets. -/
theorem IsRamified.of_isSubshiftWeaklyConjugate {α₁ α₂ : Type*}
    [TopologicalSpace α₁] [DiscreteTopology α₁]
    [TopologicalSpace α₂] [DiscreteTopology α₂] [Finite α₂]
    {X : Subshift α₁ (Zd 2)} {Y : Subshift α₂ (Zd 2)}
    (hX : IsRamified X) (hXY : IsSubshiftWeaklyConjugate X Y) : IsRamified Y := by
  rcases hXY with ⟨f, φ, hf⟩
  exact (hX.reindex φ).of_isFactorMap_target (subshiftEquivOfWeakConjugacy f φ hf).symm.isFactorMap

/-! ### Step A: Normal form for `InL0 2` via coordinatewise periods -/

private def HasCoordPeriods {β : Type} (S : Set (Zd 2 → β)) : Prop :=
  ∃ (k : ℕ) (B : Fin k → Type) (_ : ∀ i, Fintype (B i)) (ι : β → ∀ i, B i) (h : Fin k → Zd 2),
    Function.Injective ι ∧ (∀ i, h i ≠ 0) ∧ ∀ s ∈ S, ∀ (i : Fin k) (q : Zd 2),
      ι (s (q + h i)) i = ι (s q) i

private theorem hasCoordPeriods_punit :
    HasCoordPeriods (fullShift PUnit (Zd 2) : Set (Zd 2 → PUnit)) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, fun _ i ↦ i.elim0, Fin.elim0,
    fun a b _ ↦ Subsingleton.elim a b, fun i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩

private theorem hasCoordPeriods_of_period {β : Type} [Finite β] {S : Set (Zd 2 → β)}
    {h₀ : Zd 2} (hh₀ : h₀ ≠ 0) (hper : ∀ s ∈ S, ∀ q : Zd 2, s (q + h₀) = s q) :
    HasCoordPeriods S := by
  have _ : Fintype β := Fintype.ofFinite β
  exact ⟨1, fun _ ↦ β, fun _ ↦ inferInstance, fun b _ ↦ b, fun _ ↦ h₀,
    fun _ _ hab ↦ congrFun hab 0, fun _ ↦ hh₀, fun s hs _ q ↦ hper s hs q⟩

private theorem HasCoordPeriods.prod {β₁ β₂ : Type} [TopologicalSpace β₁] [TopologicalSpace β₂]
    {P₁ : Subshift β₁ (Zd 2)} {P₂ : Subshift β₂ (Zd 2)}
    (h₁ : HasCoordPeriods (P₁ : Set (Zd 2 → β₁)))
    (h₂ : HasCoordPeriods (P₂ : Set (Zd 2 → β₂))) :
    HasCoordPeriods (prodSubshift P₁ P₂ : Set (Zd 2 → β₁ × β₂)) := by
  rcases h₁ with ⟨k₁, B₁, hB₁, ι₁, v₁, hι₁, hv₁, hp₁⟩
  rcases h₂ with ⟨k₂, B₂, hB₂, ι₂, v₂, hι₂, hv₂, hp₂⟩
  let e : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂) := finSumFinEquiv
  let B' : Fin k₁ ⊕ Fin k₂ → Type := Sum.elim B₁ B₂
  let hB' : ∀ s, Fintype (B' s) := fun s ↦ match s with | .inl i₁ => hB₁ i₁ | .inr i₂ => hB₂ i₂
  let ι' : β₁ × β₂ → ∀ s, B' s := fun b s ↦ match s with
    | .inl i₁ => ι₁ b.1 i₁
    | .inr i₂ => ι₂ b.2 i₂
  let v' : Fin k₁ ⊕ Fin k₂ → Zd 2 := Sum.elim v₁ v₂
  refine ⟨k₁ + k₂, fun i ↦ B' (e.symm i), fun i ↦ hB' (e.symm i),
    fun b i ↦ ι' b (e.symm i), fun i ↦ v' (e.symm i), ?_, ?_, ?_⟩
  · intro a b hab
    refine Prod.ext (hι₁ (funext fun i₁ ↦ ?_)) (hι₂ (funext fun i₂ ↦ ?_))
    · have h := congrFun hab (e (.inl i₁))
      dsimp only at h; rw [e.symm_apply_apply] at h; exact h
    · have h := congrFun hab (e (.inr i₂))
      dsimp only at h; rw [e.symm_apply_apply] at h; exact h
  · intro i
    rcases h_eq : e.symm i with i₁ | i₂
    · dsimp only [v']; rw [h_eq]; exact hv₁ i₁
    · dsimp only [v']; rw [h_eq]; exact hv₂ i₂
  · intro s hs i q
    rcases h_eq : e.symm i with i₁ | i₂
    · dsimp only [ι', v']; rw [h_eq]; exact hp₁ (fun r ↦ (s r).1) hs.1 i₁ q
    · dsimp only [ι', v']; rw [h_eq]; exact hp₂ (fun r ↦ (s r).2) hs.2 i₂ q

private def HasNormalForm {α : Type} [TopologicalSpace α] (X : Subshift α (Zd 2)) : Prop :=
  ∃ (AZ C AP : Type) (_ : TopologicalSpace AZ) (_ : DiscreteTopology AZ) (_ : Finite AZ)
    (_ : TopologicalSpace C) (_ : DiscreteTopology C) (_ : Finite C) (_ : Nonempty C)
    (_ : TopologicalSpace AP) (_ : DiscreteTopology AP) (_ : Finite AP)
    (Z : Subshift AZ (Zd 2)) (P : Subshift AP (Zd 2))
    (π : prodSubshift Z (prodSubshift (fullShift C (Zd 2)) P) → X),
    (Z : Set (Zd 2 → AZ)).Nonempty ∧ (Z : Set (Zd 2 → AZ)).Countable ∧
    (P : Set (Zd 2 → AP)).Nonempty ∧ HasCoordPeriods (P : Set (Zd 2 → AP)) ∧
    (prodSubshift Z (prodSubshift (fullShift C (Zd 2)) P)).IsFactorMap X π

private theorem HasNormalForm.mk' {α AZ C AP : Type} [TopologicalSpace α]
    [TopologicalSpace AZ] [DiscreteTopology AZ] [Finite AZ]
    [TopologicalSpace C] [DiscreteTopology C] [Finite C] [Nonempty C]
    [TopologicalSpace AP] [DiscreteTopology AP] [Finite AP]
    {X : Subshift α (Zd 2)} (Z : Subshift AZ (Zd 2)) (P : Subshift AP (Zd 2))
    (π : prodSubshift Z (prodSubshift (fullShift C (Zd 2)) P) → X)
    (hZne : (Z : Set (Zd 2 → AZ)).Nonempty) (hZcnt : (Z : Set (Zd 2 → AZ)).Countable)
    (hPne : (P : Set (Zd 2 → AP)).Nonempty) (hPper : HasCoordPeriods (P : Set (Zd 2 → AP)))
    (hπ : (prodSubshift Z (prodSubshift (fullShift C (Zd 2)) P)).IsFactorMap X π) :
    HasNormalForm X :=
  ⟨AZ, C, AP, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Z, P, π,
    hZne, hZcnt, hPne, hPper, hπ⟩

private theorem normal_form_fullShift (A : Type) [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [Nonempty A] : HasNormalForm (fullShift A (Zd 2)) := by
  refine HasNormalForm.mk' (C := A) (fullShift PUnit (Zd 2)) (fullShift PUnit (Zd 2))
    (fun w ↦ ⟨fun q ↦ (w.1 q).2.1, trivial⟩)
    ⟨fun _ ↦ PUnit.unit, trivial⟩ (Set.to_countable _) ⟨fun _ ↦ PUnit.unit, trivial⟩
    hasCoordPeriods_punit ⟨⟨?_, fun _ _ ↦ rfl⟩, fun x ↦
      ⟨⟨fun q ↦ (PUnit.unit, (x.1 q, PUnit.unit)), trivial, trivial, trivial⟩, Subtype.ext rfl⟩⟩
  exact Continuous.subtype_mk (continuous_pi fun q ↦
    continuous_fst.comp (continuous_snd.comp ((continuous_apply q).comp continuous_subtype_val))) _

private theorem inL0_normal_form {α : Type} [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
    {X : Subshift α (Zd 2)} (hX : InL0 2 X) : HasNormalForm X := by
  induction hX with
  | fullShift A => exact normal_form_fullShift A
  | periodic α₀ H =>
    by_cases hne : ∃ h₀ ∈ H, h₀ ≠ 0
    · rcases hne with ⟨h₀, hh₀H, hh₀_ne⟩
      refine HasNormalForm.mk' (C := PUnit) (fullShift PUnit (Zd 2)) (periodicSubshift α₀ H)
        (fun w ↦ ⟨fun q ↦ (w.1 q).2.2, w.2.2.2⟩)
        ⟨fun _ ↦ PUnit.unit, trivial⟩ (Set.to_countable _)
        ⟨fun _ ↦ Classical.arbitrary α₀, fun _ _ _ ↦ rfl⟩
        (hasCoordPeriods_of_period hh₀_ne (fun s hs q ↦ hs q h₀ hh₀H))
        ⟨⟨?_, fun _ _ ↦ rfl⟩, fun x ↦
          ⟨⟨fun q ↦ (PUnit.unit, (PUnit.unit, x.1 q)), trivial, trivial, x.2⟩, Subtype.ext rfl⟩⟩
      exact Continuous.subtype_mk (continuous_pi fun q ↦
        continuous_snd.comp
          (continuous_snd.comp ((continuous_apply q).comp continuous_subtype_val))) _
    · push Not at hne
      have hbot : H = ⊥ := by
        ext h; simp only [AddSubgroup.mem_bot]; exact ⟨hne h, fun hh ↦ hh ▸ H.zero_mem⟩
      rw [hbot, periodicSubshift_bot]; exact normal_form_fullShift α₀
  | @countable α₀ _ _ _ X₀ hne hcnt =>
    refine HasNormalForm.mk' (C := PUnit) X₀ (fullShift PUnit (Zd 2))
      (fun w ↦ ⟨fun q ↦ (w.1 q).1, w.2.1⟩) hne hcnt ⟨fun _ ↦ PUnit.unit, trivial⟩
      hasCoordPeriods_punit ⟨⟨?_, fun _ _ ↦ rfl⟩, fun x ↦
        ⟨⟨fun q ↦ (x.1 q, (PUnit.unit, PUnit.unit)), x.2, trivial, trivial⟩, Subtype.ext rfl⟩⟩
    exact Continuous.subtype_mk (continuous_pi fun q ↦
      continuous_fst.comp ((continuous_apply q).comp continuous_subtype_val)) _
  | @prod _ _ _ _ _ _ _ _ X₁ X₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨AZ₁, C₁, AP₁, _, _, _, _, _, _, _, _, _, _,
      Z₁, P₁, π₁, hZ₁ne, hZ₁cnt, hP₁ne, hP₁per, hπ₁⟩
    rcases ih₂ with ⟨AZ₂, C₂, AP₂, _, _, _, _, _, _, _, _, _, _,
      Z₂, P₂, π₂, hZ₂ne, hZ₂cnt, hP₂ne, hP₂per, hπ₂⟩
    have _ : Countable Z₁ := hZ₁cnt.to_subtype
    have _ : Countable Z₂ := hZ₂cnt.to_subtype
    have _ : Countable (prodSubshift Z₁ Z₂) :=
      (prodSubshiftHomeomorph Z₁ Z₂).injective.countable
    rcases hZ₁ne with ⟨z₁, hz₁⟩; rcases hZ₂ne with ⟨z₂, hz₂⟩
    rcases hP₁ne with ⟨p₁, hp₁⟩; rcases hP₂ne with ⟨p₂, hp₂⟩
    let Dom := prodSubshift (prodSubshift Z₁ Z₂)
      (prodSubshift (fullShift (C₁ × C₂) (Zd 2)) (prodSubshift P₁ P₂))
    let fstDom : Dom → prodSubshift Z₁ (prodSubshift (fullShift C₁ (Zd 2)) P₁) :=
      fun w ↦ ⟨fun q ↦ ((w.1 q).1.1, ((w.1 q).2.1.1, (w.1 q).2.2.1)), w.2.1.1, trivial, w.2.2.2.1⟩
    let sndDom : Dom → prodSubshift Z₂ (prodSubshift (fullShift C₂ (Zd 2)) P₂) :=
      fun w ↦ ⟨fun q ↦ ((w.1 q).1.2, ((w.1 q).2.1.2, (w.1 q).2.2.2)), w.2.1.2, trivial, w.2.2.2.2⟩
    have hfst_cont : Continuous fstDom := Continuous.subtype_mk (continuous_pi fun q ↦ by
      have hq : Continuous fun w : Dom ↦ w.1 q := (continuous_apply q).comp continuous_subtype_val
      exact (continuous_fst.comp (continuous_fst.comp hq)).prodMk
        ((continuous_fst.comp (continuous_fst.comp (continuous_snd.comp hq))).prodMk
          (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hq))))) _
    have hsnd_cont : Continuous sndDom := Continuous.subtype_mk (continuous_pi fun q ↦ by
      have hq : Continuous fun w : Dom ↦ w.1 q := (continuous_apply q).comp continuous_subtype_val
      exact (continuous_snd.comp (continuous_fst.comp hq)).prodMk
        ((continuous_snd.comp (continuous_fst.comp (continuous_snd.comp hq))).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hq))))) _
    let π : Dom → prodSubshift X₁ X₂ := fun w ↦
      ⟨fun q ↦ ((π₁ (fstDom w)).1 q, (π₂ (sndDom w)).1 q), (π₁ (fstDom w)).2, (π₂ (sndDom w)).2⟩
    refine HasNormalForm.mk' (C := C₁ × C₂) (prodSubshift Z₁ Z₂) (prodSubshift P₁ P₂) π
      ⟨fun q ↦ (z₁ q, z₂ q), hz₁, hz₂⟩ (Set.to_countable _)
      ⟨fun q ↦ (p₁ q, p₂ q), hp₁, hp₂⟩ (hP₁per.prod hP₂per) ⟨⟨?_, fun g w ↦ ?_⟩, fun y ↦ ?_⟩
    · refine Continuous.subtype_mk (continuous_pi fun q ↦ ?_) _
      have hc₁ := (continuous_apply q).comp (continuous_subtype_val.comp (hπ₁.1.1.comp hfst_cont))
      have hc₂ := (continuous_apply q).comp (continuous_subtype_val.comp (hπ₂.1.1.comp hsnd_cont))
      exact hc₁.prodMk hc₂
    · have hf_sh : fstDom (Dom.restrictShift g w) =
          (prodSubshift _ _).restrictShift g (fstDom w) := Subtype.ext rfl
      have hs_sh : sndDom (Dom.restrictShift g w) =
          (prodSubshift _ _).restrictShift g (sndDom w) := Subtype.ext rfl
      refine Subtype.ext (funext fun q ↦ Prod.ext ?_ ?_)
      · exact congrFun (congrArg Subtype.val (hf_sh ▸ hπ₁.1.2 g (fstDom w))) q
      · exact congrFun (congrArg Subtype.val (hs_sh ▸ hπ₂.1.2 g (sndDom w))) q
    · obtain ⟨u₁, hu₁⟩ := hπ₁.2 ⟨fun q ↦ (y.1 q).1, y.2.1⟩
      obtain ⟨u₂, hu₂⟩ := hπ₂.2 ⟨fun q ↦ (y.1 q).2, y.2.2⟩
      let w : Dom := ⟨fun q ↦ (((u₁.1 q).1, (u₂.1 q).1),
          (((u₁.1 q).2.1, (u₂.1 q).2.1), ((u₁.1 q).2.2, (u₂.1 q).2.2))),
        ⟨u₁.2.1, u₂.2.1⟩, trivial, u₁.2.2.2, u₂.2.2.2⟩
      have hw₁ : fstDom w = u₁ := Subtype.ext <| funext fun q ↦ by rcases u₁.1 q with ⟨_, _, _⟩; rfl
      have hw₂ : sndDom w = u₂ := Subtype.ext <| funext fun q ↦ by rcases u₂.1 q with ⟨_, _, _⟩; rfl
      refine ⟨w, Subtype.ext <| funext fun q ↦ ?_⟩
      change ((π₁ (fstDom w)).1 q, (π₂ (sndDom w)).1 q) = y.1 q
      rw [hw₁, hw₂, hu₁, hu₂, Prod.eta]
  | @factor _ _ _ _ _ _ _ _ _ _ f _ hf ih =>
    rcases ih with ⟨AZ, C, AP, _, _, _, _, _, _, _, _, _, _,
      Z, P, π₀, hZne, hZcnt, hPne, hPper, hπ₀⟩
    exact HasNormalForm.mk' Z P (f ∘ π₀) hZne hZcnt hPne hPper (hf.comp hπ₀)

/-! ### Step B: Eliminating the countable factor `Z` via Zorn, Baire Category, and Weak Mixing -/

private theorem coord_period_zsmul {β B : Type*} {p₀ : Zd 2 → β} {πB : β → B} {v : Zd 2}
    (hper : ∀ q : Zd 2, πB (p₀ (q + v)) = πB (p₀ q)) (n : ℤ) (q : Zd 2) :
    πB (p₀ (q + n • v)) = πB (p₀ q) := by
  have hsub : ∀ r : Zd 2, πB (p₀ (r - v)) = πB (p₀ r) := fun r ↦ by
    have h1 := hper (r - v); rw [sub_add_cancel] at h1; exact h1.symm
  induction n using Int.induction_on with
  | zero => simp
  | succ m ihm =>
    have heq : q + ((m : ℤ) + 1) • v = (q + (m : ℤ) • v) + v := by
      rw [add_zsmul, one_zsmul, add_assoc]
    rw [heq, hper, ihm]
  | pred m ihm =>
    have heq : q + (-(m : ℤ) - 1) • v = (q + (-(m : ℤ)) • v) - v := by
      rw [sub_zsmul, one_zsmul]; abel
    rw [heq, hsub, ihm]

private theorem zmultiples_period_of_fix {AZ : Type*} [TopologicalSpace AZ] [T2Space AZ]
    {z : Zd 2 → AZ} {h₀ : Zd 2} (hfix : shift h₀ z = z) :
    z ∈ periodicSubshift AZ (AddSubgroup.zmultiples h₀) := by
  have hstep : ∀ q : Zd 2, z (q + h₀) = z q := fun q ↦ by
    simpa [shift_apply, add_comm] using congrFun hfix q
  intro q h hh
  rcases AddSubgroup.mem_zmultiples_iff.mp hh with ⟨n, rfl⟩
  exact coord_period_zsmul (πB := id) hstep n q

private theorem exists_cubeQ_subset_of_isOpen {α : Type*} [TopologicalSpace α]
    {X : Subshift α (Zd 2)} {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ M : ℕ, ∀ y : X, (∀ q ∈ cubeQ 2 M, y.1 q = x.1 q) → y ∈ U := by
  obtain ⟨U', hU'_open, hU'_eq⟩ := isOpen_induced_iff.mp hU
  have hx' : x.1 ∈ U' := by
    have : x ∈ Subtype.val ⁻¹' U' := by rw [hU'_eq]; exact hx
    exact this
  obtain ⟨F, u, hu, hF_pi⟩ := isOpen_pi_iff.mp hU'_open x.1 hx'
  refine ⟨F.sup fun q ↦ zdDist q 0, fun y hy ↦ ?_⟩
  rw [← hU'_eq]
  refine hF_pi fun q hq ↦ ?_
  have hqQ : q ∈ cubeQ 2 (F.sup fun r ↦ zdDist r 0) := mem_cubeQ_iff_zdDist_zero_le.mpr
    (Finset.le_sup (f := fun r ↦ zdDist r 0) (Finset.mem_coe.mp hq))
  change y.1 q ∈ u q; rw [hy q hqQ]; exact (hu q (Finset.mem_coe.mp hq)).2

private theorem eliminate_countable_factor {AZ β α : Type}
    [TopologicalSpace AZ] [DiscreteTopology AZ] [Finite AZ]
    [TopologicalSpace β] [Finite β]
    [TopologicalSpace α] [DiscreteTopology α] [Finite α]
    {Z : Subshift AZ (Zd 2)} {W : Subshift β (Zd 2)} {X : Subshift α (Zd 2)}
    {π : prodSubshift Z W → X} (hZ_cnt : (Z : Set (Zd 2 → AZ)).Countable)
    (hW_ne : (W : Set (Zd 2 → β)).Nonempty) (hπ : (prodSubshift Z W).IsFactorMap X π)
    (hwm : IsWeaklyMixing X) (hnt : Nontrivial X) :
    ∃ (h₀ : Zd 2) (Z₂ : Subshift AZ (Zd 2)) (π₂ : prodSubshift Z₂ W → X),
      h₀ ≠ 0 ∧ (Z₂ : Set (Zd 2 → AZ)).Nonempty ∧ (∀ z ∈ Z₂, ∀ q : Zd 2, z (q + h₀) = z q) ∧
      (prodSubshift Z₂ W).IsFactorMap X π₂ := by
  have _ : Nonempty X := hnt.to_nonempty
  have _ : Nonempty W := hW_ne.to_subtype
  have _ : Countable Z := hZ_cnt.to_subtype
  let eZW := prodSubshiftHomeomorph Z W
  let Φ : Z × W → X := π ∘ eZW.symm
  have hΦ_cont : Continuous Φ := hπ.1.1.comp eZW.symm.continuous
  have hΦ_surj : Function.Surjective Φ := hπ.2.comp eZW.symm.surjective
  have hΦ_eq : ∀ (p : Zd 2) (z : Z) (w : W),
      Φ (Z.restrictShift p z, W.restrictShift p w) = X.restrictShift p (Φ (z, w)) := fun p z w ↦ by
    have h1 : eZW ((prodSubshift Z W).restrictShift p (eZW.symm (z, w))) =
        (Z.restrictShift p z, W.restrictShift p w) := by
      rw [prodSubshiftHomeomorph_restrictShift, eZW.apply_symm_apply]
    have h2 : eZW.symm (Z.restrictShift p z, W.restrictShift p w) =
        (prodSubshift Z W).restrictShift p (eZW.symm (z, w)) := by rw [← h1, eZW.symm_apply_apply]
    dsimp only [Φ, Function.comp_apply]; rw [h2, hπ.1.2]
  let 𝒮 : Set (Set Z) := {K : Set Z | IsClosed K ∧
    (∀ p : Zd 2, ∀ z ∈ K, Z.restrictShift p z ∈ K) ∧ ∀ x : X, ∃ z ∈ K, ∃ w : W, Φ (z, w) = x}
  have huniv : (univ : Set Z) ∈ 𝒮 := ⟨isClosed_univ, fun _ _ _ ↦ trivial, fun x ↦ by
    obtain ⟨⟨z, w⟩, hzw⟩ := hΦ_surj x; exact ⟨z, trivial, w, hzw⟩⟩
  obtain ⟨Kstar, _, hKmin⟩ := zorn_superset_nonempty 𝒮 (fun c hcS hc hc_ne ↦ by
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun K hK ↦ (hcS hK).1,
      fun p z hz K hK ↦ (hcS hK).2.1 p z (hz K hK), fun x ↦ ?_⟩,
      fun K hK ↦ sInter_subset_of_mem hK⟩
    have _ : Nonempty c := hc_ne.to_subtype
    let Fx : c → Set (Z × W) := fun i ↦ (i.1 ×ˢ (univ : Set W)) ∩ Φ ⁻¹' {x}
    have hdir : Directed (· ⊇ ·) Fx := fun i j ↦ by
      by_cases hij : i.1 = j.1
      · exact ⟨i, Subset.rfl, fun p hp ↦ ⟨⟨hij ▸ hp.1.1, trivial⟩, hp.2⟩⟩
      · rcases hc i.2 j.2 hij with hsub | hsub
        · exact ⟨i, Subset.rfl, fun p hp ↦ ⟨⟨hsub hp.1.1, trivial⟩, hp.2⟩⟩
        · exact ⟨j, fun p hp ↦ ⟨⟨hsub hp.1.1, trivial⟩, hp.2⟩, Subset.rfl⟩
    have hFx_ne : ∀ i : c, (Fx i).Nonempty := fun i ↦ by
      obtain ⟨z, hz, w, hzw⟩ := (hcS i.2).2.2 x; exact ⟨(z, w), ⟨hz, trivial⟩, hzw⟩
    have hFx_cl : ∀ i : c, IsClosed (Fx i) := fun i ↦
      ((hcS i.2).1.prod isClosed_univ).inter (isClosed_singleton.preimage hΦ_cont)
    obtain ⟨⟨z, w⟩, hzw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      Fx hdir hFx_ne (fun i ↦ (hFx_cl i).isCompact) hFx_cl
    exact ⟨z, fun K hK ↦ (mem_iInter.mp hzw ⟨K, hK⟩).1.1,
      w, mem_singleton_iff.mp (mem_iInter.mp hzw (Classical.arbitrary c)).2⟩) univ huniv
  rcases hKmin.prop with ⟨hK_closed, hK_inv, hK_surj⟩
  have hK_ne : Kstar.Nonempty := by
    obtain ⟨z, hz, _, _⟩ := hK_surj (Classical.arbitrary X); exact ⟨z, hz⟩
  have _ : CompactSpace Kstar := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have _ : BaireSpace Kstar := BaireSpace.of_t2Space_locallyCompactSpace
  have _ : Nonempty Kstar := hK_ne.to_subtype
  obtain ⟨a₀, ha₀_int⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun a : Kstar ↦ ({a} : Set Kstar)) (fun _ ↦ isClosed_singleton) (by ext a; simp)
  have ha₀_open : IsOpen ({a₀} : Set Kstar) := by
    have heq : interior ({a₀} : Set Kstar) = {a₀} :=
      Subset.antisymm interior_subset (singleton_subset_iff.mpr <| by
        rcases ha₀_int with ⟨b, hb⟩; exact (interior_subset hb : b = a₀) ▸ hb)
    exact heq ▸ isOpen_interior
  obtain ⟨G₀, hG₀_open, hG₀_eq⟩ := isOpen_induced_iff.mp ha₀_open
  let z₀ : Z := a₀.1
  have hz₀ : z₀ ∈ Kstar := a₀.2
  let G : Zd 2 → Set Z := fun p ↦ Z.restrictShift (-p) ⁻¹' G₀
  have hG_open : ∀ p : Zd 2, IsOpen (G p) := fun p ↦
    hG₀_open.preimage (Z.continuous_restrictShift (-p))
  have hG_inter : ∀ p : Zd 2, Kstar ∩ G p = {Z.restrictShift p z₀} := fun p ↦ by
    ext z; simp only [mem_inter_iff, mem_singleton_iff, G, mem_preimage]
    refine ⟨fun ⟨hzK, hzG⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hmem : (⟨Z.restrictShift (-p) z, hK_inv (-p) z hzK⟩ : Kstar) ∈
          Subtype.val ⁻¹' G₀ := hzG
      rw [hG₀_eq, mem_singleton_iff, Subtype.ext_iff] at hmem
      change Z.restrictShift (-p) z = z₀ at hmem
      calc z = Z.restrictShift 0 z := (Z.restrictShift_zero z).symm
        _ = Z.restrictShift (-p + p) z := by rw [neg_add_cancel]
        _ = Z.restrictShift p (Z.restrictShift (-p) z) := Z.restrictShift_add (-p) p z
        _ = Z.restrictShift p z₀ := by rw [hmem]
    · subst h; refine ⟨hK_inv p z₀ hz₀, ?_⟩
      have hcancel : Z.restrictShift (-p) (Z.restrictShift p z₀) = z₀ := by
        rw [← Z.restrictShift_add, add_neg_cancel, Z.restrictShift_zero]
      rw [hcancel]
      have ha₀_mem : a₀ ∈ Subtype.val ⁻¹' G₀ := by rw [hG₀_eq]; exact mem_singleton a₀
      exact ha₀_mem
  let O : Set Z := range fun p : Zd 2 ↦ Z.restrictShift p z₀
  let K₁ : Set Z := Kstar \ O
  have hK₁_eq : K₁ = Kstar ∩ (⋃ p : Zd 2, G p)ᶜ := by
    ext z; simp only [K₁, O, mem_sdiff, mem_range, mem_inter_iff, mem_compl_iff, mem_iUnion]
    refine ⟨fun ⟨hzK, hnotO⟩ ↦ ⟨hzK, fun ⟨p, hzp⟩ ↦ hnotO ⟨p, ?_⟩⟩,
      fun ⟨hzK, hnotG⟩ ↦ ⟨hzK, fun ⟨p, hp⟩ ↦ hnotG ⟨p, ?_⟩⟩⟩
    · have hz_mem : z ∈ Kstar ∩ G p := ⟨hzK, hzp⟩
      rw [hG_inter p, mem_singleton_iff] at hz_mem; exact hz_mem.symm
    · subst hp; have hz_mem : Z.restrictShift p z₀ ∈ Kstar ∩ G p := by rw [hG_inter p]; rfl
      exact hz_mem.2
  have hK₁_closed : IsClosed K₁ :=
    hK₁_eq ▸ hK_closed.inter (isOpen_iUnion hG_open).isClosed_compl
  have hK₁_inv : ∀ p : Zd 2, ∀ z ∈ K₁, Z.restrictShift p z ∈ K₁ := by
    rintro p z ⟨hzK, hnotO⟩
    refine ⟨hK_inv p z hzK, fun ⟨q, hq⟩ ↦ hnotO ⟨q + -p, ?_⟩⟩; dsimp only at hq
    calc Z.restrictShift (q + -p) z₀
      _ = Z.restrictShift (-p) (Z.restrictShift q z₀) := Z.restrictShift_add q (-p) z₀
      _ = Z.restrictShift (-p) (Z.restrictShift p z) := by rw [hq]
      _ = z := by rw [← Z.restrictShift_add, add_neg_cancel, Z.restrictShift_zero]
  let Img₁ : Set X := Φ '' (K₁ ×ˢ univ)
  have hImg₁_closed : IsClosed Img₁ :=
    ((hK₁_closed.isCompact.prod isCompact_univ).image hΦ_cont).isClosed
  have hImg₁_ne_univ : Img₁ ≠ univ := fun hall ↦ by
    have hK₁_mem : K₁ ∈ 𝒮 := ⟨hK₁_closed, hK₁_inv, fun x ↦ by
      rcases (hall ▸ mem_univ x : x ∈ Img₁) with ⟨⟨z, w⟩, ⟨hz, _⟩, hzw⟩; exact ⟨z, hz, w, hzw⟩⟩
    exact (hKmin.le_of_le hK₁_mem sdiff_subset hz₀).2 ⟨0, Z.restrictShift_zero z₀⟩
  let U : Set X := Img₁ᶜ
  have hU_open : IsOpen U := hImg₁_closed.isOpen_compl
  have _ : BaireSpace X := BaireSpace.of_t2Space_locallyCompactSpace
  have _ : BaireSpace U := hU_open.baireSpace
  have _ : Nonempty U := (nonempty_compl.mpr hImg₁_ne_univ).to_subtype
  let M : Zd 2 → Set X := fun p ↦ Φ '' (({Z.restrictShift p z₀} : Set Z) ×ˢ univ)
  let FU : Zd 2 → Set U := fun p ↦ Subtype.val ⁻¹' (M p)
  have hFU_closed : ∀ p : Zd 2, IsClosed (FU p) := fun p ↦
    (((isCompact_singleton.prod isCompact_univ).image hΦ_cont).isClosed).preimage
      continuous_subtype_val
  have hFU_cov : (⋃ p : Zd 2, FU p) = univ := by
    ext u; simp only [mem_iUnion, FU, mem_preimage, mem_univ, iff_true]
    obtain ⟨z, hzK, w, hzw⟩ := hK_surj u.1
    by_cases hzO : z ∈ O
    · rcases hzO with ⟨p, rfl⟩
      exact ⟨p, (Z.restrictShift p z₀, w), ⟨mem_singleton _, trivial⟩, hzw⟩
    · exact (u.2 ⟨(z, w), ⟨⟨hzK, hzO⟩, trivial⟩, hzw⟩).elim
  obtain ⟨p₀, hp₀_int⟩ := nonempty_interior_of_iUnion_of_closed hFU_closed hFU_cov
  let z₁ : Z := Z.restrictShift p₀ z₀
  have hz₁K : z₁ ∈ Kstar := hK_inv p₀ z₀ hz₀
  let V₀ : Set X := Subtype.val '' interior (FU p₀)
  have hV₀_open : IsOpen V₀ := hU_open.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have hV₀_ne : V₀.Nonempty := hp₀_int.image _
  have hV₀_sub : V₀ ⊆ M p₀ := by
    rintro _ ⟨u, hu, rfl⟩; exact (interior_subset hu : u ∈ FU p₀)
  by_cases hper : ∃ h₀ : Zd 2, h₀ ≠ 0 ∧ Z.restrictShift h₀ z₁ = z₁
  · rcases hper with ⟨h₀, hh₀_ne, hh₀_fix⟩
    let Z₂ : Subshift AZ (Zd 2) := Subshift.hull {z₁.1}
    have hZ₂_sub : (Z₂ : Set (Zd 2 → AZ)) ⊆ (Z : Set (Zd 2 → AZ)) :=
      Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr z₁.2)
    have hz₁_memZ₂ : z₁.1 ∈ Z₂ := Subshift.subset_hull _ (mem_singleton _)
    have hZ₂_per : Z₂ ≤ periodicSubshift AZ (AddSubgroup.zmultiples h₀) :=
      Subshift.hull_le_iff.mpr (singleton_subset_iff.mpr
        (zmultiples_period_of_fix (congrArg Subtype.val hh₀_fix)))
    let incl : prodSubshift Z₂ W → prodSubshift Z W := fun u ↦ ⟨u.1, hZ₂_sub u.2.1, u.2.2⟩
    have hincl_mor : (prodSubshift Z₂ W).IsMorphism (prodSubshift Z W) incl :=
      ⟨continuous_subtype_val.subtype_mk _, fun _ _ ↦ Subtype.ext rfl⟩
    let Img₂ : Set X := Φ '' ((Subtype.val ⁻¹' (Z₂ : Set (Zd 2 → AZ))) ×ˢ univ)
    have hImg₂_closed : IsClosed Img₂ :=
      (((Z₂.isClosed.preimage continuous_subtype_val).isCompact.prod isCompact_univ).image
        hΦ_cont).isClosed
    have hImg₂_all : ∀ x : X, x ∈ Img₂ := fun x ↦ by
      rw [← hImg₂_closed.closure_eq, mem_closure_iff]; intro N hN hxN
      obtain ⟨p, y, hyV₀, hypN⟩ :=
        isTransitive_iff_open.mp hwm.isTransitive V₀ N hV₀_open hN hV₀_ne ⟨x, hxN⟩
      rcases hV₀_sub hyV₀ with ⟨⟨z, w⟩, ⟨hz_eq, _⟩, hzw⟩
      rw [mem_singleton_iff] at hz_eq; subst hz_eq
      exact ⟨X.restrictShift p y, hypN, (Z.restrictShift p z₁, W.restrictShift p w),
        ⟨Z₂.mapsTo p hz₁_memZ₂, trivial⟩, by rw [hΦ_eq, hzw]⟩
    refine ⟨h₀, Z₂, π ∘ incl, hh₀_ne, ⟨z₁.1, hz₁_memZ₂⟩,
      fun z hz q ↦ hZ₂_per hz q h₀ (AddSubgroup.mem_zmultiples h₀),
      hπ.1.comp hincl_mor, fun x ↦ ?_⟩
    rcases hImg₂_all x with ⟨⟨z, w⟩, ⟨hz₂, _⟩, hzw⟩
    refine ⟨⟨fun q ↦ (z.1 q, w.1 q), hz₂, w.2⟩, ?_⟩
    have heq : incl ⟨fun q ↦ (z.1 q, w.1 q), hz₂, w.2⟩ = eZW.symm (z, w) := Subtype.ext rfl
    change π (incl ⟨fun q ↦ (z.1 q, w.1 q), hz₂, w.2⟩) = x; rw [heq]; exact hzw
  · exfalso; push Not at hper
    have horb_inj : Function.Injective (fun p : Zd 2 ↦ Z.restrictShift p z₁) := by
      intro p₁ p₂ hp; dsimp only at hp; by_contra hne
      refine hper (p₁ - p₂) (sub_ne_zero.mpr hne) ?_
      calc Z.restrictShift (p₁ - p₂) z₁
        _ = Z.restrictShift (-p₂) (Z.restrictShift p₁ z₁) := by
          rw [sub_eq_add_neg, Z.restrictShift_add]
        _ = Z.restrictShift (-p₂) (Z.restrictShift p₂ z₁) := by rw [hp]
        _ = z₁ := by rw [← Z.restrictShift_add, add_neg_cancel, Z.restrictShift_zero]
    rcases hV₀_ne with ⟨v₀, hv₀⟩
    obtain ⟨N₀, hCylV₀⟩ := exists_cubeQ_subset_of_isOpen hV₀_open hv₀
    have hImg₁_all : ∀ x : X, x ∈ Img₁ := fun x ↦ by
      rw [← hImg₁_closed.closure_eq, mem_closure_iff]; intro N hN hxN
      obtain ⟨M_rad, hCylM_sub⟩ := exists_cubeQ_subset_of_isOpen hN hxN
      let CylM : Set X := ⋂ q ∈ cubeQ 2 M_rad, {y : X | y.1 q = x.1 q}
      have hCylM_closed : IsClosed CylM := isClosed_biInter fun q _ ↦
        isClosed_eq ((continuous_apply q).comp continuous_subtype_val) continuous_const
      have hstep : ∀ k : ℕ, ∃ (pk : Zd 2) (wk : W), max N₀ M_rad + k + 1 ≤ zdDist pk 0 ∧
          Φ (Z.restrictShift pk z₁, W.restrictShift pk wk) ∈ CylM := fun k ↦ by
        let Kn : ℕ := max N₀ M_rad + k + 1
        obtain ⟨pk, hdisj, hind⟩ :=
          (isWeaklyMixing_iff_forall_cubeQ_independent (by decide : 1 ≤ 2)).mp hwm Kn
        have hpk_dist : Kn ≤ zdDist pk 0 := by
          by_contra hlt
          have h0Q : (0 : Zd 2) ∈ (cubeQ 2 Kn : Set (Zd 2)) :=
            Finset.mem_coe.mpr (mem_cubeQ_iff_zdDist_zero_le.mpr (by simp))
          have hpkQ : pk ∈ (cubeQ 2 Kn : Set (Zd 2)) :=
            Finset.mem_coe.mpr (mem_cubeQ_iff_zdDist_zero_le.mpr (by omega))
          have hpk_sh : pk ∈ shiftSet pk (cubeQ 2 Kn : Set (Zd 2)) := by
            rw [mem_shiftSet_iff, sub_self]; exact h0Q
          exact Set.disjoint_left.mp hdisj hpkQ hpk_sh
        obtain ⟨yk, hykX, hyk1, hyk2⟩ := hind
          (fun q ↦ v₀.1 q.1) (fun r ↦ (shift (-pk) x.1) r.1)
          ⟨v₀.1, v₀.2, fun _ ↦ rfl⟩ ⟨shift (-pk) x.1, X.mapsTo (-pk) x.2, fun _ ↦ rfl⟩
        have hyk_V₀ : (⟨yk, hykX⟩ : X) ∈ V₀ := hCylV₀ ⟨yk, hykX⟩ fun q hq ↦ hyk1 ⟨q,
          Finset.mem_coe.mpr <| mem_cubeQ_iff_zdDist_zero_le.mpr <|
            (mem_cubeQ_iff_zdDist_zero_le.mp hq).trans (by dsimp [Kn]; omega)⟩
        rcases hV₀_sub hyk_V₀ with ⟨⟨z', wk⟩, ⟨hz'_eq, _⟩, hzwk⟩
        rw [mem_singleton_iff] at hz'_eq; subst hz'_eq
        refine ⟨pk, wk, hpk_dist, ?_⟩
        rw [hΦ_eq, hzwk, mem_iInter₂]; intro q hq
        have hqKn : q ∈ (cubeQ 2 Kn : Set (Zd 2)) := Finset.mem_coe.mpr <|
          mem_cubeQ_iff_zdDist_zero_le.mpr <|
            (mem_cubeQ_iff_zdDist_zero_le.mp hq).trans (by dsimp [Kn]; omega)
        have hpq : pk + q ∈ shiftSet pk (cubeQ 2 Kn : Set (Zd 2)) := by
          rw [mem_shiftSet_iff, add_sub_cancel_left]; exact hqKn
        simpa [Subshift.coe_restrictShift, shift_apply] using hyk2 ⟨pk + q, hpq⟩
      choose pk wk hpk_dist hpk_cyl using hstep
      let s : ℕ → Z × W := fun k ↦ (Z.restrictShift (pk k) z₁, W.restrictShift (pk k) (wk k))
      let T : ℕ → Set (Z × W) := fun n ↦ closure (s '' Ici n)
      have hT_anti : ∀ n : ℕ, T (n + 1) ⊆ T n := fun n ↦
        closure_mono (image_mono (Ici_subset_Ici.mpr (Nat.le_succ n)))
      have hT_ne : ∀ n : ℕ, (T n).Nonempty := fun n ↦
        ⟨s n, subset_closure ⟨n, mem_Ici.mpr le_rfl, rfl⟩⟩
      obtain ⟨⟨z_inf, w_inf⟩, hz_inf_mem⟩ :=
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          T hT_anti hT_ne isClosed_closure.isCompact (fun _ ↦ isClosed_closure)
      have hT0_sub : T 0 ⊆ (Kstar ×ˢ (univ : Set W)) ∩ Φ ⁻¹' CylM := closure_minimal
        (by rintro _ ⟨k, _, rfl⟩; exact ⟨⟨hK_inv (pk k) z₁ hz₁K, trivial⟩, hpk_cyl k⟩)
        ((hK_closed.prod isClosed_univ).inter (hCylM_closed.preimage hΦ_cont))
      rcases hT0_sub (mem_iInter.mp hz_inf_mem 0) with ⟨⟨hz_infK, _⟩, hz_inf_cyl⟩
      have hz_inf_notO : z_inf ∉ O := by
        rintro ⟨q, hq_eq⟩; dsimp only at hq_eq
        let q' : Zd 2 := q - p₀
        have hq'_eq : Z.restrictShift q' z₁ = z_inf := by
          dsimp [z₁, q']; rw [← Z.restrictShift_add, add_sub_cancel, hq_eq]
        let Nbig : ℕ := zdDist q' 0
        have hdisj_tail : s '' Ici Nbig ⊆ (G q ×ˢ (univ : Set W))ᶜ := by
          rintro _ ⟨k, hk, rfl⟩ ⟨hskG, _⟩
          have hmem : Z.restrictShift (pk k) z₁ ∈ Kstar ∩ G q := ⟨hK_inv (pk k) z₁ hz₁K, hskG⟩
          rw [hG_inter q, hq_eq, mem_singleton_iff, ← hq'_eq] at hmem
          have hpk_eq : pk k = q' := horb_inj hmem
          have hd1 := hpk_dist k; have hd2 : zdDist (pk k) 0 = Nbig := by rw [hpk_eq]
          have hk' : Nbig ≤ k := mem_Ici.mp hk; omega
        have hT_compl : T Nbig ⊆ (G q ×ˢ (univ : Set W))ᶜ :=
          closure_minimal hdisj_tail ((hG_open q).prod isOpen_univ).isClosed_compl
        have hz_in_Gq : z_inf ∈ G q := by
          have : z_inf ∈ Kstar ∩ G q := by rw [hG_inter q, hq_eq]; rfl
          exact this.2
        exact hT_compl (mem_iInter.mp hz_inf_mem Nbig) ⟨hz_in_Gq, trivial⟩
      exact ⟨Φ (z_inf, w_inf), hCylM_sub _ (fun q hq ↦ mem_iInter₂.mp hz_inf_cyl q hq),
        (z_inf, w_inf), ⟨⟨hz_infK, hz_inf_notO⟩, trivial⟩, rfl⟩
    exact hImg₁_ne_univ (eq_univ_of_forall hImg₁_all)

/-! ### Step C: Lukomskaya's Van der Waerden proof and `2R`-grafting obstruction -/

private theorem van_der_waerden :
    ∀ k c : ℕ, 0 < c → ∃ N : ℕ, ∀ f : ℕ → Fin c, ∃ a d : ℕ,
      0 < d ∧ a + k * d < N ∧ ∀ i ≤ k, f (a + i * d) = f a
  | 0, _, _ => ⟨1, fun _ ↦ ⟨0, 1, by omega, by omega, fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rfl⟩⟩
  | 1, c, _ => ⟨c + 1, fun f ↦ by
      obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (c + 1) ↦ f n.1)
        (by simp)
      have hval_ne : x.1 ≠ y.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
      · refine ⟨x.1, y.1 - x.1, by omega, by have := y.2; omega, fun i hi ↦ ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · simp
        · simpa [Nat.add_sub_of_le hlt.le] using hxy.symm
      · exact (hval_ne heq).elim
      · refine ⟨y.1, x.1 - y.1, by omega, by have := x.2; omega, fun i hi ↦ ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · simp
        · simpa [Nat.add_sub_of_le hgt.le] using hxy⟩
  | k + 2, c, hc => by
    have ih_k1 := van_der_waerden (k + 1)
    have hfan : ∀ m : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ f : ℕ → Fin c,
        (∃ a d : ℕ, 0 < d ∧ a + (k + 2) * d < M ∧ ∀ i ≤ k + 2, f (a + i * d) = f a) ∨
        (∃ (b : ℕ) (a d : Fin m → ℕ), b < M ∧ (∀ j, 0 < d j) ∧
          (∀ j, a j + (k + 2) * d j = b) ∧
          (∀ j, ∀ i ≤ k + 1, f (a j + i * d j) = f (a j)) ∧
          (∀ j, f b ≠ f (a j)) ∧
          Pairwise fun j₁ j₂ ↦ f (a j₁) ≠ f (a j₂)) := by
      intro m
      induction m with
      | zero =>
        exact ⟨1, by omega, fun _ ↦ Or.inr
          ⟨0, Fin.elim0, Fin.elim0, by omega, fun j ↦ j.elim0, fun j ↦ j.elim0,
            fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩⟩
      | succ m ihm =>
        rcases ihm with ⟨M, hM_pos, hM⟩
        obtain ⟨N₀, hN₀⟩ := ih_k1 (c ^ M) (Nat.pow_pos hc)
        let N : ℕ := N₀ + 1
        let M' : ℕ := 2 * N * M
        refine ⟨M', by dsimp [M', N]; positivity, fun f ↦ ?_⟩
        let ev : (Fin M → Fin c) ≃ Fin (c ^ M) := Fintype.equivFinOfCardEq (by simp)
        obtain ⟨B₀, D, hD_pos, hBD_lt, hB_ap⟩ :=
          hN₀ (fun B ↦ ev (fun r : Fin M ↦ f (B * M + r.1)))
        have hBD_N : B₀ + (k + 1) * D < N := by dsimp [N]; omega
        have hblock_eq : ∀ s ≤ k + 1, ∀ r < M, f ((B₀ + s * D) * M + r) = f (B₀ * M + r) :=
          fun s hs r hr ↦ congrFun (ev.injective (hB_ap s hs)) ⟨r, hr⟩
        rcases hM (fun r ↦ f (B₀ * M + r)) with ⟨a₀, d₀, hd₀_pos, ha₀_lt, ha₀_ap⟩ |
          ⟨b, a, d, hb_lt, hd_pos, hfocus, hap, hfb_ne, hpw⟩
        · refine Or.inl ⟨B₀ * M + a₀, d₀, hd₀_pos, ?_, fun i hi ↦ ?_⟩
          · have : B₀ + 1 ≤ N := by nlinarith
            dsimp [M']; nlinarith
          · have hassoc : B₀ * M + a₀ + i * d₀ = B₀ * M + (a₀ + i * d₀) := by omega
            rw [hassoc]; exact ha₀_ap i hi
        · let b' : ℕ := (B₀ + (k + 2) * D) * M + b
          have hb'_lt : b' < M' := by
            have : D < N := by nlinarith
            dsimp [b', M']; nlinarith
          let a' : Fin (m + 1) → ℕ := Fin.cases (B₀ * M + b) (fun j ↦ B₀ * M + a j)
          let d' : Fin (m + 1) → ℕ := Fin.cases (D * M) (fun j ↦ D * M + d j)
          have hd'_pos : ∀ idx : Fin (m + 1), 0 < d' idx :=
            Fin.cases (Nat.mul_pos hD_pos hM_pos) (fun j ↦ Nat.add_pos_right _ (hd_pos j))
          have hfocus' : ∀ idx : Fin (m + 1), a' idx + (k + 2) * d' idx = b' :=
            Fin.cases (by dsimp [a', d', b']; ring) (fun j ↦ by
              dsimp [a', d', b']; have := hfocus j; linarith)
          have hap' : ∀ idx : Fin (m + 1), ∀ i ≤ k + 1, f (a' idx + i * d' idx) = f (a' idx) :=
            Fin.cases (fun i hi ↦ by
              dsimp [a', d']
              have heq : B₀ * M + b + i * (D * M) = (B₀ + i * D) * M + b := by ring
              rw [heq]; exact hblock_eq i hi b hb_lt)
            (fun j i hi ↦ by
              dsimp [a', d']
              have heq : B₀ * M + a j + i * (D * M + d j) =
                  (B₀ + i * D) * M + (a j + i * d j) := by ring
              have hltM : a j + i * d j < M := by
                have := hfocus j
                have := Nat.mul_le_mul_right (d j) (show i ≤ k + 2 by omega)
                omega
              rw [heq, hblock_eq i hi (a j + i * d j) hltM]; exact hap j i hi)
          by_cases hmatch : ∃ idx : Fin (m + 1), f b' = f (a' idx)
          · rcases hmatch with ⟨idx, hidx⟩
            refine Or.inl ⟨a' idx, d' idx, hd'_pos idx, ?_, fun i hi ↦ ?_⟩
            · rw [hfocus' idx]; exact hb'_lt
            · rcases Nat.of_le_succ hi with hik | rfl
              · exact hap' idx i hik
              · rw [hfocus' idx]; exact hidx
          · push Not at hmatch
            refine Or.inr ⟨b', a', d', hb'_lt, hd'_pos, hfocus', hap', hmatch, ?_⟩
            intro idx₁ idx₂ hne
            rcases Fin.eq_zero_or_eq_succ idx₁ with rfl | ⟨j₁, rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ idx₂ with rfl | ⟨j₂, rfl⟩
            · exact (hne rfl).elim
            · exact hfb_ne j₂
            · exact (hfb_ne j₁).symm
            · exact hpw fun hj ↦ hne (congrArg Fin.succ hj)
    rcases hfan c with ⟨M, _, hM⟩
    refine ⟨M, fun f ↦ ?_⟩
    rcases hM f with hleft | ⟨b, a, _, _, _, _, _, hfb_ne, hpw⟩
    · exact hleft
    · exfalso
      let pts : Fin (c + 1) → Fin c := Fin.cases (f b) (fun j ↦ f (a j))
      have hinj : Function.Injective pts := fun i₁ i₂ heq ↦ by_contra fun hne ↦ by
        rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨j₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩
        · exact hne rfl
        · exact hfb_ne j₂ heq
        · exact (hfb_ne j₁).symm heq
        · exact hpw (fun hj ↦ hne (congrArg Fin.succ hj)) heq
      have hcard_le := Fintype.card_le_of_injective pts hinj
      simp at hcard_le

private theorem subsingleton_not_areIndependentVecs {V : Set (Zd 2)}
    (hVpw : V.Pairwise AreIndependentVecs) {w : Zd 2} (hw : w ≠ 0) :
    {v ∈ V | ¬ AreIndependentVecs v w}.Subsingleton := by
  rintro v₁ ⟨hv₁V, hnot₁⟩ v₂ ⟨hv₂V, hnot₂⟩
  rw [areIndependentVecs_iff_det_ne_zero, not_not] at hnot₁ hnot₂
  by_contra hne
  have hdet := areIndependentVecs_iff_det_ne_zero.mp (hVpw hv₁V hv₂V hne)
  by_cases hw0 : w 0 = 0
  · have hw1 : w 1 ≠ 0 := fun hw1 ↦ hw (by rw [← eta_vec2 w, hw0, hw1, vec2_zero])
    have hmul : (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * w 1 = 0 := by
      calc (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * w 1
        _ = (v₁ 0 * w 1 - v₁ 1 * w 0) * v₂ 1 - v₁ 1 * (v₂ 0 * w 1 - v₂ 1 * w 0) -
            (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * 0 := by rw [hw0]; ring
        _ = 0 := by rw [hnot₁, hnot₂]; ring
    exact hdet ((mul_eq_zero.mp hmul).resolve_right hw1)
  · have hmul : (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * w 0 = 0 := by
      calc (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * w 0
        _ = -(v₁ 0 * (v₂ 0 * w 1 - v₂ 1 * w 0)) + v₂ 0 * (v₁ 0 * w 1 - v₁ 1 * w 0) := by ring
        _ = 0 := by rw [hnot₁, hnot₂]; ring
    exact hdet ((mul_eq_zero.mp hmul).resolve_right hw0)

private theorem not_isRamified_of_fullShift_prod_coordPeriods {C AP α : Type}
    [TopologicalSpace C] [DiscreteTopology C] [Finite C]
    [TopologicalSpace AP] [DiscreteTopology AP] [Finite AP]
    [TopologicalSpace α] [DiscreteTopology α]
    {P : Subshift AP (Zd 2)} {X : Subshift α (Zd 2)}
    {π : prodSubshift (fullShift C (Zd 2)) P → X}
    (hP : HasCoordPeriods (P : Set (Zd 2 → AP)))
    (hπ : (prodSubshift (fullShift C (Zd 2)) P).IsFactorMap X π)
    (hram : IsRamified X) : False := by
  classical
  have _ : Nonempty X := hram.nontrivial.to_nonempty
  have _ : Nonempty α := ⟨(Classical.arbitrary X).1 0⟩
  obtain ⟨U, loc, hloc⟩ :=
    (Subshift.isMorphism_iff_exists_slidingBlockCode
      (prodSubshift (fullShift C (Zd 2)) P) X π).mp hπ.1
  let R : ℕ := U.sup fun u ↦ zdDist u 0
  have hU_le : ∀ u ∈ U, zdDist u 0 ≤ R := fun u hu ↦ Finset.le_sup (f := fun w ↦ zdDist w 0) hu
  rcases hP with ⟨k, B, hB_fin, ι, h, hι_inj, hh_ne, hper⟩
  let _ : ∀ i : Fin k, Fintype (B i) := hB_fin
  rcases hram (2 * R) with ⟨V, hVinf, hVpw, hVram⟩
  let Bad : Set (Zd 2) := ⋃ i : Fin k, {v ∈ V | ¬ AreIndependentVecs v (h i)}
  have hBad_fin : Bad.Finite :=
    finite_iUnion fun i ↦ (subsingleton_not_areIndependentVecs hVpw (hh_ne i)).finite
  obtain ⟨v, hvV, hv_notBad⟩ := (hVinf.sdiff hBad_fin).nonempty
  have hv_ind : ∀ i : Fin k, AreIndependentVecs v (h i) := fun i ↦ by
    by_contra hnot; exact hv_notBad (mem_iUnion.mpr ⟨i, hvV, hnot⟩)
  rcases hVram v hvV with ⟨x, hx, u, F, hng⟩
  obtain ⟨w₀, hw₀_eq⟩ := hπ.2 ⟨x, hx⟩
  have hx_loc : x = slidingBlockCode U loc w₀.1 :=
    (congrArg Subtype.val hw₀_eq).symm.trans (hloc w₀)
  let c₀ : Zd 2 → C := fun q ↦ (w₀.1 q).1
  let p₀ : Zd 2 → AP := fun q ↦ (w₀.1 q).2
  have hp₀ : p₀ ∈ P := w₀.2.2
  let det : Fin k → ℤ := fun i ↦ v 0 * (h i) 1 - v 1 * (h i) 0
  have hdet_pos : ∀ i : Fin k, 0 < (det i).natAbs := fun i ↦
    Int.natAbs_pos.mpr (areIndependentVecs_iff_det_ne_zero.mp (hv_ind i))
  let sgn : Fin k → ℤ := fun i ↦ if 0 ≤ det i then 1 else -1
  have hsgn_mul : ∀ i : Fin k, sgn i * det i = ((det i).natAbs : ℤ) := fun i ↦ by
    dsimp [sgn]; split_ifs <;> omega
  let D : ℕ := ∏ i : Fin k, (det i).natAbs
  have hD_pos : 0 < D := by
    change 0 < ∏ i ∈ (Finset.univ : Finset (Fin k)), (det i).natAbs
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert i s his ih => rw [Finset.prod_insert his]; exact Nat.mul_pos (hdet_pos i) ih
  let other : Fin k → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (det j).natAbs
  have hother_mul : ∀ i : Fin k, other i * (det i).natAbs = D := fun i ↦
    Finset.prod_erase_mul Finset.univ (fun j ↦ (det j).natAbs) (Finset.mem_univ i)
  let αc : Fin k → ℤ := fun i ↦ u 0 * (h i) 1 - u 1 * (h i) 0
  let βc : Fin k → ℤ := fun i ↦ v 0 * u 1 - v 1 * u 0
  let A : Fin k → ℤ := fun i ↦ (other i : ℤ) * (sgn i * αc i)
  let Bcoef : Fin k → ℤ := fun i ↦ (other i : ℤ) * (sgn i * βc i)
  have hDu_eq : ∀ i : Fin k, (D : ℤ) • u = A i • v + Bcoef i • h i := fun i ↦ by
    have hcram : det i • u = αc i • v + βc i • h i := cramer_zd2 v (h i) u
    have hD_cast : (D : ℤ) = (other i : ℤ) * (sgn i * det i) := by
      rw [hsgn_mul, ← Nat.cast_mul, hother_mul]
    calc (D : ℤ) • u = (other i : ℤ) • (sgn i • (det i • u)) := by
          rw [hD_cast, mul_zsmul, mul_zsmul]
      _ = (other i : ℤ) • (sgn i • (αc i • v + βc i • h i)) := by rw [hcram]
      _ = A i • v + Bcoef i • h i := by
        rw [zsmul_add, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
        simp only [A, Bcoef, mul_assoc]
  let F' : Finset (Zd 2) := finsetNeighborhood F R
  let Col : Type := F' → ∀ i : Fin k, B i
  have _ : Nonempty Col := ⟨fun q i ↦ ι (p₀ q.1) i⟩
  let evCol : Col ≃ Fin (Fintype.card Col) := Fintype.equivFin Col
  let Ψ : ℤ → Col := fun t q i ↦ ι (p₀ (t • v + q.1)) i
  let MA : ℕ := Finset.univ.sup fun i : Fin k ↦ (A i).natAbs
  obtain ⟨N_vdw, hN_vdw⟩ := van_der_waerden (2 * MA) (Fintype.card Col) Fintype.card_pos
  obtain ⟨a₀, m, hm_pos, _, hap⟩ := hN_vdw (fun n ↦ evCol (Ψ (n : ℤ)))
  have hΨ_ap : ∀ s ≤ 2 * MA, Ψ ((a₀ : ℤ) + (s : ℤ) * (m : ℤ)) = Ψ (a₀ : ℤ) := fun s hs ↦ by
    simpa [Nat.cast_add, Nat.cast_mul] using evCol.injective (hap s hs)
  let lam : ℤ := (a₀ : ℤ) + (MA : ℤ) * (m : ℤ)
  have hΨ_lam : Ψ lam = Ψ (a₀ : ℤ) := hΨ_ap MA (by omega)
  have hΨ_shift : ∀ i : Fin k, Ψ (lam + (m : ℤ) * A i) = Ψ lam := fun i ↦ by
    have hAi_abs : (A i).natAbs ≤ MA :=
      Finset.le_sup (f := fun j : Fin k ↦ (A j).natAbs) (Finset.mem_univ i)
    let idx : ℕ := ((MA : ℤ) + A i).toNat
    have hidx_cast : (idx : ℤ) = (MA : ℤ) + A i := Int.toNat_of_nonneg (by omega)
    have hval : (a₀ : ℤ) + (idx : ℤ) * (m : ℤ) = lam + (m : ℤ) * A i := by
      rw [hidx_cast]; dsimp [lam]; ring
    rw [← hval, hΨ_ap idx (by omega), hΨ_lam]
  let mu : ℤ := (m : ℤ) * (D : ℤ)
  have hmu_pos : 0 < mu := by dsimp [mu]; positivity
  have hp₀_agree : ∀ q ∈ F', p₀ ((mu • u + lam • v) + q) = p₀ (lam • v + q) := fun q hq ↦ by
    apply hι_inj; funext i
    have hmu_u : mu • u = ((m : ℤ) * A i) • v + ((m : ℤ) * Bcoef i) • h i := by
      calc mu • u = (m : ℤ) • (A i • v + Bcoef i • h i) := by dsimp [mu]; rw [mul_zsmul, hDu_eq i]
        _ = ((m : ℤ) * A i) • v + ((m : ℤ) * Bcoef i) • h i := by
          rw [zsmul_add, ← mul_zsmul, ← mul_zsmul]
    have hcoord : (mu • u + lam • v) + q =
        ((lam + (m : ℤ) * A i) • v + q) + ((m : ℤ) * Bcoef i) • h i := by
      have hlin := add_zsmul v lam ((m : ℤ) * A i)
      rw [hmu_u, hlin]; abel
    rw [hcoord, coord_period_zsmul (πB := fun b ↦ ι b i) (fun r ↦ hper p₀ hp₀ i r)]
    exact congrFun (congrFun (hΨ_shift i) ⟨q, hq⟩) i
  let c₁ : Zd 2 → C := fun s ↦
    if s ∈ shiftSet (lam • v) (F' : Set (Zd 2)) then c₀ (mu • u + s) else c₀ s
  let w₁ : prodSubshift (fullShift C (Zd 2)) P := ⟨fun s ↦ (c₁ s, p₀ s), trivial, hp₀⟩
  refine hng lam mu hmu_pos ⟨(π w₁).1, (π w₁).2, fun s hs ↦ ?_, fun q ↦ ?_⟩
  · rw [hloc w₁, hx_loc]
    refine slidingBlockCode_apply_congr loc fun u' hu' ↦ ?_
    have hs_not : s + u' ∉ shiftSet (lam • v) (F' : Set (Zd 2)) := fun hmem ↦
      notMem_zdNeighborhood_finsetNeighborhood (r := 0) (by simpa using hs) (hU_le u' hu')
        (subset_zdNeighborhood _ 0 hmem)
    change (c₁ (s + u'), p₀ (s + u')) = w₀.1 (s + u')
    have hc₁_eq : c₁ (s + u') = c₀ (s + u') := by simp only [c₁, hs_not, ↓reduceIte]
    rw [hc₁_eq]
  · rw [hloc w₁, patternAt_apply, hx_loc, slidingBlockCode_apply, slidingBlockCode_apply]
    refine congrArg loc (funext fun u' ↦ ?_)
    have hqu' := add_mem_finsetNeighborhood (Finset.mem_coe.mp q.2) (hU_le u'.1 u'.2)
    have hmem_sh : (lam • v + q.1) + u'.1 ∈ shiftSet (lam • v) (F' : Set (Zd 2)) := by
      rw [add_assoc, mem_shiftSet_iff, add_sub_cancel_left]; exact Finset.mem_coe.mpr hqu'
    have hc₁_eq : c₁ ((lam • v + q.1) + u'.1) = c₀ (((mu • u + lam • v) + q.1) + u'.1) := by
      simp only [c₁, hmem_sh, ↓reduceIte]; congr 1; abel
    have hp₀_eq : p₀ ((lam • v + q.1) + u'.1) = p₀ (((mu • u + lam • v) + q.1) + u'.1) := by
      simpa [add_assoc] using (hp₀_agree (q.1 + u'.1) hqu').symm
    change (c₁ ((lam • v + q.1) + u'.1), p₀ ((lam • v + q.1) + u'.1)) =
      w₀.1 (((mu • u + lam • v) + q.1) + u'.1)
    rw [hc₁_eq, hp₀_eq]

/-- Every ramified weakly mixing `ℤ^2`-subshift over a finite discrete alphabet does not belong to
`L^0`. -/
theorem not_inL0_of_isRamified_of_isWeaklyMixing {α : Type} [TopologicalSpace α]
    [DiscreteTopology α] [Fintype α] {X : Subshift α (Zd 2)}
    (hram : IsRamified X) (hwm : IsWeaklyMixing X) : ¬ InL0 2 X := by
  intro hL0
  rcases inL0_normal_form hL0 with ⟨AZ, C, AP, _, _, _, _, _, _, _, _, _, _,
    Z, P, π, _, hZcnt, hPne, hPper, hπ⟩
  let W : Subshift (C × AP) (Zd 2) := prodSubshift (fullShift C (Zd 2)) P
  have hW_ne : (W : Set (Zd 2 → C × AP)).Nonempty := by
    rcases hPne with ⟨p₀, hp₀⟩
    exact ⟨fun q ↦ (Classical.arbitrary C, p₀ q), trivial, hp₀⟩
  obtain ⟨h₀, Z₂, π₂, hh₀_ne, _, hZ₂_per, hπ₂⟩ :=
    eliminate_countable_factor hZcnt hW_ne hπ hwm hram.nontrivial
  let P' : Subshift (AZ × AP) (Zd 2) := prodSubshift Z₂ P
  have hP'_per : HasCoordPeriods (P' : Set (Zd 2 → AZ × AP)) :=
    (hasCoordPeriods_of_period hh₀_ne hZ₂_per).prod hPper
  let swapVal : prodSubshift (fullShift C (Zd 2)) P' → Zd 2 → AZ × (C × AP) :=
    fun u q ↦ ((u.1 q).2.1, ((u.1 q).1, (u.1 q).2.2))
  have hswap_cont : Continuous swapVal := by
    refine continuous_pi fun q ↦ ?_
    have hq : Continuous fun u : prodSubshift (fullShift C (Zd 2)) P' ↦ u.1 q :=
      (continuous_apply q).comp continuous_subtype_val
    exact (continuous_fst.comp (continuous_snd.comp hq)).prodMk
      ((continuous_fst.comp hq).prodMk (continuous_snd.comp (continuous_snd.comp hq)))
  let swapDom : prodSubshift (fullShift C (Zd 2)) P' → prodSubshift Z₂ W :=
    fun u ↦ ⟨swapVal u, u.2.2.1, trivial, u.2.2.2⟩
  have hswap_fac :
      (prodSubshift (fullShift C (Zd 2)) P').IsFactorMap (prodSubshift Z₂ W) swapDom := by
    refine ⟨⟨hswap_cont.subtype_mk _, fun _ _ ↦ Subtype.ext rfl⟩, fun v ↦ ?_⟩
    refine ⟨⟨fun q ↦ ((v.1 q).2.1, ((v.1 q).1, (v.1 q).2.2)), trivial, v.2.1, v.2.2.2⟩,
      Subtype.ext <| funext fun q ↦ ?_⟩
    rcases v.1 q with ⟨_, _, _⟩; rfl
  exact not_isRamified_of_fullShift_prod_coordPeriods hP'_per (hπ₂.comp hswap_fac) hram

/-! ### Counterexample for unrestricted infinite pattern supports `F : Set (Zd 2)` -/

/-- Source product subshift `fullShift Bool (Zd 2) × periodicSubshift Bool ⟨(1, 0)⟩` for
`rowGatedSubshift`. -/
def rowGatedSource : Subshift (Bool × Bool) (Zd 2) :=
  prodSubshift (fullShift Bool (Zd 2)) (periodicSubshift Bool (AddSubgroup.zmultiples (vec2 1 0)))

/-- Local `1`-block gating rule `(y, b) ↦ (y, y && b)` at `{0} ⊆ ℤ^2`. -/
def rowGateRule (w : ({0} : Finset (Zd 2)) → Bool × Bool) : Bool × Bool :=
  let a := w ⟨0, Finset.mem_singleton_self 0⟩
  (a.1, a.1 && a.2)

/-- The row-gated `ℤ^2`-subshift over `Bool × Bool`, obtained as the `1`-block factor
`(y, b) ↦ p ↦ (y p, y p && b p)` of `fullShift Bool (Zd 2) × periodicSubshift Bool ⟨(1, 0)⟩`:
each horizontal row carries a hidden constant bit `b_j` revealed only at cells where
`y(i, j) = true`. -/
def rowGatedSubshift : Subshift (Bool × Bool) (Zd 2) :=
  rowGatedSource.imageOfMorphism
    (fun z ↦ slidingBlockCode {0} rowGateRule z.1)
    (by exact (continuous_slidingBlockCode_of_discrete {0} rowGateRule).comp continuous_subtype_val)
    (by exact isShiftEquivariant_slidingBlockCode rowGatedSource {0} rowGateRule)

/-- Explicit configuration-level characterization of membership in `rowGatedSubshift`: no cell takes
value `(false, true)`, and within each horizontal row `j` all cells with first bit `true` share the
same second bit. -/
theorem mem_rowGatedSubshift_iff {w : Zd 2 → Bool × Bool} :
    w ∈ rowGatedSubshift ↔
      (∀ p : Zd 2, w p ≠ (false, true)) ∧
      ∀ i₁ i₂ j : ℤ, (w (vec2 i₁ j)).1 = true → (w (vec2 i₂ j)).1 = true →
        (w (vec2 i₁ j)).2 = (w (vec2 i₂ j)).2 := by
  classical
  change (∃ z : rowGatedSource, slidingBlockCode {0} rowGateRule z.1 = w) ↔ _
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨hno, hrow⟩ ↦ ?_⟩
  · subst hz
    refine ⟨fun p hp ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
    · simp only [slidingBlockCode_apply, add_zero, rowGateRule, Prod.mk.injEq] at hp
      rcases hp with ⟨h1, h2⟩; rw [h1] at h2; cases h2
    · simp only [slidingBlockCode_apply, add_zero, rowGateRule] at h₁ h₂ ⊢
      have hb_per : (z.1 (vec2 i₂ j + (i₁ - i₂) • vec2 1 0)).2 = (z.1 (vec2 i₂ j)).2 :=
        z.2.2 (vec2 i₂ j) ((i₁ - i₂) • vec2 1 0)
          (AddSubgroup.mem_zmultiples_iff.mpr ⟨i₁ - i₂, rfl⟩)
      have hvec : vec2 i₂ j + (i₁ - i₂) • vec2 1 0 = vec2 i₁ j := by
        ext k; fin_cases k <;> simp
      rw [hvec] at hb_per
      rw [h₁, h₂, Bool.true_and, Bool.true_and, hb_per]
  · let bRow : ℤ → Bool := fun j ↦
      if hex : ∃ i : ℤ, (w (vec2 i j)).1 = true then
        (w (vec2 (Classical.choose hex) j)).2
      else false
    let b : Zd 2 → Bool := fun p ↦ bRow (p 1)
    have hb_per : b ∈ periodicSubshift Bool (AddSubgroup.zmultiples (vec2 1 0)) := by
      intro p h hh
      rcases AddSubgroup.mem_zmultiples_iff.mp hh with ⟨n, rfl⟩
      exact congrArg bRow (by simp)
    refine ⟨⟨fun p ↦ ((w p).1, b p), trivial, hb_per⟩, funext fun p ↦ ?_⟩
    simp only [slidingBlockCode_apply, add_zero, rowGateRule]
    rcases hp_pair : w p with ⟨_ | _, w₂⟩
    · cases w₂
      · rfl
      · exact (hno p hp_pair).elim
    · have hex : ∃ i : ℤ, (w (vec2 i (p 1))).1 = true :=
        ⟨p 0, by rw [eta_vec2 p, hp_pair]⟩
      have hch := Classical.choose_spec hex
      have heq2 : (w (vec2 (Classical.choose hex) (p 1))).2 = w₂ := by
        have hr := hrow (Classical.choose hex) (p 0) (p 1) hch (by rw [eta_vec2 p, hp_pair])
        rwa [eta_vec2 p, hp_pair] at hr
      have hb_eq : b p = w₂ := by
        dsimp [b, bRow]; simp only [hex, ↓reduceDIte]; exact heq2
      simp [hb_eq]

/-- `rowGatedSubshift` belongs to `L^0_2`. -/
theorem rowGatedSubshift_inL0 : InL0 2 rowGatedSubshift :=
  InL0.factor
    (InL0.prod (InL0.fullShift Bool)
      (InL0.periodic Bool (AddSubgroup.zmultiples (vec2 1 0))))
    (rowGatedSource.isFactorMap_rangeFactorization
      (fun z ↦ slidingBlockCode {0} rowGateRule z.1)
      ((continuous_slidingBlockCode_of_discrete {0} rowGateRule).comp continuous_subtype_val)
      (isShiftEquivariant_slidingBlockCode rowGatedSource {0} rowGateRule))

/-- `rowGatedSubshift` is weakly mixing. -/
theorem rowGatedSubshift_isWeaklyMixing : IsWeaklyMixing rowGatedSubshift := by
  classical
  rw [isWeaklyMixing_iff_forall_cubeQ_independent (by decide : 1 ≤ 2)]
  intro n
  let p : Zd 2 := vec2 0 (2 * (n : ℤ) + 1)
  have hdisj : Disjoint (cubeQ 2 n : Set (Zd 2)) (shiftSet p (cubeQ 2 n : Set (Zd 2))) :=
    Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
      have h1 := (mem_cubeQ_iff.mp (Finset.mem_coe.mp hq1) 1).2
      have h2 := (mem_cubeQ_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hq2)) 1).1
      have hqp : (q - p) 1 = q 1 - (2 * (n : ℤ) + 1) := by simp [p]
      rw [hqp] at h2; omega
  refine ⟨p, hdisj, fun π₁ π₂ ⟨w₁, hw₁, hπ₁⟩ ⟨w₂, hw₂, hπ₂⟩ ↦ ?_⟩
  rcases mem_rowGatedSubshift_iff.mp hw₁ with ⟨hno₁, hrow₁⟩
  rcases mem_rowGatedSubshift_iff.mp hw₂ with ⟨hno₂, hrow₂⟩
  let Q : Set (Zd 2) := (cubeQ 2 n : Set (Zd 2))
  let pQ : Set (Zd 2) := shiftSet p Q
  let w : Zd 2 → Bool × Bool := fun q ↦
    if q ∈ Q then w₁ q else if q ∈ pQ then w₂ q else (false, false)
  refine ⟨w, mem_rowGatedSubshift_iff.mpr ⟨fun q ↦ ?_, fun i₁ i₂ j ht₁ ht₂ ↦ ?_⟩,
    fun q ↦ ?_, fun q ↦ ?_⟩
  · dsimp [w]; split_ifs
    · exact hno₁ q
    · exact hno₂ q
    · decide
  · have hj_Q : ∀ i : ℤ, vec2 i j ∈ Q → -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ) := fun i hi ↦
      mem_cubeQ_iff.mp (Finset.mem_coe.mp hi) 1
    have hj_pQ : ∀ i : ℤ, vec2 i j ∈ pQ → (n : ℤ) + 1 ≤ j := fun i hi ↦ by
      have hmem := (mem_cubeQ_iff.mp (Finset.mem_coe.mp (mem_shiftSet_iff.mp hi)) 1).1
      have hsub : (vec2 i j - p) 1 = j - (2 * (n : ℤ) + 1) := by simp [p]
      rw [hsub] at hmem; omega
    by_cases h1Q : vec2 i₁ j ∈ Q
    · simp only [w, h1Q, ↓reduceIte] at ht₁ ⊢
      by_cases h2Q : vec2 i₂ j ∈ Q
      · simp only [w, h2Q, ↓reduceIte] at ht₂ ⊢
        exact hrow₁ i₁ i₂ j ht₁ ht₂
      · have h2p : vec2 i₂ j ∉ pQ := fun h2p ↦ by
          have := (hj_Q i₁ h1Q).2; have := hj_pQ i₂ h2p; omega
        simp only [w, h2Q, h2p, ↓reduceIte] at ht₂; cases ht₂
    · by_cases h1p : vec2 i₁ j ∈ pQ
      · simp only [w, h1Q, h1p, ↓reduceIte] at ht₁ ⊢
        have h2Q : vec2 i₂ j ∉ Q := fun h2Q ↦ by
          have := (hj_Q i₂ h2Q).2; have := hj_pQ i₁ h1p; omega
        by_cases h2p : vec2 i₂ j ∈ pQ
        · simp only [w, h2Q, h2p, ↓reduceIte] at ht₂ ⊢
          exact hrow₂ i₁ i₂ j ht₁ ht₂
        · simp only [w, h2Q, h2p, ↓reduceIte] at ht₂; cases ht₂
      · simp only [w, h1Q, h1p, ↓reduceIte] at ht₁; cases ht₁
  · simp [w, hπ₁ q]
  · have hnotQ : q.1 ∉ Q := Set.disjoint_right.mp hdisj q.2
    simp [w, hnotQ, hπ₂ q]

/-- `rowGatedSubshift` satisfies `IsRamifiedUnrestricted` when infinite pattern supports `F ⊆ ℤ^2`
are allowed. -/
theorem rowGatedSubshift_isRamifiedUnrestricted : IsRamifiedUnrestricted rowGatedSubshift := by
  refine isRamifiedUnrestricted_of_seq (fun m ↦ vec2 ((m : ℤ) + 1) 1) ?_ fun r ↦ ?_
  · intro m₁ m₂ hne
    rw [areIndependentVecs_iff_det_ne_zero]
    simp only [vec2_zero_idx, vec2_one_idx]; omega
  · let vr : Zd 2 := vec2 ((r : ℤ) + 1) 1
    let x : Zd 2 → Bool × Bool := fun q ↦ (true, decide (q 1 = 0))
    have hx : x ∈ rowGatedSubshift := mem_rowGatedSubshift_iff.mpr
      ⟨by rintro _ h; have h1 := congrArg Prod.fst h; simp [x] at h1, fun _ _ _ _ _ ↦ rfl⟩
    let F : Set (Zd 2) := {q : Zd 2 | q 0 = 0}
    refine ⟨x, hx, vec2 0 1, F, fun lam mu hmu hg ↦ ?_⟩
    rcases hg with ⟨y, hy, hout, happ⟩
    rcases mem_rowGatedSubshift_iff.mp hy with ⟨_, hrow⟩
    let q₀ : Zd 2 := vec2 0 (-lam - mu)
    have hq₀F : q₀ ∈ F := rfl
    have hy_p1 : y (vec2 (lam * ((r : ℤ) + 1)) (-mu)) = (true, true) := by
      have hp1_eq : lam • vr + q₀ = vec2 (lam * ((r : ℤ) + 1)) (-mu) := by
        ext k; fin_cases k
        · simp [vr, q₀]
        · simp [vr, q₀]; ring
      have hsrc_eq : (mu • vec2 0 1 + lam • vr) + q₀ = vec2 (lam * ((r : ℤ) + 1)) 0 := by
        ext k; fin_cases k
        · simp [vr, q₀]
        · simp [vr, q₀]; ring
      have hv := happ ⟨q₀, hq₀F⟩
      rw [hp1_eq, patternAt_apply, hsrc_eq] at hv
      simpa [x] using hv
    let i₂ : ℤ := lam * ((r : ℤ) + 1) + (r : ℤ) + 1
    have hp2_out : vec2 i₂ (-mu) ∉ zdNeighborhood (shiftSet (lam • vr) F) r := by
      rintro ⟨s, hs, hdist⟩
      have hs0 : (s - lam • vr) 0 = 0 := mem_shiftSet_iff.mp hs
      have hs0_eq : s 0 = lam * ((r : ℤ) + 1) := by
        have : s 0 - lam * ((r : ℤ) + 1) = 0 := hs0; linarith
      have hd0 := (natAbs_sub_le_zdDist (vec2 i₂ (-mu)) s 0).trans hdist
      simp only [vec2_zero_idx, hs0_eq, i₂] at hd0; omega
    have hy_p2 : y (vec2 i₂ (-mu)) = (true, false) := by
      rw [hout (vec2 i₂ (-mu)) hp2_out]
      have hne0 : (-mu : ℤ) ≠ 0 := by omega
      simp [x, hne0]
    have heq2 := hrow (lam * ((r : ℤ) + 1)) i₂ (-mu) (by rw [hy_p1]) (by rw [hy_p2])
    rw [hy_p1, hy_p2] at heq2; cases heq2

/-- Existence of a weakly mixing `ℤ^2`-subshift in `L^0_2` that satisfies `IsRamifiedUnrestricted`,
showing that the finiteness condition on pattern supports `F` in `IsRamification` cannot be
omitted. -/
theorem exists_inL0_isWeaklyMixing_isRamifiedUnrestricted :
    ∃ (α : Type) (_ : TopologicalSpace α) (_ : DiscreteTopology α) (_ : Fintype α)
      (X : Subshift α (Zd 2)),
      InL0 2 X ∧ IsWeaklyMixing X ∧ IsRamifiedUnrestricted X :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, rowGatedSubshift,
    rowGatedSubshift_inL0, rowGatedSubshift_isWeaklyMixing,
    rowGatedSubshift_isRamifiedUnrestricted⟩

end Papers.arxiv_2411_08939
