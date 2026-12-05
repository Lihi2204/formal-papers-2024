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

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lattices `ℤ^d`, Continuous `ℤ^d`-Actions, Weak Factors, and Wang Subshifts

This module formalizes the geometric lattice `ℤ^d` with `ℓ^∞` metric, continuous `ℤ^d`-actions,
factors, conjugacies, weak factors, weak conjugacies, patterns, independence, periodic and
product subshifts, and Wang tile subshifts of finite type under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08939.Zd`, `vec1`, `vec2`, `zdDist`, `HasBoundedDiam`, `HasMinSetDist`,
  `cubeS`, `cubeQ`, `shiftSet`, `zdNeighborhood`, `finsetNeighborhood`: integer grid `ℤ^d`,
  `ℓ^∞` distance, bounded-diameter and set-separation predicates, cubes `S_n` and `Q_n`, translates,
  and `r`-neighborhoods.
* `Papers.arxiv_2411_08939.IsZdSpace`, `IsZdFactorMap`, `IsZdFactor`, `IsZdConjugacy`,
  `IsZdConjugate`, `IsWeakFactorMap`, `IsWeakFactor`, `IsWeakConjugacy`, `IsWeaklyConjugate`,
  `IsSubshiftWeakFactorMap`, `IsSubshiftWeakFactor`, `IsSubshiftWeakConjugacy`,
  `IsSubshiftWeaklyConjugate`, `reindexSubshift`, `subshiftEquivOfWeakConjugacy`: continuous
  `ℤ^d`-actions, factors, conjugacies, weak factors, and weak conjugacies.
* `Papers.arxiv_2411_08939.ExtendsPattern`, `disjointUnionPattern`, `patternCylinder`,
  `AppearsAt`, `IsValidConfig`, `IsValidPattern`, `AreIndependent`, `periodicSubshift`,
  `prodSubshift`, `WangTile`, `IsValidWangConfig`, `wangSubshift`, `wangSubshiftTyped`:
  patterns, independence of disjoint regions, `H`-periodic shifts, product subshifts, and Wang
  tile subshifts of finite type.

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Sections 2.1–2.2):
  - Section 2.1: continuous `ℤ^d`-actions, factor maps, conjugacies, weak factors, and weak
    conjugacies (`IsZdSpace`, `IsZdFactorMap`, `IsWeakFactorMap`, `IsWeaklyConjugate`,
    `IsSubshiftWeakFactor`, `IsSubshiftWeaklyConjugate`).
  - Section 2.2: `ℓ^∞` distance on `ℤ^d`, cubes `S_n` and `Q_n`, patterns, valid patterns,
    independent regions, `H`-periodic subshifts, subshifts of finite type, and Wang tile subshifts
    (`zdDist`, `cubeS`, `cubeQ`, `IsValidPattern`, `AreIndependent`, `periodicSubshift`,
    `WangTile`, `wangSubshift`, `wangSubshift_isOfFiniteType`, `wangSubshiftTyped`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

/-! ### Grid `ℤ^d` and `ℓ^∞` geometry -/

/-- The `d`-dimensional integer lattice `ℤ^d`, modeled as `Fin d → ℤ`. -/
abbrev Zd (d : ℕ) : Type := Fin d → ℤ

/-- One-dimensional lattice vector `(x) ∈ ℤ^1`. -/
def vec1 (x : ℤ) : Zd 1 := fun _ ↦ x

/-- Coordinate evaluation of `vec1 x`. -/
@[simp, grind =] theorem vec1_apply (x : ℤ) (i : Fin 1) : vec1 x i = x := rfl
/-- Zero vector in `ℤ^1`. -/
@[simp] theorem vec1_zero : vec1 0 = 0 := rfl
/-- Addition of `vec1` vectors. -/
@[simp] theorem vec1_add (x y : ℤ) : vec1 (x + y) = vec1 x + vec1 y := rfl
/-- Negation of a `vec1` vector. -/
@[simp] theorem vec1_neg (x : ℤ) : vec1 (-x) = -vec1 x := rfl
/-- Subtraction of `vec1` vectors. -/
@[simp] theorem vec1_sub (x y : ℤ) : vec1 (x - y) = vec1 x - vec1 y := rfl
/-- Integer scalar multiplication on `vec1`. -/
theorem vec1_zsmul (k x : ℤ) : vec1 (k • x) = k • vec1 x := rfl
/-- Injectivity of `vec1`. -/
@[simp] theorem vec1_inj {x y : ℤ} : vec1 x = vec1 y ↔ x = y :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ h ▸ rfl⟩
/-- Eta identity for `ℤ^1` vectors. -/
theorem eta_vec1 (p : Zd 1) : vec1 (p 0) = p :=
  funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl

/-- Two-dimensional lattice vector `(x, y) ∈ ℤ^2`. -/
def vec2 (x y : ℤ) : Zd 2 := fun i ↦ if i.1 = 0 then x else y

/-- First coordinate of `vec2 x y`. -/
@[simp, grind =] theorem vec2_zero_idx (x y : ℤ) : vec2 x y 0 = x := rfl
/-- Second coordinate of `vec2 x y`. -/
@[simp, grind =] theorem vec2_one_idx (x y : ℤ) : vec2 x y 1 = y := rfl
/-- Zero vector in `ℤ^2`. -/
@[simp] theorem vec2_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl
/-- Addition of `vec2` vectors. -/
@[simp] theorem vec2_add (x₁ y₁ x₂ y₂ : ℤ) :
    vec2 (x₁ + x₂) (y₁ + y₂) = vec2 x₁ y₁ + vec2 x₂ y₂ := by ext i; fin_cases i <;> rfl
/-- Negation of a `vec2` vector. -/
@[simp] theorem vec2_neg (x y : ℤ) : vec2 (-x) (-y) = -vec2 x y := by ext i; fin_cases i <;> rfl
/-- Subtraction of `vec2` vectors. -/
@[simp] theorem vec2_sub (x₁ y₁ x₂ y₂ : ℤ) :
    vec2 (x₁ - x₂) (y₁ - y₂) = vec2 x₁ y₁ - vec2 x₂ y₂ := by ext i; fin_cases i <;> rfl
/-- Integer scalar multiplication on `vec2`. -/
theorem vec2_zsmul (k x y : ℤ) :
    vec2 (k • x) (k • y) = k • vec2 x y := by ext i; fin_cases i <;> rfl
/-- Equality of `vec2` vectors via equality of both coordinates. -/
@[simp] theorem vec2_eq_iff {x₁ y₁ x₂ y₂ : ℤ} : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩
/-- Eta identity reconstructing any `p : Zd 2` from `p 0` and `p 1`. -/
@[simp] theorem eta_vec2 (p : Zd 2) : vec2 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl

/-- The `ℓ^∞` distance `max_i |p_i - q_i|` on `ℤ^d`. -/
def zdDist {d : ℕ} (p q : Zd d) : ℕ := Finset.univ.sup fun i : Fin d ↦ (p i - q i).natAbs

/-- Upper-bound characterization of `zdDist p q ≤ n`. -/
theorem zdDist_le_iff {d : ℕ} {p q : Zd d} {n : ℕ} :
    zdDist p q ≤ n ↔ ∀ i : Fin d, (p i - q i).natAbs ≤ n := by simp [zdDist]

/-- Each coordinate distance `|p_i - q_i|` is bounded by `zdDist p q`. -/
theorem natAbs_sub_le_zdDist {d : ℕ} (p q : Zd d) (i : Fin d) :
    (p i - q i).natAbs ≤ zdDist p q :=
  Finset.le_sup (f := fun j : Fin d ↦ (p j - q j).natAbs) (Finset.mem_univ i)

/-- Distance from a point to itself is zero. -/
@[simp] theorem zdDist_self {d : ℕ} (p : Zd d) : zdDist p p = 0 := by simp [zdDist]

/-- Vanishing of `zdDist` characterizes equality of lattice points. -/
@[simp] theorem zdDist_eq_zero_iff {d : ℕ} {p q : Zd d} : zdDist p q = 0 ↔ p = q := by
  rw [← Nat.le_zero, zdDist_le_iff]
  exact ⟨fun h ↦ funext fun i ↦ by have := h i; omega, fun h ↦ h ▸ fun _ ↦ by simp⟩

/-- Symmetry of `zdDist`. -/
theorem zdDist_comm {d : ℕ} (p q : Zd d) : zdDist p q = zdDist q p :=
  congrArg (Finset.univ.sup ·) (funext fun _ ↦ by omega)

/-- Triangle inequality for `zdDist`. -/
theorem zdDist_triangle {d : ℕ} (p q r : Zd d) : zdDist p r ≤ zdDist p q + zdDist q r := by
  rw [zdDist_le_iff]; intro i
  have hpq := natAbs_sub_le_zdDist p q i; have hqr := natAbs_sub_le_zdDist q r i; omega

/-- Translation invariance of `zdDist` on the left. -/
@[simp] theorem zdDist_add_left {d : ℕ} (r p q : Zd d) : zdDist (r + p) (r + q) = zdDist p q :=
  congrArg (Finset.univ.sup ·) (funext fun i ↦ by
    change (r i + p i - (r i + q i)).natAbs = (p i - q i).natAbs; omega)

/-- `zdDist` on `ℤ^1` reduces to `|x - y|`. -/
@[simp] theorem zdDist_vec1 (x y : ℤ) : zdDist (vec1 x) (vec1 y) = (x - y).natAbs := by
  simp [zdDist]

/-- `zdDist` on `ℤ^2` reduces to the maximum of horizontal and vertical distances. -/
theorem zdDist_vec2 (p q : Zd 2) :
    zdDist p q = max (p 0 - q 0).natAbs (p 1 - q 1).natAbs := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [zdDist, huniv]

/-- A subset `F ⊆ ℤ^d` has diameter at most `m` when all pairs in `F` lie at distance `≤ m`. -/
def HasBoundedDiam {d : ℕ} (F : Set (Zd d)) (m : ℕ) : Prop := ∀ p ∈ F, ∀ q ∈ F, zdDist p q ≤ m

/-- Characterization of `HasBoundedDiam F m`. -/
@[simp, grind =] theorem hasBoundedDiam_iff {d : ℕ} {F : Set (Zd d)} {m : ℕ} :
    HasBoundedDiam F m ↔ ∀ p ∈ F, ∀ q ∈ F, zdDist p q ≤ m := Iff.rfl

/-- Two sets `F, G ⊆ ℤ^d` have set distance at least `n` when `d(p, q) ≥ n` for all `p ∈ F`,
`q ∈ G`. -/
def HasMinSetDist {d : ℕ} (F G : Set (Zd d)) (n : ℕ) : Prop := ∀ p ∈ F, ∀ q ∈ G, n ≤ zdDist p q

/-- Characterization of `HasMinSetDist F G n`. -/
@[simp, grind =] theorem hasMinSetDist_iff {d : ℕ} {F G : Set (Zd d)} {n : ℕ} :
    HasMinSetDist F G n ↔ ∀ p ∈ F, ∀ q ∈ G, n ≤ zdDist p q := Iff.rfl

/-- Positive minimum distance between two sets implies they are disjoint. -/
theorem HasMinSetDist.disjoint_of_pos {d : ℕ} {F G : Set (Zd d)} {n : ℕ}
    (h : HasMinSetDist F G n) (hn : 1 ≤ n) : Disjoint F G :=
  Set.disjoint_left.mpr fun p hpF hpG ↦ by have h0 := h p hpF p hpG; rw [zdDist_self] at h0; omega

/-- The non-negative cube `S_n = [0, n - 1]^d` in `ℤ^d`. -/
def cubeS (d n : ℕ) : Finset (Zd d) := Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (n : ℤ)

/-- Membership in `cubeS d n`. -/
@[simp, grind =] theorem mem_cubeS_iff {d n : ℕ} {p : Zd d} :
    p ∈ cubeS d n ↔ ∀ i : Fin d, 0 ≤ p i ∧ p i < (n : ℤ) := by simp [cubeS]

/-- The centered symmetric cube `Q_n = [-n, n]^d` in `ℤ^d`. -/
def cubeQ (d n : ℕ) : Finset (Zd d) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Membership in `cubeQ d n`. -/
@[simp, grind =] theorem mem_cubeQ_iff {d n : ℕ} {p : Zd d} :
    p ∈ cubeQ d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ p i ∧ p i ≤ (n : ℤ) := by simp [cubeQ]

/-- `p` lies in `cubeQ d n` if and only if its `ℓ^∞` distance from `0` is at most `n`. -/
theorem mem_cubeQ_iff_zdDist_zero_le {d n : ℕ} {p : Zd d} :
    p ∈ cubeQ d n ↔ zdDist p 0 ≤ n := by
  rw [mem_cubeQ_iff, zdDist_le_iff]
  exact forall_congr' fun i ↦ by
    change -(n : ℤ) ≤ p i ∧ p i ≤ (n : ℤ) ↔ (p i - 0).natAbs ≤ n; omega

/-- Left translate `p + F = {p + q | q ∈ F}` of a subset `F ⊆ ℤ^d`. -/
def shiftSet {d : ℕ} (p : Zd d) (F : Set (Zd d)) : Set (Zd d) := (p + ·) '' F

/-- Membership characterization for `shiftSet p F`. -/
@[simp, grind =] theorem mem_shiftSet_iff {d : ℕ} {p q : Zd d} {F : Set (Zd d)} :
    q ∈ shiftSet p F ↔ q - p ∈ F :=
  ⟨fun ⟨r, hr, hpr⟩ ↦ by subst hpr; simpa using hr, fun h ↦ ⟨q - p, h, by abel_nf⟩⟩

/-- Translating a set by `0` leaves it unchanged. -/
@[simp] theorem shiftSet_zero {d : ℕ} (F : Set (Zd d)) : shiftSet 0 F = F := by ext q; simp

/-- Translating a set by `p + q` equals translating by `q` then by `p`. -/
theorem shiftSet_add {d : ℕ} (p q : Zd d) (F : Set (Zd d)) :
    shiftSet (p + q) F = shiftSet p (shiftSet q F) := by ext r; simp [sub_sub]

/-- Closed `r`-neighborhood `{p ∈ ℤ^d | ∃ q ∈ F, d(p, q) ≤ r}` of `F ⊆ ℤ^d`. -/
def zdNeighborhood {d : ℕ} (F : Set (Zd d)) (r : ℕ) : Set (Zd d) := {p | ∃ q ∈ F, zdDist p q ≤ r}

/-- Membership characterization for `zdNeighborhood F r`. -/
@[simp, grind =] theorem mem_zdNeighborhood_iff {d : ℕ} {F : Set (Zd d)} {r : ℕ} {p : Zd d} :
    p ∈ zdNeighborhood F r ↔ ∃ q ∈ F, zdDist p q ≤ r := Iff.rfl

/-- Every set is contained in its `r`-neighborhood. -/
theorem subset_zdNeighborhood {d : ℕ} (F : Set (Zd d)) (r : ℕ) :
    F ⊆ zdNeighborhood F r := fun p hp ↦ ⟨p, hp, by simp⟩

/-- Monotonicity of `zdNeighborhood` in both the base set and the radius. -/
theorem zdNeighborhood_mono {d : ℕ} {F G : Set (Zd d)} {r s : ℕ} (hFG : F ⊆ G) (hrs : r ≤ s) :
    zdNeighborhood F r ⊆ zdNeighborhood G s := fun _ ⟨q, hq, hdist⟩ ↦ ⟨q, hFG hq, hdist.trans hrs⟩

/-- Closed `r`-neighborhood of a finite subset `F : Finset (Zd d)` as a `Finset`. -/
def finsetNeighborhood {d : ℕ} (F : Finset (Zd d)) (r : ℕ) : Finset (Zd d) :=
  F.biUnion fun q ↦ (cubeQ d r).image (q + ·)

/-- Membership characterization for `finsetNeighborhood F r`. -/
@[simp, grind =] theorem mem_finsetNeighborhood_iff {d : ℕ} {F : Finset (Zd d)} {r : ℕ}
    {p : Zd d} : p ∈ finsetNeighborhood F r ↔ ∃ q ∈ F, zdDist p q ≤ r := by
  simp only [finsetNeighborhood, Finset.mem_biUnion, Finset.mem_image, mem_cubeQ_iff_zdDist_zero_le]
  refine ⟨fun ⟨q, hq, v, hv, hqv⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hpq⟩ ↦ ⟨q, hq, p - q, ?_, by abel⟩⟩
  · subst hqv
    have heq : zdDist (q + v) q = zdDist v 0 := by
      simpa using zdDist_add_left q v 0
    exact heq ▸ hv
  · have heq : zdDist (p - q) 0 = zdDist p q := by
      simpa [sub_eq_add_neg, add_comm] using zdDist_add_left (-q) p q
    exact heq ▸ hpq

/-- Coercion of `finsetNeighborhood F r` to `Set (Zd d)` equals `zdNeighborhood F r`. -/
@[simp, norm_cast] theorem coe_finsetNeighborhood {d : ℕ} (F : Finset (Zd d)) (r : ℕ) :
    (finsetNeighborhood F r : Set (Zd d)) = zdNeighborhood (F : Set (Zd d)) r := by ext p; simp

/-! ### Continuous `ℤ^d`-actions, factors, conjugacies, and weak counterparts -/

/-- A topological space `X` equipped with an additive `ℤ^d`-action is a continuous `ℤ^d`-space
when every group element acts continuously on `X`. -/
def IsZdSpace (d : ℕ) (X : Type*) [TopologicalSpace X] [AddAction (Zd d) X] : Prop :=
  ∀ p : Zd d, Continuous fun x : X ↦ p +ᵥ x

/-- Continuous surjective equivariant factor map between `ℤ^d`-spaces. -/
def IsZdFactorMap {d : ℕ} {X Y : Type*} [TopologicalSpace X] [AddAction (Zd d) X]
    [TopologicalSpace Y] [AddAction (Zd d) Y] (f : X → Y) : Prop :=
  Continuous f ∧ Function.Surjective f ∧ ∀ (p : Zd d) (x : X), p +ᵥ f x = f (p +ᵥ x)

/-- `Y` is a factor of `X` as a `ℤ^d`-space if there exists a factor map `X → Y`. -/
def IsZdFactor {d : ℕ} (X Y : Type*) [TopologicalSpace X] [AddAction (Zd d) X]
    [TopologicalSpace Y] [AddAction (Zd d) Y] : Prop := ∃ f : X → Y, IsZdFactorMap (d := d) f

/-- Equivariant homeomorphism (conjugacy) between `ℤ^d`-spaces. -/
def IsZdConjugacy {d : ℕ} {X Y : Type*} [TopologicalSpace X] [AddAction (Zd d) X]
    [TopologicalSpace Y] [AddAction (Zd d) Y] (f : X ≃ₜ Y) : Prop :=
  ∀ (p : Zd d) (x : X), p +ᵥ f x = f (p +ᵥ x)

/-- Two `ℤ^d`-spaces are conjugate when there exists a conjugacy `X ≃ₜ Y`. -/
def IsZdConjugate {d : ℕ} (X Y : Type*) [TopologicalSpace X] [AddAction (Zd d) X]
    [TopologicalSpace Y] [AddAction (Zd d) Y] : Prop := ∃ f : X ≃ₜ Y, IsZdConjugacy (d := d) f

/-- Weak factor map `(f, φ)` from a `ℤ^d`-space `X` onto a `ℤ^e`-space `Y` along `φ : ℤ^e →+ ℤ^d`.
-/
def IsWeakFactorMap {d e : ℕ} {X Y : Type*} [TopologicalSpace X] [AddAction (Zd d) X]
    [TopologicalSpace Y] [AddAction (Zd e) Y] (f : X → Y) (φ : Zd e →+ Zd d) : Prop :=
  Continuous f ∧ Function.Surjective f ∧ ∀ (p : Zd e) (x : X), p +ᵥ f x = f (φ p +ᵥ x)

/-- `Y` is a weak factor of `X` when there exist `f : X → Y` and `φ : ℤ^e →+ ℤ^d` forming a weak
factor map. -/
def IsWeakFactor {d e : ℕ} (X Y : Type*) [TopologicalSpace X] [AddAction (Zd d) X]
    [TopologicalSpace Y] [AddAction (Zd e) Y] : Prop :=
  ∃ (f : X → Y) (φ : Zd e →+ Zd d), IsWeakFactorMap f φ

/-- Weak conjugacy `(f, φ)` between a `ℤ^d`-space `X` and a `ℤ^e`-space `Y`. -/
def IsWeakConjugacy {d e : ℕ} {X Y : Type*} [TopologicalSpace X] [AddAction (Zd d) X]
    [TopologicalSpace Y] [AddAction (Zd e) Y] (f : X ≃ₜ Y) (φ : Zd e ≃+ Zd d) : Prop :=
  ∀ (p : Zd e) (x : X), p +ᵥ f x = f (φ p +ᵥ x)

/-- `X` and `Y` are weakly conjugate when there exists a weak conjugacy between them. -/
def IsWeaklyConjugate {d e : ℕ} (X Y : Type*) [TopologicalSpace X] [AddAction (Zd d) X]
    [TopologicalSpace Y] [AddAction (Zd e) Y] : Prop :=
  ∃ (f : X ≃ₜ Y) (φ : Zd e ≃+ Zd d), IsWeakConjugacy f φ

section SubshiftActions

variable {d e k : ℕ} {α α₁ α₂ α₃ : Type*}
  [TopologicalSpace α] [TopologicalSpace α₁] [TopologicalSpace α₂] [TopologicalSpace α₃]

/-- Additive `ℤ^d`-action on any subshift `X : Subshift α (Zd d)` via `X.restrictShift`. -/
instance instAddActionZdSubshift (X : Subshift α (Zd d)) : AddAction (Zd d) X where
  vadd p x := X.restrictShift p x
  zero_vadd x := by exact X.restrictShift_zero x
  add_vadd p q x := by
    change X.restrictShift (p + q) x = X.restrictShift p (X.restrictShift q x)
    rw [add_comm p q, X.restrictShift_add]

/-- Every subshift `X : Subshift α (Zd d)` is a continuous `ℤ^d`-space. -/
theorem isZdSpace_subshift (X : Subshift α (Zd d)) : IsZdSpace d X :=
  fun p ↦ X.continuous_restrictShift p

/-- Subshift-level weak factor map `(f, φ)` from `X : Subshift α₁ (Zd d)` onto
`Y : Subshift α₂ (Zd e)`. -/
def IsSubshiftWeakFactorMap (X : Subshift α₁ (Zd d)) (Y : Subshift α₂ (Zd e))
    (f : X → Y) (φ : Zd e →+ Zd d) : Prop :=
  Continuous f ∧ Function.Surjective f ∧
    ∀ (p : Zd e) (x : X), Y.restrictShift p (f x) = f (X.restrictShift (φ p) x)

/-- `IsSubshiftWeakFactorMap` coincides with `IsWeakFactorMap` for the shift actions. -/
@[simp, grind =] theorem isSubshiftWeakFactorMap_iff_isWeakFactorMap
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)} {f : X → Y} {φ : Zd e →+ Zd d} :
    IsSubshiftWeakFactorMap X Y f φ ↔ IsWeakFactorMap f φ := Iff.rfl

/-- `Y` is a weak factor of `X` when there exist `f : X → Y` and `φ : Zd e →+ Zd d` forming a
subshift weak factor map. -/
def IsSubshiftWeakFactor (X : Subshift α₁ (Zd d)) (Y : Subshift α₂ (Zd e)) : Prop :=
  ∃ (f : X → Y) (φ : Zd e →+ Zd d), IsSubshiftWeakFactorMap X Y f φ

/-- Reflexivity of `IsSubshiftWeakFactor`. -/
theorem IsSubshiftWeakFactor.refl (X : Subshift α (Zd d)) : IsSubshiftWeakFactor X X :=
  ⟨id, AddMonoidHom.id (Zd d), continuous_id, Function.surjective_id, fun _ _ ↦ rfl⟩

/-- Transitivity of `IsSubshiftWeakFactor`. -/
theorem IsSubshiftWeakFactor.trans {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)}
    {Z : Subshift α₃ (Zd k)} (hXY : IsSubshiftWeakFactor X Y) (hYZ : IsSubshiftWeakFactor Y Z) :
    IsSubshiftWeakFactor X Z := by
  rcases hXY with ⟨f, φ, hf_cont, hf_surj, hf_eq⟩
  rcases hYZ with ⟨g, ψ, hg_cont, hg_surj, hg_eq⟩
  exact ⟨g ∘ f, φ.comp ψ, hg_cont.comp hf_cont, hg_surj.comp hf_surj,
    fun p x ↦ by simp [hg_eq, hf_eq]⟩

/-- Every ordinary subshift factor map `X.IsFactorMap Y f` is a weak factor map via `id`. -/
theorem IsSubshiftWeakFactorMap.of_isFactorMap {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)}
    {f : X → Y} (hf : X.IsFactorMap Y f) :
    IsSubshiftWeakFactorMap X Y f (AddMonoidHom.id (Zd d)) :=
  ⟨hf.1.1, hf.2, fun p x ↦ (hf.1.2 p x).symm⟩

/-- Every ordinary subshift factor `Y` of `X` is a weak factor of `X`. -/
theorem IsSubshiftWeakFactor.of_isFactorMap {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)}
    {f : X → Y} (hf : X.IsFactorMap Y f) : IsSubshiftWeakFactor X Y :=
  ⟨f, AddMonoidHom.id (Zd d), .of_isFactorMap hf⟩

/-- Subshift-level weak conjugacy `(f, φ)` between `X : Subshift α₁ (Zd d)` and
`Y : Subshift α₂ (Zd e)`. -/
def IsSubshiftWeakConjugacy (X : Subshift α₁ (Zd d)) (Y : Subshift α₂ (Zd e))
    (f : X ≃ₜ Y) (φ : Zd e ≃+ Zd d) : Prop :=
  ∀ (p : Zd e) (x : X), Y.restrictShift p (f x) = f (X.restrictShift (φ p) x)

/-- Two subshifts `X` and `Y` are weakly conjugate when there exists a weak conjugacy between them.
-/
def IsSubshiftWeaklyConjugate (X : Subshift α₁ (Zd d)) (Y : Subshift α₂ (Zd e)) : Prop :=
  ∃ (f : X ≃ₜ Y) (φ : Zd e ≃+ Zd d), IsSubshiftWeakConjugacy X Y f φ

/-- Every weak conjugacy induces a weak factor map. -/
theorem IsSubshiftWeakConjugacy.isSubshiftWeakFactorMap {X : Subshift α₁ (Zd d)}
    {Y : Subshift α₂ (Zd e)} {f : X ≃ₜ Y} {φ : Zd e ≃+ Zd d}
    (h : IsSubshiftWeakConjugacy X Y f φ) :
    IsSubshiftWeakFactorMap X Y f φ.toAddMonoidHom := ⟨f.continuous, f.surjective, h⟩

/-- Weakly conjugate subshifts are weak factors of one another. -/
theorem IsSubshiftWeaklyConjugate.isSubshiftWeakFactor {X : Subshift α₁ (Zd d)}
    {Y : Subshift α₂ (Zd e)} (h : IsSubshiftWeaklyConjugate X Y) : IsSubshiftWeakFactor X Y := by
  rcases h with ⟨f, φ, hf⟩; exact ⟨f, φ.toAddMonoidHom, hf.isSubshiftWeakFactorMap⟩

/-- Reflexivity of `IsSubshiftWeaklyConjugate`. -/
theorem IsSubshiftWeaklyConjugate.refl (X : Subshift α (Zd d)) : IsSubshiftWeaklyConjugate X X :=
  ⟨Homeomorph.refl X, AddEquiv.refl (Zd d), fun _ _ ↦ rfl⟩

/-- Symmetry of `IsSubshiftWeakConjugacy`. -/
theorem IsSubshiftWeakConjugacy.symm {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)}
    {f : X ≃ₜ Y} {φ : Zd e ≃+ Zd d} (h : IsSubshiftWeakConjugacy X Y f φ) :
    IsSubshiftWeakConjugacy Y X f.symm φ.symm := fun q y ↦
  f.injective <| by
    rw [f.apply_symm_apply]
    have h1 := h (φ.symm q) (f.symm y)
    rw [f.apply_symm_apply, φ.apply_symm_apply] at h1
    exact h1.symm

/-- Symmetry of `IsSubshiftWeaklyConjugate`. -/
theorem IsSubshiftWeaklyConjugate.symm {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)}
    (h : IsSubshiftWeaklyConjugate X Y) : IsSubshiftWeaklyConjugate Y X := by
  rcases h with ⟨f, φ, hf⟩; exact ⟨f.symm, φ.symm, hf.symm⟩

/-- Transitivity of `IsSubshiftWeaklyConjugate`. -/
theorem IsSubshiftWeaklyConjugate.trans {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)}
    {Z : Subshift α₃ (Zd k)} (hXY : IsSubshiftWeaklyConjugate X Y)
    (hYZ : IsSubshiftWeaklyConjugate Y Z) : IsSubshiftWeaklyConjugate X Z := by
  rcases hXY with ⟨f, φ, hf⟩; rcases hYZ with ⟨g, ψ, hg⟩
  refine ⟨f.trans g, ψ.trans φ, fun p x ↦ ?_⟩
  simp only [Homeomorph.trans_apply, AddEquiv.trans_apply]
  rw [hg, hf]

/-- Every topological conjugacy `SubshiftEquiv X Y` is a weak conjugacy with `φ = id`. -/
theorem isSubshiftWeakConjugacy_of_subshiftEquiv {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)}
    (e : SubshiftEquiv X Y) :
    IsSubshiftWeakConjugacy X Y e.toHomeomorph (AddEquiv.refl (Zd d)) :=
  fun p x ↦ (e.map_restrictShift p x).symm

/-- Every topological conjugacy `SubshiftEquiv X Y` witnesses `IsSubshiftWeaklyConjugate X Y`. -/
theorem isSubshiftWeaklyConjugate_of_subshiftEquiv {X : Subshift α₁ (Zd d)}
    {Y : Subshift α₂ (Zd d)} (e : SubshiftEquiv X Y) : IsSubshiftWeaklyConjugate X Y :=
  ⟨e.toHomeomorph, AddEquiv.refl (Zd d), isSubshiftWeakConjugacy_of_subshiftEquiv e⟩

/-- Pullback subshift `{z : Zd e → α | z ∘ φ.symm ∈ X}` obtained by reindexing coordinates along an
additive isomorphism `φ : Zd e ≃+ Zd d`. -/
def reindexSubshift (φ : Zd e ≃+ Zd d) (X : Subshift α (Zd d)) : Subshift α (Zd e) where
  carrier := {z : Zd e → α | (z ∘ φ.symm) ∈ X}
  isClosed := X.isClosed.preimage (by fun_prop)
  mapsTo := by
    intro p z hz
    have heq : (shift p z) ∘ φ.symm = shift (φ p) (z ∘ φ.symm) := funext fun q ↦ by
      simp only [Function.comp_apply, shift_apply, map_add, φ.symm_apply_apply]
    change (shift p z) ∘ φ.symm ∈ X; exact heq ▸ X.mapsTo (φ p) hz

/-- Membership characterization for `reindexSubshift φ X`. -/
@[simp, grind =] theorem mem_reindexSubshift_iff {φ : Zd e ≃+ Zd d} {X : Subshift α (Zd d)}
    {z : Zd e → α} : z ∈ reindexSubshift φ X ↔ (z ∘ φ.symm) ∈ X := Iff.rfl

/-- Canonical homeomorphism between `X` and `reindexSubshift φ X`. -/
def reindexHomeomorph (φ : Zd e ≃+ Zd d) (X : Subshift α (Zd d)) :
    X ≃ₜ reindexSubshift φ X where
  toFun x := ⟨x.1 ∘ φ, by
    change (x.1 ∘ φ) ∘ φ.symm ∈ X
    have heq : (x.1 ∘ φ) ∘ φ.symm = x.1 := funext fun q ↦ congrArg x.1 (φ.apply_symm_apply q)
    rw [heq]; exact x.2⟩
  invFun z := ⟨z.1 ∘ φ.symm, z.2⟩
  left_inv x := Subtype.ext <| funext fun q ↦ congrArg x.1 (φ.apply_symm_apply q)
  right_inv z := Subtype.ext <| funext fun p ↦ congrArg z.1 (φ.symm_apply_apply p)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun p ↦ ?_) _
    exact (continuous_apply (φ p)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun q ↦ ?_) _
    exact (continuous_apply (φ.symm q)).comp continuous_subtype_val

/-- Factoring any weak conjugacy `(f, φ)` through `reindexSubshift φ X` yields a `SubshiftEquiv`
over the same lattice `Zd e`. -/
def subshiftEquivOfWeakConjugacy {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)}
    (f : X ≃ₜ Y) (φ : Zd e ≃+ Zd d) (hf : IsSubshiftWeakConjugacy X Y f φ) :
    SubshiftEquiv (reindexSubshift φ X) Y where
  toHomeomorph := (reindexHomeomorph φ X).symm.trans f
  map_shift' p z := by
    change f ⟨(shift p z.1) ∘ φ.symm, _⟩ = Y.restrictShift p (f ⟨z.1 ∘ φ.symm, z.2⟩)
    rw [hf p ⟨z.1 ∘ φ.symm, z.2⟩]; congr 1
    refine Subtype.ext (funext fun q ↦ ?_)
    simp only [Subshift.coe_restrictShift, shift_apply, Function.comp_apply, map_add,
      φ.symm_apply_apply]

end SubshiftActions

/-! ### Patterns, cylinders, periodic shifts, products, and Wang tiles -/

section PatternsAndShifts

variable {d : ℕ} {α : Type*}

/-- A pattern `π' : F' → α` extends `π : F → α` if `F ⊆ F'` and `π'` agrees with `π` on `F`. -/
def ExtendsPattern {F F' : Set (Zd d)} (π' : F' → α) (π : F → α) : Prop :=
  ∃ h : F ⊆ F', ∀ p : F, π' ⟨p.1, h p.2⟩ = π p

/-- Reflexivity of `ExtendsPattern`. -/
@[simp] theorem extendsPattern_refl {F : Set (Zd d)} (π : F → α) : ExtendsPattern π π :=
  ⟨Subset.rfl, fun _ ↦ rfl⟩

/-- Transitivity of `ExtendsPattern`. -/
theorem ExtendsPattern.trans {F₁ F₂ F₃ : Set (Zd d)} {π₁ : F₁ → α} {π₂ : F₂ → α} {π₃ : F₃ → α}
    (h₂₃ : ExtendsPattern π₃ π₂) (h₁₂ : ExtendsPattern π₂ π₁) : ExtendsPattern π₃ π₁ := by
  rcases h₁₂ with ⟨hsub₁₂, heq₁₂⟩; rcases h₂₃ with ⟨hsub₂₃, heq₂₃⟩
  exact ⟨hsub₁₂.trans hsub₂₃, fun p ↦ (heq₂₃ ⟨p.1, hsub₁₂ p.2⟩).trans (heq₁₂ p)⟩

/-- Union `π ∪ π'` of two patterns `π : F → α` and `π' : G → α` on `F ∪ G`. -/
noncomputable def disjointUnionPattern {F G : Set (Zd d)}
    (π : F → α) (π' : G → α) : (F ∪ G : Set (Zd d)) → α := by
  classical exact fun p ↦ if hp : p.1 ∈ F then π ⟨p.1, hp⟩ else π' ⟨p.1, p.2.resolve_left hp⟩

/-- Evaluating `disjointUnionPattern π π'` at a point of `F` yields `π`. -/
@[simp] theorem disjointUnionPattern_left {F G : Set (Zd d)} (π : F → α) (π' : G → α) (p : F) :
    disjointUnionPattern π π' ⟨p.1, Or.inl p.2⟩ = π p := by
  classical simp [disjointUnionPattern, p.2]

/-- When `Disjoint F G`, evaluating `disjointUnionPattern π π'` at a point of `G` yields `π'`. -/
theorem disjointUnionPattern_right {F G : Set (Zd d)} (hFG : Disjoint F G)
    (π : F → α) (π' : G → α) (q : G) :
    disjointUnionPattern π π' ⟨q.1, Or.inr q.2⟩ = π' q := by
  classical simp [disjointUnionPattern, Set.disjoint_right.mp hFG q.2]

/-- Cylinder `[π]` of configurations in `Zd d → α` extending a pattern `π : F → α`. -/
def patternCylinder {F : Set (Zd d)} (π : F → α) : Set (Zd d → α) := {x | ∀ p : F, x p.1 = π p}

/-- Membership characterization for `patternCylinder π`. -/
@[simp, grind =] theorem mem_patternCylinder_iff {F : Set (Zd d)} {π : F → α} {x : Zd d → α} :
    x ∈ patternCylinder π ↔ ∀ p : F, x p.1 = π p := Iff.rfl

/-- Over a discrete alphabet, the cylinder of any finite-domain pattern is open. -/
theorem isOpen_patternCylinder [TopologicalSpace α] [DiscreteTopology α]
    {F : Set (Zd d)} (hF : F.Finite) (π : F → α) : IsOpen (patternCylinder π) := by
  classical
  have heq : patternCylinder π =
      F.pi fun p ↦ if hp : p ∈ F then ({π ⟨p, hp⟩} : Set α) else univ := by
    ext x; simp only [mem_patternCylinder_iff, mem_pi, Subtype.forall]
    exact forall₂_congr fun p hp ↦ by simp [hp]
  exact heq ▸ isOpen_set_pi hF fun _ _ ↦ isOpen_discrete _

/-- A pattern `π : F → α` appears at position `p ∈ ℤ^d` in a configuration `x` if `x(p + q) = π(q)`
for all `q ∈ F`. -/
def AppearsAt {F : Set (Zd d)} (π : F → α) (p : Zd d) (x : Zd d → α) : Prop :=
  ∀ q : F, x (p + q.1) = π q

/-- Characterization of `AppearsAt π p x`. -/
@[simp, grind =] theorem appearsAt_iff {F : Set (Zd d)} {π : F → α} {p : Zd d} {x : Zd d → α} :
    AppearsAt π p x ↔ ∀ q : F, x (p + q.1) = π q := Iff.rfl

/-- Appearance at `0` means `x` directly extends `π`. -/
theorem appearsAt_zero_iff {F : Set (Zd d)} {π : F → α} {x : Zd d → α} :
    AppearsAt π 0 x ↔ ∀ q : F, x q.1 = π q := by simp [AppearsAt]

variable [TopologicalSpace α]

/-- A configuration `x` is valid with respect to a subshift `X` when `x ∈ X`. -/
def IsValidConfig (X : Subshift α (Zd d)) (x : Zd d → α) : Prop := x ∈ X

/-- Characterization of `IsValidConfig X x`. -/
@[simp, grind =] theorem isValidConfig_iff {X : Subshift α (Zd d)} {x : Zd d → α} :
    IsValidConfig X x ↔ x ∈ X := Iff.rfl

/-- A pattern `π : F → α` is valid in `X` if some valid configuration `x ∈ X` extends `π` at `0`.
-/
def IsValidPattern (X : Subshift α (Zd d)) {F : Set (Zd d)} (π : F → α) : Prop :=
  ∃ x ∈ X, ∀ q : F, x q.1 = π q

/-- Characterization of `IsValidPattern X π`. -/
@[simp, grind =] theorem isValidPattern_iff {X : Subshift α (Zd d)} {F : Set (Zd d)} {π : F → α} :
    IsValidPattern X π ↔ ∃ x ∈ X, ∀ q : F, x q.1 = π q := Iff.rfl

/-- Shift invariance on `ℤ^d` makes pattern validity at `0` equivalent to appearance at any `p`. -/
theorem isValidPattern_iff_exists_appearsAt (X : Subshift α (Zd d)) {F : Set (Zd d)}
    (π : F → α) (p : Zd d) : IsValidPattern X π ↔ ∃ x ∈ X, AppearsAt π p x :=
  ⟨fun ⟨x, hx, hπ⟩ ↦ ⟨shift (-p) x, X.mapsTo (-p) hx, fun q ↦ by simpa [shift_apply] using hπ q⟩,
    fun ⟨x, hx, hπ⟩ ↦ ⟨shift p x, X.mapsTo p hx, fun q ↦ hπ q⟩⟩

/-- Two disjoint regions `F, G ⊆ ℤ^d` are independent in `X` if every valid `F`-pattern and every
valid `G`-pattern admit a common valid configuration extending both. -/
def AreIndependent (X : Subshift α (Zd d)) (F G : Set (Zd d)) : Prop :=
  Disjoint F G ∧ ∀ (π : F → α) (π' : G → α),
    IsValidPattern X π → IsValidPattern X π' →
      ∃ x ∈ X, (∀ p : F, x p.1 = π p) ∧ (∀ q : G, x q.1 = π' q)

/-- Characterization of `AreIndependent X F G` via validity of `disjointUnionPattern π π'`. -/
theorem areIndependent_iff_disjointUnionPattern {X : Subshift α (Zd d)} {F G : Set (Zd d)} :
    AreIndependent X F G ↔ Disjoint F G ∧ ∀ (π : F → α) (π' : G → α),
      IsValidPattern X π → IsValidPattern X π' → IsValidPattern X (disjointUnionPattern π π') := by
  refine and_congr_right fun hFG ↦ forall₂_congr fun π π' ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ⟨fun ⟨x, hx, hF, hG⟩ ↦ ⟨x, hx, fun r ↦ ?_⟩,
      fun ⟨x, hx, hFG'⟩ ↦ ⟨x, hx, fun p ↦ ?_, fun q ↦ ?_⟩⟩
  · rcases r with ⟨r, hr | hr⟩
    · rw [disjointUnionPattern_left π π' ⟨r, hr⟩]; exact hF ⟨r, hr⟩
    · rw [disjointUnionPattern_right hFG π π' ⟨r, hr⟩]; exact hG ⟨r, hr⟩
  · simpa using hFG' ⟨p.1, Or.inl p.2⟩
  · simpa [disjointUnionPattern_right hFG π π' q] using hFG' ⟨q.1, Or.inr q.2⟩

/-- Symmetry of `AreIndependent`. -/
theorem AreIndependent.symm {X : Subshift α (Zd d)} {F G : Set (Zd d)}
    (h : AreIndependent X F G) : AreIndependent X G F :=
  ⟨h.1.symm, fun π π' hπ hπ' ↦ by obtain ⟨x, hx, hG, hF⟩ := h.2 π' π hπ' hπ; exact ⟨x, hx, hF, hG⟩⟩

/-- Subset monotonicity of `AreIndependent`. -/
theorem AreIndependent.mono {X : Subshift α (Zd d)} {F G F' G' : Set (Zd d)}
    (h : AreIndependent X F G) (hF : F' ⊆ F) (hG : G' ⊆ G) : AreIndependent X F' G' := by
  refine ⟨h.1.mono hF hG, fun π π' ⟨x₁, hx₁, hπ₁⟩ ⟨x₂, hx₂, hπ₂⟩ ↦ ?_⟩
  obtain ⟨x, hx, h₁, h₂⟩ := h.2 (fun p ↦ x₁ p.1) (fun q ↦ x₂ q.1)
    ⟨x₁, hx₁, fun _ ↦ rfl⟩ ⟨x₂, hx₂, fun _ ↦ rfl⟩
  exact ⟨x, hx, fun p ↦ (h₁ ⟨p.1, hF p.2⟩).trans (hπ₁ p), fun q ↦ (h₂ ⟨q.1, hG q.2⟩).trans (hπ₂ q)⟩

/-- Simultaneous translation invariance of `AreIndependent`. -/
theorem AreIndependent.shift {X : Subshift α (Zd d)} {F G : Set (Zd d)}
    (h : AreIndependent X F G) (p : Zd d) : AreIndependent X (shiftSet p F) (shiftSet p G) := by
  refine ⟨Set.disjoint_left.mpr fun r hrF hrG ↦ h.1.le_bot
      ⟨mem_shiftSet_iff.mp hrF, mem_shiftSet_iff.mp hrG⟩,
    fun π π' ⟨x₁, hx₁, hπ₁⟩ ⟨x₂, hx₂, hπ₂⟩ ↦ ?_⟩
  obtain ⟨x, hx, hF, hG⟩ := h.2
    (fun q ↦ SymbolicDynamics.FullShift.shift p x₁ q.1)
    (fun q ↦ SymbolicDynamics.FullShift.shift p x₂ q.1)
    ⟨SymbolicDynamics.FullShift.shift p x₁, X.mapsTo p hx₁, fun _ ↦ rfl⟩
    ⟨SymbolicDynamics.FullShift.shift p x₂, X.mapsTo p hx₂, fun _ ↦ rfl⟩
  refine ⟨SymbolicDynamics.FullShift.shift (-p) x, X.mapsTo (-p) hx, fun q ↦ ?_, fun q ↦ ?_⟩
  · have hval := hF ⟨q.1 - p, mem_shiftSet_iff.mp q.2⟩
    simp only [shift_apply] at hval ⊢
    have h₁ : -p + q.1 = q.1 - p := by abel
    have h₂ : p + (q.1 - p) = q.1 := by abel
    rw [h₁, hval, h₂, hπ₁ q]
  · have hval := hG ⟨q.1 - p, mem_shiftSet_iff.mp q.2⟩
    simp only [shift_apply] at hval ⊢
    have h₁ : -p + q.1 = q.1 - p := by abel
    have h₂ : p + (q.1 - p) = q.1 := by abel
    rw [h₁, hval, h₂, hπ₂ q]

/-- Equivalence of `AreIndependent` under translation by `p`. -/
@[simp] theorem areIndependent_shiftSet_iff {X : Subshift α (Zd d)} {F G : Set (Zd d)} {p : Zd d} :
    AreIndependent X (shiftSet p F) (shiftSet p G) ↔ AreIndependent X F G :=
  ⟨fun h ↦ by simpa [← shiftSet_add] using h.shift (-p), fun h ↦ h.shift p⟩

end PatternsAndShifts

/-- The `H`-periodic subshift `{x ∈ α^{ℤ^d} | ∀ p ∈ ℤ^d, ∀ h ∈ H, x(p + h) = x(p)}`. -/
def periodicSubshift {d : ℕ} (α : Type*) [TopologicalSpace α] [T2Space α]
    (H : AddSubgroup (Zd d)) : Subshift α (Zd d) where
  carrier := {x : Zd d → α | ∀ (p : Zd d), ∀ h ∈ H, x (p + h) = x p}
  isClosed := by
    have heq : {x : Zd d → α | ∀ (p : Zd d), ∀ h ∈ H, x (p + h) = x p} =
        ⋂ (p : Zd d) (h : Zd d) (_ : h ∈ H), {x : Zd d → α | x (p + h) = x p} := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iInter]
    exact heq ▸ isClosed_iInter fun p ↦ isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply (p + h)) (continuous_apply p)
  mapsTo := by
    intro g x hx p h hh
    simp only [shift_apply, ← add_assoc g p h]
    exact hx (g + p) h hh

/-- Membership characterization for `periodicSubshift α H`. -/
@[simp, grind =] theorem mem_periodicSubshift_iff {d : ℕ} {α : Type*} [TopologicalSpace α]
    [T2Space α] {H : AddSubgroup (Zd d)} {x : Zd d → α} :
    x ∈ periodicSubshift α H ↔ ∀ (p : Zd d), ∀ h ∈ H, x (p + h) = x p := Iff.rfl

/-- Over the trivial subgroup `⊥`, `periodicSubshift α ⊥` equals `fullShift α (Zd d)`. -/
@[simp] theorem periodicSubshift_bot {d : ℕ} (α : Type*) [TopologicalSpace α] [T2Space α] :
    periodicSubshift α (⊥ : AddSubgroup (Zd d)) = fullShift α (Zd d) := by
  ext x
  exact ⟨fun _ ↦ by rw [← SetLike.mem_coe, Subshift.coe_fullShift]; trivial,
    fun _ p h hh ↦ by rw [AddSubgroup.mem_bot.mp hh, add_zero]⟩

/-- Product subshift `X × Y ⊆ (α₁ × α₂)^{ℤ^d}` of two `ℤ^d`-subshifts `X` and `Y`. -/
def prodSubshift {d : ℕ} {α₁ α₂ : Type*} [TopologicalSpace α₁] [TopologicalSpace α₂]
    (X : Subshift α₁ (Zd d)) (Y : Subshift α₂ (Zd d)) : Subshift (α₁ × α₂) (Zd d) where
  carrier := {z : Zd d → α₁ × α₂ | (fun p ↦ (z p).1) ∈ X ∧ (fun p ↦ (z p).2) ∈ Y}
  isClosed :=
    (X.isClosed.preimage (by fun_prop)).inter (Y.isClosed.preimage (by fun_prop))
  mapsTo := by intro g z ⟨hz₁, hz₂⟩; exact ⟨X.mapsTo g hz₁, Y.mapsTo g hz₂⟩

/-- Membership characterization for `prodSubshift X Y`. -/
@[simp, grind =] theorem mem_prodSubshift_iff {d : ℕ} {α₁ α₂ : Type*}
    [TopologicalSpace α₁] [TopologicalSpace α₂]
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)} {z : Zd d → α₁ × α₂} :
    z ∈ prodSubshift X Y ↔ (fun p ↦ (z p).1) ∈ X ∧ (fun p ↦ (z p).2) ∈ Y := Iff.rfl

/-- Canonical shift-commuting homeomorphism between `prodSubshift X Y` and `X × Y`. -/
def prodSubshiftHomeomorph {d : ℕ} {α₁ α₂ : Type*} [TopologicalSpace α₁] [TopologicalSpace α₂]
    (X : Subshift α₁ (Zd d)) (Y : Subshift α₂ (Zd d)) : prodSubshift X Y ≃ₜ X × Y where
  toFun z := (⟨fun p ↦ (z.1 p).1, z.2.1⟩, ⟨fun p ↦ (z.1 p).2, z.2.2⟩)
  invFun xy := ⟨fun p ↦ (xy.1.1 p, xy.2.1 p), xy.1.2, xy.2.2⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ Prod.eta _
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk
        (continuous_pi fun p ↦
          continuous_fst.comp ((continuous_apply p).comp continuous_subtype_val)) _
    · exact Continuous.subtype_mk
        (continuous_pi fun p ↦
          continuous_snd.comp ((continuous_apply p).comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun p ↦ Continuous.prodMk ?_ ?_) _
    · exact (continuous_apply p).comp (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_apply p).comp (continuous_subtype_val.comp continuous_snd)

/-- Equivariance of `prodSubshiftHomeomorph` with respect to the coordinatewise shift action. -/
@[simp] theorem prodSubshiftHomeomorph_restrictShift {d : ℕ} {α₁ α₂ : Type*}
    [TopologicalSpace α₁] [TopologicalSpace α₂]
    (X : Subshift α₁ (Zd d)) (Y : Subshift α₂ (Zd d)) (p : Zd d) (z : prodSubshift X Y) :
    prodSubshiftHomeomorph X Y ((prodSubshift X Y).restrictShift p z) =
      (X.restrictShift p (prodSubshiftHomeomorph X Y z).1,
        Y.restrictShift p (prodSubshiftHomeomorph X Y z).2) := by
  ext <;> rfl

/-- A Wang tile over a color set `C`, assigning a color in `C` to each of the four edges of the
unit square (`left`, `top`, `right`, `bottom`). -/
@[ext]
structure WangTile (C : Type*) where
  /-- Color on the left (west) edge. -/
  left : C
  /-- Color on the top (north) edge. -/
  top : C
  /-- Color on the right (east) edge. -/
  right : C
  /-- Color on the bottom (south) edge. -/
  bottom : C
  deriving DecidableEq

/-- Default Wang tile when `C` is inhabited. -/
instance instInhabitedWangTile {C : Type*} [Inhabited C] : Inhabited (WangTile C) :=
  ⟨⟨default, default, default, default⟩⟩

/-- Discrete topology on `WangTile C`. -/
instance instTopologicalSpaceWangTile (C : Type*) : TopologicalSpace (WangTile C) := ⊥

/-- Witness that `WangTile C` carries the discrete topology. -/
instance instDiscreteTopologyWangTile (C : Type*) : DiscreteTopology (WangTile C) := ⟨rfl⟩

/-- Equivalence between `WangTile C` and `(C × C) × (C × C)`. -/
def wangTileEquivTuple (C : Type*) : WangTile C ≃ (C × C) × (C × C) where
  toFun t := ((t.left, t.top), (t.right, t.bottom))
  invFun q := ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩
  left_inv t := by cases t; rfl
  right_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Finite-type instance on `WangTile C` over a finite color set `C`. -/
instance instFintypeWangTile {C : Type*} [Fintype C] : Fintype (WangTile C) :=
  Fintype.ofEquiv ((C × C) × (C × C)) (wangTileEquivTuple C).symm

/-- Cardinality of `WangTile C` is `|C|^4`. -/
@[simp] theorem card_wangTile {C : Type*} [Fintype C] :
    Fintype.card (WangTile C) = Fintype.card C ^ 4 := by
  simp only [Fintype.card_congr (wangTileEquivTuple C), Fintype.card_prod]; ring

/-- A grid configuration `x : Zd 2 → WangTile C` is a valid Wang tiling for tileset `T` if every
cell uses a tile from `T` and horizontally and vertically adjacent cells have matching edge colors.
-/
def IsValidWangConfig {C : Type*} (T : Set (WangTile C)) (x : Zd 2 → WangTile C) : Prop :=
  (∀ p : Zd 2, x p ∈ T) ∧
    (∀ p : Zd 2, (x p).right = (x (p + vec2 1 0)).left) ∧
    (∀ p : Zd 2, (x p).top = (x (p + vec2 0 1)).bottom)

/-- Characterization of `IsValidWangConfig T x`. -/
@[simp, grind =] theorem isValidWangConfig_iff {C : Type*} {T : Set (WangTile C)}
    {x : Zd 2 → WangTile C} :
    IsValidWangConfig T x ↔ (∀ p : Zd 2, x p ∈ T) ∧
      (∀ p : Zd 2, (x p).right = (x (p + vec2 1 0)).left) ∧
      (∀ p : Zd 2, (x p).top = (x (p + vec2 0 1)).bottom) := Iff.rfl

/-- Enlarging the Wang tileset preserves valid Wang configurations. -/
theorem IsValidWangConfig.mono {C : Type*} {T₁ T₂ : Set (WangTile C)} (h : T₁ ⊆ T₂)
    {x : Zd 2 → WangTile C} (hx : IsValidWangConfig T₁ x) : IsValidWangConfig T₂ x :=
  ⟨fun p ↦ h (hx.1 p), hx.2⟩

/-- The `ℤ^2`-subshift `X_T ⊆ (WangTile C)^{ℤ^2}` of valid Wang tilings over tileset `T`. -/
def wangSubshift {C : Type*} (T : Set (WangTile C)) : Subshift (WangTile C) (Zd 2) where
  carrier := {x | IsValidWangConfig T x}
  isClosed := by
    have heq : {x : Zd 2 → WangTile C | IsValidWangConfig T x} =
        (⋂ p : Zd 2, (fun x : Zd 2 → WangTile C ↦ x p) ⁻¹' T) ∩
        ((⋂ p : Zd 2, {x : Zd 2 → WangTile C | (x p).right = (x (p + vec2 1 0)).left}) ∩
          (⋂ p : Zd 2, {x : Zd 2 → WangTile C | (x p).top = (x (p + vec2 0 1)).bottom})) := by
      ext x; simp [IsValidWangConfig]
    rw [heq]
    refine (isClosed_iInter fun p ↦ (isClosed_discrete T).preimage (continuous_apply p)).inter
      ((isClosed_iInter fun p ↦ ?_).inter (isClosed_iInter fun p ↦ ?_))
    · let rmap : WangTile C → WangTile C := fun t ↦ ⟨t.right, t.right, t.right, t.right⟩
      let lmap : WangTile C → WangTile C := fun t ↦ ⟨t.left, t.left, t.left, t.left⟩
      have heq' : {x : Zd 2 → WangTile C | (x p).right = (x (p + vec2 1 0)).left} =
          {x : Zd 2 → WangTile C | rmap (x p) = lmap (x (p + vec2 1 0))} := by
        ext x; simp [rmap, lmap, WangTile.ext_iff]
      exact heq' ▸ isClosed_eq
        ((continuous_of_discreteTopology (f := rmap)).comp (continuous_apply p))
        ((continuous_of_discreteTopology (f := lmap)).comp (continuous_apply (p + vec2 1 0)))
    · let tmap : WangTile C → WangTile C := fun t ↦ ⟨t.top, t.top, t.top, t.top⟩
      let bmap : WangTile C → WangTile C := fun t ↦ ⟨t.bottom, t.bottom, t.bottom, t.bottom⟩
      have heq' : {x : Zd 2 → WangTile C | (x p).top = (x (p + vec2 0 1)).bottom} =
          {x : Zd 2 → WangTile C | tmap (x p) = bmap (x (p + vec2 0 1))} := by
        ext x; simp [tmap, bmap, WangTile.ext_iff]
      exact heq' ▸ isClosed_eq
        ((continuous_of_discreteTopology (f := tmap)).comp (continuous_apply p))
        ((continuous_of_discreteTopology (f := bmap)).comp (continuous_apply (p + vec2 0 1)))
  mapsTo := by
    intro g x ⟨hT, hH, hV⟩
    exact ⟨fun p ↦ hT (g + p), fun p ↦ by simpa [shift_apply, add_assoc] using hH (g + p),
      fun p ↦ by simpa [shift_apply, add_assoc] using hV (g + p)⟩

/-- Membership characterization for `wangSubshift T`. -/
@[simp, grind =] theorem mem_wangSubshift_iff {C : Type*} {T : Set (WangTile C)}
    {x : Zd 2 → WangTile C} : x ∈ wangSubshift T ↔ IsValidWangConfig T x := Iff.rfl

/-- Monotonicity of `wangSubshift` with respect to tileset inclusion. -/
theorem wangSubshift_mono {C : Type*} {T₁ T₂ : Set (WangTile C)} (h : T₁ ⊆ T₂) :
    (wangSubshift T₁ : Set (Zd 2 → WangTile C)) ⊆ (wangSubshift T₂ : Set (Zd 2 → WangTile C)) :=
  fun _ hx ↦ hx.mono h

/-- Over a finite inhabited color set `C`, `wangSubshift T` is a subshift of finite type with
window `{(0, 0), (1, 0), (0, 1)}`. -/
theorem wangSubshift_isOfFiniteType {C : Type*} [Finite C] [Inhabited C]
    (T : Set (WangTile C)) : (wangSubshift T).IsOfFiniteType := by
  have _ : Fintype C := Fintype.ofFinite C
  let W : Finset (Zd 2) := {0, vec2 1 0, vec2 0 1}
  let localOK : (Zd 2 → WangTile C) → Prop := fun cfg ↦
    cfg 0 ∈ T ∧ (cfg 0).right = (cfg (vec2 1 0)).left ∧ (cfg 0).top = (cfg (vec2 0 1)).bottom
  let F : Set (Pattern (WangTile C) (Zd 2)) := {q | q.support = W ∧ ¬ localOK q.config}
  refine Subshift.HasWindow.isOfFiniteType (W := W) ⟨F, fun q hq ↦ hq.1.le, ?_⟩
  ext x
  simp only [mem_wangSubshift_iff, IsValidWangConfig, Subshift.mem_ofForbidden_iff, F,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hT, hH, hV⟩ q ⟨hsup, hnot⟩ p hoc ↦ hnot ?_, fun h ↦ ?_⟩
  · rw [Pattern.occursInAt_iff, hsup] at hoc
    have h0 : x p = q.config 0 := by simpa using hoc 0 (by simp [W])
    have h10 : x (p + vec2 1 0) = q.config (vec2 1 0) := hoc (vec2 1 0) (by simp [W])
    have h01 : x (p + vec2 0 1) = q.config (vec2 0 1) := hoc (vec2 0 1) (by simp [W])
    exact ⟨h0 ▸ hT p, by rw [← h0, ← h10, hH p], by rw [← h0, ← h01, hV p]⟩
  · have hloc : ∀ p : Zd 2, localOK (Pattern.fromConfig (shift p x) W).config := fun p ↦ by
      by_contra hnot
      exact h (Pattern.fromConfig (shift p x) W) ⟨Pattern.fromConfig_support _ _, hnot⟩ p
        (Pattern.fromConfig_shift_eq_iff_occursInAt.mp rfl)
    have h0W : (0 : Zd 2) ∈ W := by simp [W]
    have h10W : vec2 1 0 ∈ W := by simp [W]
    have h01W : vec2 0 1 ∈ W := by simp [W]
    refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
    · have hp := (hloc p).1
      rwa [Pattern.fromConfig_config_of_mem _ _ h0W, shift_apply, add_zero] at hp
    · have hp := (hloc p).2.1
      rwa [Pattern.fromConfig_config_of_mem _ _ h0W, Pattern.fromConfig_config_of_mem _ _ h10W,
        shift_apply, shift_apply, add_zero] at hp
    · have hp := (hloc p).2.2
      rwa [Pattern.fromConfig_config_of_mem _ _ h0W, Pattern.fromConfig_config_of_mem _ _ h01W,
        shift_apply, shift_apply, add_zero] at hp

/-- Typed Wang subshift `X_T ⊆ T^{ℤ^2}` whose alphabet is the subtype `T : Set (WangTile C)`. -/
def wangSubshiftTyped {C : Type*} (T : Set (WangTile C)) : Subshift T (Zd 2) where
  carrier := {y : Zd 2 → T |
    (∀ p : Zd 2, (y p).1.right = (y (p + vec2 1 0)).1.left) ∧
      (∀ p : Zd 2, (y p).1.top = (y (p + vec2 0 1)).1.bottom)}
  isClosed := by
    have heq : {y : Zd 2 → T |
        (∀ p : Zd 2, (y p).1.right = (y (p + vec2 1 0)).1.left) ∧
          (∀ p : Zd 2, (y p).1.top = (y (p + vec2 0 1)).1.bottom)} =
        (fun (y : Zd 2 → T) (p : Zd 2) ↦ (y p).1) ⁻¹' (wangSubshift T : Set _) := by
      ext y; simp [IsValidWangConfig, Subtype.prop]
    exact heq ▸ (wangSubshift T).isClosed.preimage (by fun_prop)
  mapsTo := by
    intro g y ⟨hH, hV⟩
    exact ⟨fun p ↦ by simpa [shift_apply, add_assoc] using hH (g + p),
      fun p ↦ by simpa [shift_apply, add_assoc] using hV (g + p)⟩

/-- Membership characterization for `wangSubshiftTyped T`. -/
@[simp, grind =] theorem mem_wangSubshiftTyped_iff {C : Type*} {T : Set (WangTile C)}
    {y : Zd 2 → T} :
    y ∈ wangSubshiftTyped T ↔
      (∀ p : Zd 2, (y p).1.right = (y (p + vec2 1 0)).1.left) ∧
        (∀ p : Zd 2, (y p).1.top = (y (p + vec2 0 1)).1.bottom) := Iff.rfl

/-- Canonical topological conjugacy between `wangSubshiftTyped T` and `wangSubshift T`. -/
def wangSubshiftTypedEquiv {C : Type*} (T : Set (WangTile C)) :
    SubshiftEquiv (wangSubshiftTyped T) (wangSubshift T) :=
  SubshiftEquiv.ofEquiv
    { toFun := fun y ↦ ⟨fun p ↦ (y.1 p).1, fun p ↦ (y.1 p).2, y.2.1, y.2.2⟩
      invFun := fun x ↦ ⟨fun p ↦ ⟨x.1 p, x.2.1 p⟩, x.2.2⟩
      left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
    ((continuous_pi fun p ↦
      continuous_subtype_val.comp ((continuous_apply p).comp continuous_subtype_val)).subtype_mk _)
    ((continuous_pi fun p ↦
      ((continuous_apply p).comp continuous_subtype_val).subtype_mk _).subtype_mk _)
    (fun _ _ ↦ Subtype.ext rfl)

end Papers.arxiv_2411_08939
