module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Programs, Linear Constraints, Node States, and Activities

This module formalizes the core algebraic and extended-real domain carriers of Section 2 and
Section 2.1 of `arXiv:2410.15110v2`:

- Extended-real coordinate boxes `boundBox ℓ u`, mixed-integer programs (`MixedIntegerProgram`),
  mixed-binary programs (`IsMixedBinaryProgram`), and pure binary programs (`IsPureBinaryProgram`)
  over `BoxProjection.extendedScalarInterval` and `mixedIntPoints`.
- Single linear constraints `LinearConstraint n` (`∑ j, a j * x j ≥ rhs`), scaling, addition, and
  variable-eliminating positive linear combinations `resolve C₁ C₂ r`.
- Lexicographically ordered branch-and-bound state indices `StateIndex := ℕ ×ₗ ℕ`, node states
  `NodeState n`, domain tightening `NodeState.Tightens`, single-variable bound steps
  `NodeState.IsSingleBoundStep`, maximal/minimal activities `maxAct`, `minAct`, `resMaxAct` in
  `EReal`, and local infeasibility/feasibility predicates `IsInfeasible` and `IsFeasible`.

## Main declarations

- `Papers.«arxiv-2410.15110».boundBox`, `Papers.«arxiv-2410.15110».MixedIntegerProgram`,
  `Papers.«arxiv-2410.15110».LinearConstraint`, `Papers.«arxiv-2410.15110».resolve`.
- `Papers.«arxiv-2410.15110».StateIndex`, `Papers.«arxiv-2410.15110».NodeState`,
  `Papers.«arxiv-2410.15110».termMaxAct`, `Papers.«arxiv-2410.15110».termMinAct`,
  `Papers.«arxiv-2410.15110».maxAct`, `Papers.«arxiv-2410.15110».minAct`,
  `Papers.«arxiv-2410.15110».resMaxAct`, `Papers.«arxiv-2410.15110».IsInfeasible`,
  `Papers.«arxiv-2410.15110».IsFeasible`.

## Source correspondence

Compiled source in `chapters/preliminaries.tex`
(`arXiv:2410.15110v2`):

- `\label{sec:preliminaries}`, `\label{eq:mip}` (lines 13–39): `boundBox`, `MixedIntegerProgram`,
  `MixedIntegerProgram.IsFeasible`, `MixedIntegerProgram.IsMixedBinaryProgram`,
  `MixedIntegerProgram.IsPureBinaryProgram`, `LinearConstraint`, `LinearConstraint.Satisfies`,
  `LinearConstraint.halfspace`, `resolve`.
- `\label{sec:notation}` (lines 48–137): `StateIndex`, `lexLe_iff`, `NodeState`,
  `NodeState.localBox`, `NodeState.Tightens`, `NodeState.IsSingleBoundStep`, `maxAct`, `minAct`,
  `resMaxAct`, `IsInfeasible`, `IsFeasible`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

/-! ### Extended-real box domains and mixed-integer programs -/

/-- The coordinate box `{x : n → ℝ | ∀ j, ℓ j ≤ x j ≤ u j}` defined by extended-real bound vectors
`ℓ u : n → EReal`. -/
def boundBox {n : Type*} (ℓ u : n → EReal) : Set (n → ℝ) :=
  {x | ∀ j, x j ∈ extendedScalarInterval (ℓ j) (u j)}

lemma boundBox_def {n : Type*} (ℓ u : n → EReal) :
    boundBox ℓ u = {x | ∀ j, x j ∈ extendedScalarInterval (ℓ j) (u j)} := by
  rfl

@[simp]
lemma mem_boundBox_iff {n : Type*} {ℓ u : n → EReal} {x : n → ℝ} :
    x ∈ boundBox ℓ u ↔ ∀ j, ℓ j ≤ (x j : EReal) ∧ (x j : EReal) ≤ u j := by
  simp [boundBox]

/-- If `ℓ₁ ≤ ℓ₂` and `u₂ ≤ u₁` coordinatewise, then `boundBox ℓ₂ u₂ ⊆ boundBox ℓ₁ u₁`. -/
theorem boundBox_anti {n : Type*} {ℓ₁ u₁ ℓ₂ u₂ : n → EReal}
    (hℓ : ∀ j, ℓ₁ j ≤ ℓ₂ j) (hu : ∀ j, u₂ j ≤ u₁ j) :
    boundBox ℓ₂ u₂ ⊆ boundBox ℓ₁ u₁ := by
  intro x hx
  rw [mem_boundBox_iff] at hx ⊢
  intro j
  exact ⟨le_trans (hℓ j) (hx j).1, le_trans (hx j).2 (hu j)⟩

/-- `boundBox ℓ u` is nonempty if and only if `IsExtendedBox ℓ u` holds. -/
theorem boundBox_nonempty_iff {n : Type*} {ℓ u : n → EReal} :
    (boundBox ℓ u).Nonempty ↔ IsExtendedBox ℓ u := by
  rw [isExtendedBox_iff]
  constructor
  · rintro ⟨x, hx⟩ j
    exact nonempty_extendedScalarInterval_iff.mp ⟨x j, hx j⟩
  · intro h
    have hne : ∀ j, (extendedScalarInterval (ℓ j) (u j)).Nonempty := fun j ↦
      nonempty_extendedScalarInterval_iff.mpr (h j)
    exact ⟨fun j ↦ (hne j).some, fun j ↦ (hne j).some_mem⟩

/-- A mixed-integer linear program `min {c ⬝ᵥ x | A *ᵥ x ≥ b, ℓ ≤ x ≤ u, ∀ j ∈ I, x_j ∈ ℤ}` over
constraint indices `m` and variable indices `n`. -/
@[ext]
structure MixedIntegerProgram (m n : Type*) where
  /-- Objective vector `c : n → ℝ`. -/
  c : n → ℝ
  /-- Constraint matrix `A : Matrix m n ℝ`. -/
  A : Matrix m n ℝ
  /-- Right-hand side vector `b : m → ℝ`. -/
  b : m → ℝ
  /-- Global lower bounds `ℓ : n → EReal`. -/
  ℓ : n → EReal
  /-- Global upper bounds `u : n → EReal`. -/
  u : n → EReal
  /-- Subset `I ⊆ n` of integer-constrained variable indices. -/
  I : Set n

/-- Feasibility of `x : n → ℝ` for a `MixedIntegerProgram`: `b ≤ A *ᵥ x`, `x ∈ boundBox ℓ u`, and
`x ∈ mixedIntPoints I`. -/
def MixedIntegerProgram.IsFeasible {m n : Type*} [Fintype n]
    (P : MixedIntegerProgram m n) (x : n → ℝ) : Prop :=
  (∀ i, P.b i ≤ (P.A *ᵥ x) i) ∧ x ∈ boundBox P.ℓ P.u ∧ x ∈ mixedIntPoints P.I

@[simp]
lemma MixedIntegerProgram.isFeasible_iff {m n : Type*} [Fintype n]
    {P : MixedIntegerProgram m n} {x : n → ℝ} :
    P.IsFeasible x ↔
      (∀ i, P.b i ≤ (P.A *ᵥ x) i) ∧ x ∈ boundBox P.ℓ P.u ∧ x ∈ mixedIntPoints P.I := by
  rfl

/-- A mixed-integer program is a *mixed binary program* (MBP) if `ℓ j = 0` and `u j = 1` for every
`j ∈ I`. -/
def MixedIntegerProgram.IsMixedBinaryProgram {m n : Type*}
    (P : MixedIntegerProgram m n) : Prop :=
  ∀ j ∈ P.I, P.ℓ j = 0 ∧ P.u j = 1

@[simp]
lemma MixedIntegerProgram.isMixedBinaryProgram_iff {m n : Type*}
    {P : MixedIntegerProgram m n} :
    P.IsMixedBinaryProgram ↔ ∀ j ∈ P.I, P.ℓ j = 0 ∧ P.u j = 1 := by
  rfl

/-- A mixed-integer program is a *pure binary program* (BP) if it is a mixed binary program with
`I = Set.univ`. -/
def MixedIntegerProgram.IsPureBinaryProgram {m n : Type*}
    (P : MixedIntegerProgram m n) : Prop :=
  P.IsMixedBinaryProgram ∧ P.I = Set.univ

@[simp]
lemma MixedIntegerProgram.isPureBinaryProgram_iff {m n : Type*}
    {P : MixedIntegerProgram m n} :
    P.IsPureBinaryProgram ↔ P.IsMixedBinaryProgram ∧ P.I = Set.univ := by
  rfl

/-- Every feasible point of a mixed binary program takes binary values (`0` or `1`) on `I`. -/
theorem MixedIntegerProgram.isBinary_of_isMixedBinaryProgram {m n : Type*} [Fintype n]
    {P : MixedIntegerProgram m n} (hMBP : P.IsMixedBinaryProgram) {x : n → ℝ}
    (hx : P.IsFeasible x) {j : n} (hj : j ∈ P.I) :
    IsBinary (x j) := by
  rcases hx with ⟨_, hbox, hint⟩
  have hb := (mem_boundBox_iff.mp hbox) j
  rcases hMBP j hj with ⟨hℓ0, hu1⟩
  rw [hℓ0, hu1] at hb
  have h0 : (0 : ℝ) ≤ x j := by exact_mod_cast hb.1
  have h1 : x j ≤ (1 : ℝ) := by exact_mod_cast hb.2
  rcases mem_mixedIntPoints_iff.mp hint j hj with ⟨z, hz⟩
  rw [← hz] at h0 h1 ⊢
  rw [isBinary_iff]
  have hz0 : 0 ≤ z := by
    have h0' : ((0 : ℤ) : ℝ) ≤ (z : ℝ) := by simpa using h0
    exact Int.cast_le.mp h0'
  have hz1 : z ≤ 1 := by
    have h1' : (z : ℝ) ≤ ((1 : ℤ) : ℝ) := by simpa using h1
    exact Int.cast_le.mp h1'
  rcases eq_or_lt_of_le hz0 with rfl | hpos
  · left; simp
  · right
    have hzeq : z = 1 := le_antisymm hz1 (Int.add_one_le_iff.mpr hpos)
    simp [hzeq]

/-! ### Single linear constraints and positive variable-eliminating combinations -/

/-- A single linear inequality `∑ j, a j * x j ≥ rhs` over coordinate space `n → ℝ`. -/
@[ext]
structure LinearConstraint (n : Type*) where
  /-- Variable coefficient vector `a : n → ℝ`. -/
  a : n → ℝ
  /-- Right-hand side `rhs : ℝ`. -/
  rhs : ℝ

/-- Satisfaction of a `LinearConstraint` at `x : n → ℝ`: `C.rhs ≤ C.a ⬝ᵥ x`. -/
def LinearConstraint.Satisfies {n : Type*} [Fintype n]
    (C : LinearConstraint n) (x : n → ℝ) : Prop :=
  C.rhs ≤ C.a ⬝ᵥ x

@[simp]
lemma LinearConstraint.satisfies_iff {n : Type*} [Fintype n]
    {C : LinearConstraint n} {x : n → ℝ} :
    C.Satisfies x ↔ C.rhs ≤ C.a ⬝ᵥ x := by
  rfl

/-- The closed half-space `{x : n → ℝ | C.Satisfies x}` defined by `C`. -/
def LinearConstraint.halfspace {n : Type*} [Fintype n]
    (C : LinearConstraint n) : Set (n → ℝ) :=
  {x | C.Satisfies x}

@[simp]
lemma LinearConstraint.mem_halfspace_iff {n : Type*} [Fintype n]
    {C : LinearConstraint n} {x : n → ℝ} :
    x ∈ C.halfspace ↔ C.Satisfies x := by
  rfl

/-- Nonnegative scalar multiple `μ • C` of a linear constraint. -/
def LinearConstraint.scale {n : Type*} (μ : ℝ) (C : LinearConstraint n) : LinearConstraint n where
  a := fun j ↦ μ * C.a j
  rhs := μ * C.rhs

@[simp] lemma LinearConstraint.scale_a {n : Type*} (μ : ℝ) (C : LinearConstraint n) (j : n) :
    (C.scale μ).a j = μ * C.a j := by rfl

@[simp] lemma LinearConstraint.scale_rhs {n : Type*} (μ : ℝ) (C : LinearConstraint n) :
    (C.scale μ).rhs = μ * C.rhs := by rfl

/-- Componentwise sum `C₁ + C₂` of two linear constraints. -/
def LinearConstraint.add {n : Type*} (C₁ C₂ : LinearConstraint n) : LinearConstraint n where
  a := fun j ↦ C₁.a j + C₂.a j
  rhs := C₁.rhs + C₂.rhs

@[simp] lemma LinearConstraint.add_a {n : Type*} (C₁ C₂ : LinearConstraint n) (j : n) :
    (C₁.add C₂).a j = C₁.a j + C₂.a j := by rfl

@[simp] lemma LinearConstraint.add_rhs {n : Type*} (C₁ C₂ : LinearConstraint n) :
    (C₁.add C₂).rhs = C₁.rhs + C₂.rhs := by rfl

/-- Positive linear combination `|C₂.a r| • C₁ + |C₁.a r| • C₂` eliminating variable `r` when
`C₁.a r` and `C₂.a r` have opposite signs. -/
def resolve {n : Type*} (C₁ C₂ : LinearConstraint n) (r : n) : LinearConstraint n :=
  (C₁.scale |C₂.a r|).add (C₂.scale |C₁.a r|)

@[simp]
lemma resolve_a {n : Type*} (C₁ C₂ : LinearConstraint n) (r j : n) :
    (resolve C₁ C₂ r).a j = |C₂.a r| * C₁.a j + |C₁.a r| * C₂.a j := by rfl

@[simp]
lemma resolve_rhs {n : Type*} (C₁ C₂ : LinearConstraint n) (r : n) :
    (resolve C₁ C₂ r).rhs = |C₂.a r| * C₁.rhs + |C₁.a r| * C₂.rhs := by rfl

/-- When `C₁.a r * C₂.a r ≤ 0` (opposite signs or zero), `resolve C₁ C₂ r` has zero coefficient on
`r`. -/
theorem resolve_a_self_of_mul_nonpos {n : Type*} {C₁ C₂ : LinearConstraint n} {r : n}
    (hopp : C₁.a r * C₂.a r ≤ 0) :
    (resolve C₁ C₂ r).a r = 0 := by
  rcases lt_trichotomy (C₁.a r) 0 with h1 | h1 | h1
  · have h2 : 0 ≤ C₂.a r := nonneg_of_mul_nonpos_right hopp h1
    simp [resolve, abs_of_neg h1, abs_of_nonneg h2]
    ring
  · simp [resolve, h1]
  · have h2 : C₂.a r ≤ 0 := nonpos_of_mul_nonpos_right hopp h1
    simp [resolve, abs_of_pos h1, abs_of_nonpos h2]
    ring

/-- Soundness of `resolve`: every `x` satisfying both `C₁` and `C₂` satisfies `resolve C₁ C₂ r`. -/
theorem resolve_satisfies {n : Type*} [Fintype n] {C₁ C₂ : LinearConstraint n} (r : n)
    {x : n → ℝ} (h₁ : C₁.Satisfies x) (h₂ : C₂.Satisfies x) :
    (resolve C₁ C₂ r).Satisfies x := by
  rw [LinearConstraint.satisfies_iff] at h₁ h₂ ⊢
  have hlin : (resolve C₁ C₂ r).a ⬝ᵥ x = |C₂.a r| * (C₁.a ⬝ᵥ x) + |C₁.a r| * (C₂.a ⬝ᵥ x) := by
    simp only [dotProduct, resolve_a, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [hlin, resolve_rhs]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

/-! ### Lexicographic state indices, node states, and activities -/

/-- Lexicographically ordered `(decisionLevel, boundChangeIdx)` state index `ℕ ×ₗ ℕ`. -/
abbrev StateIndex : Type := ℕ ×ₗ ℕ

/-- Characterization of the lexicographic state order `(p, q) ≼ (p', q')`. -/
theorem lexLe_iff (p q p' q' : ℕ) :
    toLex (p, q) ≤ toLex (p', q') ↔ p < p' ∨ (p = p' ∧ q ≤ q') := by
  simp [Prod.Lex.le_iff]

/-- A branch-and-bound node state recording local variable bounds `ℓ, u : n → EReal`, together with
optional bound-change variable index `varidx` and propagating `reason` constraint. -/
@[ext]
structure NodeState (n : Type*) where
  /-- Local lower bounds `ℓ^ρ : n → EReal`. -/
  ℓ : n → EReal
  /-- Local upper bounds `u^ρ : n → EReal`. -/
  u : n → EReal
  /-- Variable index of the bound change that created this state (`none` at root). -/
  varidx : Option n := none
  /-- Reason constraint that propagated the bound change (`none` for branching decisions). -/
  reason : Option (LinearConstraint n) := none

/-- Node state constructed directly from bound vectors `(ℓ, u)` with empty metadata. -/
def NodeState.ofBounds {n : Type*} (ℓ u : n → EReal) : NodeState n :=
  { ℓ := ℓ, u := u }

@[simp] lemma NodeState.ofBounds_ℓ {n : Type*} (ℓ u : n → EReal) :
    (NodeState.ofBounds ℓ u).ℓ = ℓ := by rfl

@[simp] lemma NodeState.ofBounds_u {n : Type*} (ℓ u : n → EReal) :
    (NodeState.ofBounds ℓ u).u = u := by rfl

/-- Local domain box `boundBox ρ.ℓ ρ.u` of a `NodeState`. -/
def NodeState.localBox {n : Type*} (ρ : NodeState n) : Set (n → ℝ) :=
  boundBox ρ.ℓ ρ.u

lemma NodeState.localBox_def {n : Type*} (ρ : NodeState n) :
    ρ.localBox = boundBox ρ.ℓ ρ.u := by rfl

@[simp]
lemma NodeState.mem_localBox_iff {n : Type*} {ρ : NodeState n} {x : n → ℝ} :
    x ∈ ρ.localBox ↔ ∀ j, ρ.ℓ j ≤ (x j : EReal) ∧ (x j : EReal) ≤ ρ.u j := by
  simp [NodeState.localBox]

/-- Domain-tightening relation `ρ₂` refines `ρ₁`: `ρ₁.ℓ ≤ ρ₂.ℓ` and `ρ₂.u ≤ ρ₁.u`. -/
def NodeState.Tightens {n : Type*} (ρ₁ ρ₂ : NodeState n) : Prop :=
  (∀ j, ρ₁.ℓ j ≤ ρ₂.ℓ j) ∧ ∀ j, ρ₂.u j ≤ ρ₁.u j

@[simp]
lemma NodeState.tightens_iff {n : Type*} {ρ₁ ρ₂ : NodeState n} :
    ρ₁.Tightens ρ₂ ↔ (∀ j, ρ₁.ℓ j ≤ ρ₂.ℓ j) ∧ ∀ j, ρ₂.u j ≤ ρ₁.u j := by
  rfl

/-- If `ρ₁.Tightens ρ₂`, then `ρ₂.localBox ⊆ ρ₁.localBox`. -/
theorem NodeState.localBox_anti {n : Type*} {ρ₁ ρ₂ : NodeState n} (h : ρ₁.Tightens ρ₂) :
    ρ₂.localBox ⊆ ρ₁.localBox :=
  boundBox_anti h.1 h.2

/-- A single-variable bound-change transition from `ρ₁` to `ρ₂` on coordinate `r`: all coordinates
`j ≠ r` keep identical bounds, and either `ρ₁.ℓ r < ρ₂.ℓ r ∧ ρ₂.u r = ρ₁.u r` or
`ρ₂.u r < ρ₁.u r ∧ ρ₂.ℓ r = ρ₁.ℓ r`. -/
def NodeState.IsSingleBoundStep {n : Type*} (ρ₁ ρ₂ : NodeState n) (r : n) : Prop :=
  (∀ j ≠ r, ρ₂.ℓ j = ρ₁.ℓ j ∧ ρ₂.u j = ρ₁.u j) ∧
  ((ρ₁.ℓ r < ρ₂.ℓ r ∧ ρ₂.u r = ρ₁.u r) ∨ (ρ₂.u r < ρ₁.u r ∧ ρ₂.ℓ r = ρ₁.ℓ r))

@[simp]
lemma NodeState.isSingleBoundStep_iff {n : Type*} {ρ₁ ρ₂ : NodeState n} {r : n} :
    ρ₁.IsSingleBoundStep ρ₂ r ↔
      (∀ j ≠ r, ρ₂.ℓ j = ρ₁.ℓ j ∧ ρ₂.u j = ρ₁.u j) ∧
      ((ρ₁.ℓ r < ρ₂.ℓ r ∧ ρ₂.u r = ρ₁.u r) ∨ (ρ₂.u r < ρ₁.u r ∧ ρ₂.ℓ r = ρ₁.ℓ r)) := by
  rfl

private lemma ereal_mul_mono_pos {a : ℝ} (ha : 0 < a) {x y : EReal} (hxy : x ≤ y) :
    (a : EReal) * x ≤ (a : EReal) * y := by
  induction x using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_pos (by exact_mod_cast ha)]
    exact bot_le
  | coe rx =>
    induction y using EReal.rec with
    | bot => exact False.elim (EReal.coe_ne_bot rx (le_bot_iff.mp hxy))
    | coe ry =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxy) (le_of_lt ha)
    | top =>
      rw [EReal.mul_top_of_pos (by exact_mod_cast ha)]
      exact le_top
  | top => rw [top_le_iff.mp hxy]

private lemma ereal_mul_anti_neg {a : ℝ} (ha : a < 0) {x y : EReal} (hxy : x ≤ y) :
    (a : EReal) * y ≤ (a : EReal) * x := by
  induction x using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_neg (by exact_mod_cast ha)]
    exact le_top
  | coe rx =>
    induction y using EReal.rec with
    | bot => exact False.elim (EReal.coe_ne_bot rx (le_bot_iff.mp hxy))
    | coe ry =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonpos_left (EReal.coe_le_coe_iff.mp hxy) (le_of_lt ha)
    | top =>
      rw [EReal.mul_top_of_neg (by exact_mod_cast ha)]
      exact bot_le
  | top => rw [top_le_iff.mp hxy]

/-- Single-coordinate maximal activity `max(a * l, a * u)` in `EReal`. -/
noncomputable def termMaxAct (a : ℝ) (l u : EReal) : EReal :=
  max ((a : EReal) * l) ((a : EReal) * u)

/-- Single-coordinate minimal activity `min(a * l, a * u)` in `EReal`. -/
noncomputable def termMinAct (a : ℝ) (l u : EReal) : EReal :=
  min ((a : EReal) * l) ((a : EReal) * u)

lemma termMaxAct_def (a : ℝ) (l u : EReal) :
    termMaxAct a l u = max ((a : EReal) * l) ((a : EReal) * u) := by rfl

lemma termMinAct_def (a : ℝ) (l u : EReal) :
    termMinAct a l u = min ((a : EReal) * l) ((a : EReal) * u) := by rfl

@[simp] lemma termMaxAct_zero (l u : EReal) : termMaxAct 0 l u = 0 := by simp [termMaxAct]
@[simp] lemma termMinAct_zero (l u : EReal) : termMinAct 0 l u = 0 := by simp [termMinAct]

/-- When `0 < a` and `l ≤ u`, `termMaxAct a l u = a * u`. -/
theorem termMaxAct_of_pos {a : ℝ} (ha : 0 < a) {l u : EReal} (hlu : l ≤ u) :
    termMaxAct a l u = (a : EReal) * u :=
  max_eq_right (ereal_mul_mono_pos ha hlu)

/-- When `a < 0` and `l ≤ u`, `termMaxAct a l u = a * l`. -/
theorem termMaxAct_of_neg {a : ℝ} (ha : a < 0) {l u : EReal} (hlu : l ≤ u) :
    termMaxAct a l u = (a : EReal) * l :=
  max_eq_left (ereal_mul_anti_neg ha hlu)

/-- When `0 < a` and `l ≤ u`, `termMinAct a l u = a * l`. -/
theorem termMinAct_of_pos {a : ℝ} (ha : 0 < a) {l u : EReal} (hlu : l ≤ u) :
    termMinAct a l u = (a : EReal) * l :=
  min_eq_left (ereal_mul_mono_pos ha hlu)

/-- When `a < 0` and `l ≤ u`, `termMinAct a l u = a * u`. -/
theorem termMinAct_of_neg {a : ℝ} (ha : a < 0) {l u : EReal} (hlu : l ≤ u) :
    termMinAct a l u = (a : EReal) * u :=
  min_eq_right (ereal_mul_anti_neg ha hlu)

/-- On any valid interval `l ≤ u` with `l ≠ ⊤` and `u ≠ ⊥`, `termMaxAct a l u ≠ ⊥`. -/
theorem termMaxAct_ne_bot (a : ℝ) {l u : EReal} (hlu : l ≤ u) (hl : l ≠ ⊤) (hu : u ≠ ⊥) :
    termMaxAct a l u ≠ ⊥ := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [termMaxAct_of_neg ha hlu]
    rcases eq_bot_or_bot_lt l with rfl | hbot
    · rw [EReal.mul_bot_of_neg (by exact_mod_cast ha)]; exact top_ne_bot
    · lift l to ℝ using ⟨hl, ne_of_gt hbot⟩ with lr hlr
      rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  · simp
  · rw [termMaxAct_of_pos ha hlu]
    rcases eq_top_or_lt_top u with rfl | htop
    · rw [EReal.mul_top_of_pos (by exact_mod_cast ha)]; exact top_ne_bot
    · lift u to ℝ using ⟨ne_of_lt htop, hu⟩ with ur hur
      rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

/-- For any `x ∈ extendedScalarInterval l u`, `(a * x : EReal) ≤ termMaxAct a l u`. -/
theorem coe_mul_le_termMaxAct (a : ℝ) {l u : EReal} {x : ℝ}
    (hx : x ∈ extendedScalarInterval l u) :
    ((a * x : ℝ) : EReal) ≤ termMaxAct a l u := by
  rcases mem_extendedScalarInterval_iff.mp hx with ⟨hlx, hxu⟩
  have hlu : l ≤ u := le_trans hlx hxu
  rw [EReal.coe_mul]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [termMaxAct_of_neg ha hlu]; exact ereal_mul_anti_neg ha hlx
  · simp
  · rw [termMaxAct_of_pos ha hlu]; exact ereal_mul_mono_pos ha hxu

/-- For any `x ∈ extendedScalarInterval l u`, `termMinAct a l u ≤ (a * x : EReal)`. -/
theorem termMinAct_le_coe_mul (a : ℝ) {l u : EReal} {x : ℝ}
    (hx : x ∈ extendedScalarInterval l u) :
    termMinAct a l u ≤ ((a * x : ℝ) : EReal) := by
  rcases mem_extendedScalarInterval_iff.mp hx with ⟨hlx, hxu⟩
  have hlu : l ≤ u := le_trans hlx hxu
  rw [EReal.coe_mul]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [termMinAct_of_neg ha hlu]; exact ereal_mul_anti_neg ha hxu
  · simp
  · rw [termMinAct_of_pos ha hlu]; exact ereal_mul_mono_pos ha hlx

/-- Monotonicity of `termMaxAct` under tightening local bounds `[l₂, u₂] ⊆ [l₁, u₁]`. -/
theorem termMaxAct_anti (a : ℝ) {l₁ u₁ l₂ u₂ : EReal}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) (hlu₂ : l₂ ≤ u₂) :
    termMaxAct a l₂ u₂ ≤ termMaxAct a l₁ u₁ := by
  have hlu₁ : l₁ ≤ u₁ := le_trans hl (le_trans hlu₂ hu)
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [termMaxAct_of_neg ha hlu₂, termMaxAct_of_neg ha hlu₁]; exact ereal_mul_anti_neg ha hl
  · simp
  · rw [termMaxAct_of_pos ha hlu₂, termMaxAct_of_pos ha hlu₁]; exact ereal_mul_mono_pos ha hu

/-- Maximal activity `∑ j, max(a_j ℓ_j^ρ, a_j u_j^ρ)` of constraint `C` under state `ρ`. -/
noncomputable def maxAct {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) : EReal :=
  ∑ j, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)

/-- Minimal activity `∑ j, min(a_j ℓ_j^ρ, a_j u_j^ρ)` of constraint `C` under state `ρ`. -/
noncomputable def minAct {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) : EReal :=
  ∑ j, termMinAct (C.a j) (ρ.ℓ j) (ρ.u j)

/-- Residual maximal activity `∑ j ≠ r, max(a_j ℓ_j^ρ, a_j u_j^ρ)` excluding coordinate `r`. -/
noncomputable def resMaxAct {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : EReal :=
  ∑ j ∈ @Finset.erase n (Classical.decEq n) Finset.univ r,
    termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)

lemma maxAct_def {n : Type*} [Fintype n] (C : LinearConstraint n) (ρ : NodeState n) :
    maxAct C ρ = ∑ j, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) := by rfl

lemma minAct_def {n : Type*} [Fintype n] (C : LinearConstraint n) (ρ : NodeState n) :
    minAct C ρ = ∑ j, termMinAct (C.a j) (ρ.ℓ j) (ρ.u j) := by rfl

lemma resMaxAct_def {n : Type*} [Fintype n] (C : LinearConstraint n) (ρ : NodeState n) (r : n) :
    resMaxAct C ρ r = ∑ j ∈ @Finset.erase n (Classical.decEq n) Finset.univ r,
      termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) := by rfl

theorem resMaxAct_eq_sum_erase {n : Type*} [Fintype n] [DecidableEq n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    resMaxAct C ρ r = ∑ j ∈ Finset.univ.erase r, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) := by
  rw [resMaxAct_def]
  have hdec : @Finset.erase n (Classical.decEq n) Finset.univ r = Finset.univ.erase r := by
    ext j; simp
  rw [hdec]

/-- Decomposition `maxAct C ρ = termMaxAct (C.a r) (ρ.ℓ r) (ρ.u r) + resMaxAct C ρ r`. -/
theorem maxAct_eq_term_add_resMaxAct {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    maxAct C ρ = termMaxAct (C.a r) (ρ.ℓ r) (ρ.u r) + resMaxAct C ρ r := by
  classical
  simp only [maxAct, resMaxAct]
  convert (Finset.add_sum_erase Finset.univ
    (fun j ↦ termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)) (Finset.mem_univ r)).symm

/-- Tightening local bounds decreases or preserves `maxAct`. -/
theorem maxAct_anti {n : Type*} [Fintype n] (C : LinearConstraint n) {ρ₁ ρ₂ : NodeState n}
    (ht : ρ₁.Tightens ρ₂) (hbox₂ : IsExtendedBox ρ₂.ℓ ρ₂.u) :
    maxAct C ρ₂ ≤ maxAct C ρ₁ :=
  Finset.sum_le_sum fun j _ ↦ termMaxAct_anti (C.a j) (ht.1 j) (ht.2 j)
    (isExtendedBox_iff.mp hbox₂ j).1

/-- Tightening local bounds decreases or preserves `resMaxAct`. -/
theorem resMaxAct_anti {n : Type*} [Fintype n] (C : LinearConstraint n) {ρ₁ ρ₂ : NodeState n}
    (r : n) (ht : ρ₁.Tightens ρ₂) (hbox₂ : IsExtendedBox ρ₂.ℓ ρ₂.u) :
    resMaxAct C ρ₂ r ≤ resMaxAct C ρ₁ r :=
  Finset.sum_le_sum fun j _ ↦ termMaxAct_anti (C.a j) (ht.1 j) (ht.2 j)
    (isExtendedBox_iff.mp hbox₂ j).1

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- For every `x ∈ ρ.localBox`, `(C.a ⬝ᵥ x : EReal) ≤ maxAct C ρ`. -/
theorem dotProduct_le_maxAct {n : Type*} [Fintype n] (C : LinearConstraint n)
    {ρ : NodeState n} {x : n → ℝ} (hx : x ∈ ρ.localBox) :
    ((C.a ⬝ᵥ x : ℝ) : EReal) ≤ maxAct C ρ := by
  rw [dotProduct, ereal_coe_finset_sum, maxAct]
  exact Finset.sum_le_sum fun j _ ↦ coe_mul_le_termMaxAct (C.a j) (hx j)

/-- For every `x ∈ ρ.localBox`, `minAct C ρ ≤ (C.a ⬝ᵥ x : EReal)`. -/
theorem minAct_le_dotProduct {n : Type*} [Fintype n] (C : LinearConstraint n)
    {ρ : NodeState n} {x : n → ℝ} (hx : x ∈ ρ.localBox) :
    minAct C ρ ≤ ((C.a ⬝ᵥ x : ℝ) : EReal) := by
  rw [dotProduct, ereal_coe_finset_sum, minAct]
  exact Finset.sum_le_sum fun j _ ↦ termMinAct_le_coe_mul (C.a j) (hx j)

/-- A constraint `C` is *infeasible* under state `ρ` if `maxAct C ρ < C.rhs`. -/
def IsInfeasible {n : Type*} [Fintype n] (C : LinearConstraint n) (ρ : NodeState n) : Prop :=
  maxAct C ρ < (C.rhs : EReal)

/-- A constraint `C` is *feasible* under state `ρ` if `(C.rhs : EReal) ≤ maxAct C ρ`. -/
def IsFeasible {n : Type*} [Fintype n] (C : LinearConstraint n) (ρ : NodeState n) : Prop :=
  (C.rhs : EReal) ≤ maxAct C ρ

@[simp]
lemma isInfeasible_iff {n : Type*} [Fintype n] {C : LinearConstraint n} {ρ : NodeState n} :
    IsInfeasible C ρ ↔ maxAct C ρ < (C.rhs : EReal) := by rfl

@[simp]
lemma isFeasible_iff {n : Type*} [Fintype n] {C : LinearConstraint n} {ρ : NodeState n} :
    IsFeasible C ρ ↔ (C.rhs : EReal) ≤ maxAct C ρ := by rfl

lemma not_isFeasible_iff {n : Type*} [Fintype n] {C : LinearConstraint n} {ρ : NodeState n} :
    ¬ IsFeasible C ρ ↔ IsInfeasible C ρ := by
  simp [IsFeasible, IsInfeasible]

end Papers.arxiv_2410_15110
