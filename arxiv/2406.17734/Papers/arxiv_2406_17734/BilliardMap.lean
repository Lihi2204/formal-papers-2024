module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Slipantschuk, Oscar F. Bandtlow,
   Wolfram Just, "Non-periodic not everywhere dense trajectories in triangular billiards",
   arXiv:2406.17734 (ms_arxiv.tex), https://arxiv.org/abs/2406.17734v1, DOI:
   https://doi.org/10.1090/tran/9239 (Transactions of the American Mathematical Society, 2024).
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Triangular Billiard Map, Determinism, and Symmetry Reversal

This module formalizes the general triangular billiard map, regular and singular orbits,
generalised diagonals, recurrent regular orbits, transition determinism, block concatenation, and
time-reversed reflection symmetry, following Section 2 and Lemma 9 of `ms_arxiv.tex`
(`arXiv:2406.17734`).

## Main declarations

- `Papers.arxiv_2406_17734.billiardAdjSide`: cyclic side-index reflection `k ↦ 2 - k` on
  `ZMod 3`.
- `Papers.arxiv_2406_17734.TriBilliardGeom`, `Papers.arxiv_2406_17734.IsEuclideanTriBilliard`,
  `Papers.arxiv_2406_17734.IsSymmetricTriBilliard`,
  `Papers.arxiv_2406_17734.isoscelesBilliardGeom`: side lengths and inner angles of triangular
  billiards, Euclidean Law-of-Sines / angle-sum predicate, reflection symmetry predicate, and the
  normalized isosceles table of base angle `α`.
- `Papers.arxiv_2406_17734.BilliardPoint`, `Papers.arxiv_2406_17734.BilliardPoint.IsSingular`,
  `Papers.arxiv_2406_17734.BilliardPoint.IsRegular`,
  `Papers.arxiv_2406_17734.BilliardPoint.InPhaseClosure`,
  `Papers.arxiv_2406_17734.BilliardStepCCW`, `Papers.arxiv_2406_17734.BilliardStepCW`,
  `Papers.arxiv_2406_17734.BilliardStep`,
  `Papers.arxiv_2406_17734.billiardNextCCW`, `Papers.arxiv_2406_17734.billiardNextCW`:
  phase-space triplets `[k, φ, x]` and clockwise/counter-clockwise elastic reflection transitions.
- `Papers.arxiv_2406_17734.IsFiniteBilliardOrbit`,
  `Papers.arxiv_2406_17734.IsFiniteRegularOrbit`,
  `Papers.arxiv_2406_17734.IsInfiniteBilliardOrbit`,
  `Papers.arxiv_2406_17734.IsInfiniteRegularOrbit`,
  `Papers.arxiv_2406_17734.IsGeneralisedDiagonal`,
  `Papers.arxiv_2406_17734.IsRecurrentRegularOrbit`,
  `Papers.arxiv_2406_17734.billiardStep_unique_of_isRegular`,
  `Papers.arxiv_2406_17734.not_isRegular_of_billiardStep_isSingular`,
  `Papers.arxiv_2406_17734.IsFiniteRegularOrbit.append`,
  `Papers.arxiv_2406_17734.IsInfiniteRegularOrbit.eq_of_isFiniteRegularOrbit`,
  `Papers.arxiv_2406_17734.concatRecurrentOrbit`,
  `Papers.arxiv_2406_17734.exists_infiniteRegularOrbit_of_recurrent_blocks`:
  orbit notions, determinism of regular transitions, finite orbit concatenation, and infinite
  orbit assembly from recurrent blocks.
- `Papers.arxiv_2406_17734.BilliardPoint.reflect`,
  `Papers.arxiv_2406_17734.BilliardPoint.timeReverse`,
  `Papers.arxiv_2406_17734.BilliardPoint.symmRev`, `Papers.arxiv_2406_17734.reverseSymmOrbit`,
  `Papers.arxiv_2406_17734.isFiniteRegularOrbit_reverseSymmOrbit`: symmetry transformations and
  time-reversed reflection invariance for finite regular orbits.

## Source correspondence

- Section 2 (`\label{sec2}`, `ms_arxiv.tex`, lines 221–276):
  `Papers.arxiv_2406_17734.billiardAdjSide`,
  `Papers.arxiv_2406_17734.TriBilliardGeom`,
  `Papers.arxiv_2406_17734.IsEuclideanTriBilliard`,
  `Papers.arxiv_2406_17734.isoscelesBilliardGeom`, `Papers.arxiv_2406_17734.BilliardPoint`,
  `Papers.arxiv_2406_17734.BilliardPoint.IsSingular`,
  `Papers.arxiv_2406_17734.BilliardPoint.IsRegular`,
  `Papers.arxiv_2406_17734.BilliardStepCCW`, `Papers.arxiv_2406_17734.BilliardStepCW`,
  `Papers.arxiv_2406_17734.BilliardStep`,
  `Papers.arxiv_2406_17734.IsFiniteBilliardOrbit`,
  `Papers.arxiv_2406_17734.IsFiniteRegularOrbit`,
  `Papers.arxiv_2406_17734.IsInfiniteBilliardOrbit`,
  `Papers.arxiv_2406_17734.IsInfiniteRegularOrbit`,
  `Papers.arxiv_2406_17734.IsGeneralisedDiagonal`,
  `Papers.arxiv_2406_17734.IsRecurrentRegularOrbit`.
- Section 3.3, Lemma 9 (`\label{lem9}`, `ms_arxiv.tex`, lines 598–656):
  `Papers.arxiv_2406_17734.BilliardPoint.reflect`,
  `Papers.arxiv_2406_17734.BilliardPoint.timeReverse`,
  `Papers.arxiv_2406_17734.BilliardPoint.symmRev`,
  `Papers.arxiv_2406_17734.reverseSymmOrbit`,
  `Papers.arxiv_2406_17734.isFiniteRegularOrbit_reverseSymmOrbit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17734

open Set Real

private lemma zmod3_eq (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  match k with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-! ### Cyclic side index and adjoint index on `ZMod 3` -/

section SideIndex

/-- Adjoint reflection index `k ↦ 2 - k` on `ZMod 3` (`1 ↦ 1`, `2 ↦ 3 = 0`, `3 = 0 ↦ 2`),
swapping the left and right legs of a symmetric triangle while fixing the base `1`. -/
def billiardAdjSide (k : ZMod 3) : ZMod 3 := 2 - k
theorem billiardAdjSide_def (k : ZMod 3) : billiardAdjSide k = 2 - k := rfl
@[simp, grind =] theorem billiardAdjSide_zero : billiardAdjSide 0 = 2 := by decide
@[simp, grind =] theorem billiardAdjSide_one : billiardAdjSide 1 = 1 := by decide
@[simp, grind =] theorem billiardAdjSide_two : billiardAdjSide 2 = 0 := by decide

/-- Evaluation of `Papers.arxiv_2406_17734.billiardAdjSide` at side `3` (represented as `0 : ZMod
3`). -/
theorem billiardAdjSide_three : billiardAdjSide 3 = 2 := by decide

/-- Adjoint of side `2` expressed using side label `3` (`3 = 0` in `ZMod 3`). -/
theorem billiardAdjSide_two_eq_three : billiardAdjSide 2 = 3 := by decide

@[simp, grind =]
theorem billiardAdjSide_involutive (k : ZMod 3) : billiardAdjSide (billiardAdjSide k) = k := by
  rw [billiardAdjSide_def, billiardAdjSide_def]; ring

/-- Adjoint compatibility with cyclic addition on `ZMod 3`. -/
theorem billiardAdjSide_add (k j : ZMod 3) : billiardAdjSide (k + j) = billiardAdjSide k - j := by
  rw [billiardAdjSide_def, billiardAdjSide_def]; ring

/-- Adjoint compatibility with cyclic subtraction on `ZMod 3`. -/
theorem billiardAdjSide_sub (k j : ZMod 3) : billiardAdjSide (k - j) = billiardAdjSide k + j := by
  rw [billiardAdjSide_def, billiardAdjSide_def]; ring

/-- Adjoint shifts `+ 1` to `- 1` on `ZMod 3`. -/
theorem billiardAdjSide_add_one (k : ZMod 3) : billiardAdjSide (k + 1) = billiardAdjSide k - 1 :=
  billiardAdjSide_add k 1

/-- Adjoint shifts `- 1` to `+ 1` on `ZMod 3`. -/
theorem billiardAdjSide_sub_one (k : ZMod 3) : billiardAdjSide (k - 1) = billiardAdjSide k + 1 :=
  billiardAdjSide_sub k 1

end SideIndex

/-! ### Triangular billiard geometry and isosceles table parameters -/

section Geometry

/-- Geometric parameters of a triangular billiard: side lengths `sideLen k` (`s_k`) and opposite
inner angles `innerAngle k` (`γ_k`) indexed by `k : ZMod 3`. -/
@[ext]
structure TriBilliardGeom where
  /-- Length of side `k` (`s_k`). -/
  sideLen : ZMod 3 → ℝ
  /-- Inner angle opposite to side `k` (`γ_k`). -/
  innerAngle : ZMod 3 → ℝ

/-- A triangular billiard geometry is Euclidean if all side lengths and inner angles are positive,
the inner angles sum to `π`, and the Law of Sines holds. -/
def IsEuclideanTriBilliard (G : TriBilliardGeom) : Prop :=
  (∀ k, 0 < G.sideLen k) ∧ (∀ k, 0 < G.innerAngle k) ∧
    G.innerAngle 1 + G.innerAngle 2 + G.innerAngle 3 = π ∧
    ∀ k j : ZMod 3, G.sideLen k * sin (G.innerAngle j) = G.sideLen j * sin (G.innerAngle k)

theorem isEuclideanTriBilliard_def (G : TriBilliardGeom) :
    IsEuclideanTriBilliard G =
      ((∀ k, 0 < G.sideLen k) ∧ (∀ k, 0 < G.innerAngle k) ∧
        G.innerAngle 1 + G.innerAngle 2 + G.innerAngle 3 = π ∧
        ∀ k j : ZMod 3, G.sideLen k * sin (G.innerAngle j) = G.sideLen j * sin (G.innerAngle k)) :=
  rfl

@[simp, grind =]
theorem isEuclideanTriBilliard_iff (G : TriBilliardGeom) :
    IsEuclideanTriBilliard G ↔
      (∀ k, 0 < G.sideLen k) ∧ (∀ k, 0 < G.innerAngle k) ∧
        G.innerAngle 1 + G.innerAngle 2 + G.innerAngle 3 = π ∧
        ∀ k j : ZMod 3, G.sideLen k * sin (G.innerAngle j) = G.sideLen j * sin (G.innerAngle k) :=
  Iff.rfl

/-- Every side length in a Euclidean triangular billiard is positive. -/
theorem IsEuclideanTriBilliard.sideLen_pos {G : TriBilliardGeom}
    (hG : IsEuclideanTriBilliard G) (k : ZMod 3) : 0 < G.sideLen k := hG.1 k

/-- Every inner angle in a Euclidean triangular billiard is positive. -/
theorem IsEuclideanTriBilliard.innerAngle_pos {G : TriBilliardGeom}
    (hG : IsEuclideanTriBilliard G) (k : ZMod 3) : 0 < G.innerAngle k := hG.2.1 k

/-- The three inner angles of a Euclidean triangular billiard sum to `π`. -/
theorem IsEuclideanTriBilliard.innerAngle_sum {G : TriBilliardGeom}
    (hG : IsEuclideanTriBilliard G) : G.innerAngle 1 + G.innerAngle 2 + G.innerAngle 3 = π :=
  hG.2.2.1

/-- Every inner angle in a Euclidean triangular billiard is strictly less than `π`. -/
theorem IsEuclideanTriBilliard.innerAngle_lt_pi {G : TriBilliardGeom}
    (hG : IsEuclideanTriBilliard G) (k : ZMod 3) : G.innerAngle k < π := by
  have h0 := hG.innerAngle_pos 0
  have h1 := hG.innerAngle_pos 1
  have h2 := hG.innerAngle_pos 2
  have hsum := hG.innerAngle_sum
  change G.innerAngle 1 + G.innerAngle 2 + G.innerAngle 0 = π at hsum
  rcases zmod3_eq k with rfl | rfl | rfl <;> linarith

/-- The sine of every inner angle in a Euclidean triangular billiard is positive. -/
theorem IsEuclideanTriBilliard.sin_innerAngle_pos {G : TriBilliardGeom}
    (hG : IsEuclideanTriBilliard G) (k : ZMod 3) : 0 < sin (G.innerAngle k) :=
  sin_pos_of_pos_of_lt_pi (hG.innerAngle_pos k) (hG.innerAngle_lt_pi k)

/-- Law of Sines in a Euclidean triangular billiard. -/
theorem IsEuclideanTriBilliard.law_of_sines {G : TriBilliardGeom}
    (hG : IsEuclideanTriBilliard G) (k j : ZMod 3) :
    G.sideLen k * sin (G.innerAngle j) = G.sideLen j * sin (G.innerAngle k) :=
  hG.2.2.2 k j

/-- A triangular billiard geometry is symmetric if inner angles and side lengths are invariant
under `billiardAdjSide`. -/
def IsSymmetricTriBilliard (G : TriBilliardGeom) : Prop :=
  (∀ k, G.innerAngle (billiardAdjSide k) = G.innerAngle k) ∧
    ∀ k, G.sideLen (billiardAdjSide k) = G.sideLen k

theorem isSymmetricTriBilliard_def (G : TriBilliardGeom) :
    IsSymmetricTriBilliard G =
      ((∀ k, G.innerAngle (billiardAdjSide k) = G.innerAngle k) ∧
        ∀ k, G.sideLen (billiardAdjSide k) = G.sideLen k) := rfl

@[simp, grind =]
theorem isSymmetricTriBilliard_iff (G : TriBilliardGeom) :
    IsSymmetricTriBilliard G ↔
      (∀ k, G.innerAngle (billiardAdjSide k) = G.innerAngle k) ∧
        ∀ k, G.sideLen (billiardAdjSide k) = G.sideLen k := Iff.rfl

/-- Symmetry invariance of inner angles under `billiardAdjSide`. -/
theorem IsSymmetricTriBilliard.innerAngle_adj {G : TriBilliardGeom}
    (hG : IsSymmetricTriBilliard G) (k : ZMod 3) :
    G.innerAngle (billiardAdjSide k) = G.innerAngle k := hG.1 k

/-- Symmetry invariance of side lengths under `billiardAdjSide`. -/
theorem IsSymmetricTriBilliard.sideLen_adj {G : TriBilliardGeom}
    (hG : IsSymmetricTriBilliard G) (k : ZMod 3) :
    G.sideLen (billiardAdjSide k) = G.sideLen k := hG.2 k

/-- Isosceles triangular billiard geometry with unit base (`s_1 = 1`) and base angles `α`. -/
noncomputable def isoscelesBilliardGeom (α : ℝ) : TriBilliardGeom where
  sideLen k := if k = 1 then 1 else 1 / (2 * cos α)
  innerAngle k := if k = 1 then π - 2 * α else α

theorem isoscelesBilliardGeom_def (α : ℝ) :
    isoscelesBilliardGeom α =
      ⟨fun k ↦ if k = 1 then 1 else 1 / (2 * cos α),
       fun k ↦ if k = 1 then π - 2 * α else α⟩ := rfl

@[simp, grind =]
theorem isoscelesBilliardGeom_sideLen_zero (α : ℝ) :
    (isoscelesBilliardGeom α).sideLen 0 = 1 / (2 * cos α) := by
  rw [isoscelesBilliardGeom_def]; dsimp only
  split_ifs with h <;> first | rfl | exact absurd h (by decide)

@[simp, grind =]
theorem isoscelesBilliardGeom_sideLen_one (α : ℝ) :
    (isoscelesBilliardGeom α).sideLen 1 = 1 := by
  rw [isoscelesBilliardGeom_def]; dsimp only
  split_ifs with h <;> first | rfl | exact absurd rfl h

@[simp, grind =]
theorem isoscelesBilliardGeom_sideLen_two (α : ℝ) :
    (isoscelesBilliardGeom α).sideLen 2 = 1 / (2 * cos α) := by
  rw [isoscelesBilliardGeom_def]; dsimp only
  split_ifs with h <;> first | rfl | exact absurd h (by decide)

/-- Side length of side `3` (represented as `0 : ZMod 3`) in `isoscelesBilliardGeom α`. -/
theorem isoscelesBilliardGeom_sideLen_three (α : ℝ) :
    (isoscelesBilliardGeom α).sideLen 3 = 1 / (2 * cos α) :=
  isoscelesBilliardGeom_sideLen_zero α

@[simp, grind =]
theorem isoscelesBilliardGeom_innerAngle_zero (α : ℝ) :
    (isoscelesBilliardGeom α).innerAngle 0 = α := by
  rw [isoscelesBilliardGeom_def]; dsimp only
  split_ifs with h <;> first | rfl | exact absurd h (by decide)

@[simp, grind =]
theorem isoscelesBilliardGeom_innerAngle_one (α : ℝ) :
    (isoscelesBilliardGeom α).innerAngle 1 = π - 2 * α := by
  rw [isoscelesBilliardGeom_def]; dsimp only
  split_ifs with h <;> first | rfl | exact absurd rfl h

@[simp, grind =]
theorem isoscelesBilliardGeom_innerAngle_two (α : ℝ) :
    (isoscelesBilliardGeom α).innerAngle 2 = α := by
  rw [isoscelesBilliardGeom_def]; dsimp only
  split_ifs with h <;> first | rfl | exact absurd h (by decide)

/-- Inner angle opposite to side `3` (represented as `0 : ZMod 3`) in `isoscelesBilliardGeom α`. -/
theorem isoscelesBilliardGeom_innerAngle_three (α : ℝ) :
    (isoscelesBilliardGeom α).innerAngle 3 = α :=
  isoscelesBilliardGeom_innerAngle_zero α

/-- The isosceles billiard geometry `isoscelesBilliardGeom α` is symmetric for every `α`. -/
theorem isSymmetricTriBilliard_isoscelesBilliardGeom (α : ℝ) :
    IsSymmetricTriBilliard (isoscelesBilliardGeom α) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> rcases zmod3_eq k with rfl | rfl | rfl <;> simp

/-- Every side length of `isoscelesBilliardGeom α` is positive for `α ∈ (0, π / 2)`. -/
theorem isoscelesSideLen_pos {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2) (k : ZMod 3) :
    0 < (isoscelesBilliardGeom α).sideLen k := by
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  rcases zmod3_eq k with rfl | rfl | rfl
  · rw [isoscelesBilliardGeom_sideLen_zero]; positivity
  · rw [isoscelesBilliardGeom_sideLen_one]; positivity
  · rw [isoscelesBilliardGeom_sideLen_two]; positivity

/-- For `α ∈ (0, π / 2)`, `isoscelesBilliardGeom α` satisfies the Euclidean triangle axioms. -/
theorem isEuclideanTriBilliard_isoscelesBilliardGeom {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2) :
    IsEuclideanTriBilliard (isoscelesBilliardGeom α) := by
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  refine ⟨isoscelesSideLen_pos hα0 hα, ?_, ?_, ?_⟩
  · intro k
    rcases zmod3_eq k with rfl | rfl | rfl
    · rw [isoscelesBilliardGeom_innerAngle_zero]; exact hα0
    · rw [isoscelesBilliardGeom_innerAngle_one]; linarith
    · rw [isoscelesBilliardGeom_innerAngle_two]; exact hα0
  · change (isoscelesBilliardGeom α).innerAngle 1 + (isoscelesBilliardGeom α).innerAngle 2 +
      (isoscelesBilliardGeom α).innerAngle 0 = π
    rw [isoscelesBilliardGeom_innerAngle_one, isoscelesBilliardGeom_innerAngle_two,
      isoscelesBilliardGeom_innerAngle_zero]
    ring
  · intro k j
    have hsin2α : (cos α)⁻¹ * 2⁻¹ * sin (2 * α) = sin α := by
      rw [sin_two_mul]
      field_simp [hcos.ne']
    rcases zmod3_eq k with rfl | rfl | rfl <;> rcases zmod3_eq j with rfl | rfl | rfl <;>
      simp [hsin2α]

end Geometry

/-! ### Phase space, billiard transitions, orbits, and determinism -/

section BilliardDynamics

/-- Phase-space triplet `[k, φ, x]` recording side index `side`, outgoing ray angle `angle`,
and arc-length coordinate `pos` along side `side`. -/
@[ext]
structure BilliardPoint where
  /-- Cyclic side index `k : ZMod 3`. -/
  side : ZMod 3
  /-- Outgoing angle `φ ∈ (0, π)` measured from the positively oriented side. -/
  angle : ℝ
  /-- Spatial bounce coordinate `x` along side `side`. -/
  pos : ℝ

/-- A phase-space point is singular if its spatial coordinate lies at a corner (`0` or `s_k`). -/
def BilliardPoint.IsSingular (G : TriBilliardGeom) (p : BilliardPoint) : Prop :=
  p.pos = 0 ∨ p.pos = G.sideLen p.side

theorem BilliardPoint.isSingular_def (G : TriBilliardGeom) (p : BilliardPoint) :
    p.IsSingular G = (p.pos = 0 ∨ p.pos = G.sideLen p.side) := rfl

@[simp, grind =]
theorem BilliardPoint.isSingular_iff (G : TriBilliardGeom) (p : BilliardPoint) :
    p.IsSingular G ↔ p.pos = 0 ∨ p.pos = G.sideLen p.side := Iff.rfl

/-- A phase-space point is regular if `0 < angle < π` and `0 < pos < sideLen side`. -/
def BilliardPoint.IsRegular (G : TriBilliardGeom) (p : BilliardPoint) : Prop :=
  0 < p.angle ∧ p.angle < π ∧ 0 < p.pos ∧ p.pos < G.sideLen p.side

theorem BilliardPoint.isRegular_def (G : TriBilliardGeom) (p : BilliardPoint) :
    p.IsRegular G = (0 < p.angle ∧ p.angle < π ∧ 0 < p.pos ∧ p.pos < G.sideLen p.side) := rfl

@[simp, grind =]
theorem BilliardPoint.isRegular_iff (G : TriBilliardGeom) (p : BilliardPoint) :
    p.IsRegular G ↔ 0 < p.angle ∧ p.angle < π ∧ 0 < p.pos ∧ p.pos < G.sideLen p.side := Iff.rfl

/-- Regular phase-space points are not singular. -/
theorem BilliardPoint.IsRegular.not_isSingular {G : TriBilliardGeom} {p : BilliardPoint}
    (hp : p.IsRegular G) : ¬ p.IsSingular G := by
  rintro (h0 | hs) <;> linarith [hp.2.2.1, hp.2.2.2]

/-- Closure of the open phase space in the spatial coordinate (`0 < angle < π`,
`0 ≤ pos ≤ sideLen side`). -/
def BilliardPoint.InPhaseClosure (G : TriBilliardGeom) (p : BilliardPoint) : Prop :=
  0 < p.angle ∧ p.angle < π ∧ 0 ≤ p.pos ∧ p.pos ≤ G.sideLen p.side

theorem BilliardPoint.inPhaseClosure_def (G : TriBilliardGeom) (p : BilliardPoint) :
    p.InPhaseClosure G = (0 < p.angle ∧ p.angle < π ∧ 0 ≤ p.pos ∧ p.pos ≤ G.sideLen p.side) := rfl

@[simp, grind =]
theorem BilliardPoint.inPhaseClosure_iff (G : TriBilliardGeom) (p : BilliardPoint) :
    p.InPhaseClosure G ↔ 0 < p.angle ∧ p.angle < π ∧ 0 ≤ p.pos ∧ p.pos ≤ G.sideLen p.side :=
  Iff.rfl

/-- Every regular point belongs to the phase-space closure. -/
theorem BilliardPoint.IsRegular.inPhaseClosure {G : TriBilliardGeom} {p : BilliardPoint}
    (hp : p.IsRegular G) : p.InPhaseClosure G := ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩

/-- Division guard: `0 < sin p.angle` whenever `p.InPhaseClosure G`. -/
theorem BilliardPoint.InPhaseClosure.sin_angle_pos {G : TriBilliardGeom} {p : BilliardPoint}
    (hp : p.InPhaseClosure G) : 0 < sin p.angle := sin_pos_of_pos_of_lt_pi hp.1 hp.2.1

/-- Division guard: `sin p.angle ≠ 0` whenever `p.InPhaseClosure G`. -/
theorem BilliardPoint.InPhaseClosure.sin_angle_ne_zero {G : TriBilliardGeom} {p : BilliardPoint}
    (hp : p.InPhaseClosure G) : sin p.angle ≠ 0 := hp.sin_angle_pos.ne'

/-- Division guard: `0 < sin p.angle` whenever `p.IsRegular G`. -/
theorem BilliardPoint.IsRegular.sin_angle_pos {G : TriBilliardGeom} {p : BilliardPoint}
    (hp : p.IsRegular G) : 0 < sin p.angle := hp.inPhaseClosure.sin_angle_pos

/-- Division guard: `sin p.angle ≠ 0` whenever `p.IsRegular G`. -/
theorem BilliardPoint.IsRegular.sin_angle_ne_zero {G : TriBilliardGeom} {p : BilliardPoint}
    (hp : p.IsRegular G) : sin p.angle ≠ 0 := hp.sin_angle_pos.ne'

/-- Counter-clockwise billiard transition `k ↦ k + 1` updating outgoing angle and arc-length
coordinate by the Law of Sines. -/
def BilliardStepCCW (G : TriBilliardGeom) (p q : BilliardPoint) : Prop :=
  q.side = p.side + 1 ∧ q.angle = π - p.angle - G.innerAngle (p.side - 1) ∧
    q.pos = (G.sideLen p.side - p.pos) * sin p.angle / sin q.angle

theorem billiardStepCCW_def (G : TriBilliardGeom) (p q : BilliardPoint) :
    BilliardStepCCW G p q =
      (q.side = p.side + 1 ∧ q.angle = π - p.angle - G.innerAngle (p.side - 1) ∧
        q.pos = (G.sideLen p.side - p.pos) * sin p.angle / sin q.angle) := rfl

@[simp, grind =]
theorem billiardStepCCW_iff (G : TriBilliardGeom) (p q : BilliardPoint) :
    BilliardStepCCW G p q ↔
      q.side = p.side + 1 ∧ q.angle = π - p.angle - G.innerAngle (p.side - 1) ∧
        q.pos = (G.sideLen p.side - p.pos) * sin p.angle / sin q.angle := Iff.rfl

/-- Clockwise billiard transition `k ↦ k - 1` updating outgoing angle and arc-length coordinate by
the Law of Sines. -/
def BilliardStepCW (G : TriBilliardGeom) (p q : BilliardPoint) : Prop :=
  q.side = p.side - 1 ∧ q.angle = π - p.angle + G.innerAngle (p.side + 1) ∧
    q.pos = G.sideLen q.side - p.pos * sin p.angle / sin q.angle

theorem billiardStepCW_def (G : TriBilliardGeom) (p q : BilliardPoint) :
    BilliardStepCW G p q =
      (q.side = p.side - 1 ∧ q.angle = π - p.angle + G.innerAngle (p.side + 1) ∧
        q.pos = G.sideLen q.side - p.pos * sin p.angle / sin q.angle) := rfl

@[simp, grind =]
theorem billiardStepCW_iff (G : TriBilliardGeom) (p q : BilliardPoint) :
    BilliardStepCW G p q ↔
      q.side = p.side - 1 ∧ q.angle = π - p.angle + G.innerAngle (p.side + 1) ∧
        q.pos = G.sideLen q.side - p.pos * sin p.angle / sin q.angle := Iff.rfl

/-- A single step of the triangular billiard map (either counter-clockwise or clockwise). -/
def BilliardStep (G : TriBilliardGeom) (p q : BilliardPoint) : Prop :=
  BilliardStepCCW G p q ∨ BilliardStepCW G p q

theorem billiardStep_def (G : TriBilliardGeom) (p q : BilliardPoint) :
    BilliardStep G p q = (BilliardStepCCW G p q ∨ BilliardStepCW G p q) := rfl

@[simp, grind =]
theorem billiardStep_iff (G : TriBilliardGeom) (p q : BilliardPoint) :
    BilliardStep G p q ↔ BilliardStepCCW G p q ∨ BilliardStepCW G p q := Iff.rfl

/-- Explicit counter-clockwise successor phase point under the billiard map. -/
noncomputable def billiardNextCCW (G : TriBilliardGeom) (p : BilliardPoint) : BilliardPoint where
  side := p.side + 1
  angle := π - p.angle - G.innerAngle (p.side - 1)
  pos := (G.sideLen p.side - p.pos) * sin p.angle / sin (π - p.angle - G.innerAngle (p.side - 1))

theorem billiardNextCCW_def (G : TriBilliardGeom) (p : BilliardPoint) :
    billiardNextCCW G p =
      ⟨p.side + 1, π - p.angle - G.innerAngle (p.side - 1),
       (G.sideLen p.side - p.pos) * sin p.angle /
         sin (π - p.angle - G.innerAngle (p.side - 1))⟩ := rfl
@[simp, grind =] theorem billiardNextCCW_side (G : TriBilliardGeom) (p : BilliardPoint) :
    (billiardNextCCW G p).side = p.side + 1 := rfl
@[simp, grind =] theorem billiardNextCCW_angle (G : TriBilliardGeom) (p : BilliardPoint) :
    (billiardNextCCW G p).angle = π - p.angle - G.innerAngle (p.side - 1) := rfl
@[simp, grind =] theorem billiardNextCCW_pos (G : TriBilliardGeom) (p : BilliardPoint) :
    (billiardNextCCW G p).pos = (G.sideLen p.side - p.pos) * sin p.angle /
      sin (π - p.angle - G.innerAngle (p.side - 1)) := rfl

/-- Characterization of `BilliardStepCCW` as equality with `billiardNextCCW`. -/
theorem billiardStepCCW_iff_eq_billiardNextCCW (G : TriBilliardGeom) (p q : BilliardPoint) :
    BilliardStepCCW G p q ↔ q = billiardNextCCW G p := by
  constructor
  · rintro ⟨hs, ha, hp⟩; ext <;> simp [hs, ha, hp]
  · rintro rfl; simp

/-- Explicit clockwise successor phase point under the billiard map. -/
noncomputable def billiardNextCW (G : TriBilliardGeom) (p : BilliardPoint) : BilliardPoint where
  side := p.side - 1
  angle := π - p.angle + G.innerAngle (p.side + 1)
  pos := G.sideLen (p.side - 1) -
    p.pos * sin p.angle / sin (π - p.angle + G.innerAngle (p.side + 1))

theorem billiardNextCW_def (G : TriBilliardGeom) (p : BilliardPoint) :
    billiardNextCW G p =
      ⟨p.side - 1, π - p.angle + G.innerAngle (p.side + 1),
       G.sideLen (p.side - 1) -
         p.pos * sin p.angle / sin (π - p.angle + G.innerAngle (p.side + 1))⟩ := rfl
@[simp, grind =] theorem billiardNextCW_side (G : TriBilliardGeom) (p : BilliardPoint) :
    (billiardNextCW G p).side = p.side - 1 := rfl
@[simp, grind =] theorem billiardNextCW_angle (G : TriBilliardGeom) (p : BilliardPoint) :
    (billiardNextCW G p).angle = π - p.angle + G.innerAngle (p.side + 1) := rfl
@[simp, grind =] theorem billiardNextCW_pos (G : TriBilliardGeom) (p : BilliardPoint) :
    (billiardNextCW G p).pos = G.sideLen (p.side - 1) -
      p.pos * sin p.angle / sin (π - p.angle + G.innerAngle (p.side + 1)) := rfl

/-- Characterization of `BilliardStepCW` as equality with `billiardNextCW`. -/
theorem billiardStepCW_iff_eq_billiardNextCW (G : TriBilliardGeom) (p q : BilliardPoint) :
    BilliardStepCW G p q ↔ q = billiardNextCW G p := by
  constructor
  · rintro ⟨hs, ha, hp⟩; ext <;> simp [hs, ha, hp]
  · rintro rfl; simp

/-- A finite billiard orbit of length `T` in the phase-space closure. -/
def IsFiniteBilliardOrbit (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) : Prop :=
  (∀ t ≤ T, (orb t).InPhaseClosure G) ∧ ∀ t < T, BilliardStep G (orb t) (orb (t + 1))
theorem isFiniteBilliardOrbit_def (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) :
    IsFiniteBilliardOrbit G T orb =
      ((∀ t ≤ T, (orb t).InPhaseClosure G) ∧ ∀ t < T, BilliardStep G (orb t) (orb (t + 1))) := rfl
@[simp, grind =]
theorem isFiniteBilliardOrbit_iff (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) :
    IsFiniteBilliardOrbit G T orb ↔
      (∀ t ≤ T, (orb t).InPhaseClosure G) ∧ ∀ t < T, BilliardStep G (orb t) (orb (t + 1)) := Iff.rfl

/-- A finite regular billiard orbit of length `T`: every point up to time `T` is regular. -/
def IsFiniteRegularOrbit (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) : Prop :=
  (∀ t ≤ T, (orb t).IsRegular G) ∧ ∀ t < T, BilliardStep G (orb t) (orb (t + 1))
theorem isFiniteRegularOrbit_def (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) :
    IsFiniteRegularOrbit G T orb =
      ((∀ t ≤ T, (orb t).IsRegular G) ∧ ∀ t < T, BilliardStep G (orb t) (orb (t + 1))) := rfl
@[simp, grind =]
theorem isFiniteRegularOrbit_iff (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) :
    IsFiniteRegularOrbit G T orb ↔
      (∀ t ≤ T, (orb t).IsRegular G) ∧ ∀ t < T, BilliardStep G (orb t) (orb (t + 1)) := Iff.rfl

/-- Every finite regular orbit is a finite billiard orbit. -/
theorem IsFiniteRegularOrbit.isFiniteBilliardOrbit {G : TriBilliardGeom} {T : ℕ}
    {orb : ℕ → BilliardPoint} (h : IsFiniteRegularOrbit G T orb) :
    IsFiniteBilliardOrbit G T orb := ⟨fun t ht ↦ (h.1 t ht).inPhaseClosure, h.2⟩

/-- An infinite billiard orbit in the phase-space closure. -/
def IsInfiniteBilliardOrbit (G : TriBilliardGeom) (orb : ℕ → BilliardPoint) : Prop :=
  (∀ t, (orb t).InPhaseClosure G) ∧ ∀ t, BilliardStep G (orb t) (orb (t + 1))
theorem isInfiniteBilliardOrbit_def (G : TriBilliardGeom) (orb : ℕ → BilliardPoint) :
    IsInfiniteBilliardOrbit G orb =
      ((∀ t, (orb t).InPhaseClosure G) ∧ ∀ t, BilliardStep G (orb t) (orb (t + 1))) := rfl
@[simp, grind =]
theorem isInfiniteBilliardOrbit_iff (G : TriBilliardGeom) (orb : ℕ → BilliardPoint) :
    IsInfiniteBilliardOrbit G orb ↔
      (∀ t, (orb t).InPhaseClosure G) ∧ ∀ t, BilliardStep G (orb t) (orb (t + 1)) := Iff.rfl

/-- An infinite regular billiard orbit: every point is regular and each transition satisfies
`BilliardStep`. -/
def IsInfiniteRegularOrbit (G : TriBilliardGeom) (orb : ℕ → BilliardPoint) : Prop :=
  (∀ t, (orb t).IsRegular G) ∧ ∀ t, BilliardStep G (orb t) (orb (t + 1))
theorem isInfiniteRegularOrbit_def (G : TriBilliardGeom) (orb : ℕ → BilliardPoint) :
    IsInfiniteRegularOrbit G orb =
      ((∀ t, (orb t).IsRegular G) ∧ ∀ t, BilliardStep G (orb t) (orb (t + 1))) := rfl
@[simp, grind =]
theorem isInfiniteRegularOrbit_iff (G : TriBilliardGeom) (orb : ℕ → BilliardPoint) :
    IsInfiniteRegularOrbit G orb ↔
      (∀ t, (orb t).IsRegular G) ∧ ∀ t, BilliardStep G (orb t) (orb (t + 1)) := Iff.rfl

/-- Every infinite regular orbit is an infinite billiard orbit. -/
theorem IsInfiniteRegularOrbit.isInfiniteBilliardOrbit {G : TriBilliardGeom}
    {orb : ℕ → BilliardPoint} (h : IsInfiniteRegularOrbit G orb) :
    IsInfiniteBilliardOrbit G orb := ⟨fun t ↦ (h.1 t).inPhaseClosure, h.2⟩

/-- A generalised diagonal (saddle connection) of length `T > 0`: starts and ends at singular
points with all intermediate points regular. -/
def IsGeneralisedDiagonal (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) : Prop :=
  0 < T ∧ IsFiniteBilliardOrbit G T orb ∧ (orb 0).IsSingular G ∧ (orb T).IsSingular G ∧
    ∀ t, 0 < t → t < T → (orb t).IsRegular G
theorem isGeneralisedDiagonal_def (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) :
    IsGeneralisedDiagonal G T orb =
      (0 < T ∧ IsFiniteBilliardOrbit G T orb ∧ (orb 0).IsSingular G ∧ (orb T).IsSingular G ∧
        ∀ t, 0 < t → t < T → (orb t).IsRegular G) := rfl
@[simp, grind =]
theorem isGeneralisedDiagonal_iff (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) :
    IsGeneralisedDiagonal G T orb ↔
      0 < T ∧ IsFiniteBilliardOrbit G T orb ∧ (orb 0).IsSingular G ∧ (orb T).IsSingular G ∧
        ∀ t, 0 < t → t < T → (orb t).IsRegular G := Iff.rfl

/-- A recurrent regular orbit of length `T > 0`: returns to the initial side and angle. -/
def IsRecurrentRegularOrbit (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) : Prop :=
  0 < T ∧ IsFiniteRegularOrbit G T orb ∧ (orb T).side = (orb 0).side ∧
    (orb T).angle = (orb 0).angle
theorem isRecurrentRegularOrbit_def (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) :
    IsRecurrentRegularOrbit G T orb =
      (0 < T ∧ IsFiniteRegularOrbit G T orb ∧ (orb T).side = (orb 0).side ∧
        (orb T).angle = (orb 0).angle) := rfl

@[simp, grind =]
theorem isRecurrentRegularOrbit_iff (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) :
    IsRecurrentRegularOrbit G T orb ↔
      0 < T ∧ IsFiniteRegularOrbit G T orb ∧ (orb T).side = (orb 0).side ∧
        (orb T).angle = (orb 0).angle := Iff.rfl

/-- Trigonometric side-length identity for Euclidean triangular billiards:
`s_{k+1} sin(φ + γ_{k-1}) + s_{k-1} sin(φ - γ_{k+1}) = s_k sin φ`. -/
theorem IsEuclideanTriBilliard.sideLen_succ_mul_sin_add_add_sideLen_pred_mul_sin_sub
    {G : TriBilliardGeom} (hG : IsEuclideanTriBilliard G) (k : ZMod 3) (φ : ℝ) :
    G.sideLen (k + 1) * sin (φ + G.innerAngle (k - 1)) +
        G.sideLen (k - 1) * sin (φ - G.innerAngle (k + 1)) =
      G.sideLen k * sin φ := by
  have hsin : sin (G.innerAngle k) ≠ 0 := (hG.sin_innerAngle_pos k).ne'
  have hsum : G.innerAngle k + G.innerAngle (k + 1) + G.innerAngle (k - 1) = π := by
    have hs := hG.innerAngle_sum
    change G.innerAngle 1 + G.innerAngle 2 + G.innerAngle 0 = π at hs
    rcases zmod3_eq k with rfl | rfl | rfl
    · rw [show (0 : ZMod 3) + 1 = 1 from rfl, show (0 : ZMod 3) - 1 = 2 from rfl]; linarith
    · rw [show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) - 1 = 0 from rfl]; linarith
    · rw [show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) - 1 = 1 from rfl]; linarith
  have hsin_sum : sin (G.innerAngle (k + 1) + G.innerAngle (k - 1)) = sin (G.innerAngle k) := by
    rw [show G.innerAngle (k + 1) + G.innerAngle (k - 1) = π - G.innerAngle k by linarith,
      sin_pi_sub]
  apply mul_right_cancel₀ hsin
  calc
    (G.sideLen (k + 1) * sin (φ + G.innerAngle (k - 1)) +
        G.sideLen (k - 1) * sin (φ - G.innerAngle (k + 1))) * sin (G.innerAngle k)
      = (G.sideLen (k + 1) * sin (G.innerAngle k)) * sin (φ + G.innerAngle (k - 1)) +
          (G.sideLen (k - 1) * sin (G.innerAngle k)) * sin (φ - G.innerAngle (k + 1)) := by ring
    _ = (G.sideLen k * sin (G.innerAngle (k + 1))) * sin (φ + G.innerAngle (k - 1)) +
          (G.sideLen k * sin (G.innerAngle (k - 1))) * sin (φ - G.innerAngle (k + 1)) := by
        rw [hG.law_of_sines (k + 1) k, hG.law_of_sines (k - 1) k]
    _ = G.sideLen k * sin φ * sin (G.innerAngle (k + 1) + G.innerAngle (k - 1)) := by
        rw [sin_add, sin_sub, sin_add]; ring
    _ = (G.sideLen k * sin φ) * sin (G.innerAngle k) := by rw [hsin_sum]

private lemma ccw_cw_sum_contradiction {G : TriBilliardGeom} (hG : IsEuclideanTriBilliard G)
    {p q₁ q₂ : BilliardPoint} (hccw : BilliardStepCCW G p q₁) (hcw : BilliardStepCW G p q₂)
    (hlt : (G.sideLen p.side - p.pos) * sin p.angle + p.pos * sin p.angle <
      G.sideLen (p.side + 1) * sin q₁.angle + G.sideLen (p.side - 1) * sin q₂.angle) : False := by
  have hsq1 : sin q₁.angle = sin (p.angle + G.innerAngle (p.side - 1)) := by
    rw [hccw.2.1, show π - p.angle - G.innerAngle (p.side - 1) =
      π - (p.angle + G.innerAngle (p.side - 1)) by ring, sin_pi_sub]
  have hsq2 : sin q₂.angle = sin (p.angle - G.innerAngle (p.side + 1)) := by
    rw [hcw.2.1, show π - p.angle + G.innerAngle (p.side + 1) =
      π - (p.angle - G.innerAngle (p.side + 1)) by ring, sin_pi_sub]
  have hid := hG.sideLen_succ_mul_sin_add_add_sideLen_pred_mul_sin_sub p.side p.angle
  rw [← hsq1, ← hsq2] at hid
  linarith

/-- Regular billiard transitions are deterministic: at most one regular successor exists from any
phase-space point in a Euclidean triangular billiard. -/
theorem billiardStep_unique_of_isRegular {G : TriBilliardGeom} (hG : IsEuclideanTriBilliard G)
    {p q₁ q₂ : BilliardPoint} (h1 : BilliardStep G p q₁) (h2 : BilliardStep G p q₂)
    (hr1 : q₁.IsRegular G) (hr2 : q₂.IsRegular G) : q₁ = q₂ := by
  rcases h1 with hccw1 | hcw1 <;> rcases h2 with hccw2 | hcw2
  · exact ((billiardStepCCW_iff_eq_billiardNextCCW G p q₁).mp hccw1).trans
      ((billiardStepCCW_iff_eq_billiardNextCCW G p q₂).mp hccw2).symm
  · have hlt1 : (G.sideLen p.side - p.pos) * sin p.angle <
        G.sideLen (p.side + 1) * sin q₁.angle := by
      have hp1 : q₁.pos < G.sideLen (p.side + 1) := hccw1.1 ▸ hr1.2.2.2
      rw [hccw1.2.2] at hp1
      exact (div_lt_iff₀ hr1.sin_angle_pos).mp hp1
    have hlt2 : p.pos * sin p.angle < G.sideLen (p.side - 1) * sin q₂.angle := by
      have hp2 : 0 < q₂.pos := hr2.2.2.1
      rw [hcw2.2.2, hcw2.1] at hp2
      exact (div_lt_iff₀ hr2.sin_angle_pos).mp (by linarith)
    exact absurd (ccw_cw_sum_contradiction hG hccw1 hcw2 (by linarith)) id
  · have hlt2 : (G.sideLen p.side - p.pos) * sin p.angle <
        G.sideLen (p.side + 1) * sin q₂.angle := by
      have hp2 : q₂.pos < G.sideLen (p.side + 1) := hccw2.1 ▸ hr2.2.2.2
      rw [hccw2.2.2] at hp2
      exact (div_lt_iff₀ hr2.sin_angle_pos).mp hp2
    have hlt1 : p.pos * sin p.angle < G.sideLen (p.side - 1) * sin q₁.angle := by
      have hp1 : 0 < q₁.pos := hr1.2.2.1
      rw [hcw1.2.2, hcw1.1] at hp1
      exact (div_lt_iff₀ hr1.sin_angle_pos).mp (by linarith)
    exact absurd (ccw_cw_sum_contradiction hG hccw2 hcw1 (by linarith)) id
  · exact ((billiardStepCW_iff_eq_billiardNextCW G p q₁).mp hcw1).trans
      ((billiardStepCW_iff_eq_billiardNextCW G p q₂).mp hcw2).symm

/-- If a regular point `p` has a singular transition `q₁` in the phase closure, then no transition
from `p` can be regular. -/
theorem not_isRegular_of_billiardStep_isSingular {G : TriBilliardGeom}
    (hG : IsEuclideanTriBilliard G) {p q₁ q₂ : BilliardPoint} (hp : p.IsRegular G)
    (h1 : BilliardStep G p q₁) (hb1 : q₁.InPhaseClosure G) (hs1 : q₁.IsSingular G)
    (h2 : BilliardStep G p q₂) : ¬ q₂.IsRegular G := by
  intro hr2
  rcases h1 with hccw1 | hcw1
  · have hq1_pos : 0 < q₁.pos := by
      rw [hccw1.2.2]
      exact div_pos (mul_pos (sub_pos.mpr hp.2.2.2) hp.sin_angle_pos) hb1.sin_angle_pos
    have hq1_eq : q₁.pos = G.sideLen (p.side + 1) := by
      rcases hs1 with h0 | hs
      · linarith
      · rwa [hccw1.1] at hs
    have heq1 : (G.sideLen p.side - p.pos) * sin p.angle =
        G.sideLen (p.side + 1) * sin q₁.angle := by
      rw [hccw1.2.2] at hq1_eq
      exact (div_eq_iff hb1.sin_angle_ne_zero).mp hq1_eq
    rcases h2 with hccw2 | hcw2
    · have hq : q₁ = q₂ := ((billiardStepCCW_iff_eq_billiardNextCCW G p q₁).mp hccw1).trans
        ((billiardStepCCW_iff_eq_billiardNextCCW G p q₂).mp hccw2).symm
      exact hr2.not_isSingular (hq ▸ hs1)
    · have hlt2 : p.pos * sin p.angle < G.sideLen (p.side - 1) * sin q₂.angle := by
        have hp2 : 0 < q₂.pos := hr2.2.2.1
        rw [hcw2.2.2, hcw2.1] at hp2
        exact (div_lt_iff₀ hr2.sin_angle_pos).mp (by linarith)
      exact ccw_cw_sum_contradiction hG hccw1 hcw2 (by linarith)
  · have hq1_lt : q₁.pos < G.sideLen (p.side - 1) := by
      rw [hcw1.2.2, hcw1.1]
      have hpos : 0 < p.pos * sin p.angle / sin q₁.angle :=
        div_pos (mul_pos hp.2.2.1 hp.sin_angle_pos) hb1.sin_angle_pos
      linarith
    have hq1_eq : q₁.pos = 0 := by
      rcases hs1 with h0 | hs
      · exact h0
      · rw [hcw1.1] at hs; linarith
    have heq1 : p.pos * sin p.angle = G.sideLen (p.side - 1) * sin q₁.angle := by
      rw [hcw1.2.2, hcw1.1] at hq1_eq
      exact (div_eq_iff hb1.sin_angle_ne_zero).mp (by linarith)
    rcases h2 with hccw2 | hcw2
    · have hlt2 : (G.sideLen p.side - p.pos) * sin p.angle <
          G.sideLen (p.side + 1) * sin q₂.angle := by
        have hp2 : q₂.pos < G.sideLen (p.side + 1) := hccw2.1 ▸ hr2.2.2.2
        rw [hccw2.2.2] at hp2
        exact (div_lt_iff₀ hr2.sin_angle_pos).mp hp2
      exact ccw_cw_sum_contradiction hG hccw2 hcw1 (by linarith)
    · have hq : q₁ = q₂ := ((billiardStepCW_iff_eq_billiardNextCW G p q₁).mp hcw1).trans
        ((billiardStepCW_iff_eq_billiardNextCW G p q₂).mp hcw2).symm
      exact hr2.not_isSingular (hq ▸ hs1)

/-- Concatenation of two finite regular orbits with matching junction point `orb₁ T₁ = orb₂ 0`. -/
theorem IsFiniteRegularOrbit.append {G : TriBilliardGeom} {T₁ T₂ : ℕ}
    {orb₁ orb₂ : ℕ → BilliardPoint} (h1 : IsFiniteRegularOrbit G T₁ orb₁)
    (h2 : IsFiniteRegularOrbit G T₂ orb₂) (hjoin : orb₁ T₁ = orb₂ 0) :
    IsFiniteRegularOrbit G (T₁ + T₂) (fun t ↦ if t ≤ T₁ then orb₁ t else orb₂ (t - T₁)) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only
    split_ifs with hle
    · exact h1.1 t hle
    · exact h2.1 (t - T₁) (by omega)
  · by_cases hlt : t < T₁
    · have hle1 : t ≤ T₁ := hlt.le
      have hle2 : t + 1 ≤ T₁ := Nat.succ_le_of_lt hlt
      simp only [hle1, ↓reduceIte, hle2]
      exact h1.2 t hlt
    · by_cases heq : t = T₁
      · subst heq
        have hnle : ¬ (t + 1 ≤ t) := by omega
        simp only [le_rfl, ↓reduceIte, hnle, hjoin, Nat.add_sub_cancel_left]
        exact h2.2 0 (by omega)
      · have hnle1 : ¬ (t ≤ T₁) := by omega
        have hnle2 : ¬ (t + 1 ≤ T₁) := by omega
        simp only [hnle1, ↓reduceIte, hnle2, show t + 1 - T₁ = t - T₁ + 1 by omega]
        exact h2.2 (t - T₁) (by omega)

/-- Any infinite regular orbit sharing its point at time `t₀` with the start of a finite regular
orbit agrees with that finite orbit for its full duration `T`. -/
theorem IsInfiniteRegularOrbit.eq_of_isFiniteRegularOrbit {G : TriBilliardGeom}
    (hG : IsEuclideanTriBilliard G) {T : ℕ} {orb seg : ℕ → BilliardPoint}
    (horb : IsInfiniteRegularOrbit G orb) (hseg : IsFiniteRegularOrbit G T seg) {t₀ : ℕ}
    (hinit : orb t₀ = seg 0) : ∀ j ≤ T, orb (t₀ + j) = seg j := by
  intro j hj
  induction j with
  | zero => simpa using hinit
  | succ j ih =>
    have hstep_orb : BilliardStep G (orb (t₀ + j)) (orb (t₀ + j + 1)) := horb.2 (t₀ + j)
    rw [ih (Nat.le_of_succ_le hj)] at hstep_orb
    exact billiardStep_unique_of_isRegular hG hstep_orb (hseg.2 j hj)
      (horb.1 (t₀ + j + 1)) (hseg.1 (j + 1) hj)

/-- Induced return map `x ↦ ((stepFn x).2 (stepFn x).1).pos` of a recurrent-block family. -/
noncomputable def concatRecurrentReturnMap (stepFn : ℝ → ℕ × (ℕ → BilliardPoint)) (x : ℝ) : ℝ :=
  ((stepFn x).2 (stepFn x).1).pos

theorem concatRecurrentReturnMap_def (stepFn : ℝ → ℕ × (ℕ → BilliardPoint)) (x : ℝ) :
    concatRecurrentReturnMap stepFn x = ((stepFn x).2 (stepFn x).1).pos := rfl

/-- Internal state `(blockIndex, basePos, offset)` tracking block concatenation along recurrent
orbit segments. -/
noncomputable def concatRecurrentState (stepFn : ℝ → ℕ × (ℕ → BilliardPoint)) (x₀ : ℝ) :
    ℕ → ℕ × ℝ × ℕ
  | 0 => (0, x₀, 0)
  | t + 1 =>
    let st := concatRecurrentState stepFn x₀ t
    if st.2.2 + 1 < (stepFn st.2.1).1 then (st.1, st.2.1, st.2.2 + 1)
    else (st.1 + 1, concatRecurrentReturnMap stepFn st.2.1, 0)

/-- Cumulative return time `retTime n` after `n` recurrent blocks starting from `x₀`. -/
noncomputable def concatRecurrentTime (stepFn : ℝ → ℕ × (ℕ → BilliardPoint)) (x₀ : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => concatRecurrentTime stepFn x₀ n +
      (stepFn ((concatRecurrentReturnMap stepFn)^[n] x₀)).1

@[simp, grind =]
theorem concatRecurrentTime_zero (stepFn : ℝ → ℕ × (ℕ → BilliardPoint)) (x₀ : ℝ) :
    concatRecurrentTime stepFn x₀ 0 = 0 := rfl

/-- Recurrence at `n + 1` for `Papers.arxiv_2406_17734.concatRecurrentTime`. -/
theorem concatRecurrentTime_succ (stepFn : ℝ → ℕ × (ℕ → BilliardPoint)) (x₀ : ℝ) (n : ℕ) :
    concatRecurrentTime stepFn x₀ (n + 1) = concatRecurrentTime stepFn x₀ n +
      (stepFn ((concatRecurrentReturnMap stepFn)^[n] x₀)).1 := rfl

/-- Infinite billiard orbit obtained by concatenating recurrent blocks from `stepFn` starting at
`x₀`. -/
noncomputable def concatRecurrentOrbit (stepFn : ℝ → ℕ × (ℕ → BilliardPoint)) (x₀ : ℝ) (t : ℕ) :
    BilliardPoint :=
  let st := concatRecurrentState stepFn x₀ t
  (stepFn st.2.1).2 st.2.2

theorem concatRecurrentOrbit_def (stepFn : ℝ → ℕ × (ℕ → BilliardPoint)) (x₀ : ℝ) (t : ℕ) :
    concatRecurrentOrbit stepFn x₀ t =
      (stepFn (concatRecurrentState stepFn x₀ t).2.1).2
        (concatRecurrentState stepFn x₀ t).2.2 := rfl

private lemma concatRecurrentState_mem {S : Set ℝ} {stepFn : ℝ → ℕ × (ℕ → BilliardPoint)}
    (hT : ∀ x ∈ S, 0 < (stepFn x).1)
    (hNext : ∀ x ∈ S, ((stepFn x).2 (stepFn x).1).pos ∈ S)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) :
    ∀ t, (concatRecurrentState stepFn x₀ t).2.1 ∈ S ∧
      (concatRecurrentState stepFn x₀ t).2.2 <
        (stepFn (concatRecurrentState stepFn x₀ t).2.1).1 := by
  intro t
  induction t with
  | zero => exact ⟨hx₀, hT x₀ hx₀⟩
  | succ t ih =>
    rcases ih with ⟨hx, _⟩
    simp only [concatRecurrentState]
    split_ifs with hlt
    · exact ⟨hx, hlt⟩
    · exact ⟨hNext _ hx, hT _ (hNext _ hx)⟩

private lemma iterate_mem_of_next {S : Set ℝ} (f : ℝ → ℝ) (hf : ∀ x ∈ S, f x ∈ S)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) : ∀ n, f^[n] x₀ ∈ S
  | 0 => hx₀
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact hf _ (iterate_mem_of_next f hf hx₀ n)

private lemma concatRecurrentState_add {S : Set ℝ} {stepFn : ℝ → ℕ × (ℕ → BilliardPoint)}
    (hT : ∀ x ∈ S, 0 < (stepFn x).1)
    (hNext : ∀ x ∈ S, ((stepFn x).2 (stepFn x).1).pos ∈ S)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) :
    ∀ n j, j < (stepFn ((concatRecurrentReturnMap stepFn)^[n] x₀)).1 →
      concatRecurrentState stepFn x₀ (concatRecurrentTime stepFn x₀ n + j) =
        (n, (concatRecurrentReturnMap stepFn)^[n] x₀, j) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hst := ih (Nat.lt_of_succ_lt hj)
      rw [concatRecurrentTime_zero, zero_add] at hst ⊢
      change concatRecurrentState stepFn x₀ (j + 1) = _
      rw [concatRecurrentState, hst]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  | succ n ih =>
    have hTn : 0 < (stepFn ((concatRecurrentReturnMap stepFn)^[n] x₀)).1 :=
      hT _ (iterate_mem_of_next _ hNext hx₀ n)
    have hbase := ih ((stepFn ((concatRecurrentReturnMap stepFn)^[n] x₀)).1 - 1)
      (Nat.sub_lt hTn zero_lt_one)
    have htime : concatRecurrentTime stepFn x₀ (n + 1) =
        concatRecurrentTime stepFn x₀ n +
          ((stepFn ((concatRecurrentReturnMap stepFn)^[n] x₀)).1 - 1) + 1 := by
      rw [concatRecurrentTime_succ]
      omega
    have hzero : concatRecurrentState stepFn x₀ (concatRecurrentTime stepFn x₀ (n + 1)) =
        (n + 1, (concatRecurrentReturnMap stepFn)^[n + 1] x₀, 0) := by
      rw [htime, concatRecurrentState, hbase]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Function.iterate_succ_apply']
    intro j hj
    induction j with
    | zero => simpa using hzero
    | succ j ihj =>
      have hst := ihj (Nat.lt_of_succ_lt hj)
      rw [← Nat.add_assoc, concatRecurrentState, hst]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]

/-- Concatenating recurrent regular blocks in `S` produces an infinite regular billiard orbit. -/
theorem isInfiniteRegularOrbit_concatRecurrentOrbit {G : TriBilliardGeom} {S : Set ℝ}
    {k₀ : ZMod 3} {φ₀ : ℝ} {stepFn : ℝ → ℕ × (ℕ → BilliardPoint)}
    (hT : ∀ x ∈ S, 0 < (stepFn x).1)
    (hOrb : ∀ x ∈ S, IsRecurrentRegularOrbit G (stepFn x).1 (stepFn x).2)
    (hInit : ∀ x ∈ S, (stepFn x).2 0 = ⟨k₀, φ₀, x⟩)
    (hNext : ∀ x ∈ S, ((stepFn x).2 (stepFn x).1).pos ∈ S)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) :
    IsInfiniteRegularOrbit G (concatRecurrentOrbit stepFn x₀) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨hx, hj⟩ := concatRecurrentState_mem hT hNext hx₀ t
    rw [concatRecurrentOrbit_def]
    exact (hOrb _ hx).2.1.1 _ hj.le
  · obtain ⟨hx, hj⟩ := concatRecurrentState_mem hT hNext hx₀ t
    rw [concatRecurrentOrbit_def, concatRecurrentOrbit_def]
    dsimp only [concatRecurrentState]
    split_ifs with hlt
    · exact (hOrb _ hx).2.1.2 _ hj
    · have hj_eq : (concatRecurrentState stepFn x₀ t).2.2 + 1 =
          (stepFn (concatRecurrentState stepFn x₀ t).2.1).1 := by omega
      have hstep := (hOrb _ hx).2.1.2 _ hj
      rw [hj_eq] at hstep
      have hrec := hOrb _ hx
      have hend : (stepFn (concatRecurrentState stepFn x₀ t).2.1).2
          (stepFn (concatRecurrentState stepFn x₀ t).2.1).1 =
          ⟨k₀, φ₀, concatRecurrentReturnMap stepFn (concatRecurrentState stepFn x₀ t).2.1⟩ := by
        ext <;> [rw [hrec.2.2.1, hInit _ hx]; rw [hrec.2.2.2, hInit _ hx]; rfl]
      dsimp only
      change BilliardStep G _ ((stepFn (concatRecurrentReturnMap stepFn _)).2 0)
      rwa [concatRecurrentReturnMap_def, hInit _ (hNext _ hx), ← concatRecurrentReturnMap_def,
        ← hend]

/-- Evaluation of `concatRecurrentOrbit` along block `n` for offsets `j ≤ T_n`. -/
theorem concatRecurrentOrbit_add {G : TriBilliardGeom} {S : Set ℝ}
    {k₀ : ZMod 3} {φ₀ : ℝ} {stepFn : ℝ → ℕ × (ℕ → BilliardPoint)}
    (hT : ∀ x ∈ S, 0 < (stepFn x).1)
    (hOrb : ∀ x ∈ S, IsRecurrentRegularOrbit G (stepFn x).1 (stepFn x).2)
    (hInit : ∀ x ∈ S, (stepFn x).2 0 = ⟨k₀, φ₀, x⟩)
    (hNext : ∀ x ∈ S, ((stepFn x).2 (stepFn x).1).pos ∈ S)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) (n j : ℕ)
    (hj : j ≤ (stepFn ((concatRecurrentReturnMap stepFn)^[n] x₀)).1) :
    concatRecurrentOrbit stepFn x₀ (concatRecurrentTime stepFn x₀ n + j) =
      (stepFn ((concatRecurrentReturnMap stepFn)^[n] x₀)).2 j := by
  rcases lt_or_eq_of_le hj with hlt | heq
  · rw [concatRecurrentOrbit_def, concatRecurrentState_add hT hNext hx₀ n j hlt]
  · rw [heq, ← concatRecurrentTime_succ, ← Nat.add_zero (concatRecurrentTime stepFn x₀ (n + 1))]
    have hn_mem := iterate_mem_of_next (concatRecurrentReturnMap stepFn) hNext hx₀ n
    have hn1_mem := iterate_mem_of_next (concatRecurrentReturnMap stepFn) hNext hx₀ (n + 1)
    rw [concatRecurrentOrbit_def, concatRecurrentState_add hT hNext hx₀ (n + 1) 0 (hT _ hn1_mem),
      hInit _ hn1_mem]
    have hrec := hOrb _ hn_mem
    ext
    · rw [hrec.2.2.1, hInit _ hn_mem]
    · rw [hrec.2.2.2, hInit _ hn_mem]
    · simp [concatRecurrentReturnMap, Function.iterate_succ_apply']

/-- At cumulative return times `concatRecurrentTime stepFn x₀ n`, `concatRecurrentOrbit` sits at
`⟨k₀, φ₀, (concatRecurrentReturnMap stepFn)^[n] x₀⟩`. -/
theorem concatRecurrentOrbit_concatRecurrentTime {G : TriBilliardGeom} {S : Set ℝ}
    {k₀ : ZMod 3} {φ₀ : ℝ} {stepFn : ℝ → ℕ × (ℕ → BilliardPoint)}
    (hT : ∀ x ∈ S, 0 < (stepFn x).1)
    (hOrb : ∀ x ∈ S, IsRecurrentRegularOrbit G (stepFn x).1 (stepFn x).2)
    (hInit : ∀ x ∈ S, (stepFn x).2 0 = ⟨k₀, φ₀, x⟩)
    (hNext : ∀ x ∈ S, ((stepFn x).2 (stepFn x).1).pos ∈ S)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) (n : ℕ) :
    concatRecurrentOrbit stepFn x₀ (concatRecurrentTime stepFn x₀ n) =
      ⟨k₀, φ₀, (concatRecurrentReturnMap stepFn)^[n] x₀⟩ := by
  have hn_mem := iterate_mem_of_next (concatRecurrentReturnMap stepFn) hNext hx₀ n
  rw [← Nat.add_zero (concatRecurrentTime stepFn x₀ n),
    concatRecurrentOrbit_add hT hOrb hInit hNext hx₀ n 0 (Nat.zero_le _), hInit _ hn_mem]

/-- Existence of an infinite regular orbit and strictly increasing return times assembled from
recurrent regular blocks over an invariant set `S`. -/
theorem exists_infiniteRegularOrbit_of_recurrent_blocks {G : TriBilliardGeom} {S : Set ℝ}
    {k₀ : ZMod 3} {φ₀ : ℝ} {stepFn : ℝ → ℕ × (ℕ → BilliardPoint)}
    (hT : ∀ x ∈ S, 0 < (stepFn x).1)
    (hOrb : ∀ x ∈ S, IsRecurrentRegularOrbit G (stepFn x).1 (stepFn x).2)
    (hInit : ∀ x ∈ S, (stepFn x).2 0 = ⟨k₀, φ₀, x⟩)
    (hNext : ∀ x ∈ S, ((stepFn x).2 (stepFn x).1).pos ∈ S)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) :
    ∃ orb : ℕ → BilliardPoint, ∃ retTime : ℕ → ℕ,
      IsInfiniteRegularOrbit G orb ∧ orb 0 = ⟨k₀, φ₀, x₀⟩ ∧
      StrictMono retTime ∧ retTime 0 = 0 ∧
      ∀ n, orb (retTime n) = ⟨k₀, φ₀, ((fun y ↦ ((stepFn y).2 (stepFn y).1).pos)^[n] x₀)⟩ := by
  refine ⟨concatRecurrentOrbit stepFn x₀, concatRecurrentTime stepFn x₀,
    isInfiniteRegularOrbit_concatRecurrentOrbit hT hOrb hInit hNext hx₀, ?_, ?_, rfl, ?_⟩
  · simpa using concatRecurrentOrbit_concatRecurrentTime hT hOrb hInit hNext hx₀ 0
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [concatRecurrentTime_succ]
    exact Nat.lt_add_of_pos_right (hT _ (iterate_mem_of_next _ hNext hx₀ n))
  · intro n
    exact concatRecurrentOrbit_concatRecurrentTime hT hOrb hInit hNext hx₀ n

end BilliardDynamics

/-! ### Symmetry transformations and Lemma 9 -/

section Symmetry

/-- Spatial reflection across the triangle's symmetry axis:
`[k, φ, x] ↦ [billiardAdjSide k, π - φ, s_k - x]`. -/
noncomputable def BilliardPoint.reflect (G : TriBilliardGeom) (p : BilliardPoint) :
    BilliardPoint :=
  ⟨billiardAdjSide p.side, π - p.angle, G.sideLen p.side - p.pos⟩
theorem BilliardPoint.reflect_def (G : TriBilliardGeom) (p : BilliardPoint) :
    p.reflect G = ⟨billiardAdjSide p.side, π - p.angle, G.sideLen p.side - p.pos⟩ := rfl
@[simp, grind =] theorem BilliardPoint.reflect_side (G : TriBilliardGeom) (p : BilliardPoint) :
    (p.reflect G).side = billiardAdjSide p.side := rfl
@[simp, grind =] theorem BilliardPoint.reflect_angle (G : TriBilliardGeom) (p : BilliardPoint) :
    (p.reflect G).angle = π - p.angle := rfl
@[simp, grind =] theorem BilliardPoint.reflect_pos (G : TriBilliardGeom) (p : BilliardPoint) :
    (p.reflect G).pos = G.sideLen p.side - p.pos := rfl

/-- Time-reversal transformation on phase-space points: `[k, φ, x] ↦ [k, π - φ, x]`. -/
noncomputable def BilliardPoint.timeReverse (p : BilliardPoint) : BilliardPoint :=
  ⟨p.side, π - p.angle, p.pos⟩
theorem BilliardPoint.timeReverse_def (p : BilliardPoint) :
    p.timeReverse = ⟨p.side, π - p.angle, p.pos⟩ := rfl
@[simp, grind =] theorem BilliardPoint.timeReverse_side (p : BilliardPoint) :
    p.timeReverse.side = p.side := rfl
@[simp, grind =] theorem BilliardPoint.timeReverse_angle (p : BilliardPoint) :
    p.timeReverse.angle = π - p.angle := rfl
@[simp, grind =] theorem BilliardPoint.timeReverse_pos (p : BilliardPoint) :
    p.timeReverse.pos = p.pos := rfl

/-- Combined reflection and time-reversal transformation:
`[k, φ, x] ↦ [billiardAdjSide k, φ, s_k - x]`. -/
def BilliardPoint.symmRev (G : TriBilliardGeom) (p : BilliardPoint) : BilliardPoint :=
  ⟨billiardAdjSide p.side, p.angle, G.sideLen p.side - p.pos⟩
theorem BilliardPoint.symmRev_def (G : TriBilliardGeom) (p : BilliardPoint) :
    p.symmRev G = ⟨billiardAdjSide p.side, p.angle, G.sideLen p.side - p.pos⟩ := rfl
@[simp, grind =] theorem BilliardPoint.symmRev_side (G : TriBilliardGeom) (p : BilliardPoint) :
    (p.symmRev G).side = billiardAdjSide p.side := rfl
@[simp, grind =] theorem BilliardPoint.symmRev_angle (G : TriBilliardGeom) (p : BilliardPoint) :
    (p.symmRev G).angle = p.angle := rfl
@[simp, grind =] theorem BilliardPoint.symmRev_pos (G : TriBilliardGeom) (p : BilliardPoint) :
    (p.symmRev G).pos = G.sideLen p.side - p.pos := rfl

/-- `BilliardPoint.symmRev` equals `timeReverse ∘ reflect`. -/
theorem BilliardPoint.symmRev_eq_timeReverse_reflect (G : TriBilliardGeom) (p : BilliardPoint) :
    p.symmRev G = (p.reflect G).timeReverse := by ext <;> simp

/-- Time-reversed reflected orbit `t ↦ (orb (T - t)).symmRev G` of length `T`. -/
def reverseSymmOrbit (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) (t : ℕ) :
    BilliardPoint :=
  (orb (T - t)).symmRev G
theorem reverseSymmOrbit_def (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) (t : ℕ) :
    reverseSymmOrbit G T orb t = (orb (T - t)).symmRev G := rfl
@[simp, grind =]
theorem reverseSymmOrbit_apply (G : TriBilliardGeom) (T : ℕ) (orb : ℕ → BilliardPoint) (t : ℕ) :
    reverseSymmOrbit G T orb t = (orb (T - t)).symmRev G := rfl

private lemma symmRev_isRegular {G : TriBilliardGeom} (hG : IsSymmetricTriBilliard G)
    {p : BilliardPoint} (hp : p.IsRegular G) : (p.symmRev G).IsRegular G := by
  refine ⟨hp.1, hp.2.1, sub_pos.mpr hp.2.2.2, ?_⟩
  rw [BilliardPoint.symmRev_side, BilliardPoint.symmRev_pos, hG.sideLen_adj]
  linarith [hp.2.2.1]

private lemma billiardAdjSide_add_one_sub_one (k : ZMod 3) :
    billiardAdjSide (k + 1) - 1 = billiardAdjSide (k - 1) := by
  rcases zmod3_eq k with rfl | rfl | rfl <;> rfl

private lemma billiardAdjSide_sub_one_add_one (k : ZMod 3) :
    billiardAdjSide (k - 1) + 1 = billiardAdjSide (k + 1) := by
  rcases zmod3_eq k with rfl | rfl | rfl <;> rfl

private lemma symmRev_billiardStep {G : TriBilliardGeom} (hG : IsSymmetricTriBilliard G)
    {p q : BilliardPoint} (hp : p.IsRegular G) (hq : q.IsRegular G)
    (hstep : BilliardStep G p q) : BilliardStep G (q.symmRev G) (p.symmRev G) := by
  have hsinp := hp.sin_angle_ne_zero
  have hsinq := hq.sin_angle_ne_zero
  rcases hstep with hccw | hcw
  · left
    refine ⟨by simp [hccw.1, billiardAdjSide_add_one], ?_, ?_⟩
    · have hadj : billiardAdjSide q.side - 1 = billiardAdjSide (p.side - 1) := by
        rw [hccw.1, billiardAdjSide_add_one_sub_one]
      simp only [BilliardPoint.symmRev_angle, BilliardPoint.symmRev_side, hadj, hG.innerAngle_adj]
      linarith [hccw.2.1]
    · simp only [BilliardPoint.symmRev_pos, BilliardPoint.symmRev_side, BilliardPoint.symmRev_angle,
        hG.sideLen_adj]
      rw [hccw.2.2]; field_simp [hsinp, hsinq]; ring
  · right
    refine ⟨by simp [hcw.1, billiardAdjSide_sub_one], ?_, ?_⟩
    · have hadj : billiardAdjSide q.side + 1 = billiardAdjSide (p.side + 1) := by
        rw [hcw.1, billiardAdjSide_sub_one_add_one]
      simp only [BilliardPoint.symmRev_angle, BilliardPoint.symmRev_side, hadj, hG.innerAngle_adj]
      linarith [hcw.2.1]
    · simp only [BilliardPoint.symmRev_pos, BilliardPoint.symmRev_side, BilliardPoint.symmRev_angle,
        hG.sideLen_adj]
      rw [hcw.2.2, hcw.1]; field_simp [hsinp, hsinq]; ring

/-- In a symmetric triangular billiard, reversing and reflecting a finite regular orbit of length
`T` yields another finite regular orbit of length `T`. -/
theorem isFiniteRegularOrbit_reverseSymmOrbit {G : TriBilliardGeom}
    (hG : IsSymmetricTriBilliard G) {T : ℕ} {orb : ℕ → BilliardPoint}
    (horb : IsFiniteRegularOrbit G T orb) :
    IsFiniteRegularOrbit G T (reverseSymmOrbit G T orb) := by
  refine ⟨fun t ht ↦ symmRev_isRegular hG (horb.1 (T - t) (Nat.sub_le T t)), fun t ht ↦ ?_⟩
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  simpa only [reverseSymmOrbit_apply, hsub] using symmRev_billiardStep hG
    (horb.1 (T - (t + 1)) (by omega)) (horb.1 (T - (t + 1) + 1) (by omega))
    (horb.2 (T - (t + 1)) (by omega))

end Symmetry

end Papers.arxiv_2406_17734

end
