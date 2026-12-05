module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Joseph Cooper, Kareem Jaber,
   Raul Marquez, Steven J. Miller, "Variants of Conway Checkers and k-nacci Jumping",
   arXiv:2408.08856, https://arxiv.org/abs/2408.08856. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Definitions and Preliminaries for Variants of Conway Checkers

This module formalizes the foundational definitions and Section 2 preliminaries from
Bruda, Cooper, Jaber, Marquez, and Miller, *Variants of Conway Checkers and $k$-nacci Jumping*
(`arXiv:2408.08856`):

* `taxicabDist`: Definition 2.1, taxicab distance
  $d(x, T) = \sum_{i=1}^d |x_i - T_i|$ on $\mathbb{Z}^d$.
* `Board`, `IsAxialUnitVec`, `Move`, `Reachable`, `initialBoard`: boardstates and moves in the
  Conway $(m, k, d)$-game on $\mathbb{Z}^d$.
* `boardEnergy`: Definition 2.2, the energy $\sum_{x \in \mathbb{Z}^d} B(x) f(x)$ of a
  boardstate $B$ with respect to a weight function $f : \mathbb{Z}^d \to \mathbb{R}$.
* `IsPagodaFunction`: Definition 2.3, pagoda functions on $\mathbb{Z}^d$ whose board energy is
  non-increasing under every legal move.
* `not_reachable_of_boardEnergy_gt` and `not_reachable_of_infinite_removed`: Theorem 2.4, the
  two fundamental conditions for a target
  boardstate to be unattainable in finitely many moves, together with the strict single-square
  bound `checker_mul_pagoda_lt_initial_boardEnergy`.
* `RowAttainable` and `maxRowAttainable`: Definition 2.9, attainability of row $n$ and the
  maximum attainable row $n_M$.
-/

public section

namespace Papers.arxiv_2408_08856

open Finset

/-- A boardstate on $\mathbb{Z}^d$ assigns a non-negative integer number of checkers to each
lattice cell $x \in \mathbb{Z}^d$. -/
abbrev Board (d : ℕ) := (Fin d → ℤ) → ℕ

/-- **Definition 2.1**: Given a point $T \in \mathbb{Z}^d$, the taxicab distance
$d(x, T) = \sum_{i=1}^d |x_i - T_i|$ between $x$ and $T$. -/
def taxicabDist {d : ℕ} (x T : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (x i - T i).natAbs

theorem taxicabDist_def {d : ℕ} (x T : Fin d → ℤ) :
    taxicabDist x T = ∑ i : Fin d, (x i - T i).natAbs := by rfl

@[simp]
theorem taxicabDist_self {d : ℕ} (x : Fin d → ℤ) : taxicabDist x x = 0 := by
  simp [taxicabDist]

theorem taxicabDist_comm {d : ℕ} (x y : Fin d → ℤ) :
    taxicabDist x y = taxicabDist y x := by
  unfold taxicabDist
  refine sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

theorem taxicabDist_triangle {d : ℕ} (x y z : Fin d → ℤ) :
    taxicabDist x z ≤ taxicabDist x y + taxicabDist y z := by
  unfold taxicabDist
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [h]
  exact Int.natAbs_add_le (x i - y i) (y i - z i)

theorem taxicabDist_cast_int {d : ℕ} (x T : Fin d → ℤ) :
    (taxicabDist x T : ℤ) = ∑ i : Fin d, |x i - T i| := by
  unfold taxicabDist
  push_cast
  rfl

/-- A vector $v \in \mathbb{Z}^d$ is an axial unit step if $v = \pm e_i$ for some coordinate
$i \in \{1, \dots, d\}$. -/
def IsAxialUnitVec {d : ℕ} [DecidableEq (Fin d)] (v : Fin d → ℤ) : Prop :=
  ∃ (i : Fin d) (s : ℤ), (s = 1 ∨ s = -1) ∧ v = Pi.single i s

theorem isAxialUnitVec_iff {d : ℕ} [DecidableEq (Fin d)] (v : Fin d → ℤ) :
    IsAxialUnitVec v ↔ ∃ (i : Fin d) (s : ℤ), (s = 1 ∨ s = -1) ∧ v = Pi.single i s := by
  rfl

theorem taxicabDist_of_isAxialUnitVec {d : ℕ} [DecidableEq (Fin d)] {v : Fin d → ℤ}
    (hv : IsAxialUnitVec v) (x : Fin d → ℤ) :
    taxicabDist (x + v) x = 1 := by
  rcases hv with ⟨i, s, hs, rfl⟩
  unfold taxicabDist
  have hsub : ∀ j : Fin d,
      (x + (Pi.single i s : Fin d → ℤ)) j - x j = (Pi.single i s : Fin d → ℤ) j := by
    intro j
    simp
  simp_rw [hsub]
  rw [Fintype.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    rcases hs with rfl | rfl <;> rfl
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

theorem taxicabDist_zsmul_isAxialUnitVec {d : ℕ} [DecidableEq (Fin d)] {v : Fin d → ℤ}
    (hv : IsAxialUnitVec v) (x : Fin d → ℤ) (m : ℤ) :
    taxicabDist (x + m • v) x = m.natAbs := by
  rcases hv with ⟨i, s, hs, rfl⟩
  unfold taxicabDist
  have hsub : ∀ j : Fin d,
      (x + m • (Pi.single i s : Fin d → ℤ)) j - x j =
        m * (Pi.single i s : Fin d → ℤ) j := by
    intro j
    simp
  simp_rw [hsub]
  rw [Fintype.sum_eq_single i]
  · simp only [Pi.single_eq_same, Int.natAbs_mul]
    rcases hs with rfl | rfl <;> simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

theorem taxicabDist_add_zsmul_le {d : ℕ} [DecidableEq (Fin d)] {v : Fin d → ℤ}
    (hv : IsAxialUnitVec v) (x T : Fin d → ℤ) (j k : ℕ) (hjk : j ≤ k) :
    taxicabDist (x + (j : ℤ) • v) T ≤ taxicabDist (x + (k : ℤ) • v) T + (k - j) := by
  have h1 := taxicabDist_triangle (x + (j : ℤ) • v) (x + (k : ℤ) • v) T
  have h2 : (x + (j : ℤ) • v) = (x + (k : ℤ) • v) + (-((k - j : ℕ) : ℤ)) • v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hkj : (j : ℤ) = (k : ℤ) - ((k - j : ℕ) : ℤ) := by omega
    rw [hkj]
    ring
  have h3 : taxicabDist (x + (j : ℤ) • v) (x + (k : ℤ) • v) = k - j := by
    conv_lhs => rw [h2]
    rw [taxicabDist_zsmul_isAxialUnitVec hv (x + (k : ℤ) • v) (-((k - j : ℕ) : ℤ))]
    simp
  omega

/-- The $k+1$ squares $x, x + v, \dots, x + k v$ along an axial unit vector $v$ are pairwise
distinct. -/
theorem add_zsmul_injective_of_isAxialUnitVec {d : ℕ} [DecidableEq (Fin d)] {v : Fin d → ℤ}
    (hv : IsAxialUnitVec v) (x : Fin d → ℤ) :
    Function.Injective (fun j : ℤ => x + j • v) := by
  rcases hv with ⟨i, s, hs, rfl⟩
  intro a b hab
  have h := congr_fun hab i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    add_right_inj] at h
  rcases hs with rfl | rfl <;> omega

/-- The updated boardstate after a single $k$-nacci jump from $x$ in direction $v$:
$1$ checker is removed from each of $x, x + v, \dots, x + (k-1)v$, and $1$ checker is added to
$x + k v$. -/
def moveBoard {d : ℕ} (k : ℕ) (B : Board d)
    (x v : Fin d → ℤ) (y : Fin d → ℤ) : ℕ :=
  if y = x + (k : ℤ) • v then B y + 1
  else if ∃ j < k, y = x + (j : ℤ) • v then B y - 1
  else B y

theorem moveBoard_def {d : ℕ} (k : ℕ) (B : Board d)
    (x v y : Fin d → ℤ) :
    moveBoard k B x v y =
      if y = x + (k : ℤ) • v then B y + 1
      else if ∃ j < k, y = x + (j : ℤ) • v then B y - 1
      else B y := by rfl

theorem moveBoard_land {d : ℕ} (k : ℕ) (B : Board d)
    (x v : Fin d → ℤ) :
    moveBoard k B x v (x + (k : ℤ) • v) = B (x + (k : ℤ) • v) + 1 := by
  simp [moveBoard]

theorem moveBoard_step {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} (B : Board d)
    {x v : Fin d → ℤ} (hv : IsAxialUnitVec v) {j : ℕ} (hj : j < k) :
    moveBoard k B x v (x + (j : ℤ) • v) = B (x + (j : ℤ) • v) - 1 := by
  unfold moveBoard
  have hne : x + (j : ℤ) • v ≠ x + (k : ℤ) • v := by
    intro h
    have := add_zsmul_injective_of_isAxialUnitVec hv x h
    omega
  have hex : ∃ i < k, x + (j : ℤ) • v = x + (i : ℤ) • v := ⟨j, hj, rfl⟩
  rw [ite_eq_right hne, ite_eq_left hex]

theorem moveBoard_other {d : ℕ} (k : ℕ) (B : Board d)
    (x v y : Fin d → ℤ) (h : ∀ j ≤ k, y ≠ x + (j : ℤ) • v) :
    moveBoard k B x v y = B y := by
  unfold moveBoard
  have h1 : y ≠ x + (k : ℤ) • v := h k le_rfl
  have h2 : ¬ ∃ j < k, y = x + (j : ℤ) • v := by
    rintro ⟨j, hj, rfl⟩
    exact h j (Nat.le_of_lt hj) rfl
  rw [ite_eq_right h1, ite_eq_right h2]

/-- A single legal move in the $k$-jumping Conway game on $\mathbb{Z}^d$: a checker at $x$
jumps over $k - 1$ checkers at $x + v, \dots, x + (k-1)v$ along an axial unit vector $v$ and
lands at $x + k v$, removing a checker from each of $x, \dots, x + (k-1)v$. -/
def Move {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (B B' : Board d) : Prop :=
  2 ≤ k ∧ ∃ (x v : Fin d → ℤ), IsAxialUnitVec v ∧
    (∀ j < k, 1 ≤ B (x + (j : ℤ) • v)) ∧
    B' = moveBoard k B x v

theorem move_iff {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (B B' : Board d) :
    Move k B B' ↔ 2 ≤ k ∧ ∃ (x v : Fin d → ℤ), IsAxialUnitVec v ∧
      (∀ j < k, 1 ≤ B (x + (j : ℤ) • v)) ∧ B' = moveBoard k B x v := by
  rfl

/-- `Reachable k B₀ B` holds if boardstate $B$ can be reached from initial boardstate $B_0$
in finitely many moves of the $k$-jumping game. -/
def Reachable {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (B₀ B : Board d) : Prop :=
  Relation.ReflTransGen (Move k) B₀ B

theorem reachable_def {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (B₀ B : Board d) :
    Reachable k B₀ B = Relation.ReflTransGen (Move k) B₀ B := by rfl

@[simp]
theorem reachable_refl {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (B : Board d) :
    Reachable k B B :=
  Relation.ReflTransGen.refl

theorem Reachable.trans {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {B₀ B₁ B₂ : Board d}
    (h1 : Reachable k B₀ B₁) (h2 : Reachable k B₁ B₂) : Reachable k B₀ B₂ :=
  Relation.ReflTransGen.trans h1 h2

theorem Move.reachable {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {B B' : Board d}
    (h : Move k B B') : Reachable k B B' :=
  Relation.ReflTransGen.single h

/-- Adding extra checkers $C$ to a boardstate preserves the validity of any single move. -/
theorem Move.add_right {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {B B' : Board d}
    (h : Move k B B') (C : Board d) : Move k (B + C) (B' + C) := by
  rcases h with ⟨hk, x, v, hv, hB, rfl⟩
  refine ⟨hk, x, v, hv, fun j hj => ?_, ?_⟩
  · exact le_trans (hB j hj) (Nat.le_add_right _ _)
  · ext y
    simp only [Pi.add_apply, moveBoard]
    split_ifs with h1 h2
    · omega
    · rcases h2 with ⟨j, hj, rfl⟩
      have hpos := hB j hj
      omega
    · rfl

/-- Superposition of reachable states: if $A_1'$ is reachable from $A_1$ and $A_2'$ is reachable
from $A_2$, then $A_1' + A_2'$ is reachable from $A_1 + A_2$. -/
theorem Reachable.add {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {A₁ A₁' A₂ A₂' : Board d}
    (h1 : Reachable k A₁ A₁') (h2 : Reachable k A₂ A₂') :
    Reachable k (A₁ + A₂) (A₁' + A₂') := by
  have h1' : Reachable k (A₁ + A₂) (A₁' + A₂) := by
    induction h1 with
    | refl => exact reachable_refl k _
    | tail _ hstep ih => exact ih.trans (hstep.add_right A₂).reachable
  have h2' : Reachable k (A₁' + A₂) (A₁' + A₂') := by
    rw [add_comm A₁' A₂, add_comm A₁' A₂']
    induction h2 with
    | refl => exact reachable_refl k _
    | tail _ hstep ih => exact ih.trans (hstep.add_right A₁').reachable
  exact h1'.trans h2'

/-- A single move changes the checker count on at most $k + 1$ squares. -/
theorem Move.finite_diff {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {B B' : Board d}
    (h : Move k B B') : {y : Fin d → ℤ | B' y ≠ B y}.Finite := by
  rcases h with ⟨_, x, v, _, _, rfl⟩
  refine ((Finset.range (k + 1)).image (fun j : ℕ => x + (j : ℤ) • v)).finite_toSet.subset ?_
  intro y hy
  rw [Set.mem_ofPred] at hy
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  by_contra hnot
  apply hy
  apply moveBoard_other
  intro j hj hEq
  exact hnot ⟨j, Nat.lt_succ_of_le hj, hEq.symm⟩

/-- Any boardstate reachable in finitely many moves from $B_0$ differs from $B_0$ on only finitely
many squares. -/
theorem Reachable.finite_diff {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {B₀ B : Board d}
    (h : Reachable k B₀ B) : {y : Fin d → ℤ | B y ≠ B₀ y}.Finite := by
  induction h with
  | refl => simp
  | @tail B₁ B₂ _ hstep ih =>
    refine (ih.union hstep.finite_diff).subset ?_
    intro y hy
    rw [Set.mem_ofPred] at hy
    simp only [Set.mem_union, Set.mem_ofPred]
    by_cases h1 : B₁ y = B₀ y
    · right; rw [h1]; exact hy
    · left; exact h1

/-- **Definition 2.2**: Given a function $f : \mathbb{Z}^d \to \mathbb{R}$, the energy of a
boardstate $B$ with respect to $f$ is the sum of $f$ applied to each checker's square. -/
noncomputable def boardEnergy {d : ℕ} (f : (Fin d → ℤ) → ℝ) (B : Board d) : ℝ :=
  ∑' x : Fin d → ℤ, (B x : ℝ) * f x

theorem boardEnergy_def {d : ℕ} (f : (Fin d → ℤ) → ℝ) (B : Board d) :
    boardEnergy f B = ∑' x : Fin d → ℤ, (B x : ℝ) * f x := by rfl

/-- Under a single move $B \to B'$ from $x$ along $v$, summability with respect to $f$ is
preserved and the change in energy is $f(x + k v) - \sum_{j=0}^{k-1} f(x + j v)$. -/
theorem moveBoard_boardEnergy_sub {d : ℕ} [DecidableEq (Fin d)] {k : ℕ}
    (f : (Fin d → ℤ) → ℝ) (B : Board d) {x v : Fin d → ℤ}
    (hv : IsAxialUnitVec v) (hB : ∀ j < k, 1 ≤ B (x + (j : ℤ) • v))
    (hsum : Summable (fun y : Fin d → ℤ => (B y : ℝ) * f y)) :
    Summable (fun y : Fin d → ℤ => (moveBoard k B x v y : ℝ) * f y) ∧
      boardEnergy f (moveBoard k B x v) - boardEnergy f B =
        f (x + (k : ℤ) • v) - ∑ j ∈ Finset.range k, f (x + (j : ℤ) • v) := by
  let S : Finset (Fin d → ℤ) := (Finset.range (k + 1)).image (fun j : ℕ => x + (j : ℤ) • v)
  have hdiff : ∀ y ∉ S, (moveBoard k B x v y : ℝ) * f y = (B y : ℝ) * f y := by
    intro y hy
    rw [moveBoard_other]
    intro j hj hEq
    apply hy
    simp only [S, Finset.mem_image, Finset.mem_range]
    exact ⟨j, Nat.lt_succ_of_le hj, hEq.symm⟩
  have hzero : ∀ y ∉ S,
      (moveBoard k B x v y : ℝ) * f y - (B y : ℝ) * f y = 0 := by
    intro y hy
    rw [hdiff y hy, sub_self]
  have hsum_sub :
      Summable (fun y : Fin d → ℤ => (moveBoard k B x v y : ℝ) * f y - (B y : ℝ) * f y) :=
    summable_of_ne_finset_zero hzero
  have hsum' : Summable (fun y : Fin d → ℤ => (moveBoard k B x v y : ℝ) * f y) := by
    have hEq : (fun y : Fin d → ℤ => (moveBoard k B x v y : ℝ) * f y) =
        fun y => ((moveBoard k B x v y : ℝ) * f y - (B y : ℝ) * f y) + (B y : ℝ) * f y := by
      ext y; ring
    rw [hEq]
    exact hsum_sub.add hsum
  refine ⟨hsum', ?_⟩
  unfold boardEnergy
  rw [← Summable.tsum_sub hsum' hsum]
  rw [tsum_eq_sum hzero]
  have hinj : Set.InjOn (fun j : ℕ => x + (j : ℤ) • v) (Finset.range (k + 1)) := by
    intro a _ b _ hab
    exact Int.ofNat.inj (add_zsmul_injective_of_isAxialUnitVec hv x hab)
  rw [Finset.sum_image hinj, Finset.sum_range_succ]
  have hland : (moveBoard k B x v (x + (k : ℤ) • v) : ℝ) * f (x + (k : ℤ) • v) -
      (B (x + (k : ℤ) • v) : ℝ) * f (x + (k : ℤ) • v) = f (x + (k : ℤ) • v) := by
    rw [moveBoard_land]
    push_cast
    ring
  have hsteps : ∑ j ∈ Finset.range k,
      ((moveBoard k B x v (x + (j : ℤ) • v) : ℝ) * f (x + (j : ℤ) • v) -
        (B (x + (j : ℤ) • v) : ℝ) * f (x + (j : ℤ) • v)) =
      - ∑ j ∈ Finset.range k, f (x + (j : ℤ) • v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < k := Finset.mem_range.mp hj
    rw [moveBoard_step B hv hj']
    have hpos := hB j hj'
    rw [Nat.cast_sub hpos]
    push_cast
    ring
  rw [hland, hsteps]
  ring

/-- **Definition 2.3**: A function $p : \mathbb{Z}^d \to \mathbb{R}$ is called a *pagoda function*
if the energy of the board with respect to $p$ is non-increasing for any possible move. -/
def IsPagodaFunction {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (p : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ B B' : Board d, Summable (fun x => (B x : ℝ) * p x) → Move k B B' →
    Summable (fun x => (B' x : ℝ) * p x) ∧ boardEnergy p B' ≤ boardEnergy p B

theorem isPagodaFunction_def {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (p : (Fin d → ℤ) → ℝ) :
    IsPagodaFunction k p =
      (∀ B B' : Board d, Summable (fun x => (B x : ℝ) * p x) → Move k B B' →
        Summable (fun x => (B' x : ℝ) * p x) ∧ boardEnergy p B' ≤ boardEnergy p B) := by rfl

/-- Local step inequality characterization of a pagoda function: if
$p(x + k v) \le \sum_{j=0}^{k-1} p(x + j v)$ for every $x \in \mathbb{Z}^d$ and axial unit
vector $v$, then $p$ is a pagoda function. -/
theorem isPagodaFunction_of_step_le {d : ℕ} [DecidableEq (Fin d)] {k : ℕ}
    {p : (Fin d → ℤ) → ℝ}
    (hstep : ∀ x v : Fin d → ℤ, IsAxialUnitVec v →
      p (x + (k : ℤ) • v) ≤ ∑ j ∈ Finset.range k, p (x + (j : ℤ) • v)) :
    IsPagodaFunction k p := by
  intro B B' hsum hmove
  rcases hmove with ⟨_, x, v, hv, hB, rfl⟩
  obtain ⟨hsum', hdiff⟩ := moveBoard_boardEnergy_sub p B hv hB hsum
  refine ⟨hsum', ?_⟩
  have hle := hstep x v hv
  linarith

/-- Along any finite sequence of moves (`Reachable k B₀ B`), a pagoda function preserves
summability and ensures `boardEnergy p B ≤ boardEnergy p B₀`. -/
theorem Reachable.boardEnergy_le {d : ℕ} [DecidableEq (Fin d)] {k : ℕ}
    {p : (Fin d → ℤ) → ℝ} (hp : IsPagodaFunction k p) {B₀ B : Board d}
    (hsum : Summable (fun x => (B₀ x : ℝ) * p x)) (hreach : Reachable k B₀ B) :
    Summable (fun x => (B x : ℝ) * p x) ∧ boardEnergy p B ≤ boardEnergy p B₀ := by
  induction hreach with
  | refl => exact ⟨hsum, le_rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hsum1, hle1⟩ := ih
    obtain ⟨hsum2, hle2⟩ := hp _ _ hsum1 hstep
    exact ⟨hsum2, le_trans hle2 hle1⟩

/-- **Theorem 2.4(i)**: For a target boardstate $B$,
if the energy of $B$ with respect to a pagoda function $p$ is greater than the initial energy of
the board $B_0$, then $B$ is not attainable in finitely many moves. -/
theorem not_reachable_of_boardEnergy_gt {d : ℕ} [DecidableEq (Fin d)] {k : ℕ}
    {p : (Fin d → ℤ) → ℝ} (hp : IsPagodaFunction k p) {B₀ B : Board d}
    (hsum : Summable (fun x => (B₀ x : ℝ) * p x))
    (hgt : boardEnergy p B₀ < boardEnergy p B) :
    ¬ Reachable k B₀ B := by
  intro hreach
  have hle := (hreach.boardEnergy_le hp hsum).2
  linarith

/-- **Theorem 2.4(ii)**: If there are infinitely
many squares where checkers present in the initial boardstate $B_0$ have been removed in the
target state $B$, then it is not possible to reach $B$ in finitely many moves. -/
theorem not_reachable_of_infinite_removed {d : ℕ} [DecidableEq (Fin d)] {k : ℕ}
    {B₀ B : Board d} (hinf : {x : Fin d → ℤ | B x < B₀ x}.Infinite) :
    ¬ Reachable k B₀ B := by
  intro hreach
  apply hinf
  refine hreach.finite_diff.subset ?_
  intro x hx
  rw [Set.mem_ofPred] at hx ⊢
  omega

/-- Consequence of Theorem 2.4(i)–(ii) used for all upper bounds in the paper: if the initial
boardstate $B_0$ has infinitely many occupied squares and $p > 0$ everywhere is a pagoda function
for which $B_0$ has finite initial energy, then in any state $B$ reachable in finitely many moves
and for any target square $T \in \mathbb{Z}^d$, the single-square energy $B(T) p(T)$ is strictly
less than the initial board energy `boardEnergy p B₀`. -/
theorem checker_mul_pagoda_lt_initial_boardEnergy {d : ℕ} [DecidableEq (Fin d)] {k : ℕ}
    {p : (Fin d → ℤ) → ℝ} (hp : IsPagodaFunction k p) (hpos : ∀ x, 0 < p x)
    {B₀ B : Board d} (hinf : {x : Fin d → ℤ | 0 < B₀ x}.Infinite)
    (hsum : Summable (fun x => (B₀ x : ℝ) * p x))
    (hreach : Reachable k B₀ B) (T : Fin d → ℤ) :
    (B T : ℝ) * p T < boardEnergy p B₀ := by
  obtain ⟨hsumB, hle⟩ := hreach.boardEnergy_le hp hsum
  have hfin : ({T} ∪ {x : Fin d → ℤ | B x ≠ B₀ x}).Finite :=
    (Set.finite_singleton T).union hreach.finite_diff
  obtain ⟨y, hy_init, hy_not⟩ := hinf.exists_notMem_finite hfin
  rw [Set.mem_ofPred] at hy_init
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred, not_or, not_ne_iff] at hy_not
  rcases hy_not with ⟨hyT, hyEq⟩
  have hyB : 1 ≤ B y := by omega
  have hnonneg : ∀ x : Fin d → ℤ, 0 ≤ (B x : ℝ) * p x := fun x =>
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos x))
  let S : Finset (Fin d → ℤ) := {T, y}
  have hsum_le : ∑ x ∈ S, (B x : ℝ) * p x ≤ boardEnergy p B :=
    hsumB.sum_le_tsum S (fun x _ => hnonneg x)
  have hTy : T ≠ y := fun h => hyT h.symm
  have hS : ∑ x ∈ S, (B x : ℝ) * p x = (B T : ℝ) * p T + (B y : ℝ) * p y :=
    Finset.sum_pair hTy
  have hy_pos : 0 < (B y : ℝ) * p y := by
    refine mul_pos ?_ (hpos y)
    exact Nat.cast_pos.mpr (by omega)
  linarith

/-- The initial boardstate of the Conway $(m, k, d)$-game: $m$ checkers on every square
$x \in \mathbb{Z}^d$ with vertical coordinate $x_0 \le 0$, and $0$ checkers on every square
with $x_0 > 0$. -/
def initialBoard (m d : ℕ) (x : Fin d → ℤ) : ℕ :=
  if ∀ h : 0 < d, x ⟨0, h⟩ ≤ 0 then m else 0

theorem initialBoard_def (m d : ℕ) (x : Fin d → ℤ) :
    initialBoard m d x = if ∀ h : 0 < d, x ⟨0, h⟩ ≤ 0 then m else 0 := by rfl

@[simp]
theorem initialBoard_of_le_zero {m d : ℕ} (hd : 0 < d) {x : Fin d → ℤ}
    (hx : x ⟨0, hd⟩ ≤ 0) : initialBoard m d x = m := by
  unfold initialBoard
  exact ite_eq_left (fun _ => hx)

@[simp]
theorem initialBoard_of_gt_zero {m d : ℕ} (hd : 0 < d) {x : Fin d → ℤ}
    (hx : 0 < x ⟨0, hd⟩) : initialBoard m d x = 0 := by
  unfold initialBoard
  refine ite_eq_right ?_
  intro h
  have := h hd
  omega

/-- For $m \ge 1$ and $d \ge 1$, the initial boardstate `initialBoard m d` has infinitely many
occupied squares. -/
theorem infinite_occupied_initialBoard {m d : ℕ} (hm : 1 ≤ m) (hd : 0 < d) :
    {x : Fin d → ℤ | 0 < initialBoard m d x}.Infinite := by
  let f : ℕ → (Fin d → ℤ) := fun n => fun i => if i = ⟨0, hd⟩ then -(n : ℤ) else 0
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congr_fun hab ⟨0, hd⟩
    simp only [f, ↓reduceIte, neg_inj, Nat.cast_inj] at h
    exact h
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨n, rfl⟩
  rw [Set.mem_ofPred]
  have hle : f n ⟨0, hd⟩ ≤ 0 := by
    simp only [f, ↓reduceIte, Left.neg_nonpos_iff, Nat.cast_nonneg]
  rw [initialBoard_of_le_zero hd hle]
  omega

/-- Row $n \in \mathbb{Z}$ is attainable in the Conway $(m, k, d)$-game if there is a boardstate $B$
reachable in finitely many moves from `initialBoard m d` with at least one checker on some
square $x \in \mathbb{Z}^d$ in row $n$ ($x_0 = n$). -/
def RowAttainable (m k d : ℕ) (n : ℤ) : Prop :=
  ∃ B : Board d, Reachable k (initialBoard m d) B ∧
    ∃ x : Fin d → ℤ, (∀ h : 0 < d, x ⟨0, h⟩ = n) ∧ 1 ≤ B x

theorem rowAttainable_iff (m k d : ℕ) (n : ℤ) :
    RowAttainable m k d n ↔
      ∃ B : Board d, Reachable k (initialBoard m d) B ∧
        ∃ x : Fin d → ℤ, (∀ h : 0 < d, x ⟨0, h⟩ = n) ∧ 1 ≤ B x := by rfl

/-- **Definition 2.9**: The maximum row attainable in the Conway $(m, k, d)$-game,
$n_M := \max \{n \in \mathbb{Z} : \text{row } n \text{ is attainable in finitely many moves}\}$. -/
noncomputable def maxRowAttainable (m k d : ℕ) : ℤ :=
  sSup {n : ℤ | RowAttainable m k d n}

theorem maxRowAttainable_def (m k d : ℕ) :
    maxRowAttainable m k d = sSup {n : ℤ | RowAttainable m k d n} := by rfl

/-- Row $0$ is always attainable in $0$ moves when $m \ge 1$. -/
theorem rowAttainable_zero {m k d : ℕ} (hm : 1 ≤ m) :
    RowAttainable m k d 0 := by
  refine ⟨initialBoard m d, reachable_refl k _, 0, fun _ => rfl, ?_⟩
  unfold initialBoard
  have hcond : ∀ h : 0 < d, (0 : Fin d → ℤ) ⟨0, h⟩ ≤ 0 := fun _ => le_rfl
  rw [ite_eq_left hcond]
  exact hm

/-- If every attainable row is bounded above by $U$ and some row is attainable, then
`maxRowAttainable m k d ≤ U`. -/
theorem maxRowAttainable_le {m k d : ℕ} {U : ℤ} (hm : 1 ≤ m)
    (hub : ∀ n : ℤ, RowAttainable m k d n → n ≤ U) :
    maxRowAttainable m k d ≤ U := by
  unfold maxRowAttainable
  exact csSup_le ⟨0, rowAttainable_zero hm⟩ hub

/-- If row $L$ is attainable and the set of attainable rows is bounded above by $U$, then
`L ≤ maxRowAttainable m k d`. -/
theorem le_maxRowAttainable {m k d : ℕ} {L U : ℤ}
    (hL : RowAttainable m k d L)
    (hub : ∀ n : ℤ, RowAttainable m k d n → n ≤ U) :
    L ≤ maxRowAttainable m k d := by
  unfold maxRowAttainable
  exact le_csSup ⟨U, hub⟩ hL

end Papers.arxiv_2408_08856
