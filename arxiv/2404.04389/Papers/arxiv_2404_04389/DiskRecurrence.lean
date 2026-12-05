module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2404_04389.DiskStructure
public import Papers.arxiv_2404_04389.FibonacciIdentities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card

/-!
# Intrinsic Vertex Adjacency, Blue/Yellow Matrix Recurrence, and Shell Area Step in $X_7$

This module formalizes the intrinsic adjacency, `belongsTo`, and `partiallyBelongsTo` relations
on $\partial D(r + 1) \times \partial D(r)$ (`main.tex` lines 126–163), proves the boundary
vertex-sum identity, derives the linear recurrence
$B_{r+1} = 2 B_r + Y_r$, $Y_{r+1} = B_r + Y_r$ (`eqn:matrix_form`), and proves the shell
double-counting area step $A(r + 1) = A(r) + 4 B_r + 3 Y_r$ (`main.tex` lines 211–229).

## Main declarations

- `Papers.arxiv_2404_04389.Adjacent`, `Papers.arxiv_2404_04389.diskVertices`,
  `Papers.arxiv_2404_04389.adjacentInDisk`, `Papers.arxiv_2404_04389.belongsTo`,
  `Papers.arxiv_2404_04389.partiallyBelongsTo`: intrinsic vertex adjacency, disk vertices, and
  (partial) belonging relations on `combDisk`.
- `Papers.arxiv_2404_04389.adjacentInDisk_X7_ncard_eq_one_or_two`,
  `Papers.arxiv_2404_04389.belongsTo_blue_ncard`,
  `Papers.arxiv_2404_04389.belongsTo_yellow_ncard`,
  `Papers.arxiv_2404_04389.partiallyBelongsTo_ncard`,
  `Papers.arxiv_2404_04389.sum_belongsTo_add_half_partiallyBelongsTo`: exact `1` or `2` inner
  neighbors, `2/2` blue and `1/2` yellow counts, and the boundary vertex-sum formula.
- `Papers.arxiv_2404_04389.blueCount_succ_succ`,
  `Papers.arxiv_2404_04389.yellowCount_succ_succ`,
  `Papers.arxiv_2404_04389.blueCount_eq_seven_mul_fib`,
  `Papers.arxiv_2404_04389.yellowCount_eq_seven_mul_fib`,
  `Papers.arxiv_2404_04389.blueCount_yellowCount_vec_eq_pow_mulVec`: the matrix recurrence and
  closed-form Fibonacci evaluations for `blueCount` and `yellowCount`.
- `Papers.arxiv_2404_04389.shellTriangles`,
  `Papers.arxiv_2404_04389.sharesEdgeWithDisk`,
  `Papers.arxiv_2404_04389.sharesEdgeWithDisk_iff_bridgeTri`,
  `Papers.arxiv_2404_04389.combArea_X7_step`: exact classification of triangles in
  $D(r + 1) \setminus D(r)$ sharing an edge with $D(r)$ and the double-counting area recurrence.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Section 2
(lines 126–163) and Section 4 (lines 211–229).

## Formalization Notes

- At `main.tex` lines 128–132, the text says the sum over $v \in \partial D(r)$ of
  $\#\{\text{belongs to } v\} + \frac{1}{2} \#\{\text{partially belongs to } v\}$ equals the
  total number of vertices in $D(r + 1)$; the identity actually yields the number of vertices in
  $\partial D(r + 1)$ (`sum_belongsTo_add_half_partiallyBelongsTo`).
-/

public section

namespace Papers.arxiv_2404_04389

open Finset Set

/-! ### 1. Intrinsic Vertex Adjacency, Disk Vertices, and Belonging Relations -/

/-- Two vertices `u, v : V` in an abstract simplicial complex `K` are adjacent if they are
distinct and `{u, v}` is an edge (`1`-simplex) of `K`. -/
def Adjacent {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (u v : V) : Prop :=
  u ≠ v ∧ ({u, v} : Finset V) ∈ K

theorem adjacent_def {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (u v : V) :
    Adjacent K u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∈ K := by rfl

@[simp, grind =]
theorem mem_adjacent_iff {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {u v : V} : Adjacent K u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∈ K := by rfl

theorem Adjacent.symm {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V} {u v : V}
    (h : Adjacent K u v) : Adjacent K v u :=
  ⟨h.1.symm, Finset.pair_comm v u ▸ h.2⟩

theorem Adjacent.ne {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V} {u v : V}
    (h : Adjacent K u v) : u ≠ v :=
  h.1

/-- The set of vertices lying in the combinatorial disk `combDisk K v₀ r`. -/
def diskVertices {V : Type*} (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) : Set V :=
  {u : V | {u} ∈ combDisk K v₀ r}

theorem diskVertices_def {V : Type*} (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) :
    diskVertices K v₀ r = {u : V | {u} ∈ combDisk K v₀ r} := by rfl

@[simp, grind =]
theorem mem_diskVertices_iff {V : Type*} {K : AbstractSimplicialComplex V} {v₀ : V} {r : ℕ}
    {u : V} : u ∈ diskVertices K v₀ r ↔ {u} ∈ combDisk K v₀ r := by rfl

theorem mem_diskVertices_X7_iff (r : ℕ) (v : X7Vertex) :
    v ∈ diskVertices X7 .center r ↔ v.radius ≤ r := by
  rw [mem_diskVertices_iff, mem_combDisk_X7_singleton_iff]

theorem diskVertices_X7_zero_eq :
    diskVertices X7 .center 0 = {.center} := by
  ext v
  simp only [mem_diskVertices_X7_iff, Nat.le_zero, Set.mem_singleton_iff]
  rcases v with _ | ⟨k, i⟩ <;> simp

theorem diskVertices_X7_succ_eq (r : ℕ) :
    diskVertices X7 .center (r + 1) = diskVertices X7 .center r ∪ Set.range (X7Vertex.shell r) := by
  ext v
  simp only [mem_diskVertices_X7_iff, Set.mem_union, Set.mem_range]
  rcases v with _ | ⟨k, i⟩
  · simp
  · constructor
    · intro hr
      simp only [X7Vertex.radius_shell] at hr
      rcases Nat.lt_or_eq_of_le hr with hlt | heq
      · exact Or.inl (by simp; omega)
      · have hkr : k = r := by omega
        subst hkr
        exact Or.inr ⟨i, rfl⟩
    · rintro (hr | ⟨j, h⟩)
      · exact Nat.le_succ_of_le hr
      · rw [← h]; simp

theorem diskVertices_X7_finite (r : ℕ) : (diskVertices X7 .center r).Finite := by
  induction r with
  | zero => rw [diskVertices_X7_zero_eq]; exact Set.finite_singleton _
  | succ r ih => rw [diskVertices_X7_succ_eq]; exact ih.union (Set.finite_range _)

theorem diskVertices_X7_zero_ncard : (diskVertices X7 .center 0).ncard = 1 := by
  rw [diskVertices_X7_zero_eq, Set.ncard_singleton]

theorem diskVertices_X7_ncard_succ (r : ℕ) :
    (diskVertices X7 .center (r + 1)).ncard = (diskVertices X7 .center r).ncard + shellLen r := by
  have hdisj : Disjoint (diskVertices X7 .center r) (Set.range (X7Vertex.shell r)) := by
    rw [Set.disjoint_left]
    rintro v hv ⟨i, rfl⟩
    rw [mem_diskVertices_X7_iff] at hv
    simp at hv
  rw [diskVertices_X7_succ_eq,
    Set.ncard_union_eq hdisj (diskVertices_X7_finite r) (Set.finite_range _),
    Set.ncard_range_of_injective (fun _ _ h ↦ eq_of_heq (X7Vertex.shell.inj h).2), Nat.card_fin]

/-- The set of vertices in `combDisk K v₀ r` adjacent to `v`. -/
def adjacentInDisk {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (v₀ : V)
    (r : ℕ) (v : V) : Set V :=
  {w ∈ diskVertices K v₀ r | Adjacent K v w}

theorem adjacentInDisk_def {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (v₀ : V)
    (r : ℕ) (v : V) : adjacentInDisk K v₀ r v = {w ∈ diskVertices K v₀ r | Adjacent K v w} := by
  rfl

@[simp, grind =]
theorem mem_adjacentInDisk_iff {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {v₀ : V} {r : ℕ} {v w : V} :
    w ∈ adjacentInDisk K v₀ r v ↔ w ∈ diskVertices K v₀ r ∧ Adjacent K v w := by rfl

/-- A vertex `v ∈ ∂D(r + 1)` *belongs to* `v' ∈ ∂D(r)` if `v'` is the unique vertex of `D(r)`
adjacent to `v`. -/
def belongsTo {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ)
    (v v' : V) : Prop :=
  v ∈ combBoundaryVertices K v₀ (r + 1) ∧ v' ∈ combBoundaryVertices K v₀ r ∧
    adjacentInDisk K v₀ r v = {v'}

theorem belongsTo_def {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (v₀ : V)
    (r : ℕ) (v v' : V) :
    belongsTo K v₀ r v v' ↔
      v ∈ combBoundaryVertices K v₀ (r + 1) ∧ v' ∈ combBoundaryVertices K v₀ r ∧
        adjacentInDisk K v₀ r v = {v'} := by rfl

/-- A vertex `v ∈ ∂D(r + 1)` *partially belongs to* `v' ∈ ∂D(r)` if `v'` is one of the two
vertices of `D(r)` adjacent to `v`. -/
def partiallyBelongsTo {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) (v₀ : V)
    (r : ℕ) (v v' : V) : Prop :=
  v ∈ combBoundaryVertices K v₀ (r + 1) ∧ v' ∈ combBoundaryVertices K v₀ r ∧
    v' ∈ adjacentInDisk K v₀ r v ∧ (adjacentInDisk K v₀ r v).ncard = 2

theorem partiallyBelongsTo_def {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V)
    (v₀ : V) (r : ℕ) (v v' : V) :
    partiallyBelongsTo K v₀ r v v' ↔
      v ∈ combBoundaryVertices K v₀ (r + 1) ∧ v' ∈ combBoundaryVertices K v₀ r ∧
        v' ∈ adjacentInDisk K v₀ r v ∧ (adjacentInDisk K v₀ r v).ncard = 2 := by rfl

private lemma tri_mem_fan1' (k : ℕ) (i : Fin (shellLen k)) : fanTri1 k i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inr (Or.inr (Or.inl ⟨k, i, rfl⟩))))

private lemma tri_mem_fan2' (k : ℕ) (i : Fin (shellLen k)) : fanTri2 k i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr
    (mem_x7Triangles_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, i, rfl⟩)))))

private lemma tri_mem_fan3' (k : ℕ) (i : Fin (shellLen k)) (hb : shellColor k i = true) :
    fanTri3 k i hb ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr
    (mem_x7Triangles_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, i, hb, rfl⟩)))))

private lemma tri_mem_bridge' (k : ℕ) (i : Fin (shellLen k)) : bridgeTri k i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inr (Or.inl ⟨k, i, rfl⟩)))

private lemma adjacent_X7_of_subset_tri {u w : X7Vertex} {T : Finset X7Vertex}
    (hT : T ∈ triangles X7) (hu : u ∈ T) (hw : w ∈ T) (hne : u ≠ w) : Adjacent X7 u w := by
  have hsub : ({u, w} : Finset X7Vertex) ⊆ T :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hw⟩
  exact ⟨hne, (X7.isRelLowerSet_faces hT.1).2 hsub (Finset.insert_nonempty u {w})⟩

private lemma adjacent_X7_shell_succ_iff {k : ℕ} {j : Fin (shellLen (k + 1))} {w : X7Vertex}
    (hw : w.radius ≤ k + 1) :
    Adjacent X7 (.shell (k + 1) j) w ↔
      ∃ p : Fin (shellLen k), w = .shell k p ∧
        (j = leftBridge k p ∨
          j = ⟨childStart k p.1, childStart_lt_shellLen k p⟩ ∨
          j = ⟨childStart k p.1 + 1, childStart_add_one_lt_shellLen k p⟩ ∨
          ∃ hb : shellColor k p = true,
            j = ⟨childStart k p.1 + 2, childStart_add_two_lt_shellLen k p hb⟩) := by
  constructor
  · rintro ⟨hne, hedge⟩
    rw [X7_def, mem_simplicialComplexOfTriangles_iff] at hedge
    obtain ⟨_, ⟨z, hz⟩ | ⟨T, hT, hsub⟩⟩ := hedge
    · exfalso
      have hcard := congrArg Finset.card hz
      rw [Finset.card_pair hne, Finset.card_singleton] at hcard
      omega
    · have hT_tri : T ∈ triangles X7 := mem_triangles_X7_iff.mpr hT
      have hjT : X7Vertex.shell (k + 1) j ∈ T := hsub (Finset.mem_insert_self _ _)
      have hwT : w ∈ T := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hrad_ge : k + 2 ≤ w.radius + 1 := by
        simpa using radius_le_add_one_of_mem_triangle hT_tri hwT hjT
      have hw_rad : w.radius = k + 1 := by omega
      rcases w with _ | ⟨m, p⟩
      · simp at hw_rad
      · have hmk : m = k := by simp at hw_rad; omega
        subst hmk
        refine ⟨p, rfl, ?_⟩
        rcases mem_triangles_X7_of_radial_edge hT_tri hwT hjT with
            ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hb, h1, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr ⟨hb, h1⟩))
  · rintro ⟨p, rfl, hcase⟩
    have hne : X7Vertex.shell (k + 1) j ≠ X7Vertex.shell k p := by
      intro h; have := (X7Vertex.shell.inj h).1; omega
    rcases hcase with rfl | rfl | rfl | ⟨hb, rfl⟩
    · exact adjacent_X7_of_subset_tri (tri_mem_fan1' k p) (by rw [fanTri1_def]; simp)
        (by rw [fanTri1_def]; simp) hne
    · exact adjacent_X7_of_subset_tri (tri_mem_fan2' k p) (by rw [fanTri2_def]; simp)
        (by rw [fanTri2_def]; simp) hne
    · exact adjacent_X7_of_subset_tri (tri_mem_fan2' k p) (by rw [fanTri2_def]; simp)
        (by rw [fanTri2_def]; simp) hne
    · exact adjacent_X7_of_subset_tri (tri_mem_fan3' k p hb) (by rw [fanTri3_def]; simp)
        (by rw [fanTri3_def]; simp) hne

theorem adjacentInDisk_X7_shell_succ_blue {k : ℕ} {j : Fin (shellLen (k + 1))}
    (hblue : shellColor (k + 1) j = true) :
    adjacentInDisk X7 .center (k + 1) (.shell (k + 1) j) = {.shell k (shellParent k j)} := by
  ext w
  simp only [mem_adjacentInDisk_iff, mem_diskVertices_X7_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw, hadj⟩
    obtain ⟨p, rfl, hcase⟩ := (adjacent_X7_shell_succ_iff hw).mp hadj
    congr 1
    rcases hcase with rfl | rfl | rfl | ⟨hb, rfl⟩
    · rw [shellColor_leftBridge_eq_false] at hblue; cases hblue
    · exact (shellParent_childStart k p).symm
    · exact (shellParent_childStart_add_one k p).symm
    · have hrb : (⟨childStart k p.1 + 2, childStart_add_two_lt_shellLen k p hb⟩ :
          Fin (shellLen (k + 1))) = rightBridge k p := by
        ext; dsimp; rw [rightBridge_val, hb, stepLen_true]; omega
      rw [hrb, shellColor_rightBridge_eq_false] at hblue; cases hblue
  · rintro rfl
    refine ⟨by simp, (adjacent_X7_shell_succ_iff (by simp)).mpr ⟨shellParent k j, rfl, ?_⟩⟩
    by_cases hpos : j.1 = childStart k (shellParent k j).1
    · exact Or.inr (Or.inl (Fin.ext hpos))
    · have hj := (shellParent_blue_and_middle_of_ne (by rw [hblue]; decide) hpos).2
      exact Or.inr (Or.inr (Or.inl hj))

theorem adjacentInDisk_X7_shell_succ_yellow {k : ℕ} {j : Fin (shellLen (k + 1))}
    (hyel : shellColor (k + 1) j = false) :
    adjacentInDisk X7 .center (k + 1) (.shell (k + 1) j) =
      {.shell k (shellParent k j), .shell k (shellParent k j + 1)} := by
  ext w
  simp only [mem_adjacentInDisk_iff, mem_diskVertices_X7_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hjr : j = rightBridge k (shellParent k j) := eq_rightBridge_of_shellColor_eq_false hyel
  have hjl : j = leftBridge k (shellParent k j + 1) := by
    rw [leftBridge_def, add_sub_cancel_right]; exact hjr
  constructor
  · rintro ⟨hw, hadj⟩
    obtain ⟨p, rfl, hcase⟩ := (adjacent_X7_shell_succ_iff hw).mp hadj
    rcases hcase with hlb | rfl | hmid | ⟨hb, hlast⟩
    · right; exact congrArg (X7Vertex.shell k) (leftBridge_injective k (hlb.symm.trans hjl))
    · have ht := shellColor_childStart_eq_true k p; rw [ht] at hyel; cases hyel
    · left
      have hval : (⟨childStart k p.1 + 1, childStart_add_one_lt_shellLen k p⟩ :
          Fin (shellLen (k + 1))) = j := hmid.symm
      rw [← hval, shellParent_childStart_add_one]
    · left
      have hp_eq : shellParent k j = p := by
        rw [hlast, shellParent_eq_iff, childStart_succ k p.2, hb, stepLen_true]
        change childStart k p.1 ≤ childStart k p.1 + 2 ∧
          childStart k p.1 + 2 < childStart k p.1 + 3
        omega
      exact congrArg (X7Vertex.shell k) hp_eq.symm
  · rintro (rfl | rfl)
    · refine ⟨by simp, (adjacent_X7_shell_succ_iff (by simp)).mpr ⟨shellParent k j, rfl, ?_⟩⟩
      rcases Bool.dichotomy (shellColor k (shellParent k j)) with hc | hc
      · right; right; left
        have hrb := rightBridge_val k (shellParent k j)
        rw [hc, stepLen_false] at hrb
        have hjr1 : j.1 = (rightBridge k (shellParent k j)).1 := congrArg Fin.val hjr
        have hval : j.1 = childStart k (shellParent k j).1 + 1 := by omega
        exact Fin.ext hval
      · right; right; right
        refine ⟨hc, ?_⟩
        have hrb := rightBridge_val k (shellParent k j)
        rw [hc, stepLen_true] at hrb
        have hjr1 : j.1 = (rightBridge k (shellParent k j)).1 := congrArg Fin.val hjr
        have hval : j.1 = childStart k (shellParent k j).1 + 2 := by omega
        exact Fin.ext hval
    · refine ⟨by simp, (adjacent_X7_shell_succ_iff (by simp)).mpr ⟨shellParent k j + 1, rfl, ?_⟩⟩
      exact Or.inl hjl

theorem adjacentInDisk_X7_subset_combBoundaryVertices (k : ℕ) {v : X7Vertex}
    (hv : v ∈ combBoundaryVertices X7 .center (k + 2)) :
    adjacentInDisk X7 .center (k + 1) v ⊆ combBoundaryVertices X7 .center (k + 1) := by
  obtain ⟨j, rfl⟩ := (mem_combBoundaryVertices_X7_succ_iff (k + 1) v).mp hv
  cases hc : shellColor (k + 1) j
  · rw [adjacentInDisk_X7_shell_succ_yellow hc]
    rintro w (rfl | rfl) <;>
      exact (mem_combBoundaryVertices_X7_succ_iff k _).mpr ⟨_, rfl⟩
  · rw [adjacentInDisk_X7_shell_succ_blue hc]
    rintro w rfl
    exact (mem_combBoundaryVertices_X7_succ_iff k _).mpr ⟨_, rfl⟩

theorem adjacentInDisk_X7_ncard_eq_one_or_two (k : ℕ) {v : X7Vertex}
    (hv : v ∈ combBoundaryVertices X7 .center (k + 2)) :
    (adjacentInDisk X7 .center (k + 1) v).ncard = 1 ∨
      (adjacentInDisk X7 .center (k + 1) v).ncard = 2 := by
  obtain ⟨j, rfl⟩ := (mem_combBoundaryVertices_X7_succ_iff (k + 1) v).mp hv
  cases hc : shellColor (k + 1) j
  · right
    rw [adjacentInDisk_X7_shell_succ_yellow hc,
      Set.ncard_pair (shell_ne_of_ne (fin_ne_add_one_of_two_le
        (by have := seven_le_shellLen k; omega) (shellParent k j)))]
  · left
    rw [adjacentInDisk_X7_shell_succ_blue hc, Set.ncard_singleton]

theorem belongsTo_X7_iff (k : ℕ) (v v' : X7Vertex) :
    belongsTo X7 .center (k + 1) v v' ↔
      ∃ (j : Fin (shellLen (k + 1))) (i : Fin (shellLen k)),
        v = .shell (k + 1) j ∧ v' = .shell k i ∧
          shellColor (k + 1) j = true ∧ shellParent k j = i := by
  constructor
  · rintro ⟨hv, hv', hadj⟩
    obtain ⟨j, rfl⟩ := (mem_combBoundaryVertices_X7_succ_iff (k + 1) v).mp hv
    obtain ⟨i, rfl⟩ := (mem_combBoundaryVertices_X7_succ_iff k v').mp hv'
    cases hc : shellColor (k + 1) j
    · exfalso
      rw [adjacentInDisk_X7_shell_succ_yellow hc] at hadj
      have hcard := congrArg Set.ncard hadj
      rw [Set.ncard_pair (shell_ne_of_ne (fin_ne_add_one_of_two_le
          (by have := seven_le_shellLen k; omega) (shellParent k j))),
        Set.ncard_singleton] at hcard
      omega
    · rw [adjacentInDisk_X7_shell_succ_blue hc] at hadj
      have hmem : X7Vertex.shell k (shellParent k j) ∈
          ({X7Vertex.shell k i} : Set X7Vertex) := by
        rw [← hadj]; exact Set.mem_singleton _
      have heq := eq_of_heq (X7Vertex.shell.inj (Set.mem_singleton_iff.mp hmem)).2
      exact ⟨j, i, rfl, rfl, hc, heq⟩
  · rintro ⟨j, i, rfl, rfl, hc, hp⟩
    refine ⟨(mem_combBoundaryVertices_X7_succ_iff (k + 1) _).mpr ⟨j, rfl⟩,
      (mem_combBoundaryVertices_X7_succ_iff k _).mpr ⟨i, rfl⟩, ?_⟩
    rw [adjacentInDisk_X7_shell_succ_blue hc, hp]

theorem partiallyBelongsTo_X7_iff (k : ℕ) (v v' : X7Vertex) :
    partiallyBelongsTo X7 .center (k + 1) v v' ↔
      ∃ (j : Fin (shellLen (k + 1))) (i : Fin (shellLen k)),
        v = .shell (k + 1) j ∧ v' = .shell k i ∧
          shellColor (k + 1) j = false ∧
          (j = rightBridge k i ∨ j = leftBridge k i) := by
  constructor
  · rintro ⟨hv, hv', hmem, hcard⟩
    obtain ⟨j, rfl⟩ := (mem_combBoundaryVertices_X7_succ_iff (k + 1) v).mp hv
    obtain ⟨i, rfl⟩ := (mem_combBoundaryVertices_X7_succ_iff k v').mp hv'
    cases hc : shellColor (k + 1) j
    · rw [adjacentInDisk_X7_shell_succ_yellow hc] at hmem
      have hjr : j = rightBridge k (shellParent k j) := eq_rightBridge_of_shellColor_eq_false hc
      rcases hmem with h1 | h1
      · have hp := eq_of_heq (X7Vertex.shell.inj h1).2
        exact ⟨j, i, rfl, rfl, hc, Or.inl (hp ▸ hjr)⟩
      · have hp := eq_of_heq (X7Vertex.shell.inj h1).2
        have hjl : j = leftBridge k (shellParent k j + 1) := by
          rw [leftBridge_def, add_sub_cancel_right]; exact hjr
        exact ⟨j, i, rfl, rfl, hc, Or.inr (hp ▸ hjl)⟩
    · exfalso
      rw [adjacentInDisk_X7_shell_succ_blue hc, Set.ncard_singleton] at hcard
      omega
  · rintro ⟨j, i, rfl, rfl, hc, hcase⟩
    have hcard : (adjacentInDisk X7 .center (k + 1) (.shell (k + 1) j)).ncard = 2 := by
      rw [adjacentInDisk_X7_shell_succ_yellow hc,
        Set.ncard_pair (shell_ne_of_ne (fin_ne_add_one_of_two_le
          (by have := seven_le_shellLen k; omega) (shellParent k j)))]
    refine ⟨(mem_combBoundaryVertices_X7_succ_iff (k + 1) _).mpr ⟨j, rfl⟩,
      (mem_combBoundaryVertices_X7_succ_iff k _).mpr ⟨i, rfl⟩, ?_, hcard⟩
    rw [adjacentInDisk_X7_shell_succ_yellow hc]
    rcases hcase with rfl | rfl
    · rw [shellParent_rightBridge]; exact Set.mem_insert _ _
    · rw [leftBridge_def, shellParent_rightBridge, sub_add_cancel]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

theorem belongsTo_set_blue_eq {k : ℕ} {i : Fin (shellLen k)} (hb : shellColor k i = true) :
    {v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)} =
      {.shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩,
       .shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩} := by
  ext v
  simp only [Set.mem_ofPred_eq, belongsTo_X7_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, i', rfl, hi', hcj, hp⟩
    have hii : i' = i := (eq_of_heq (X7Vertex.shell.inj hi').2).symm
    rw [hii] at hp
    have hspec := shellParent_spec k j
    rw [hp, childStart_succ k i.2, hb, stepLen_true] at hspec
    rcases (by omega : j.1 = childStart k i.1 ∨ j.1 = childStart k i.1 + 1 ∨
        j.1 = childStart k i.1 + 2) with h0 | h1 | h2
    · left; exact congrArg (X7Vertex.shell (k + 1)) (Fin.ext h0)
    · right; exact congrArg (X7Vertex.shell (k + 1)) (Fin.ext h1)
    · exfalso
      have hjr : j = rightBridge k i := by
        ext; rw [rightBridge_val, hb, stepLen_true]; omega
      rw [hjr, shellColor_rightBridge_eq_false] at hcj; cases hcj
  · rintro (rfl | rfl)
    · exact ⟨⟨childStart k i.1, childStart_lt_shellLen k i⟩, i, rfl, rfl,
        shellColor_childStart_eq_true k i, shellParent_childStart k i⟩
    · exact ⟨⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩, i, rfl, rfl,
        shellColor_childStart_add_one_eq_true k i hb, shellParent_childStart_add_one k i⟩

theorem belongsTo_set_yellow_eq {k : ℕ} {i : Fin (shellLen k)} (hy : shellColor k i = false) :
    {v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)} =
      {.shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩} := by
  ext v
  simp only [Set.mem_ofPred_eq, belongsTo_X7_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, i', rfl, hi', hcj, hp⟩
    have hii : i' = i := (eq_of_heq (X7Vertex.shell.inj hi').2).symm
    rw [hii] at hp
    have hspec := shellParent_spec k j
    rw [hp, childStart_succ k i.2, hy, stepLen_false] at hspec
    rcases (by omega : j.1 = childStart k i.1 ∨ j.1 = childStart k i.1 + 1) with h0 | h1
    · exact congrArg (X7Vertex.shell (k + 1)) (Fin.ext h0)
    · exfalso
      have hjr : j = rightBridge k i := by
        ext; rw [rightBridge_val, hy, stepLen_false]; omega
      rw [hjr, shellColor_rightBridge_eq_false] at hcj; cases hcj
  · rintro rfl
    exact ⟨⟨childStart k i.1, childStart_lt_shellLen k i⟩, i, rfl, rfl,
      shellColor_childStart_eq_true k i, shellParent_childStart k i⟩

theorem partiallyBelongsTo_set_eq (k : ℕ) (i : Fin (shellLen k)) :
    {v : X7Vertex | partiallyBelongsTo X7 .center (k + 1) v (.shell k i)} =
      {.shell (k + 1) (leftBridge k i), .shell (k + 1) (rightBridge k i)} := by
  ext v
  simp only [Set.mem_ofPred_eq, partiallyBelongsTo_X7_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, i', rfl, hi', _, hcase⟩
    have hii : i' = i := (eq_of_heq (X7Vertex.shell.inj hi').2).symm
    subst i'
    rcases hcase with rfl | rfl
    · right; rfl
    · left; rfl
  · rintro (rfl | rfl)
    · exact ⟨leftBridge k i, i, rfl, rfl, shellColor_leftBridge_eq_false k i, Or.inr rfl⟩
    · exact ⟨rightBridge k i, i, rfl, rfl, shellColor_rightBridge_eq_false k i, Or.inl rfl⟩

theorem belongsTo_blue_ncard {k : ℕ} {i : Fin (shellLen k)} (hb : shellColor k i = true) :
    {v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)}.ncard = 2 := by
  rw [belongsTo_set_blue_eq hb, Set.ncard_pair (fun h ↦ by
    have hv := congrArg Fin.val (eq_of_heq (X7Vertex.shell.inj h).2)
    dsimp at hv; omega)]

theorem belongsTo_yellow_ncard {k : ℕ} {i : Fin (shellLen k)} (hy : shellColor k i = false) :
    {v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)}.ncard = 1 := by
  rw [belongsTo_set_yellow_eq hy, Set.ncard_singleton]

theorem partiallyBelongsTo_ncard (k : ℕ) (i : Fin (shellLen k)) :
    {v : X7Vertex | partiallyBelongsTo X7 .center (k + 1) v (.shell k i)}.ncard = 2 := by
  rw [partiallyBelongsTo_set_eq, Set.ncard_pair fun h ↦ by
    have hfin := eq_of_heq (X7Vertex.shell.inj h).2
    rw [leftBridge_def] at hfin
    exact fin_ne_sub_one_of_two_le (by have := seven_le_shellLen k; omega) i
      (rightBridge_injective k hfin).symm]

private lemma list_sum_map_stepLen (l : List Bool) :
    (l.map stepLen).sum = ∑ i : Fin l.length, stepLen l[i] := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

theorem sum_fin_stepLen_eq_shellLen_succ (k : ℕ) :
    ∑ i : Fin (shellLen k), stepLen (shellColor k i) = shellLen (k + 1) := by
  rw [shellLen_succ]
  exact (list_sum_map_stepLen (shellColors k)).symm

/-- Vertex-sum identity over `∂D(k + 1)` (`main.tex` lines 128–133, counting `∂D(k + 2)`):
summing `#{belongs to v} + (1 / 2) * #{partially belongs to v}` over `v ∈ ∂D(k + 1)` equals
the number of vertices in `∂D(k + 2)`. -/
theorem sum_belongsTo_add_half_partiallyBelongsTo (k : ℕ) :
    ∑ i : Fin (shellLen k),
      (({v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)}.ncard : ℚ) +
        (1 / 2 : ℚ) *
          ({v : X7Vertex | partiallyBelongsTo X7 .center (k + 1) v (.shell k i)}.ncard : ℚ)) =
      ((combBoundaryVertices X7 .center (k + 2)).ncard : ℚ) := by
  have hterm : ∀ i : Fin (shellLen k),
      ({v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)}.ncard : ℚ) +
        (1 / 2 : ℚ) *
          ({v : X7Vertex | partiallyBelongsTo X7 .center (k + 1) v (.shell k i)}.ncard : ℚ) =
        (stepLen (shellColor k i) : ℚ) := fun i ↦ by
    rw [partiallyBelongsTo_ncard k i]
    cases hc : shellColor k i
    · rw [belongsTo_yellow_ncard hc, stepLen_false]; norm_num
    · rw [belongsTo_blue_ncard hc, stepLen_true]; norm_num
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Nat.cast_sum, sum_fin_stepLen_eq_shellLen_succ k,
    combBoundaryVertices_X7_succ_ncard (k + 1)]

/-! ### 2. Blue/Yellow Vertex Recurrence and Matrix Form (`eqn:matrix_form`) -/

theorem belongsTo_sum_eq_blueCount_succ (k : ℕ) :
    ∑ i : Fin (shellLen k), {v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)}.ncard =
      blueCount (k + 2) := by
  rw [blueCount_succ_eq_filter (k + 1)]
  let S : Finset (Fin (shellLen (k + 1))) :=
    Finset.univ.filter fun j : Fin (shellLen (k + 1)) ↦ shellColor (k + 1) j = true
  have hfib := Finset.card_eq_sum_card_fiberwise (f := shellParent k)
    (s := S) (t := (Finset.univ : Finset (Fin (shellLen k)))) (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have himg : (S.filter fun j ↦ shellParent k j = i).card =
      ((S.filter fun j ↦ shellParent k j = i).image (X7Vertex.shell (k + 1))).card :=
    (Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (X7Vertex.shell.inj h).2)).symm
  have hset : {v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)} =
      (((S.filter fun j ↦ shellParent k j = i).image (X7Vertex.shell (k + 1)) :
        Finset X7Vertex) : Set X7Vertex) := by
    ext v
    simp only [Set.mem_ofPred_eq, belongsTo_X7_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_filter, S, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, i', rfl, hi', hcj, hp⟩
      have hii : i' = i := (eq_of_heq (X7Vertex.shell.inj hi').2).symm
      rw [hii] at hp
      exact ⟨j, ⟨hcj, hp⟩, rfl⟩
    · rintro ⟨j, ⟨hcj, hp⟩, rfl⟩
      exact ⟨j, i, rfl, rfl, hcj, hp⟩
  rw [hset, Set.ncard_coe_finset, ← himg]

theorem partiallyBelongsTo_sum_eq_two_mul_yellowCount_succ (k : ℕ) :
    ∑ i : Fin (shellLen k),
        {v : X7Vertex | partiallyBelongsTo X7 .center (k + 1) v (.shell k i)}.ncard =
      2 * yellowCount (k + 2) := by
  have hsum : ∑ i : Fin (shellLen k),
      {v : X7Vertex | partiallyBelongsTo X7 .center (k + 1) v (.shell k i)}.ncard =
      2 * shellLen k := by
    rw [Finset.sum_congr rfl fun i _ ↦ partiallyBelongsTo_ncard k i, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_comm]
  have hyel : yellowCount (k + 2) = shellLen k := by
    rw [yellowCount_succ_eq_filter (k + 1)]
    have himg : (Finset.univ.filter fun j : Fin (shellLen (k + 1)) ↦
        shellColor (k + 1) j = false) = Finset.univ.image (rightBridge k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        shellColor_eq_false_iff_exists_rightBridge]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
    rw [himg, Finset.card_image_of_injective _ (rightBridge_injective k), Finset.card_fin]
  rw [hsum, hyel]

theorem blueCount_succ_succ (k : ℕ) :
    blueCount (k + 2) = 2 * blueCount (k + 1) + yellowCount (k + 1) := by
  rw [← belongsTo_sum_eq_blueCount_succ k]
  have hterm : ∀ i : Fin (shellLen k),
      {v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)}.ncard =
        2 * (if shellColor k i = true then 1 else 0) +
          (if shellColor k i = false then 1 else 0) := fun i ↦ by
    cases hc : shellColor k i
    · rw [belongsTo_yellow_ncard hc]; simp
    · rw [belongsTo_blue_ncard hc]; simp
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole, blueCount_succ_eq_filter k, yellowCount_succ_eq_filter k]
  simp

theorem yellowCount_succ_succ (k : ℕ) :
    yellowCount (k + 2) = blueCount (k + 1) + yellowCount (k + 1) := by
  have h2 := partiallyBelongsTo_sum_eq_two_mul_yellowCount_succ k
  have hsum : ∑ i : Fin (shellLen k),
      {v : X7Vertex | partiallyBelongsTo X7 .center (k + 1) v (.shell k i)}.ncard =
      2 * shellLen k := by
    rw [Finset.sum_congr rfl fun i _ ↦ partiallyBelongsTo_ncard k i, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_comm]
  rw [hsum] at h2
  have hy : yellowCount (k + 2) = shellLen k := by omega
  rw [hy, ← combPerimeter_X7_succ k, blueCount_add_yellowCount_succ k]

theorem blueCount_yellowCount_rec {k : ℕ} (hk : 1 ≤ k) :
    blueCount (k + 1) = 2 * blueCount k + yellowCount k ∧
      yellowCount (k + 1) = blueCount k + yellowCount k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨blueCount_succ_succ m, yellowCount_succ_succ m⟩

theorem blueCount_eq_seven_mul_fib {r : ℕ} (hr : 1 ≤ r) :
    blueCount r = 7 * Nat.fib (2 * r - 1) :=
  diskRec_fst_eq_seven_mul_fib blueCount_one yellowCount_one
    (fun _ hk ↦ blueCount_yellowCount_rec hk) hr

theorem yellowCount_eq_seven_mul_fib {r : ℕ} (hr : 1 ≤ r) :
    yellowCount r = 7 * Nat.fib (2 * r - 2) :=
  diskRec_snd_eq_seven_mul_fib blueCount_one yellowCount_one
    (fun _ hk ↦ blueCount_yellowCount_rec hk) hr

theorem blueCount_yellowCount_vec_eq_pow_mulVec (r : ℕ) :
    ![blueCount (r + 1), yellowCount (r + 1)] = (diskRecMatrix ^ r).mulVec ![7, 0] :=
  diskRec_vec_succ_eq_pow_mulVec blueCount_one yellowCount_one
    (fun _ hk ↦ blueCount_yellowCount_rec hk) r

/-! ### 3. Shell Triangles `D(k + 2) \ D(k + 1)` and Double-Counting Area Step -/

/-- The set of triangles in `D(k + 2) \ D(k + 1)`. -/
def shellTriangles (k : ℕ) : Set (Finset X7Vertex) :=
  {T ∈ triangles X7 | T ∈ combDisk X7 .center (k + 2) ∧ T ∉ combDisk X7 .center (k + 1)}

theorem mem_shellTriangles_iff (k : ℕ) (T : Finset X7Vertex) :
    T ∈ shellTriangles k ↔
      (∃ i : Fin (shellLen k), T = bridgeTri k i) ∨
        (∃ i : Fin (shellLen k), T = fanTri1 k i) ∨
        (∃ i : Fin (shellLen k), T = fanTri2 k i) ∨
        (∃ i : Fin (shellLen k), ∃ hb : shellColor k i = true, T = fanTri3 k i hb) := by
  constructor
  · rintro ⟨hT, hDin, hDout⟩
    have hle := (mem_combDisk_X7_triangle_iff (k + 2) hT).mp hDin
    have hnot := (mem_combDisk_X7_triangle_iff (k + 1) hT).not.mp hDout
    push Not at hnot
    obtain ⟨w, hwT, hw_rad⟩ := hnot
    have hw_eq : w.radius = k + 2 := Nat.le_antisymm (hle w hwT) hw_rad
    rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
        ⟨i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, hb, rfl⟩
    · rcases mem_centerTri_radius hwT with rfl | h1
      · simp at hw_eq
      · omega
    · have hup := hle (.shell (m + 1) (rightBridge m i)) (by rw [bridgeTri_def]; simp)
      have hmk : m = k := by rcases mem_bridgeTri_radius hwT with h | h <;> simp at hup <;> omega
      subst hmk; exact Or.inl ⟨i, rfl⟩
    · have hup := hle (.shell (m + 1) (leftBridge m i)) (by rw [fanTri1_def]; simp)
      have hmk : m = k := by rcases mem_fanTri1_radius hwT with h | h <;> simp at hup <;> omega
      subst hmk; exact Or.inr (Or.inl ⟨i, rfl⟩)
    · have hup := hle (.shell (m + 1) ⟨childStart m i.1, childStart_lt_shellLen m i⟩)
        (by rw [fanTri2_def]; simp)
      have hmk : m = k := by rcases mem_fanTri2_radius hwT with h | h <;> simp at hup <;> omega
      subst hmk; exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
    · have hup := hle (.shell (m + 1) ⟨childStart m i.1 + 1, childStart_add_one_lt_shellLen m i⟩)
        (by rw [fanTri3_def]; simp)
      have hmk : m = k := by rcases mem_fanTri3_radius hwT with h | h <;> simp at hup <;> omega
      subst hmk; exact Or.inr (Or.inr (Or.inr ⟨i, hb, rfl⟩))
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hb, rfl⟩)
    · refine ⟨tri_mem_bridge' k i,
        (mem_combDisk_X7_triangle_iff (k + 2) (tri_mem_bridge' k i)).mpr fun v hv ↦ ?_,
        fun h ↦ ?_⟩
      · rcases mem_bridgeTri_radius hv with h1 | h1 <;> omega
      · have := (mem_combDisk_X7_triangle_iff (k + 1) (tri_mem_bridge' k i)).mp h
          (.shell (k + 1) (rightBridge k i)) (by rw [bridgeTri_def]; simp)
        simp at this
    · refine ⟨tri_mem_fan1' k i,
        (mem_combDisk_X7_triangle_iff (k + 2) (tri_mem_fan1' k i)).mpr fun v hv ↦ ?_,
        fun h ↦ ?_⟩
      · rcases mem_fanTri1_radius hv with h1 | h1 <;> omega
      · have := (mem_combDisk_X7_triangle_iff (k + 1) (tri_mem_fan1' k i)).mp h
          (.shell (k + 1) (leftBridge k i)) (by rw [fanTri1_def]; simp)
        simp at this
    · refine ⟨tri_mem_fan2' k i,
        (mem_combDisk_X7_triangle_iff (k + 2) (tri_mem_fan2' k i)).mpr fun v hv ↦ ?_,
        fun h ↦ ?_⟩
      · rcases mem_fanTri2_radius hv with h1 | h1 <;> omega
      · have := (mem_combDisk_X7_triangle_iff (k + 1) (tri_mem_fan2' k i)).mp h
          (.shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩)
          (by rw [fanTri2_def]; simp)
        simp at this
    · refine ⟨tri_mem_fan3' k i hb,
        (mem_combDisk_X7_triangle_iff (k + 2) (tri_mem_fan3' k i hb)).mpr fun v hv ↦ ?_,
        fun h ↦ ?_⟩
      · rcases mem_fanTri3_radius hv with h1 | h1 <;> omega
      · have := (mem_combDisk_X7_triangle_iff (k + 1) (tri_mem_fan3' k i hb)).mp h
          (.shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩)
          (by rw [fanTri3_def]; simp)
        simp at this

theorem shellTriangles_finite (k : ℕ) : (shellTriangles k).Finite := by
  have hsub : shellTriangles k ⊆
      Set.range (bridgeTri k) ∪ Set.range (fanTri1 k) ∪ Set.range (fanTri2 k) ∪
        Set.range (fun i : {i : Fin (shellLen k) // shellColor k i = true} ↦
          fanTri3 k i.1 i.2) := by
    intro T hT
    rcases (mem_shellTriangles_iff k T).mp hT with
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hb, rfl⟩
    · left; left; left; exact ⟨i, rfl⟩
    · left; left; right; exact ⟨i, rfl⟩
    · left; right; exact ⟨i, rfl⟩
    · right; exact ⟨⟨i, hb⟩, rfl⟩
  exact (((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _) |>.subset hsub

theorem combDisk_triangles_finite (r : ℕ) :
    {T ∈ combDisk X7 .center r | T.card = 3}.Finite := by
  induction r with
  | zero =>
    have hemp : {T ∈ combDisk X7 .center 0 | T.card = 3} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, mem_combDisk_zero_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro rfl; simp
    rw [hemp]; exact Set.finite_empty
  | succ r ih =>
    rcases r with _ | k
    · have h1 : {T ∈ combDisk X7 .center 1 | T.card = 3} ⊆ Set.range centerTri := by
        rintro T ⟨hTD, hTc⟩
        have hT : T ∈ triangles X7 :=
          mem_triangles_iff.mpr ⟨combDisk_subset_complex X7 .center 1 hTD, hTc⟩
        have hle := (mem_combDisk_X7_triangle_iff 1 hT).mp hTD
        rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
            ⟨i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, hb, rfl⟩
        · exact ⟨i, rfl⟩
        · have := hle (.shell (k + 1) (rightBridge k i)) (by rw [bridgeTri_def]; simp)
          simp at this
        · have := hle (.shell (k + 1) (leftBridge k i)) (by rw [fanTri1_def]; simp)
          simp at this
        · have := hle (.shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩)
            (by rw [fanTri2_def]; simp)
          simp at this
        · have := hle (.shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩)
            (by rw [fanTri3_def]; simp)
          simp at this
      exact (Set.finite_range centerTri).subset h1
    · have hunion : {T ∈ combDisk X7 .center (k + 2) | T.card = 3} =
          {T ∈ combDisk X7 .center (k + 1) | T.card = 3} ∪ shellTriangles k := by
        ext T
        simp only [Set.mem_ofPred_eq, Set.mem_union, shellTriangles]
        constructor
        · rintro ⟨hTD, hTc⟩
          by_cases h1 : T ∈ combDisk X7 .center (k + 1)
          · exact Or.inl ⟨h1, hTc⟩
          · exact Or.inr ⟨⟨combDisk_subset_complex X7 .center (k + 2) hTD, hTc⟩, hTD, h1⟩
        · rintro (⟨h1, hTc⟩ | ⟨hT, hTD, _⟩)
          · exact ⟨combDisk_mono X7 .center (Nat.le_succ _) h1, hTc⟩
          · exact ⟨hTD, hT.2⟩
      rw [hunion]
      exact ih.union (shellTriangles_finite k)

theorem combArea_X7_succ_succ_eq_add_shellTriangles (k : ℕ) :
    combArea X7 .center (k + 2) = combArea X7 .center (k + 1) + (shellTriangles k).ncard := by
  have hunion : {T ∈ combDisk X7 .center (k + 2) | T.card = 3} =
      {T ∈ combDisk X7 .center (k + 1) | T.card = 3} ∪ shellTriangles k := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_union, shellTriangles]
    constructor
    · rintro ⟨hTD, hTc⟩
      by_cases h1 : T ∈ combDisk X7 .center (k + 1)
      · exact Or.inl ⟨h1, hTc⟩
      · exact Or.inr ⟨⟨combDisk_subset_complex X7 .center (k + 2) hTD, hTc⟩, hTD, h1⟩
    · rintro (⟨h1, hTc⟩ | ⟨hT, hTD, _⟩)
      · exact ⟨combDisk_mono X7 .center (Nat.le_succ _) h1, hTc⟩
      · exact ⟨hTD, hT.2⟩
  have hdisj : Disjoint {T ∈ combDisk X7 .center (k + 1) | T.card = 3} (shellTriangles k) :=
    Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨_, _, hnot⟩ ↦ hnot h1
  rw [combArea_def, combArea_def, hunion,
    Set.ncard_union_eq hdisj (combDisk_triangles_finite (k + 1)) (shellTriangles_finite k)]

/-- A triangle `T ∈ D(k + 2) \ D(k + 1)` shares an edge with `D(k + 1)` if there exists a
triangle `S ∈ D(k + 1)` and a `2`-element subset `e` contained in both `T` and `S`. -/
def sharesEdgeWithDisk (k : ℕ) (T : Finset X7Vertex) : Prop :=
  T ∈ shellTriangles k ∧
    ∃ S ∈ triangles X7, S ∈ combDisk X7 .center (k + 1) ∧
      ∃ e : Finset X7Vertex, e.card = 2 ∧ e ⊆ T ∧ e ⊆ S

/-- The triangles in `D(k + 2) \ D(k + 1)` that share an edge with a triangle of `D(k + 1)` are
precisely the bridge triangles `bridgeTri k i` (`main.tex` lines 220–221). -/
theorem sharesEdgeWithDisk_iff_bridgeTri (k : ℕ) (T : Finset X7Vertex) :
    sharesEdgeWithDisk k T ↔ ∃ i : Fin (shellLen k), T = bridgeTri k i := by
  constructor
  · rintro ⟨hTsh, S, hS, hSD, e, he2, heT, heS⟩
    have hS_rad := (mem_combDisk_X7_triangle_iff (k + 1) hS).mp hSD
    have he_rad : ∀ v ∈ e, v.radius ≤ k + 1 := fun v hv ↦ hS_rad v (heS hv)
    rcases (mem_shellTriangles_iff k T).mp hTsh with
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hb, rfl⟩
    · exact ⟨i, rfl⟩
    · exfalso
      have hsub : e ⊆ {.shell k i} := fun v hv ↦ by
        have hv1 := he_rad v hv
        have hvT := heT hv
        rw [fanTri1_def] at hvT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · simp at hv1
        · simp at hv1
      have hle := Finset.card_le_card hsub
      rw [he2, Finset.card_singleton] at hle
      omega
    · exfalso
      have hsub : e ⊆ {.shell k i} := fun v hv ↦ by
        have hv1 := he_rad v hv
        have hvT := heT hv
        rw [fanTri2_def] at hvT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · simp at hv1
        · simp at hv1
      have hle := Finset.card_le_card hsub
      rw [he2, Finset.card_singleton] at hle
      omega
    · exfalso
      have hsub : e ⊆ {.shell k i} := fun v hv ↦ by
        have hv1 := he_rad v hv
        have hvT := heT hv
        rw [fanTri3_def] at hvT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · simp at hv1
        · simp at hv1
      have hle := Finset.card_le_card hsub
      rw [he2, Finset.card_singleton] at hle
      omega
  · rintro ⟨i, rfl⟩
    refine ⟨(mem_shellTriangles_iff k (bridgeTri k i)).mpr (Or.inl ⟨i, rfl⟩),
      ringInnerTri k i, ringInnerTri_mem_triangles k i,
      (mem_combDisk_X7_triangle_iff (k + 1) (ringInnerTri_mem_triangles k i)).mpr
        (ringInnerTri_radius_le k i),
      ringEdge k i, ringEdge_card k i, by rw [ringEdge_def, bridgeTri_def]; simp,
      ringEdge_subset_ringInnerTri k i⟩

/-- Every boundary vertex `.shell k i ∈ ∂D(k + 1)` belongs to exactly `2` double-counted
triangles in `D(k + 2) \ D(k + 1)` (sharing an edge with `D(k + 1)`). -/
theorem trianglesInShell_sharesEdge_ncard (k : ℕ) (i : Fin (shellLen k)) :
    {T ∈ trianglesInShell (k + 1) (.shell k i) | sharesEdgeWithDisk k T}.ncard = 2 := by
  have hset : {T ∈ trianglesInShell (k + 1) (.shell k i) | sharesEdgeWithDisk k T} =
      {bridgeTri k i, bridgeTri k (i - 1)} := by
    ext T
    simp only [Set.mem_ofPred_eq, trianglesInShell_shell_eq, Finset.mem_coe,
      sharesEdgeWithDisk_iff_bridgeTri, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hTout, j, rfl⟩
      rw [x7OuterTriangles_shell] at hTout
      split_ifs at hTout <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hTout
      · rcases hTout with h | h | h | h | h
        · exact absurd h.symm fanTri3_ne_bridgeTri
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h.symm fanTri1_ne_bridgeTri
        · exact absurd h.symm fanTri2_ne_bridgeTri
      · rcases hTout with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h.symm fanTri1_ne_bridgeTri
        · exact absurd h.symm fanTri2_ne_bridgeTri
    · rintro (rfl | rfl)
      · refine ⟨?_, i, rfl⟩
        rw [x7OuterTriangles_shell]; split_ifs <;> simp
      · refine ⟨?_, i - 1, rfl⟩
        rw [x7OuterTriangles_shell]; split_ifs <;> simp
  have hne : bridgeTri k i ≠ bridgeTri k (i - 1) := fun h ↦
    fin_ne_sub_one_of_two_le (by have := seven_le_shellLen k; omega) i
      (eq_of_heq (bridgeTri_inj h).2)
  rw [hset, Set.ncard_pair hne]

private def blueFinset (k : ℕ) : Finset (Fin (shellLen k)) :=
  Finset.univ.filter fun i ↦ shellColor k i = true

private lemma mem_blueFinset_iff {k : ℕ} {i : Fin (shellLen k)} :
    i ∈ blueFinset k ↔ shellColor k i = true := by
  simp [blueFinset]

private lemma shellTriangles_eq_union (k : ℕ) :
    shellTriangles k =
      ((Finset.univ.image (bridgeTri k) : Finset (Finset X7Vertex)) : Set (Finset X7Vertex)) ∪
      ((Finset.univ.image (fanTri1 k) : Finset (Finset X7Vertex)) : Set (Finset X7Vertex)) ∪
      ((Finset.univ.image (fanTri2 k) : Finset (Finset X7Vertex)) : Set (Finset X7Vertex)) ∪
      (((blueFinset k).attach.image
        (fun i ↦ fanTri3 k i.1 (mem_blueFinset_iff.mp i.2)) :
          Finset (Finset X7Vertex)) : Set (Finset X7Vertex)) := by
  ext T
  simp only [mem_shellTriangles_iff, Set.mem_union, Finset.mem_coe, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_attach]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hb, rfl⟩)
    · left; left; left; exact ⟨i, rfl⟩
    · left; left; right; exact ⟨i, rfl⟩
    · left; right; exact ⟨i, rfl⟩
    · right; exact ⟨⟨i, mem_blueFinset_iff.mpr hb⟩, rfl⟩
  · rintro (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨⟨i, hi⟩, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, mem_blueFinset_iff.mp hi, rfl⟩))

theorem shellTriangles_ncard_eq (k : ℕ) :
    (shellTriangles k).ncard = 4 * blueCount (k + 1) + 3 * yellowCount (k + 1) := by
  let sB : Finset (Finset X7Vertex) := Finset.univ.image (bridgeTri k)
  let s1 : Finset (Finset X7Vertex) := Finset.univ.image (fanTri1 k)
  let s2 : Finset (Finset X7Vertex) := Finset.univ.image (fanTri2 k)
  let s3 : Finset (Finset X7Vertex) :=
    (blueFinset k).attach.image (fun i ↦ fanTri3 k i.1 (mem_blueFinset_iff.mp i.2))
  have hset : shellTriangles k = ((sB ∪ s1 ∪ s2 ∪ s3 : Finset (Finset X7Vertex)) :
      Set (Finset X7Vertex)) := by
    simpa only [Finset.coe_union] using shellTriangles_eq_union k
  have hdB1 : Disjoint sB s1 := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    exact fanTri1_ne_bridgeTri h
  have hdB12 : Disjoint (sB ∪ s1) s2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with hB | hF1
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hB; exact fanTri2_ne_bridgeTri h
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hF1; exact fanTri1_ne_fanTri2_same h.symm
  have hdB123 : Disjoint (sB ∪ s1 ∪ s2) s3 := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with hB1 | hF2
    · rcases Finset.mem_union.mp hB1 with hB | hF1
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hB; exact fanTri3_ne_bridgeTri h
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hF1; exact fanTri1_ne_fanTri3_same h.symm
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hF2; exact fanTri2_ne_fanTri3_same h.symm
  have hcB : sB.card = shellLen k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (bridgeTri_inj h).2),
      Finset.card_fin]
  have hc1 : s1.card = shellLen k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ fanTri1_inj_right h), Finset.card_fin]
  have hc2 : s2.card = shellLen k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ fanTri2_inj_right h), Finset.card_fin]
  have hc3 : s3.card = blueCount (k + 1) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (fanTri3_inj_right h)),
      Finset.card_attach, blueCount_succ_eq_filter k]
    rfl
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdB123,
    Finset.card_union_of_disjoint hdB12, Finset.card_union_of_disjoint hdB1, hcB, hc1, hc2, hc3,
    ← combPerimeter_X7_succ k, ← blueCount_add_yellowCount_succ k]
  ring

theorem sum_trianglesInShell_ncard_eq (k : ℕ) :
    ∑ i : Fin (shellLen k), (trianglesInShell (k + 1) (.shell k i)).ncard =
      5 * blueCount (k + 1) + 4 * yellowCount (k + 1) := by
  have hterm : ∀ i : Fin (shellLen k),
      (trianglesInShell (k + 1) (.shell k i)).ncard =
        5 * (if shellColor k i = true then 1 else 0) +
          4 * (if shellColor k i = false then 1 else 0) := fun i ↦ by
    rw [trianglesInShell_shell_eq k i, Set.ncard_coe_finset, x7OuterTriangles_shell_card k i]
    cases hc : shellColor k i <;> simp
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, blueCount_succ_eq_filter k,
    yellowCount_succ_eq_filter k]
  simp

theorem sum_trianglesInShell_ncard_eq_shellTriangles_add_perim (k : ℕ) :
    ∑ i : Fin (shellLen k), (trianglesInShell (k + 1) (.shell k i)).ncard =
      (shellTriangles k).ncard + combPerimeter X7 .center (k + 1) := by
  rw [sum_trianglesInShell_ncard_eq k, shellTriangles_ncard_eq k,
    ← blueCount_add_yellowCount_succ k]
  ring

theorem combArea_X7_step (k : ℕ) :
    combArea X7 .center (k + 2) =
      combArea X7 .center (k + 1) + (4 * blueCount (k + 1) + 3 * yellowCount (k + 1)) := by
  rw [combArea_X7_succ_succ_eq_add_shellTriangles k, shellTriangles_ncard_eq k]

theorem combArea_X7_step_fib {r : ℕ} (hr : 1 ≤ r) :
    combArea X7 .center (r + 1) =
      combArea X7 .center r + 7 * (4 * Nat.fib (2 * r - 1) + 3 * Nat.fib (2 * r - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [combArea_X7_step k, blueCount_eq_seven_mul_fib (Nat.le_add_left 1 k),
    yellowCount_eq_seven_mul_fib (Nat.le_add_left 1 k)]
  ring

end Papers.arxiv_2404_04389
