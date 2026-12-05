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

public import Papers.arxiv_2404_04389.HyperbolicTriangleIncidences

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Local Triangle Valence and Inner/Outer Decomposition in $X_7$

This module defines the inward and outward triangle stars `x7InnerTriangles v` and
`x7OuterTriangles v` around every vertex `v : X7Vertex`, proves they partition the triangles of
`X7` incident to `v`, counts `0` / `2` / `3` inward triangles and `7` / `5` / `4` outward triangles
according to vertex color, and deduces `X7_vertex_triangle_ncard` (`7` triangles at every vertex).

## Main declarations

- `Papers.arxiv_2404_04389.x7InnerTriangles`,
  `Papers.arxiv_2404_04389.x7OuterTriangles`: inward (vertices of radius `≤ v.radius`) and
  outward (containing a vertex of radius `v.radius + 1`) triangle stars at `v`.
- `Papers.arxiv_2404_04389.triangles_X7_mem_eq`,
  `Papers.arxiv_2404_04389.disjoint_x7Inner_x7Outer`: exact disjoint decomposition of
  `{T ∈ triangles X7 | v ∈ T}`.
- `Papers.arxiv_2404_04389.x7InnerTriangles_center_card`,
  `Papers.arxiv_2404_04389.x7InnerTriangles_shell_card`,
  `Papers.arxiv_2404_04389.x7OuterTriangles_center_card`,
  `Papers.arxiv_2404_04389.x7OuterTriangles_shell_card`,
  `Papers.arxiv_2404_04389.X7_vertex_triangle_ncard`: exact counts (`2` / `3` inner, `5` / `4`
  outer, and `7` total triangles at every vertex of $X_7$).

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Sections 1–2 and 4
(lines 67–75, 122–125, 211–218).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04389

open Finset Set

/-! ### 1. Inward and Outward Triangle Stars at Each Vertex -/

/-- The finset of inward triangles containing `v : X7Vertex` (those whose vertices all have radius
`≤ v.radius`): empty at `.center`, `2` at blue shell vertices, and `3` at yellow vertices. -/
noncomputable def x7InnerTriangles : X7Vertex → Finset (Finset X7Vertex)
  | .center => ∅
  | .shell 0 i => {centerTri i, centerTri (i - 1)}
  | .shell (k + 1) j =>
    if hf : shellColor (k + 1) j = false then
      if hb : shellColor k (shellParent k j) = true then
        {bridgeTri k (shellParent k j), fanTri1 k (shellParent k j + 1),
          fanTri3 k (shellParent k j) hb}
      else
        {bridgeTri k (shellParent k j), fanTri1 k (shellParent k j + 1),
          fanTri2 k (shellParent k j)}
    else if hpos : j.1 = childStart k (shellParent k j).1 then
      {fanTri1 k (shellParent k j), fanTri2 k (shellParent k j)}
    else
      {fanTri2 k (shellParent k j),
        fanTri3 k (shellParent k j) (shellParent_blue_and_middle_of_ne hf hpos).1}

theorem x7InnerTriangles_center : x7InnerTriangles .center = ∅ := by rfl

theorem x7InnerTriangles_shell_zero (i : Fin (shellLen 0)) :
    x7InnerTriangles (.shell 0 i) = {centerTri i, centerTri (i - 1)} := by rfl

theorem x7InnerTriangles_shell_succ (k : ℕ) (j : Fin (shellLen (k + 1))) :
    x7InnerTriangles (.shell (k + 1) j) =
      if hf : shellColor (k + 1) j = false then
        if hb : shellColor k (shellParent k j) = true then
          {bridgeTri k (shellParent k j), fanTri1 k (shellParent k j + 1),
            fanTri3 k (shellParent k j) hb}
        else
          {bridgeTri k (shellParent k j), fanTri1 k (shellParent k j + 1),
            fanTri2 k (shellParent k j)}
      else if hpos : j.1 = childStart k (shellParent k j).1 then
        {fanTri1 k (shellParent k j), fanTri2 k (shellParent k j)}
      else
        {fanTri2 k (shellParent k j),
          fanTri3 k (shellParent k j) (shellParent_blue_and_middle_of_ne hf hpos).1} := by rfl

/-- The finset of outward triangles containing `v : X7Vertex` (each containing a vertex of radius
`v.radius + 1`): `7` at `.center`, `5` at blue shell vertices, and `4` at yellow vertices. -/
def x7OuterTriangles : X7Vertex → Finset (Finset X7Vertex)
  | .center => Finset.univ.image centerTri
  | .shell k i =>
    let base : Finset (Finset X7Vertex) :=
      {bridgeTri k i, bridgeTri k (i - 1), fanTri1 k i, fanTri2 k i}
    if hb : shellColor k i = true then insert (fanTri3 k i hb) base else base

theorem x7OuterTriangles_center :
    x7OuterTriangles .center = Finset.univ.image centerTri := by rfl

theorem x7OuterTriangles_shell (k : ℕ) (i : Fin (shellLen k)) :
    x7OuterTriangles (.shell k i) =
      let base : Finset (Finset X7Vertex) :=
        {bridgeTri k i, bridgeTri k (i - 1), fanTri1 k i, fanTri2 k i}
      if hb : shellColor k i = true then insert (fanTri3 k i hb) base else base := by rfl

private lemma tri_mem_center (i : Fin (shellLen 0)) :
    centerTri i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inl ⟨i, rfl⟩))

private lemma tri_mem_bridge (k : ℕ) (i : Fin (shellLen k)) :
    bridgeTri k i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inr (Or.inl ⟨k, i, rfl⟩)))

private lemma tri_mem_fan1 (k : ℕ) (i : Fin (shellLen k)) :
    fanTri1 k i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inr (Or.inr (Or.inl ⟨k, i, rfl⟩))))

private lemma tri_mem_fan2 (k : ℕ) (i : Fin (shellLen k)) :
    fanTri2 k i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, i, rfl⟩)))))

private lemma tri_mem_fan3 (k : ℕ) (i : Fin (shellLen k)) (hb : shellColor k i = true) :
    fanTri3 k i hb ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, i, hb, rfl⟩)))))

private lemma fanTri3_congr {k : ℕ} {i₁ i₂ : Fin (shellLen k)}
    {hb₁ : shellColor k i₁ = true} {hb₂ : shellColor k i₂ = true} (h : i₁ = i₂) :
    fanTri3 k i₁ hb₁ = fanTri3 k i₂ hb₂ := by
  subst h; rfl

private lemma rightBridge_eq_childStart_add_two {k : ℕ} {i : Fin (shellLen k)}
    (hb : shellColor k i = true) :
    rightBridge k i = ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩ := by
  ext; dsimp; rw [rightBridge_val, hb, stepLen_true]; omega

private lemma rightBridge_eq_childStart_add_one {k : ℕ} {i : Fin (shellLen k)}
    (hb : shellColor k i = false) :
    rightBridge k i = ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ := by
  ext; dsimp; rw [rightBridge_val, hb, stepLen_false]; omega

/-- Every triangle in `x7InnerTriangles v` contains `v` and has all vertices of radius
`≤ v.radius`. -/
theorem mem_x7InnerTriangles_props {v : X7Vertex} {T : Finset X7Vertex}
    (hT : T ∈ x7InnerTriangles v) :
    T ∈ triangles X7 ∧ v ∈ T ∧ ∀ u ∈ T, u.radius ≤ v.radius := by
  rcases v with _ | ⟨k, j⟩
  · simp [x7InnerTriangles] at hT
  · rcases k with _ | k
    · simp only [x7InnerTriangles_shell_zero, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl
      · refine ⟨tri_mem_center j, by rw [centerTri_def]; simp, fun u hu ↦ ?_⟩
        rcases mem_centerTri_radius hu with rfl | h
        · simp
        · simp [h]
      · refine ⟨tri_mem_center (j - 1), by rw [centerTri_def, sub_add_cancel]; simp, fun u hu ↦ ?_⟩
        rcases mem_centerTri_radius hu with rfl | h
        · simp
        · simp [h]
    · rw [x7InnerTriangles_shell_succ] at hT
      split_ifs at hT with hf hb hpos
      · have hjr : j = rightBridge k (shellParent k j) :=
          eq_rightBridge_of_shellColor_eq_false hf
        have hjl : j = leftBridge k (shellParent k j + 1) := by
          rw [leftBridge_def, add_sub_cancel_right]; exact hjr
        have hj2 : j = ⟨childStart k (shellParent k j).1 + 2,
            childStart_add_two_lt_shellLen k (shellParent k j) hb⟩ :=
          hjr.trans (rightBridge_eq_childStart_add_two hb)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl
        · refine ⟨tri_mem_bridge k _, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) (rightBridge k (shellParent k j)) ∈
                bridgeTri k (shellParent k j) := by rw [bridgeTri_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hjr] at h1
          · rcases mem_bridgeTri_radius hu with h | h <;> simp [h]
        · refine ⟨tri_mem_fan1 k _, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) (leftBridge k (shellParent k j + 1)) ∈
                fanTri1 k (shellParent k j + 1) := by rw [fanTri1_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hjl] at h1
          · rcases mem_fanTri1_radius hu with h | h <;> simp [h]
        · refine ⟨tri_mem_fan3 k _ hb, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) ⟨childStart k (shellParent k j).1 + 2,
                childStart_add_two_lt_shellLen k (shellParent k j) hb⟩ ∈
                fanTri3 k (shellParent k j) hb := by rw [fanTri3_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hj2] at h1
          · rcases mem_fanTri3_radius hu with h | h <;> simp [h]
      · have hbf : shellColor k (shellParent k j) = false := Bool.eq_false_iff.mpr hb
        have hjr : j = rightBridge k (shellParent k j) :=
          eq_rightBridge_of_shellColor_eq_false hf
        have hjl : j = leftBridge k (shellParent k j + 1) := by
          rw [leftBridge_def, add_sub_cancel_right]; exact hjr
        have hj1 : j = ⟨childStart k (shellParent k j).1 + 1,
            childStart_add_one_lt_shellLen k (shellParent k j)⟩ :=
          hjr.trans (rightBridge_eq_childStart_add_one hbf)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl
        · refine ⟨tri_mem_bridge k _, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) (rightBridge k (shellParent k j)) ∈
                bridgeTri k (shellParent k j) := by rw [bridgeTri_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hjr] at h1
          · rcases mem_bridgeTri_radius hu with h | h <;> simp [h]
        · refine ⟨tri_mem_fan1 k _, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) (leftBridge k (shellParent k j + 1)) ∈
                fanTri1 k (shellParent k j + 1) := by rw [fanTri1_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hjl] at h1
          · rcases mem_fanTri1_radius hu with h | h <;> simp [h]
        · refine ⟨tri_mem_fan2 k _, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) ⟨childStart k (shellParent k j).1 + 1,
                childStart_add_one_lt_shellLen k (shellParent k j)⟩ ∈
                fanTri2 k (shellParent k j) := by rw [fanTri2_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hj1] at h1
          · rcases mem_fanTri2_radius hu with h | h <;> simp [h]
      · have hj : j = ⟨childStart k (shellParent k j).1,
            childStart_lt_shellLen k (shellParent k j)⟩ := Fin.ext hpos
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl
        · refine ⟨tri_mem_fan1 k _, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) ⟨childStart k (shellParent k j).1,
                childStart_lt_shellLen k (shellParent k j)⟩ ∈
                fanTri1 k (shellParent k j) := by rw [fanTri1_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hj] at h1
          · rcases mem_fanTri1_radius hu with h | h <;> simp [h]
        · refine ⟨tri_mem_fan2 k _, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) ⟨childStart k (shellParent k j).1,
                childStart_lt_shellLen k (shellParent k j)⟩ ∈
                fanTri2 k (shellParent k j) := by rw [fanTri2_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hj] at h1
          · rcases mem_fanTri2_radius hu with h | h <;> simp [h]
      · obtain ⟨hblue, hj⟩ := shellParent_blue_and_middle_of_ne hf hpos
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl
        · refine ⟨tri_mem_fan2 k _, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) ⟨childStart k (shellParent k j).1 + 1,
                childStart_add_one_lt_shellLen k (shellParent k j)⟩ ∈
                fanTri2 k (shellParent k j) := by rw [fanTri2_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hj] at h1
          · rcases mem_fanTri2_radius hu with h | h <;> simp [h]
        · refine ⟨tri_mem_fan3 k _ hblue, ?_, fun u hu ↦ ?_⟩
          · have h1 : X7Vertex.shell (k + 1) ⟨childStart k (shellParent k j).1 + 1,
                childStart_add_one_lt_shellLen k (shellParent k j)⟩ ∈
                fanTri3 k (shellParent k j) hblue := by rw [fanTri3_def]; simp
            rwa [← congrArg (X7Vertex.shell (k + 1)) hj] at h1
          · rcases mem_fanTri3_radius hu with h | h <;> simp [h]

/-- Every triangle in `x7OuterTriangles v` contains `v` and contains a vertex of radius
`v.radius + 1`. -/
theorem mem_x7OuterTriangles_props {v : X7Vertex} {T : Finset X7Vertex}
    (hT : T ∈ x7OuterTriangles v) :
    T ∈ triangles X7 ∧ v ∈ T ∧ ∃ u ∈ T, u.radius = v.radius + 1 := by
  rcases v with _ | ⟨k, i⟩
  · simp only [x7OuterTriangles_center, Finset.mem_image, Finset.mem_univ, true_and] at hT
    obtain ⟨i, rfl⟩ := hT
    exact ⟨tri_mem_center i, by rw [centerTri_def]; simp,
      .shell 0 i, by rw [centerTri_def]; simp, rfl⟩
  · rw [x7OuterTriangles_shell] at hT
    have hbase : ∀ {S : Finset X7Vertex},
        S ∈ ({bridgeTri k i, bridgeTri k (i - 1), fanTri1 k i, fanTri2 k i} :
          Finset (Finset X7Vertex)) →
        S ∈ triangles X7 ∧ X7Vertex.shell k i ∈ S ∧
          ∃ u ∈ S, u.radius = (X7Vertex.shell k i).radius + 1 := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · exact ⟨tri_mem_bridge k i, by rw [bridgeTri_def]; simp,
          .shell (k + 1) (rightBridge k i), by rw [bridgeTri_def]; simp, rfl⟩
      · exact ⟨tri_mem_bridge k (i - 1), by rw [bridgeTri_def, sub_add_cancel]; simp,
          .shell (k + 1) (rightBridge k (i - 1)), by rw [bridgeTri_def]; simp, rfl⟩
      · exact ⟨tri_mem_fan1 k i, by rw [fanTri1_def]; simp,
          .shell (k + 1) (leftBridge k i), by rw [fanTri1_def]; simp, rfl⟩
      · exact ⟨tri_mem_fan2 k i, by rw [fanTri2_def]; simp,
          .shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩,
          by rw [fanTri2_def]; simp, rfl⟩
    split_ifs at hT with hb
    · rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact ⟨tri_mem_fan3 k i hb, by rw [fanTri3_def]; simp,
          .shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩,
          by rw [fanTri3_def]; simp, rfl⟩
      · exact hbase hT'
    · exact hbase hT

private lemma bridgeTri_mem_inner (k : ℕ) (i : Fin (shellLen k)) :
    bridgeTri k i ∈ x7InnerTriangles (.shell (k + 1) (rightBridge k i)) := by
  rw [x7InnerTriangles_shell_succ]
  have hp : shellParent k (rightBridge k i) = i := shellParent_rightBridge k i
  split_ifs with hf hb hpos
  · simp only [Finset.mem_insert, Finset.mem_singleton]; left; exact congrArg (bridgeTri k) hp.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton]; left; exact congrArg (bridgeTri k) hp.symm
  · exact absurd (shellColor_rightBridge_eq_false k i) hf
  · exact absurd (shellColor_rightBridge_eq_false k i) hf

private lemma fanTri1_leftBridge_mem_inner (k : ℕ) (i : Fin (shellLen k)) :
    fanTri1 k i ∈ x7InnerTriangles (.shell (k + 1) (leftBridge k i)) := by
  rw [x7InnerTriangles_shell_succ]
  have hp : shellParent k (leftBridge k i) + 1 = i := by
    rw [leftBridge_def, shellParent_rightBridge, sub_add_cancel]
  split_ifs with hf hb hpos
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    right; left; exact congrArg (fanTri1 k) hp.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    right; left; exact congrArg (fanTri1 k) hp.symm
  · exact absurd (shellColor_leftBridge_eq_false k i) hf
  · exact absurd (shellColor_leftBridge_eq_false k i) hf

private lemma fanTri1_childStart_mem_inner (k : ℕ) (i : Fin (shellLen k)) :
    fanTri1 k i ∈ x7InnerTriangles
      (.shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩) := by
  rw [x7InnerTriangles_shell_succ]
  have hp : shellParent k ⟨childStart k i.1, childStart_lt_shellLen k i⟩ = i :=
    shellParent_childStart k i
  split_ifs with hf hb hpos
  · have ht := shellColor_childStart_eq_true k i; rw [ht] at hf; cases hf
  · have ht := shellColor_childStart_eq_true k i; rw [ht] at hf; cases hf
  · simp only [Finset.mem_insert, Finset.mem_singleton]; left; exact congrArg (fanTri1 k) hp.symm
  · exfalso; apply hpos; rw [hp]

private lemma fanTri2_childStart_mem_inner (k : ℕ) (i : Fin (shellLen k)) :
    fanTri2 k i ∈ x7InnerTriangles
      (.shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩) := by
  rw [x7InnerTriangles_shell_succ]
  have hp : shellParent k ⟨childStart k i.1, childStart_lt_shellLen k i⟩ = i :=
    shellParent_childStart k i
  split_ifs with hf hb hpos
  · have ht := shellColor_childStart_eq_true k i; rw [ht] at hf; cases hf
  · have ht := shellColor_childStart_eq_true k i; rw [ht] at hf; cases hf
  · simp only [Finset.mem_insert, Finset.mem_singleton]; right; exact congrArg (fanTri2 k) hp.symm
  · exfalso; apply hpos; rw [hp]

private lemma fanTri2_childMid_mem_inner (k : ℕ) (i : Fin (shellLen k)) :
    fanTri2 k i ∈ x7InnerTriangles
      (.shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩) := by
  rw [x7InnerTriangles_shell_succ]
  have hp : shellParent k ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ = i :=
    shellParent_childStart_add_one k i
  split_ifs with hf hb hpos
  · exfalso
    have hc := shellColor_childStart_add_one k i
    have hb' : shellColor k i = true := hp ▸ hb
    rw [hf, hb'] at hc
    cases hc
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    right; right; exact congrArg (fanTri2 k) hp.symm
  · exfalso; rw [hp] at hpos; dsimp at hpos; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    left; exact congrArg (fanTri2 k) hp.symm

private lemma fanTri3_childMid_mem_inner (k : ℕ) (i : Fin (shellLen k))
    (hb : shellColor k i = true) :
    fanTri3 k i hb ∈ x7InnerTriangles
      (.shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩) := by
  rw [x7InnerTriangles_shell_succ]
  have hp : shellParent k ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ = i :=
    shellParent_childStart_add_one k i
  split_ifs with hf hb' hpos
  · have ht := shellColor_childStart_add_one_eq_true k i hb; rw [ht] at hf; cases hf
  · have ht := shellColor_childStart_add_one_eq_true k i hb; rw [ht] at hf; cases hf
  · exfalso; rw [hp] at hpos; dsimp at hpos; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    right; exact fanTri3_congr hp.symm

private lemma fanTri3_childEnd_mem_inner (k : ℕ) (i : Fin (shellLen k))
    (hb : shellColor k i = true) :
    fanTri3 k i hb ∈ x7InnerTriangles
      (.shell (k + 1) ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩) := by
  have hr : (⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩ :
      Fin (shellLen (k + 1))) = rightBridge k i :=
    (rightBridge_eq_childStart_add_two hb).symm
  rw [hr, x7InnerTriangles_shell_succ]
  have hp : shellParent k (rightBridge k i) = i := shellParent_rightBridge k i
  split_ifs with hf hb' hpos
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    right; right; exact fanTri3_congr hp.symm
  · exfalso; exact hb' (hp.symm ▸ hb)
  · exact absurd (shellColor_rightBridge_eq_false k i) hf
  · exact absurd (shellColor_rightBridge_eq_false k i) hf

/-- Every triangle of `X7` containing `v` lies in either `x7InnerTriangles v` or
`x7OuterTriangles v`. -/
theorem mem_triangles_X7_of_mem {v : X7Vertex} {T : Finset X7Vertex}
    (hT : T ∈ triangles X7) (hv : v ∈ T) :
    T ∈ x7InnerTriangles v ∨ T ∈ x7OuterTriangles v := by
  rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
      ⟨i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, hb, rfl⟩
  · rcases v with _ | ⟨k, j⟩
    · right; rw [x7OuterTriangles_center]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [centerTri_def] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h1 | h1 | h1
      · cases h1
      · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; obtain rfl := eq_of_heq hj
        left; rw [x7InnerTriangles_shell_zero]; simp
      · obtain ⟨rfl, hj⟩ := X7Vertex.shell.inj h1; obtain rfl := eq_of_heq hj
        left; rw [x7InnerTriangles_shell_zero, add_sub_cancel_right]; simp
  · rcases v with _ | ⟨k, j⟩
    · have h := mem_bridgeTri_radius hv; simp at h
    · rcases shell_level_mem_bridgeTri hv with ⟨rfl, h1 | h1⟩ | ⟨rfl, h1⟩
      · obtain rfl := eq_of_heq h1; right
        rw [x7OuterTriangles_shell]; split_ifs <;> simp
      · obtain rfl := eq_of_heq h1; right
        rw [x7OuterTriangles_shell]; split_ifs <;> simp
      · obtain rfl := eq_of_heq h1; left; exact bridgeTri_mem_inner m i
  · rcases v with _ | ⟨k, j⟩
    · have h := mem_fanTri1_radius hv; simp at h
    · rcases shell_level_mem_fanTri1 hv with ⟨rfl, h1⟩ | ⟨rfl, h1 | h1⟩
      · obtain rfl := eq_of_heq h1; right
        rw [x7OuterTriangles_shell]; split_ifs <;> simp
      · obtain rfl := eq_of_heq h1; left; exact fanTri1_leftBridge_mem_inner m i
      · obtain rfl := eq_of_heq h1; left; exact fanTri1_childStart_mem_inner m i
  · rcases v with _ | ⟨k, j⟩
    · have h := mem_fanTri2_radius hv; simp at h
    · rcases shell_level_mem_fanTri2 hv with ⟨rfl, h1⟩ | ⟨rfl, h1 | h1⟩
      · obtain rfl := eq_of_heq h1; right
        rw [x7OuterTriangles_shell]; split_ifs <;> simp
      · obtain rfl := eq_of_heq h1; left; exact fanTri2_childStart_mem_inner m i
      · obtain rfl := eq_of_heq h1; left; exact fanTri2_childMid_mem_inner m i
  · rcases v with _ | ⟨k, j⟩
    · have h := mem_fanTri3_radius hv; simp at h
    · rcases shell_level_mem_fanTri3 hv with ⟨rfl, h1⟩ | ⟨rfl, h1 | h1⟩
      · obtain rfl := eq_of_heq h1; right
        rw [x7OuterTriangles_shell]; split_ifs; simp
      · obtain rfl := eq_of_heq h1; left; exact fanTri3_childMid_mem_inner m i hb
      · obtain rfl := eq_of_heq h1; left; exact fanTri3_childEnd_mem_inner m i hb

/-- Exact decomposition `{T ∈ triangles X7 | v ∈ T} = ↑(x7InnerTriangles v ∪ x7OuterTriangles v)`.
-/
theorem triangles_X7_mem_eq (v : X7Vertex) :
    {T ∈ triangles X7 | v ∈ T} = ((x7InnerTriangles v ∪ x7OuterTriangles v :
      Finset (Finset X7Vertex)) : Set (Finset X7Vertex)) := by
  ext T
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union]
  refine ⟨fun ⟨hT, hv⟩ ↦ mem_triangles_X7_of_mem hT hv, fun h ↦ h.elim
    (fun h' ↦ let ⟨h1, h2, _⟩ := mem_x7InnerTriangles_props h'; ⟨h1, h2⟩)
    (fun h' ↦ let ⟨h1, h2, _⟩ := mem_x7OuterTriangles_props h'; ⟨h1, h2⟩)⟩

/-- `x7InnerTriangles v` and `x7OuterTriangles v` are disjoint. -/
theorem disjoint_x7Inner_x7Outer (v : X7Vertex) :
    Disjoint (x7InnerTriangles v) (x7OuterTriangles v) := by
  rw [Finset.disjoint_left]
  intro T h1 h2
  obtain ⟨_, _, hle⟩ := mem_x7InnerTriangles_props h1
  obtain ⟨_, _, u, hu, hu_rad⟩ := mem_x7OuterTriangles_props h2
  have := hle u hu
  omega

/-! ### 2. Exact Cardinalities and 7-Valence Theorem -/

theorem x7InnerTriangles_center_card : (x7InnerTriangles .center).card = 0 := by
  rw [x7InnerTriangles_center, Finset.card_empty]

theorem x7InnerTriangles_shell_card (k : ℕ) (i : Fin (shellLen k)) :
    (x7InnerTriangles (.shell k i)).card = if shellColor k i then 2 else 3 := by
  rcases k with _ | k
  · have h0 : shellColor 0 i = true := shellColor_zero i
    have hrhs : (if shellColor 0 i then 2 else 3) = 2 := by simp [h0]
    rw [hrhs, x7InnerTriangles_shell_zero]
    exact Finset.card_pair (fun h ↦ fin_ne_sub_one_of_two_le (by decide) i (centerTri_inj h))
  · rcases Bool.dichotomy (shellColor (k + 1) i) with hc | hc
    · have hrhs : (if shellColor (k + 1) i then 2 else 3) = 3 := by simp [hc]
      rw [hrhs, x7InnerTriangles_shell_succ]
      split_ifs with h1
      · have he1 : bridgeTri k (shellParent k i) ≠ fanTri1 k (shellParent k i + 1) :=
          fanTri1_ne_bridgeTri.symm
        have he2 : bridgeTri k (shellParent k i) ≠ fanTri3 k (shellParent k i) h1 :=
          fanTri3_ne_bridgeTri.symm
        have he3 : fanTri1 k (shellParent k i + 1) ≠ fanTri3 k (shellParent k i) h1 :=
          fanTri1_ne_fanTri3_same
        rw [Finset.card_insert_of_notMem (by simp [he1, he2]), Finset.card_pair he3]
      · have he1 : bridgeTri k (shellParent k i) ≠ fanTri1 k (shellParent k i + 1) :=
          fanTri1_ne_bridgeTri.symm
        have he2 : bridgeTri k (shellParent k i) ≠ fanTri2 k (shellParent k i) :=
          fanTri2_ne_bridgeTri.symm
        have he3 : fanTri1 k (shellParent k i + 1) ≠ fanTri2 k (shellParent k i) :=
          fanTri1_ne_fanTri2_same
        rw [Finset.card_insert_of_notMem (by simp [he1, he2]), Finset.card_pair he3]
    · have hrhs : (if shellColor (k + 1) i then 2 else 3) = 2 := by simp [hc]
      rw [hrhs, x7InnerTriangles_shell_succ]
      split_ifs with h1
      · rw [hc] at h1; cases h1
      · rw [hc] at h1; cases h1
      · exact Finset.card_pair fanTri1_ne_fanTri2_same
      · exact Finset.card_pair fanTri2_ne_fanTri3_same

theorem x7OuterTriangles_center_card : (x7OuterTriangles .center).card = 7 := by
  rw [x7OuterTriangles_center, Finset.card_image_of_injective _ centerTri_inj, Finset.card_fin,
    shellLen_zero]

theorem x7OuterTriangles_shell_card (k : ℕ) (i : Fin (shellLen k)) :
    (x7OuterTriangles (.shell k i)).card = if shellColor k i then 5 else 4 := by
  rw [x7OuterTriangles_shell]
  have hb_ne : bridgeTri k i ≠ bridgeTri k (i - 1) := fun h ↦
    fin_ne_sub_one_of_two_le (by have := seven_le_shellLen k; omega) i
      (eq_of_heq (bridgeTri_inj h).2)
  have hbase_card :
      ({bridgeTri k i, bridgeTri k (i - 1), fanTri1 k i, fanTri2 k i} :
        Finset (Finset X7Vertex)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by
        simp [hb_ne, fanTri1_ne_bridgeTri.symm, fanTri2_ne_bridgeTri.symm]),
      Finset.card_insert_of_notMem (by
        simp [fanTri1_ne_bridgeTri.symm, fanTri2_ne_bridgeTri.symm]),
      Finset.card_pair fanTri1_ne_fanTri2_same]
  split_ifs with hb
  · rw [Finset.card_insert_of_notMem (by
      simp [fanTri3_ne_bridgeTri, fanTri1_ne_fanTri3_same.symm, fanTri2_ne_fanTri3_same.symm]),
      hbase_card]
  · exact hbase_card

/-- Every vertex of `X7` lies in exactly `7` triangles. -/
theorem X7_vertex_triangle_ncard (v : X7Vertex) :
    {T ∈ triangles X7 | v ∈ T}.ncard = 7 := by
  rw [triangles_X7_mem_eq v, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint (disjoint_x7Inner_x7Outer v)]
  rcases v with _ | ⟨k, i⟩
  · rw [x7InnerTriangles_center_card, x7OuterTriangles_center_card]
  · rw [x7InnerTriangles_shell_card k i, x7OuterTriangles_shell_card k i]
    cases shellColor k i <;> rfl

end Papers.arxiv_2404_04389
