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

public import Papers.arxiv_2404_04389.HyperbolicValence
public import Papers.arxiv_2404_04389.HyperbolicPseudomanifold

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Disk Structure, Boundary $\partial D(r)$, and Intrinsic Color Partition in $X_7$

This module characterizes the inductive combinatorial disks `combDisk X7 .center r`, their
boundary edges `combBoundaryEdges X7 .center (k + 1)` and boundary vertices
`combBoundaryVertices X7 .center (k + 1)`, proves `combPerimeter X7 .center (k + 1) = shellLen k`,
and defines the intrinsic Blue/Yellow vertex partition on $\partial D(r)$ (`2` vs `3` triangles in
$D(r)$, `5` vs `4` triangles in $D(r + 1) \setminus D(r)$).

## Main declarations

- `Papers.arxiv_2404_04389.mem_combDisk_X7_iff`,
  `Papers.arxiv_2404_04389.mem_combDisk_X7_singleton_iff`,
  `Papers.arxiv_2404_04389.mem_combDisk_X7_triangle_iff`: exact radial characterization of
  `combDisk X7 .center r` (`∀ v ∈ τ, v.radius ≤ r`).
- `Papers.arxiv_2404_04389.ringEdge`,
  `Papers.arxiv_2404_04389.mem_combBoundaryEdges_X7_succ_iff`,
  `Papers.arxiv_2404_04389.mem_combBoundaryVertices_X7_succ_iff`,
  `Papers.arxiv_2404_04389.combPerimeter_X7_succ`: exact boundary edge/vertex classification and
  `combPerimeter X7 .center (k + 1) = shellLen k`.
- `Papers.arxiv_2404_04389.trianglesInDisk`, `Papers.arxiv_2404_04389.trianglesInShell`,
  `Papers.arxiv_2404_04389.blueBoundaryVertices`,
  `Papers.arxiv_2404_04389.yellowBoundaryVertices`,
- `Papers.arxiv_2404_04389.blueCount`, `Papers.arxiv_2404_04389.yellowCount`:
  intrinsic Blue/Yellow partition of $\partial D(r)$ and base values `B 1 = 7`, `Y 1 = 0`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Sections 1–2 and 4
(lines 76–107, 112–125, 211–224).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04389

open Finset Set

/-! ### 1. Radial Bounds on Triangles and Exact Characterization of `combDisk X7 .center r` -/

/-- Every two vertices belonging to a triangle of `X7` differ in radius by at most `1`. -/
theorem radius_le_add_one_of_mem_triangle {T : Finset X7Vertex} (hT : T ∈ triangles X7)
    {u v : X7Vertex} (hu : u ∈ T) (hv : v ∈ T) : v.radius ≤ u.radius + 1 := by
  rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
      ⟨i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, hb, rfl⟩
  · rcases mem_centerTri_radius hu with rfl | h1 <;>
      rcases mem_centerTri_radius hv with rfl | h2 <;> simp_all
  · rcases mem_bridgeTri_radius hu with h1 | h1 <;> rcases mem_bridgeTri_radius hv with h2 | h2 <;>
      omega
  · rcases mem_fanTri1_radius hu with h1 | h1 <;> rcases mem_fanTri1_radius hv with h2 | h2 <;>
      omega
  · rcases mem_fanTri2_radius hu with h1 | h1 <;> rcases mem_fanTri2_radius hv with h2 | h2 <;>
      omega
  · rcases mem_fanTri3_radius hu with h1 | h1 <;> rcases mem_fanTri3_radius hv with h2 | h2 <;>
      omega

/-- The canonical ring edge `{.shell k i, .shell k (i + 1)}` on shell `k`. -/
def ringEdge (k : ℕ) (i : Fin (shellLen k)) : Finset X7Vertex :=
  {.shell k i, .shell k (i + 1)}

theorem ringEdge_def (k : ℕ) (i : Fin (shellLen k)) :
    ringEdge k i = {.shell k i, .shell k (i + 1)} := by rfl

theorem ringEdge_card (k : ℕ) (i : Fin (shellLen k)) : (ringEdge k i).card = 2 :=
  Finset.card_pair
    (shell_ne_of_ne (fin_ne_add_one_of_two_le (by have := seven_le_shellLen k; omega) i))

theorem ringEdge_inj (k : ℕ) : Function.Injective (ringEdge k) := by
  intro a b h
  have h1 : a ∈ ({b, b + 1} : Finset (Fin (shellLen k))) := by
    have hm : X7Vertex.shell k a ∈ ringEdge k b :=
      h ▸ (by rw [ringEdge_def]; exact Finset.mem_insert_self _ _)
    rw [ringEdge_def, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · exact (eq_of_heq (X7Vertex.shell.inj hm).2) ▸ Finset.mem_insert_self _ _
    · exact (eq_of_heq (X7Vertex.shell.inj hm).2) ▸
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h2 : a + 1 ∈ ({b, b + 1} : Finset (Fin (shellLen k))) := by
    have hm : X7Vertex.shell k (a + 1) ∈ ringEdge k b :=
      h ▸ (by rw [ringEdge_def]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [ringEdge_def, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · exact (eq_of_heq (X7Vertex.shell.inj hm).2) ▸ Finset.mem_insert_self _ _
    · exact (eq_of_heq (X7Vertex.shell.inj hm).2) ▸
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact eq_of_mem_pair_succ (by have := seven_le_shellLen k; omega) h1 h2

/-- The unique inner triangle of `X7` lying in `D(k + 1)` and containing `ringEdge k i`:
`centerTri i` for `k = 0`, and `x7RingInnerTri m i` for `k = m + 1`. -/
noncomputable def ringInnerTri (k : ℕ) (i : Fin (shellLen k)) : Finset X7Vertex :=
  match k with
  | 0 => centerTri i
  | m + 1 => x7RingInnerTri m i

theorem ringInnerTri_mem_triangles (k : ℕ) (i : Fin (shellLen k)) :
    ringInnerTri k i ∈ triangles X7 := by
  cases k with
  | zero => exact mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inl ⟨i, rfl⟩))
  | succ m => exact x7RingInnerTri_mem_triangles m i

theorem ringEdge_subset_ringInnerTri (k : ℕ) (i : Fin (shellLen k)) :
    ringEdge k i ⊆ ringInnerTri k i := by
  cases k with
  | zero => rw [ringEdge_def, ringInnerTri, centerTri_def]; simp
  | succ m => exact pair_subset_x7RingInnerTri m i

theorem ringInnerTri_radius_le (k : ℕ) (i : Fin (shellLen k)) :
    ∀ v ∈ ringInnerTri k i, v.radius ≤ k + 1 := by
  cases k with
  | zero =>
    intro v hv
    rcases mem_centerTri_radius hv with rfl | h
    · simp
    · simp [h]
  | succ m =>
    intro v hv
    rcases x7RingInnerTri_eq_cases m i with heq | heq | ⟨_, heq⟩
    · rw [ringInnerTri, heq] at hv
      rcases mem_fanTri1_radius hv with h | h <;> omega
    · rw [ringInnerTri, heq] at hv
      rcases mem_fanTri2_radius hv with h | h <;> omega
    · rw [ringInnerTri, heq] at hv
      rcases mem_fanTri3_radius hv with h | h <;> omega

theorem ringInnerTri_exists_radius_eq (k : ℕ) (i : Fin (shellLen k)) :
    ∃ u ∈ ringInnerTri k i, u.radius = k := by
  cases k with
  | zero => exact ⟨.center, by rw [ringInnerTri, centerTri_def]; simp, rfl⟩
  | succ m =>
    rcases x7RingInnerTri_eq_cases m i with heq | heq | ⟨_, heq⟩
    · exact ⟨.shell m (shellParent m i + 1), by rw [ringInnerTri, heq, fanTri1_def]; simp, rfl⟩
    · exact ⟨.shell m (shellParent m i), by rw [ringInnerTri, heq, fanTri2_def]; simp, rfl⟩
    · exact ⟨.shell m (shellParent m i), by rw [ringInnerTri, heq, fanTri3_def]; simp, rfl⟩

theorem ringInnerTri_ne_bridgeTri (k : ℕ) (i : Fin (shellLen k)) :
    ringInnerTri k i ≠ bridgeTri k i := by
  cases k with
  | zero =>
    intro h
    have hm := mem_bridgeTri_radius (h ▸ (by rw [ringInnerTri, centerTri_def]; simp :
      X7Vertex.center ∈ ringInnerTri 0 i))
    simp at hm
  | succ m => exact x7RingInnerTri_ne_bridgeTri m i (m + 1) i

private lemma subset_pair_of_subset_tri_same_radius {k : ℕ} {τ : Finset X7Vertex}
    (hτ : τ.Nonempty) {T : Finset X7Vertex} (hT : T ∈ x7Triangles) (hτT : τ ⊆ T)
    (hr : ∀ v ∈ τ, v.radius = k + 1) :
    (∃ i : Fin (shellLen k), τ = {.shell k i}) ∨
      (∃ i : Fin (shellLen k), τ ⊆ ringEdge k i) := by
  have hτne : τ ≠ ∅ := hτ.ne_empty
  rcases hT with ⟨i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, rfl⟩ | ⟨m, i, hb, rfl⟩
  · obtain ⟨w, hw⟩ := hτ
    have hw1 := hr w hw
    rcases mem_centerTri_radius (hτT hw) with rfl | h1
    · simp at hw1
    · have hk0 : k = 0 := by omega
      subst hk0
      refine Or.inr ⟨i, fun v hv ↦ ?_⟩
      have hv1 := hr v hv
      have hvt := hτT hv
      rw [centerTri_def] at hvt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
      rcases hvt with rfl | rfl | rfl
      · simp at hv1
      · rw [ringEdge_def]; exact Finset.mem_insert_self _ _
      · rw [ringEdge_def]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · obtain ⟨w, hw⟩ := hτ
    have hw1 := hr w hw
    rcases mem_bridgeTri_radius (hτT hw) with h1 | h1
    · have hkm : k = m := by omega
      subst hkm
      refine Or.inr ⟨i, fun v hv ↦ ?_⟩
      have hv1 := hr v hv
      have hvt := hτT hv
      rw [bridgeTri_def] at hvt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
      rcases hvt with rfl | rfl | rfl
      · rw [ringEdge_def]; exact Finset.mem_insert_self _ _
      · rw [ringEdge_def]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · simp at hv1
    · have hkm : k = m + 1 := by omega
      subst hkm
      have hsub : τ ⊆ {.shell (m + 1) (rightBridge m i)} := fun v hv ↦ by
        have hv1 := hr v hv
        have hvt := hτT hv
        rw [bridgeTri_def] at hvt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl
        · simp at hv1
        · simp at hv1
        · exact Finset.mem_singleton_self _
      exact Or.inl ⟨rightBridge m i, (Finset.subset_singleton_iff.mp hsub).resolve_left hτne⟩
  · obtain ⟨w, hw⟩ := hτ
    have hw1 := hr w hw
    rcases mem_fanTri1_radius (hτT hw) with h1 | h1
    · have hkm : k = m := by omega
      subst hkm
      have hsub : τ ⊆ {.shell _ i} := fun v hv ↦ by
        have hv1 := hr v hv
        have hvt := hτT hv
        rw [fanTri1_def] at hvt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · simp at hv1
        · simp at hv1
      exact Or.inl ⟨i, (Finset.subset_singleton_iff.mp hsub).resolve_left hτne⟩
    · have hkm : k = m + 1 := by omega
      subst hkm
      refine Or.inr ⟨leftBridge m i, fun v hv ↦ ?_⟩
      have hv1 := hr v hv
      have hvt := hτT hv
      rw [fanTri1_def] at hvt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
      rcases hvt with rfl | rfl | rfl
      · simp at hv1
      · rw [ringEdge_def]; exact Finset.mem_insert_self _ _
      · have hc0 : (⟨childStart m i.1, childStart_lt_shellLen m i⟩ : Fin (shellLen (m + 1))) =
            leftBridge m i + 1 := by
          rw [leftBridge_eq_childStart_sub_one, sub_add_cancel]
        rw [ringEdge_def, hc0]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · obtain ⟨w, hw⟩ := hτ
    have hw1 := hr w hw
    rcases mem_fanTri2_radius (hτT hw) with h1 | h1
    · have hkm : k = m := by omega
      subst hkm
      have hsub : τ ⊆ {.shell _ i} := fun v hv ↦ by
        have hv1 := hr v hv
        have hvt := hτT hv
        rw [fanTri2_def] at hvt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · simp at hv1
        · simp at hv1
      exact Or.inl ⟨i, (Finset.subset_singleton_iff.mp hsub).resolve_left hτne⟩
    · have hkm : k = m + 1 := by omega
      subst hkm
      refine Or.inr ⟨⟨childStart m i.1, childStart_lt_shellLen m i⟩, fun v hv ↦ ?_⟩
      have hv1 := hr v hv
      have hvt := hτT hv
      rw [fanTri2_def] at hvt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
      rcases hvt with rfl | rfl | rfl
      · simp at hv1
      · rw [ringEdge_def]; exact Finset.mem_insert_self _ _
      · rw [ringEdge_def, fin_mk_add_one_eq (childStart_add_one_lt_shellLen m i)]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · obtain ⟨w, hw⟩ := hτ
    have hw1 := hr w hw
    rcases mem_fanTri3_radius (hτT hw) with h1 | h1
    · have hkm : k = m := by omega
      subst hkm
      have hsub : τ ⊆ {.shell _ i} := fun v hv ↦ by
        have hv1 := hr v hv
        have hvt := hτT hv
        rw [fanTri3_def] at hvt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · simp at hv1
        · simp at hv1
      exact Or.inl ⟨i, (Finset.subset_singleton_iff.mp hsub).resolve_left hτne⟩
    · have hkm : k = m + 1 := by omega
      subst hkm
      refine Or.inr ⟨⟨childStart m i.1 + 1, childStart_add_one_lt_shellLen m i⟩, fun v hv ↦ ?_⟩
      have hv1 := hr v hv
      have hvt := hτT hv
      rw [fanTri3_def] at hvt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
      rcases hvt with rfl | rfl | rfl
      · simp at hv1
      · rw [ringEdge_def]; exact Finset.mem_insert_self _ _
      · rw [ringEdge_def, fin_mk_add_one_eq (childStart_add_two_lt_shellLen m i hb)]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Exact radial characterization of faces in `combDisk X7 .center r`: a finite set `τ` lies in
`combDisk X7 .center r` iff `τ ∈ X7` and every vertex of `τ` has radius `≤ r`. -/
theorem mem_combDisk_X7_iff (r : ℕ) (τ : Finset X7Vertex) :
    τ ∈ combDisk X7 .center r ↔ τ ∈ X7 ∧ ∀ v ∈ τ, v.radius ≤ r := by
  induction r generalizing τ with
  | zero =>
    rw [mem_combDisk_zero_iff]
    constructor
    · rintro rfl
      exact ⟨X7.singleton_mem .center, fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; simp⟩
    · rintro ⟨hτX, hr⟩
      obtain ⟨hτne, _⟩ := hτX
      have hsub : τ ⊆ {.center} := fun v hv ↦ by
        have hv0 := hr v hv
        rcases v with _ | ⟨_, _⟩
        · exact Finset.mem_singleton_self _
        · simp at hv0
      exact (Finset.subset_singleton_iff.mp hsub).resolve_left hτne.ne_empty
  | succ r ih =>
    rw [mem_combDisk_succ_iff]
    constructor
    · rintro (hτ | ⟨hτne, T, hT, hτT, u, hu, huT⟩)
      · obtain ⟨hX, hr⟩ := (ih τ).mp hτ
        exact ⟨hX, fun v hv ↦ Nat.le_succ_of_le (hr v hv)⟩
      · have hur : u.radius ≤ r := ((ih {u}).mp hu).2 u (Finset.mem_singleton_self u)
        exact ⟨(X7.isRelLowerSet_faces hT.1).2 hτT hτne, fun v hv ↦
          (radius_le_add_one_of_mem_triangle hT huT (hτT hv)).trans (Nat.succ_le_succ hur)⟩
    · rintro ⟨hτX, hτr⟩
      by_cases hle : ∀ v ∈ τ, v.radius ≤ r
      · exact Or.inl ((ih τ).mpr ⟨hτX, hle⟩)
      · right
        push Not at hle
        obtain ⟨w, hwτ, hwr⟩ := hle
        have hwr_eq : w.radius = r + 1 := Nat.le_antisymm (hτr w hwτ) hwr
        obtain ⟨hτne, ⟨v, rfl⟩ | ⟨T, hT, hτT⟩⟩ := hτX
        · have hwv : w = v := Finset.mem_singleton.mp hwτ
          rw [← hwv]
          rcases w with _ | ⟨k, i⟩
          · simp at hwr_eq
          · have hrk : r = k := by rw [X7Vertex.radius_shell] at hwr_eq; omega
            subst hrk
            obtain ⟨u, huT, hur⟩ := ringInnerTri_exists_radius_eq r i
            refine ⟨Finset.singleton_nonempty _, ringInnerTri r i,
              ringInnerTri_mem_triangles r i, ?_, u, ?_, huT⟩
            · exact Finset.singleton_subset_iff.mpr
                (ringEdge_subset_ringInnerTri r i (by rw [ringEdge_def]; simp))
            · exact (ih {u}).mpr ⟨X7.singleton_mem u, fun x hx ↦ by
                rw [Finset.mem_singleton.mp hx, hur]⟩
        · by_cases huT : ∃ u ∈ T, u.radius ≤ r
          · obtain ⟨u, hu, hur⟩ := huT
            refine ⟨hτne, T, mem_triangles_X7_iff.mpr hT, hτT, u, ?_, hu⟩
            exact (ih {u}).mpr ⟨X7.singleton_mem u, fun x hx ↦ by
              rw [Finset.mem_singleton.mp hx]; exact hur⟩
          · push Not at huT
            have hT_mem : T ∈ triangles X7 := mem_triangles_X7_iff.mpr hT
            have hτ_eq : ∀ v ∈ τ, v.radius = r + 1 := fun v hv ↦
              Nat.le_antisymm (hτr v hv) (huT v (hτT hv))
            rcases subset_pair_of_subset_tri_same_radius hτne hT hτT hτ_eq with
                ⟨i, rfl⟩ | ⟨i, hsub⟩
            · obtain ⟨u, hu, hur⟩ := ringInnerTri_exists_radius_eq r i
              refine ⟨hτne, ringInnerTri r i, ringInnerTri_mem_triangles r i, ?_, u, ?_, hu⟩
              · exact Finset.singleton_subset_iff.mpr
                  (ringEdge_subset_ringInnerTri r i (by rw [ringEdge_def]; simp))
              · exact (ih {u}).mpr ⟨X7.singleton_mem u, fun x hx ↦ by
                  rw [Finset.mem_singleton.mp hx, hur]⟩
            · obtain ⟨u, hu, hur⟩ := ringInnerTri_exists_radius_eq r i
              refine ⟨hτne, ringInnerTri r i, ringInnerTri_mem_triangles r i,
                hsub.trans (ringEdge_subset_ringInnerTri r i), u, ?_, hu⟩
              exact (ih {u}).mpr ⟨X7.singleton_mem u, fun x hx ↦ by
                rw [Finset.mem_singleton.mp hx, hur]⟩

theorem mem_combDisk_X7_singleton_iff (r : ℕ) (v : X7Vertex) :
    {v} ∈ combDisk X7 .center r ↔ v.radius ≤ r := by
  rw [mem_combDisk_X7_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h v (Finset.mem_singleton_self v),
    fun h ↦ ⟨X7.singleton_mem v, fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact h⟩⟩

theorem mem_combDisk_X7_triangle_iff (r : ℕ) {T : Finset X7Vertex} (hT : T ∈ triangles X7) :
    T ∈ combDisk X7 .center r ↔ ∀ v ∈ T, v.radius ≤ r := by
  rw [mem_combDisk_X7_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hT.1, h⟩⟩

theorem combArea_X7_zero : combArea X7 .center 0 = 0 :=
  combArea_zero X7 .center

theorem combArea_X7_one : combArea X7 .center 1 = 7 := by
  have hset : {T ∈ combDisk X7 .center 1 | T.card = 3} =
      ((Finset.univ.image centerTri : Finset (Finset X7Vertex)) : Set (Finset X7Vertex)) := by
    ext T
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hTD, hTc⟩
      have hT : T ∈ triangles X7 :=
        mem_triangles_iff.mpr ⟨combDisk_subset_complex X7 .center 1 hTD, hTc⟩
      have hr := (mem_combDisk_X7_triangle_iff 1 hT).mp hTD
      rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
          ⟨i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, hb, rfl⟩
      · exact ⟨i, rfl⟩
      · have h := hr (.shell (k + 1) (rightBridge k i)) (by rw [bridgeTri_def]; simp)
        simp at h
      · have h := hr (.shell (k + 1) (leftBridge k i)) (by rw [fanTri1_def]; simp)
        simp at h
      · have h := hr (.shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩)
          (by rw [fanTri2_def]; simp)
        simp at h
      · have h := hr (.shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩)
          (by rw [fanTri3_def]; simp)
        simp at h
    · rintro ⟨i, rfl⟩
      refine ⟨(mem_combDisk_X7_triangle_iff 1 (tri_mem_center' i)).mpr fun v hv ↦ ?_,
        centerTri_card i⟩
      rcases mem_centerTri_radius hv with rfl | h <;> simp_all
  rw [combArea_def, hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ centerTri_inj,
    Finset.card_fin, shellLen_zero]
where
  tri_mem_center' (i : Fin (shellLen 0)) : centerTri i ∈ triangles X7 :=
    mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inl ⟨i, rfl⟩))

/-! ### 2. Exact Boundary Edges, Boundary Vertices, and Perimeter of `D(k + 1)` -/

theorem mem_combBoundaryEdges_X7_succ_iff (k : ℕ) (e : Finset X7Vertex) :
    e ∈ combBoundaryEdges X7 .center (k + 1) ↔ ∃ i : Fin (shellLen k), e = ringEdge k i := by
  simp only [mem_combBoundaryEdges_iff,
    PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff,
    PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isRidge_iff]
  constructor
  · rintro ⟨⟨-, T₀, ⟨⟨hT₀_D, hT₀_2⟩, hT₀_uni⟩, heT₀⟩, he2⟩
    have heD : e ∈ combDisk X7 .center (k + 1) :=
      (combDisk X7 .center (k + 1)).isRelLowerSet_faces hT₀_D |>.2 heT₀
        (Finset.card_pos.mp (by omega))
    have heX : e ∈ X7 := combDisk_subset_complex X7 .center (k + 1) heD
    have hT₀_eq : T₀ = e := (Finset.eq_of_subset_of_card_le heT₀ (by omega)).symm
    subst T₀
    have he_ridgeX : X7.toPreAbstractSimplicialComplex.IsRidge 2 e :=
      (PreAbstractSimplicialComplex.isRidge_iff).mpr ⟨heX, he2⟩
    obtain ⟨T₁, T₂, hT₁₂, hincX⟩ :=
      Set.encard_eq_two.mp (X7_edge_incidentFacets_encard he_ridgeX)
    have hT₁_tri : T₁ ∈ triangles X7 := by
      have hm : T₁ ∈ X7.toPreAbstractSimplicialComplex.incidentFacets 2 e :=
        hincX ▸ Set.mem_insert T₁ {T₂}
      rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff] at hm
      exact ⟨hm.1, hm.2.2⟩
    have hT₂_tri : T₂ ∈ triangles X7 := by
      have hm : T₂ ∈ X7.toPreAbstractSimplicialComplex.incidentFacets 2 e :=
        hincX ▸ Set.mem_insert_of_mem T₁ (Set.mem_singleton T₂)
      rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff] at hm
      exact ⟨hm.1, hm.2.2⟩
    have heT₁ : e ⊆ T₁ := by
      have hm : T₁ ∈ X7.toPreAbstractSimplicialComplex.incidentFacets 2 e :=
        hincX ▸ Set.mem_insert T₁ {T₂}
      exact (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hm).2.1
    have heT₂ : e ⊆ T₂ := by
      have hm : T₂ ∈ X7.toPreAbstractSimplicialComplex.incidentFacets 2 e :=
        hincX ▸ Set.mem_insert_of_mem T₁ (Set.mem_singleton T₂)
      exact (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hm).2.1
    obtain ⟨U, hU_eq⟩ := Set.encard_eq_one.mp hT₀_uni
    have hnot_both : ¬ (T₁ ∈ combDisk X7 .center (k + 1) ∧ T₂ ∈ combDisk X7 .center (k + 1)) := by
      rintro ⟨h1D, h2D⟩
      have h1U : T₁ = U := Set.mem_singleton_iff.mp
        (hU_eq ▸ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
          ⟨h1D, heT₁, hT₁_tri.2⟩)
      have h2U : T₂ = U := Set.mem_singleton_iff.mp
        (hU_eq ▸ PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
          ⟨h2D, heT₂, hT₂_tri.2⟩)
      exact hT₁₂ (h1U.trans h2U.symm)
    have hex_out : ∃ T ∈ triangles X7, e ⊆ T ∧ T ∉ combDisk X7 .center (k + 1) := by
      by_cases h1 : T₁ ∈ combDisk X7 .center (k + 1)
      · exact ⟨T₂, hT₂_tri, heT₂, fun h2 ↦ hnot_both ⟨h1, h2⟩⟩
      · exact ⟨T₁, hT₁_tri, heT₁, h1⟩
    obtain ⟨Tout, hTout_tri, heTout, hTout_not⟩ := hex_out
    have hrad_out : ∃ u ∈ Tout, k + 2 ≤ u.radius := by
      have hn := (mem_combDisk_X7_triangle_iff (k + 1) hTout_tri).not.mp hTout_not
      push Not at hn
      exact hn
    obtain ⟨u, huTout, hu_rad⟩ := hrad_out
    have he_eq_rad : ∀ v ∈ e, v.radius = k + 1 := fun v hv ↦ by
      have hv_le := ((mem_combDisk_X7_iff (k + 1) e).mp heD).2 v hv
      have hu_le := radius_le_add_one_of_mem_triangle hTout_tri (heTout hv) huTout
      omega
    obtain ⟨Tgen, hTgen_mem, heTgen⟩ : ∃ T ∈ x7Triangles, e ⊆ T := by
      rw [X7_def, mem_simplicialComplexOfTriangles_iff] at heX
      obtain ⟨_, ⟨v, rfl⟩ | ⟨T, hT, hsub⟩⟩ := heX
      · simp at he2
      · exact ⟨T, hT, hsub⟩
    rcases subset_pair_of_subset_tri_same_radius (Finset.card_pos.mp (by omega)) hTgen_mem heTgen
        he_eq_rad with ⟨i, rfl⟩ | ⟨i, hsub⟩
    · simp at he2
    · exact ⟨i, Finset.eq_of_subset_of_card_le hsub (by rw [ringEdge_card, he2])⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨Finset.card_pos.mp (by rw [ringEdge_card]; omega), ringEdge k i, ⟨⟨?_,
      ringEdge_card k i⟩, ?_⟩, Finset.Subset.rfl⟩, ringEdge_card k i⟩
    · exact (mem_combDisk_X7_iff (k + 1) (ringEdge k i)).mpr
        ⟨(X7.isRelLowerSet_faces (ringInnerTri_mem_triangles k i).1).2
          (ringEdge_subset_ringInnerTri k i) (Finset.card_pos.mp (by rw [ringEdge_card]; omega)),
         fun v hv ↦ by
          rw [ringEdge_def, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp⟩
    · have hring_in : ringInnerTri k i ∈ combDisk X7 .center (k + 1) :=
        (mem_combDisk_X7_triangle_iff (k + 1) (ringInnerTri_mem_triangles k i)).mpr
          (ringInnerTri_radius_le k i)
      have hbridge_tri : bridgeTri k i ∈ triangles X7 :=
        mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inr (Or.inl ⟨k, i, rfl⟩)))
      have hbridge_out : bridgeTri k i ∉ combDisk X7 .center (k + 1) := fun h ↦ by
        have hrad := (mem_combDisk_X7_triangle_iff (k + 1) hbridge_tri).mp h
          (.shell (k + 1) (rightBridge k i)) (by rw [bridgeTri_def]; simp)
        simp at hrad
      have hinc_pair : X7.toPreAbstractSimplicialComplex.incidentFacets 2 (ringEdge k i) =
          {ringInnerTri k i, bridgeTri k i} := by
        ext T
        simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hTX, heT, hTc⟩
          have hT_tri : T ∈ triangles X7 := ⟨hTX, hTc⟩
          cases k with
          | zero =>
            have h1 := heT (by rw [ringEdge_def]; exact Finset.mem_insert_self _ _)
            have h2 := heT (by
              rw [ringEdge_def]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT_tri) with
                ⟨j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, _, rfl⟩
            · rw [centerTri_def] at h1 h2
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              left; refine congrArg centerTri (eq_of_mem_pair_succ (by decide) ?_ ?_).symm
              · rcases h1 with h | h | h
                · cases h
                · exact (eq_of_heq (X7Vertex.shell.inj h).2) ▸ Finset.mem_insert_self _ _
                · exact (eq_of_heq (X7Vertex.shell.inj h).2) ▸
                    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · rcases h2 with h | h | h
                · cases h
                · exact (eq_of_heq (X7Vertex.shell.inj h).2) ▸ Finset.mem_insert_self _ _
                · exact (eq_of_heq (X7Vertex.shell.inj h).2) ▸
                    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · rcases shell_level_mem_bridgeTri h1 with ⟨rfl, ha1⟩ | ⟨_, _⟩ <;>
                  rcases shell_level_mem_bridgeTri h2 with ⟨_, ha2⟩ | ⟨_, _⟩
              · refine Or.inr (congrArg (bridgeTri 0)
                  (eq_of_mem_pair_succ (n := shellLen 0) (by decide) ?_ ?_).symm)
                · rcases ha1 with h | h
                  · exact (eq_of_heq h) ▸ Finset.mem_insert_self _ _
                  · exact (eq_of_heq h) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                · rcases ha2 with h | h
                  · exact (eq_of_heq h) ▸ Finset.mem_insert_self _ _
                  · exact (eq_of_heq h) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · omega
              · omega
              · omega
            · rcases shell_level_mem_fanTri1 h1 with ⟨rfl, ha1⟩ | ⟨_, _⟩ <;>
                  rcases shell_level_mem_fanTri1 h2 with ⟨_, ha2⟩ | ⟨_, _⟩
              · exact absurd (eq_of_heq (ha1.trans ha2.symm))
                  (fin_ne_add_one_of_two_le (by decide) i)
              · omega
              · omega
              · omega
            · rcases shell_level_mem_fanTri2 h1 with ⟨rfl, ha1⟩ | ⟨_, _⟩ <;>
                  rcases shell_level_mem_fanTri2 h2 with ⟨_, ha2⟩ | ⟨_, _⟩
              · exact absurd (eq_of_heq (ha1.trans ha2.symm))
                  (fin_ne_add_one_of_two_le (by decide) i)
              · omega
              · omega
              · omega
            · rcases shell_level_mem_fanTri3 h1 with ⟨rfl, ha1⟩ | ⟨_, _⟩ <;>
                  rcases shell_level_mem_fanTri3 h2 with ⟨_, ha2⟩ | ⟨_, _⟩
              · exact absurd (eq_of_heq (ha1.trans ha2.symm))
                  (fin_ne_add_one_of_two_le (by decide) i)
              · omega
              · omega
              · omega
          | succ m => exact mem_triangles_X7_of_shell_succ_edge hT_tri heT
        · rintro (rfl | rfl)
          · exact ⟨(ringInnerTri_mem_triangles k i).1, ringEdge_subset_ringInnerTri k i,
              (ringInnerTri_mem_triangles k i).2⟩
          · exact ⟨hbridge_tri.1, by rw [ringEdge_def, bridgeTri_def]; simp, bridgeTri_card k i⟩
      have hset : (combDisk X7 .center (k + 1)).incidentFacets 2 (ringEdge k i) =
          {ringInnerTri k i} := by
        ext T
        simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hTD, heT, hTc⟩
          have hm : T ∈ X7.toPreAbstractSimplicialComplex.incidentFacets 2 (ringEdge k i) :=
            PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
              ⟨combDisk_subset_complex X7 .center (k + 1) hTD, heT, hTc⟩
          rw [hinc_pair] at hm
          rcases hm with rfl | rfl
          · rfl
          · exact absurd hTD hbridge_out
        · rintro rfl
          exact ⟨hring_in, ringEdge_subset_ringInnerTri k i, (ringInnerTri_mem_triangles k i).2⟩
      rw [hset, Set.encard_singleton]

theorem combPerimeter_X7_succ (k : ℕ) :
    combPerimeter X7 .center (k + 1) = shellLen k := by
  have hset : combBoundaryEdges X7 .center (k + 1) =
      Set.range (ringEdge k) := by
    ext e
    simp only [mem_combBoundaryEdges_X7_succ_iff, Set.mem_range, eq_comm]
  rw [combPerimeter_def, hset, Set.ncard_range_of_injective (ringEdge_inj k), Nat.card_fin]

theorem mem_combBoundaryVertices_X7_succ_iff (k : ℕ) (v : X7Vertex) :
    v ∈ combBoundaryVertices X7 .center (k + 1) ↔ ∃ i : Fin (shellLen k), v = .shell k i := by
  simp only [mem_combBoundaryVertices_iff,
    PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff,
    PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isRidge_iff]
  constructor
  · rintro ⟨-, e, ⟨⟨heD, he2⟩, he_one⟩, hve⟩
    have he_bdy : e ∈ combBoundaryEdges X7 .center (k + 1) := by
      simp only [mem_combBoundaryEdges_iff,
        PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff,
        PreAbstractSimplicialComplex.isBoundaryRidge_iff,
        PreAbstractSimplicialComplex.isRidge_iff]
      exact ⟨⟨Finset.card_pos.mp (by omega), e, ⟨⟨heD, he2⟩, he_one⟩, Finset.Subset.rfl⟩, he2⟩
    obtain ⟨i, rfl⟩ := (mem_combBoundaryEdges_X7_succ_iff k e).mp he_bdy
    have hv := Finset.singleton_subset_iff.mp hve
    rw [ringEdge_def, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨i + 1, rfl⟩
  · rintro ⟨i, rfl⟩
    have he_bdy : ringEdge k i ∈ combBoundaryEdges X7 .center (k + 1) :=
      (mem_combBoundaryEdges_X7_succ_iff k (ringEdge k i)).mpr ⟨i, rfl⟩
    simp only [mem_combBoundaryEdges_iff,
      PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff,
      PreAbstractSimplicialComplex.isBoundaryRidge_iff,
      PreAbstractSimplicialComplex.isRidge_iff] at he_bdy
    obtain ⟨⟨-, e, he_bnd, hsub⟩, _⟩ := he_bdy
    refine ⟨Finset.singleton_nonempty _, e, he_bnd,
      (Finset.singleton_subset_iff.mpr (by rw [ringEdge_def]; simp)).trans hsub⟩

theorem combBoundaryVertices_X7_succ_ncard (k : ℕ) :
    (combBoundaryVertices X7 .center (k + 1)).ncard = shellLen k := by
  have hset : combBoundaryVertices X7 .center (k + 1) = Set.range (X7Vertex.shell k) := by
    ext v
    simp only [mem_combBoundaryVertices_X7_succ_iff, Set.mem_range, eq_comm]
  rw [hset, Set.ncard_range_of_injective (fun _ _ h ↦ eq_of_heq (X7Vertex.shell.inj h).2),
    Nat.card_fin]

/-! ### 3. Intrinsic Blue/Yellow Boundary Vertex Partition on $\partial D(r)$ -/

/-- Triangles of `X7` lying in `D(r)` and incident to `v`. -/
def trianglesInDisk (r : ℕ) (v : X7Vertex) : Set (Finset X7Vertex) :=
  {T ∈ triangles X7 | T ∈ combDisk X7 .center r ∧ v ∈ T}

/-- Triangles of `X7` lying in `D(r + 1) \ D(r)` and incident to `v`. -/
def trianglesInShell (r : ℕ) (v : X7Vertex) : Set (Finset X7Vertex) :=
  {T ∈ triangles X7 | T ∈ combDisk X7 .center (r + 1) ∧ T ∉ combDisk X7 .center r ∧ v ∈ T}

theorem trianglesInDisk_shell_eq (k : ℕ) (i : Fin (shellLen k)) :
    trianglesInDisk (k + 1) (.shell k i) =
      ((x7InnerTriangles (.shell k i) : Finset (Finset X7Vertex)) : Set (Finset X7Vertex)) := by
  ext T
  simp only [trianglesInDisk, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hT, hTD, hv⟩
    rcases mem_triangles_X7_of_mem hT hv with hin | hout
    · exact hin
    · obtain ⟨_, _, u, hu, hu_rad⟩ := mem_x7OuterTriangles_props hout
      have hle := ((mem_combDisk_X7_triangle_iff (k + 1) hT).mp hTD) u hu
      simp at hu_rad; omega
  · intro hT
    obtain ⟨hTX, hv, hle⟩ := mem_x7InnerTriangles_props hT
    exact ⟨hTX, (mem_combDisk_X7_triangle_iff (k + 1) hTX).mpr fun u hu ↦ by
      have := hle u hu; simp_all, hv⟩

theorem trianglesInShell_shell_eq (k : ℕ) (i : Fin (shellLen k)) :
    trianglesInShell (k + 1) (.shell k i) =
      ((x7OuterTriangles (.shell k i) : Finset (Finset X7Vertex)) : Set (Finset X7Vertex)) := by
  ext T
  simp only [trianglesInShell, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hT, _, hTnotD, hv⟩
    rcases mem_triangles_X7_of_mem hT hv with hin | hout
    · exfalso
      apply hTnotD
      obtain ⟨_, _, hle⟩ := mem_x7InnerTriangles_props hin
      exact (mem_combDisk_X7_triangle_iff (k + 1) hT).mpr fun u hu ↦
        (hle u hu).trans (by simp)
    · exact hout
  · intro hT
    obtain ⟨hTX, hv, u, hu, hu_rad⟩ := mem_x7OuterTriangles_props hT
    refine ⟨hTX, (mem_combDisk_X7_triangle_iff (k + 2) hTX).mpr fun w hw ↦ ?_,
      fun hDin ↦ ?_, hv⟩
    · exact (radius_le_add_one_of_mem_triangle hTX hv hw).trans (by simp)
    · have := (mem_combDisk_X7_triangle_iff (k + 1) hTX).mp hDin u hu
      simp at hu_rad; omega

/-- The intrinsic set of Blue boundary vertices in $\partial D(r)$ (those adjacent to `2` triangles
in `D(r)`). -/
def blueBoundaryVertices (r : ℕ) : Set X7Vertex :=
  {v ∈ combBoundaryVertices X7 .center r | (trianglesInDisk r v).ncard = 2}

/-- The intrinsic set of Yellow boundary vertices in $\partial D(r)$ (those adjacent to `3`
triangles in `D(r)`). -/
def yellowBoundaryVertices (r : ℕ) : Set X7Vertex :=
  {v ∈ combBoundaryVertices X7 .center r | (trianglesInDisk r v).ncard = 3}

/-- Number $B_r$ of Blue boundary vertices in $\partial D(r)$. -/
noncomputable def blueCount (r : ℕ) : ℕ :=
  (blueBoundaryVertices r).ncard

/-- Number $Y_r$ of Yellow boundary vertices in $\partial D(r)$. -/
noncomputable def yellowCount (r : ℕ) : ℕ :=
  (yellowBoundaryVertices r).ncard

theorem mem_blueBoundaryVertices_succ_iff (k : ℕ) (v : X7Vertex) :
    v ∈ blueBoundaryVertices (k + 1) ↔
      ∃ i : Fin (shellLen k), v = .shell k i ∧ shellColor k i = true := by
  simp only [blueBoundaryVertices, Set.mem_ofPred_eq, mem_combBoundaryVertices_X7_succ_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, hcard⟩
    refine ⟨i, rfl, ?_⟩
    rw [trianglesInDisk_shell_eq k i, Set.ncard_coe_finset,
      x7InnerTriangles_shell_card k i] at hcard
    cases hc : shellColor k i
    · simp [hc] at hcard
    · rfl
  · rintro ⟨i, rfl, hc⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    rw [trianglesInDisk_shell_eq k i, Set.ncard_coe_finset, x7InnerTriangles_shell_card k i, hc]
    rfl

theorem mem_yellowBoundaryVertices_succ_iff (k : ℕ) (v : X7Vertex) :
    v ∈ yellowBoundaryVertices (k + 1) ↔
      ∃ i : Fin (shellLen k), v = .shell k i ∧ shellColor k i = false := by
  simp only [yellowBoundaryVertices, Set.mem_ofPred_eq, mem_combBoundaryVertices_X7_succ_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, hcard⟩
    refine ⟨i, rfl, ?_⟩
    rw [trianglesInDisk_shell_eq k i, Set.ncard_coe_finset,
      x7InnerTriangles_shell_card k i] at hcard
    cases hc : shellColor k i
    · rfl
    · simp [hc] at hcard
  · rintro ⟨i, rfl, hc⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    rw [trianglesInDisk_shell_eq k i, Set.ncard_coe_finset, x7InnerTriangles_shell_card k i, hc]
    rfl

theorem blueCount_one : blueCount 1 = 7 := by
  have hset : blueBoundaryVertices 1 = Set.range (X7Vertex.shell 0) := by
    ext v
    simp only [mem_blueBoundaryVertices_succ_iff, Set.mem_range]
    exact ⟨fun ⟨i, hv, _⟩ ↦ ⟨i, hv.symm⟩, fun ⟨i, hv⟩ ↦ ⟨i, hv.symm, shellColor_zero i⟩⟩
  rw [blueCount, hset,
    Set.ncard_range_of_injective (fun _ _ h ↦ eq_of_heq (X7Vertex.shell.inj h).2),
    Nat.card_fin, shellLen_zero]

theorem yellowCount_one : yellowCount 1 = 0 := by
  have hset : yellowBoundaryVertices 1 = ∅ := by
    ext v
    simp only [mem_yellowBoundaryVertices_succ_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro i _ h
    rw [shellColor_zero i] at h
    cases h
  rw [yellowCount, hset, Set.ncard_empty]

theorem blueCount_succ_eq_filter (k : ℕ) :
    blueCount (k + 1) =
      (Finset.univ.filter fun i : Fin (shellLen k) ↦ shellColor k i = true).card := by
  have hset : blueBoundaryVertices (k + 1) =
      (((Finset.univ.filter fun i : Fin (shellLen k) ↦ shellColor k i = true).image
        (X7Vertex.shell k) : Finset X7Vertex) : Set X7Vertex) := by
    ext v
    simp only [mem_blueBoundaryVertices_succ_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hv, hc⟩ ↦ ⟨i, hc, hv.symm⟩, fun ⟨i, hc, hv⟩ ↦ ⟨i, hv.symm, hc⟩⟩
  rw [blueCount, hset, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun _ _ h ↦ eq_of_heq (X7Vertex.shell.inj h).2)]

theorem yellowCount_succ_eq_filter (k : ℕ) :
    yellowCount (k + 1) =
      (Finset.univ.filter fun i : Fin (shellLen k) ↦ shellColor k i = false).card := by
  have hset : yellowBoundaryVertices (k + 1) =
      (((Finset.univ.filter fun i : Fin (shellLen k) ↦ shellColor k i = false).image
        (X7Vertex.shell k) : Finset X7Vertex) : Set X7Vertex) := by
    ext v
    simp only [mem_yellowBoundaryVertices_succ_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hv, hc⟩ ↦ ⟨i, hc, hv.symm⟩, fun ⟨i, hc, hv⟩ ↦ ⟨i, hv.symm, hc⟩⟩
  rw [yellowCount, hset, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun _ _ h ↦ eq_of_heq (X7Vertex.shell.inj h).2)]

theorem blueCount_add_yellowCount_succ (k : ℕ) :
    blueCount (k + 1) + yellowCount (k + 1) = combPerimeter X7 .center (k + 1) := by
  rw [blueCount_succ_eq_filter k, yellowCount_succ_eq_filter k, combPerimeter_X7_succ k]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (shellLen k))))
    (p := fun i ↦ shellColor k i = true)
  have hnot : (Finset.univ.filter fun i : Fin (shellLen k) ↦ ¬ shellColor k i = true) =
      Finset.univ.filter fun i : Fin (shellLen k) ↦ shellColor k i = false := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
  rw [hnot] at hpart
  simpa using hpart

theorem trianglesInShell_ncard_of_mem_blue {r : ℕ} (hr : 1 ≤ r) {v : X7Vertex}
    (hv : v ∈ blueBoundaryVertices r) : (trianglesInShell r v).ncard = 5 := by
  rcases r with _ | k
  · omega
  · obtain ⟨i, rfl, hc⟩ := (mem_blueBoundaryVertices_succ_iff k v).mp hv
    rw [trianglesInShell_shell_eq k i, Set.ncard_coe_finset, x7OuterTriangles_shell_card k i, hc]
    rfl

theorem trianglesInShell_ncard_of_mem_yellow {r : ℕ} (hr : 1 ≤ r) {v : X7Vertex}
    (hv : v ∈ yellowBoundaryVertices r) : (trianglesInShell r v).ncard = 4 := by
  rcases r with _ | k
  · omega
  · obtain ⟨i, rfl, hc⟩ := (mem_yellowBoundaryVertices_succ_iff k v).mp hv
    rw [trianglesInShell_shell_eq k i, Set.ncard_coe_finset, x7OuterTriangles_shell_card k i, hc]
    rfl

end Papers.arxiv_2404_04389
