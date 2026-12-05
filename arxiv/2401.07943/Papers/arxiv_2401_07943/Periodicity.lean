module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import Papers.arxiv_2401_07943.Barriers

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.GCD.Basic

/-!
# Birays, Eventual Additive Periodicity, and the Periodicity Theorem

This module formalizes Section 4 (together with its Section 5 Forest Nim world extension) of
Aidan Hennessey, *Tree and Tripod Nim* (`arXiv:2401.07943v1`):

1. **Eventual additive periodicity (`IsAddPeriodic`)**:
   - `IsAddPeriodic f` (`∃ N π, 0 < π ∧ ∀ n > N, f (n + π) = f n + π`), multiple-of-period
     iteration `IsAddPeriodic.add_mul`, and unit-shift invariance `IsAddPeriodic.shift_iff`.
2. **World P-position coordinate bounds**:
   - `NimWorld.coord_le_one_add_sum_erase_of_isP_interior`: on interior world P-positions, every
     leaf coordinate satisfies $a_i \le 1 + \sum_{j \ne i} a_j$.
   - `endNim3Center2World` and `exists_exterior_isP_not_coord_le_one_add_sum_erase`: concrete
     3-stack End-Nim counterexample at an exterior coordinate (`n = 0`).
   - `NimWorld.coord_le_one_add_inner_add_sum_erase_of_isP`: sharp uniform bound across all world
     positions (interior and exterior) incorporating $\sum_u \mathrm{innerSize}(u)$.
3. **Birays, seeing, size, and completion sequence (Definitions 4.1–4.4)**:
   - `Biray W`, `Biray.coords`, `Biray.pos`, `Biray.carrier`, `Biray.ray`, `Biray.colRay`,
     `Biray.Sees`, `Biray.SeesInWorld`, `Biray.size`, `Biray.size_lt_of_seesInWorld`, and
     `Biray.completionSeq`.
4. **Periodicity Theorem (Theorem 5)**:
   - `Biray.isAddPeriodic_completionSeq_iff`, `Biray.exists_shift_isP_iff`, and
     `Biray.isAddPeriodic_completionSeq`, proved by nested strong induction on `Fintype.card U` and
     `Biray.size` via partial barrier isometries (`IsPartialBarrierIsometry.isP_iff`) and pigeonhole
     on Type-1 shadow patterns.

## Main declarations

- `IsAddPeriodic`, `IsAddPeriodic.add_mul`, `IsAddPeriodic.shift_iff`
- `NimWorld.coord_le_one_add_sum_erase_of_isP_interior`, `endNim3Center2World`,
  `exists_exterior_isP_not_coord_le_one_add_sum_erase`,
  `NimWorld.coord_le_one_add_inner_add_sum_erase_of_isP`
- `Biray`, `Biray.coords`, `Biray.pos`, `Biray.carrier`, `Biray.ray`, `Biray.colRay`,
  `Biray.Sees`, `Biray.SeesInWorld`, `Biray.size`, `Biray.size_lt_of_seesInWorld`,
  `Biray.completionSeq`
- `Biray.isAddPeriodic_completionSeq_iff`, `Biray.exists_shift_isP_iff`,
  `Biray.isAddPeriodic_completionSeq`

## Source correspondence

- Section 4 (`main.tex`, lines 569–650, `arXiv:2401.07943v1`): Definitions 4.1–4.4 and Theorem 5
  (Periodicity Theorem).
- Section 5 (`main.tex`, line 662): extension of birays and the Periodicity Theorem to Forest Nim
  worlds.

## Formalization Notes

- Section 4, proof of the Periodicity Theorem (`main.tex`, lines 642–648, `arXiv:2401.07943v1`):
  the proof states that for any P-position $p = l_W^{-1}(a_1, \dots, a_d)$ in a world $W$ and each
  $i$, $a_i \le 1 + \sum_{j \ne i} a_j$, and applies this bound at $p = l_W^{-1}(k, n, a_3, \dots,
  a_d)$ with $0 \le n \le N + m\pi$. On interior positions ($a_j > 0$ for all $j$),
  `NimWorld.coord_le_one_add_sum_erase_of_isP_interior` confirms the stated inequality. At an
  exterior position with $n = 0$, exhausting leaf $2$ can expose an adjacent internal vertex of
  fixed size $s$, contributing $s$ to the leaf sum along leaf $1$: on `endNim3Center2World`
  (`SimpleGraph.pathGraph 3` with center stack size $2$), the exterior position at $(2, 0)$ is
  two-stack Nim $(2, 2)$ (hence a P-position), yet $a_0 = 2 > 1 + 0$
  (`exists_exterior_isP_not_coord_le_one_add_sum_erase`). Adding $\sum_u \mathrm{innerSize}(u)$
  (`NimWorld.coord_le_one_add_inner_add_sum_erase_of_isP`) holds across all interior and exterior
  world positions and yields the finite Type-1 shadow window required by Theorem 5.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2401_07943

/-! ### 1. Eventual Additive Periodicity -/

/-- A sequence `f : ℕ → ℕ` is **eventually additively periodic** if there exist `N` and `π > 0`
such that `f (n + π) = f n + π` for all `n > N`. -/
def IsAddPeriodic (f : ℕ → ℕ) : Prop :=
  ∃ N π : ℕ, 0 < π ∧ ∀ n > N, f (n + π) = f n + π

theorem isAddPeriodic_def (f : ℕ → ℕ) :
    IsAddPeriodic f = (∃ N π : ℕ, 0 < π ∧ ∀ n > N, f (n + π) = f n + π) := by rfl

@[simp]
theorem isAddPeriodic_iff {f : ℕ → ℕ} :
    IsAddPeriodic f ↔ ∃ N π : ℕ, 0 < π ∧ ∀ n > N, f (n + π) = f n + π := by rfl

/-- Iterating an eventual additive period `π` by `k * π` shifts values by `k * π`. -/
theorem IsAddPeriodic.add_mul {f : ℕ → ℕ} {N π : ℕ}
    (h : ∀ n > N, f (n + π) = f n + π) {n : ℕ} (hn : N < n) (k : ℕ) :
    f (n + k * π) = f n + k * π := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : n + (k + 1) * π = n + k * π + π := by rw [Nat.succ_mul, Nat.add_assoc]
    rw [hstep, h (n + k * π) (by omega), ih, Nat.succ_mul, Nat.add_assoc]

/-- Eventual additive periodicity is invariant under a unit index shift `n ↦ f (n + 1)`. -/
theorem IsAddPeriodic.shift_iff {f : ℕ → ℕ} :
    IsAddPeriodic (fun n ↦ f (n + 1)) ↔ IsAddPeriodic f := by
  constructor
  · rintro ⟨N, π, hπ, h⟩
    refine ⟨N + 1, π, hπ, fun n hn ↦ ?_⟩
    have h1 : n - 1 + π + 1 = n + π := by omega
    have h2 : n - 1 + 1 = n := by omega
    simpa only [h1, h2] using h (n - 1) (by omega)
  · rintro ⟨N, π, hπ, h⟩
    refine ⟨N, π, hπ, fun n hn ↦ ?_⟩
    dsimp only
    rw [show n + π + 1 = n + 1 + π by omega]
    exact h (n + 1) (by omega)

/-! ### 2. World P-Position Coordinate Bounds and Exterior Counterexample -/

private lemma ofPlayable_varLeaf {V : Type*} {p : ForestNimPos V} {l : V}
    (hl : p.IsPlayable l) : (ForestRay.ofPlayable p l).varLeaf = l := by
  set R := ForestRay.ofPlayable p l
  by_contra hne
  have h0 : (R.seq 0).size R.varLeaf = 0 := R.size_seq_varLeaf 0
  have h1 : (R.seq 1).size R.varLeaf = 1 := R.size_seq_varLeaf 1
  rw [ForestRay.ofPlayable_seq hl, ForestNimPos.move_size_of_ne _ hne] at h0 h1
  omega

namespace NimWorld

section Bounds

variable {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)

/-- Every vertex of `W` with subsingleton neighborhood in `W.graph` equals `W.leaf i` for some `i`.
-/
theorem exists_leaf_of_subsingleton {u : U} (hu : (W.graph.neighborSet u).Subsingleton) :
    ∃ i : Fin d, W.leaf i = u := by
  classical
  let f : Fin d → {v : U // (W.graph.neighborSet v).Subsingleton} :=
    fun i ↦ ⟨W.leaf i, W.subsingleton_neighborSet_leaf i⟩
  have hinj : Injective f := fun _ _ h ↦ W.leaf_injective (congrArg Subtype.val h)
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_congr W.leafEquiv⟩
  obtain ⟨i, hi⟩ := hbij.2 ⟨u, hu⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- The graph of any world position `W.posOf x` is a subgraph of `W.graph`. -/
theorem posOf_graph_le (x : LatticeCoords d) : (W.posOf x).graph ≤ W.graph := by
  by_cases hx : ∀ j : Fin d, 0 < x.1 j
  · rw [W.posOf_graph_of_pos hx]
  · push Not at hx
    obtain ⟨j, hj⟩ := hx
    rw [W.posOf_graph_of_eq_zero (i := j) (by omega)]
    exact W.graph.deleteIncidenceSet_le _

/-- Any leaf `W.leaf i` with `0 < x.1 i` is playable in `W.posOf x` (interior or exterior). -/
theorem isPlayable_posOf_leaf_of_pos {x : LatticeCoords d} {i : Fin d} (hi : 0 < x.1 i) :
    (W.posOf x).IsPlayable (W.leaf i) := by
  rw [ForestNimPos.isPlayable_iff, ForestNimPos.mem_verts_iff, W.posOf_size_leaf]
  exact ⟨hi, fun a ha b hb ↦
    W.subsingleton_neighborSet_leaf i (W.posOf_graph_le x ha) (W.posOf_graph_le x hb)⟩

/-- **Interior P-completion coordinate bound** (`main.tex`, line 644): for every interior
P-position `W.posOf x` (`0 < x.1 j` for all `j`), `x.1 i ≤ 1 + ∑ j ∈ Finset.univ.erase i, x.1 j`. -/
theorem coord_le_one_add_sum_erase_of_isP_interior {x : LatticeCoords d}
    (hx : ∀ j : Fin d, 0 < x.1 j) (hP : (W.posOf x).IsP) (i : Fin d) :
    x.1 i ≤ 1 + ∑ j ∈ Finset.univ.erase i, x.1 j := by
  classical
  let L := LatticeRay.through i x.1 fun j _ ↦ hx j
  have hseq : (W.rayOf L).seq (x.1 i) = W.posOf x := by
    rw [W.rayOf_seq]; congr 1; ext j; simp [L]
  have hcomp : x.1 i = (W.rayOf L).pCompletion :=
    ((W.rayOf L).isP_seq_iff_eq_pCompletion).mp (hseq ▸ hP)
  have hbound := (W.rayOf L).pCompletion_le_leafSum_add_one
  have hsub : (W.rayOf L).otherPlayableLeaves ⊆ (Finset.univ.erase i).image W.leaf := by
    intro u hu
    obtain ⟨hne, hplay⟩ := ForestRay.mem_otherPlayableLeaves_iff.mp hu
    rw [W.rayOf_varLeaf, LatticeRay.through_axis] at hne
    rw [W.rayOf_seq] at hplay
    obtain ⟨j, rfl⟩ :=
      (W.isPlayable_posOf_iff_of_pos (L.point_pos_of_pos Nat.one_pos) u).mp hplay
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨fun hji ↦ hne (congrArg W.leaf hji), Finset.mem_univ j⟩, rfl⟩
  have hls : (W.rayOf L).leafSum ≤ ∑ j ∈ Finset.univ.erase i, x.1 j := by
    rw [ForestRay.leafSum_def]
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ W.leaf_injective h]
    refine le_of_eq (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [W.rayOf_seq, W.posOf_size_leaf, LatticeRay.through_point_val,
      Function.update_of_ne (Finset.mem_erase.mp hj).1]
  omega

/-- **Uniform P-completion coordinate bound** across all positions in `W.world`: for every
P-position `W.posOf x` and every `i : Fin d`,
`x.1 i ≤ 1 + (∑ u : U, W.innerSize u) + ∑ j ∈ Finset.univ.erase i, x.1 j`. -/
theorem coord_le_one_add_inner_add_sum_erase_of_isP {x : LatticeCoords d}
    (hP : (W.posOf x).IsP) (i : Fin d) :
    x.1 i ≤ 1 + (∑ u : U, W.innerSize u) + ∑ j ∈ Finset.univ.erase i, x.1 j := by
  classical
  rcases Nat.eq_zero_or_pos (x.1 i) with hi0 | hi_pos
  · omega
  · set p := W.posOf x
    have hplay : p.IsPlayable (W.leaf i) := W.isPlayable_posOf_leaf_of_pos hi_pos
    let R := ForestRay.ofPlayable p (W.leaf i)
    have hseq : R.seq (x.1 i) = p :=
      (W.posOf_size_leaf x i) ▸ ForestRay.ofPlayable_seq_self hplay
    have hcomp : x.1 i = R.pCompletion := (R.isP_seq_iff_eq_pCompletion).mp (hseq ▸ hP)
    have hbound := R.pCompletion_le_leafSum_add_one
    have hvar : R.varLeaf = W.leaf i := ofPlayable_varLeaf hplay
    let S := Finset.univ.erase (W.leaf i)
    have hsub : R.otherPlayableLeavesAt (x.1 i) ⊆ S := fun u hu ↦
      Finset.mem_erase.mpr ⟨hvar ▸ (ForestRay.mem_otherPlayableLeavesAt_iff.mp hu).1,
        Finset.mem_univ u⟩
    have hls1 : R.leafSum ≤ ∑ u ∈ S, p.size u := by
      rw [R.leafSum_eq_of_pos hi_pos, hseq]; exact Finset.sum_le_sum_of_subset hsub
    have hsplit : ∑ u ∈ S, p.size u =
        (∑ u ∈ S.filter (fun u ↦ ¬ (W.graph.neighborSet u).Subsingleton), p.size u) +
          ∑ u ∈ S.filter (fun u ↦ (W.graph.neighborSet u).Subsingleton), p.size u := by
      rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    have hinner :
        ∑ u ∈ S.filter (fun u ↦ ¬ (W.graph.neighborSet u).Subsingleton), p.size u ≤
          ∑ u : U, W.innerSize u := by
      refine (le_of_eq (Finset.sum_congr rfl fun u hu ↦ ?_)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      rw [W.posOf_size_apply, W.sizeFn_of_not_subsingleton _ (Finset.mem_filter.mp hu).2]
    have hleaves_eq :
        S.filter (fun u ↦ (W.graph.neighborSet u).Subsingleton) =
          (Finset.univ.erase i).image W.leaf := by
      ext u
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_image]
      refine ⟨fun ⟨hne, hsub_u⟩ ↦ ?_, fun ⟨j, hji, hju⟩ ↦ by
        subst hju; exact ⟨W.leaf_injective.ne hji, W.subsingleton_neighborSet_leaf j⟩⟩
      obtain ⟨j, hj⟩ := W.exists_leaf_of_subsingleton hsub_u
      exact ⟨j, fun hji ↦ hne (hj.symm.trans (congrArg W.leaf hji)), hj⟩
    have hleaves :
        ∑ u ∈ S.filter (fun u ↦ (W.graph.neighborSet u).Subsingleton), p.size u =
          ∑ j ∈ Finset.univ.erase i, x.1 j := by
      rw [hleaves_eq, Finset.sum_image fun _ _ _ _ h ↦ W.leaf_injective h]
      exact Finset.sum_congr rfl fun j _ ↦ W.posOf_size_leaf x j
    rw [hsplit] at hls1
    omega

end Bounds

end NimWorld

private lemma pathGraph3_subsingleton_iff (u : Fin 3) :
    ((SimpleGraph.pathGraph 3).neighborSet u).Subsingleton ↔ u = 0 ∨ u = 2 := by
  fin_cases u
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ a ha b hb ↦ ?_⟩
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at ha hb; omega
  · refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    have h0 : (0 : Fin 3) ∈ (SimpleGraph.pathGraph 3).neighborSet 1 := by
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj]; omega
    have h2 : (2 : Fin 3) ∈ (SimpleGraph.pathGraph 3).neighborSet 1 := by
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj]; omega
    exact absurd (h h0 h2) (by decide)
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ a ha b hb ↦ ?_⟩
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at ha hb; omega

/-- Concrete 3-stack End-Nim world on `Fin 3` (`SimpleGraph.pathGraph 3`) with fixed center stack
size `2` at vertex `1` and variable leaves `0` and `2`. -/
def endNim3Center2World : NimWorld (Fin 3) 2 where
  graph := SimpleGraph.pathGraph 3
  acyclic := SimpleGraph.isAcyclic_pathGraph 3
  innerSize _ := 2
  innerSize_pos _ _ := by decide
  leafEquiv :=
    { toFun := fun i ↦
        if i = 0 then ⟨0, (pathGraph3_subsingleton_iff 0).mpr (Or.inl rfl)⟩
        else ⟨2, (pathGraph3_subsingleton_iff 2).mpr (Or.inr rfl)⟩
      invFun := fun u ↦ if u.1 = 0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨u, hu⟩ ↦ by
        rcases (pathGraph3_subsingleton_iff u).mp hu with rfl | rfl <;> rfl }

private lemma isPlayable_of_zero_at {q : ForestNimPos (Fin 3)} {e : Fin 3} (hqe : q.size e = 0)
    {u : Fin 3} (hue : u ≠ e) : q.IsPlayable u ↔ 0 < q.size u := by
  rw [ForestNimPos.isPlayable_iff, ForestNimPos.mem_verts_iff]
  have hnot : e ∉ q.size.support := by simp [hqe]
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun a ha b hb ↦ ?_⟩⟩
  have hau : a ≠ u := (q.graph.ne_of_adj ha).symm
  have hbu : b ≠ u := (q.graph.ne_of_adj hb).symm
  have hae : a ≠ e := fun h ↦ hnot (h ▸ (q.adj_mem ha).2)
  have hbe : b ≠ e := fun h ↦ hnot (h ▸ (q.adj_mem hb).2)
  omega

private lemma isP_iff_of_end_zero {e o : Fin 3} (heo : e ≠ o) (he1 : e ≠ 1) (ho1 : o ≠ 1)
    {q : ForestNimPos (Fin 3)} (hqe : q.size e = 0) : q.IsP ↔ q.size o = q.size 1 := by
  induction q using (wellFounded_forestNimDigraph (Fin 3)).induction with
  | h q ih =>
    rw [ForestNimPos.isP_iff]
    constructor
    · intro hP
      rcases lt_trichotomy (q.size o) (q.size 1) with hlt | heq | hgt
      · have hp1 := (isPlayable_of_zero_at hqe he1.symm).mpr (by omega)
        have hadj := forestNimDigraph_adj.mpr ⟨1, hp1, q.size o, hlt, rfl⟩
        have hm := (ih _ hadj (by rw [ForestNimPos.move_size_of_ne _ he1, hqe])).mpr
          (by rw [ForestNimPos.move_size_of_ne _ ho1, ForestNimPos.move_size_self])
        exact (hP _ hadj hm).elim
      · exact heq
      · have hpo := (isPlayable_of_zero_at hqe heo.symm).mpr (by omega)
        have hadj := forestNimDigraph_adj.mpr ⟨o, hpo, q.size 1, hgt, rfl⟩
        have hm := (ih _ hadj (by rw [ForestNimPos.move_size_of_ne _ heo, hqe])).mpr
          (by rw [ForestNimPos.move_size_self, ForestNimPos.move_size_of_ne _ ho1.symm])
        exact (hP _ hadj hm).elim
    · intro heq q' hadj
      obtain ⟨u, hu, m, hm, rfl⟩ := forestNimDigraph_adj.mp hadj
      have hue : u ≠ e := fun h ↦ by rw [h, hqe] at hm; omega
      have hm_e : (q.move u m).size e = 0 := by rw [ForestNimPos.move_size_of_ne _ hue.symm, hqe]
      rw [ih _ (forestNimDigraph_adj.mpr ⟨u, hu, m, hm, rfl⟩) hm_e]
      have hu_cases : u = o ∨ u = 1 := by omega
      rcases hu_cases with rfl | rfl
      · rw [ForestNimPos.move_size_self, ForestNimPos.move_size_of_ne _ ho1.symm]; omega
      · rw [ForestNimPos.move_size_of_ne _ ho1, ForestNimPos.move_size_self]; omega

/-- **Exterior counterexample to the unadjusted leaf-sum coordinate inequality**: in the 3-stack
End-Nim world `endNim3Center2World` (`SimpleGraph.pathGraph 3`, center stack size `2`), the
exterior position at `x = ![2, 0]` is a P-position (two-stack Nim `(2, 2)`), yet
`x.1 0 = 2 > 1 + ∑ j ∈ Finset.univ.erase 0, x.1 j = 1`. -/
theorem exists_exterior_isP_not_coord_le_one_add_sum_erase :
    ∃ (W : NimWorld (Fin 3) 2) (x : LatticeCoords 2) (i : Fin 2),
      W.graph.IsTree ∧ W.posOf x ∈ W.exterior ∧ (W.posOf x).IsP ∧
        ¬ x.1 i ≤ 1 + ∑ j ∈ Finset.univ.erase i, x.1 j := by
  have h21_pos : ∀ j : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) j := fun j ↦ by fin_cases j <;> decide
  let x : LatticeCoords 2 := ⟨Function.update ![2, 1] 1 0, atMostOneZero_update h21_pos 1 0⟩
  have hx0 : x.1 0 = 2 := by simp [x]
  have hx1 : x.1 1 = 0 := by simp [x]
  refine ⟨endNim3Center2World, x, 0, SimpleGraph.isTree_pathGraph_add_one 2,
    endNim3Center2World.posOf_mem_exterior_iff.mpr ⟨1, hx1⟩, ?_, ?_⟩
  · set W := endNim3Center2World
    have hl0 := (pathGraph3_subsingleton_iff (W.leaf 0)).mp (W.subsingleton_neighborSet_leaf 0)
    have hl1 := (pathGraph3_subsingleton_iff (W.leaf 1)).mp (W.subsingleton_neighborSet_leaf 1)
    have hl_ne : W.leaf 0 ≠ W.leaf 1 := W.leaf_injective.ne (by decide)
    have hs1 : (W.posOf x).size 1 = 2 := by
      rw [W.posOf_size_apply, W.sizeFn_of_not_subsingleton]
      · rfl
      · rw [show W.graph = SimpleGraph.pathGraph 3 from rfl, pathGraph3_subsingleton_iff]; decide
    have hs_l0 : (W.posOf x).size (W.leaf 0) = 2 := (W.posOf_size_leaf x 0).trans hx0
    have hs_l1 : (W.posOf x).size (W.leaf 1) = 0 := (W.posOf_size_leaf x 1).trans hx1
    rcases hl1 with h1 | h1 <;> rcases hl0 with h0 | h0
    · exact absurd (h0.trans h1.symm) hl_ne
    · rw [h1] at hs_l1; rw [h0] at hs_l0
      exact (isP_iff_of_end_zero (e := 0) (o := 2) (by decide) (by decide) (by decide) hs_l1).mpr
        (hs_l0.trans hs1.symm)
    · rw [h1] at hs_l1; rw [h0] at hs_l0
      exact (isP_iff_of_end_zero (e := 2) (o := 0) (by decide) (by decide) (by decide) hs_l1).mpr
        (hs_l0.trans hs1.symm)
    · exact absurd (h0.trans h1.symm) hl_ne
  · have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton, hx0, hx1]
    omega

/-! ### 3. Birays, Seeing, Size, and Completion Sequence (Definitions 4.1–4.4) -/

/-- **Definition 4.1 (Biray)**: a 2-parameter family of positions in a `d`-dimensional world `W`
obtained by varying two distinct leaf coordinates `axis₁ ≠ axis₂` over `(m, n) ≠ (0, 0)` while
holding all remaining leaf coordinates fixed at positive integers `fixed j > 0`. -/
@[ext]
structure Biray {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) where
  /-- First variable leaf coordinate index. -/
  axis₁ : Fin d
  /-- Second variable leaf coordinate index. -/
  axis₂ : Fin d
  /-- The two variable leaf indices are distinct. -/
  axis_ne : axis₁ ≠ axis₂
  /-- Fixed stack sizes on leaves outside `{axis₁, axis₂}` (normalized to `0` at both axes). -/
  fixed : Fin d → ℕ
  /-- Normalization at `axis₁`. -/
  fixed_axis₁ : fixed axis₁ = 0
  /-- Normalization at `axis₂`. -/
  fixed_axis₂ : fixed axis₂ = 0
  /-- Every leaf outside `{axis₁, axis₂}` has strictly positive fixed stack size. -/
  fixed_pos : ∀ j : Fin d, j ≠ axis₁ → j ≠ axis₂ → 0 < fixed j

namespace Biray

section API

variable {U : Type*} [Fintype U] {d : ℕ} {W : NimWorld U d}

/-- Dual biray swapping `axis₁` and `axis₂`. -/
def symm (B : Biray W) : Biray W where
  axis₁ := B.axis₂
  axis₂ := B.axis₁
  axis_ne := B.axis_ne.symm
  fixed := B.fixed
  fixed_axis₁ := B.fixed_axis₂
  fixed_axis₂ := B.fixed_axis₁
  fixed_pos j hj1 hj2 := B.fixed_pos j hj2 hj1

/-- Row lattice ray `B_b` (`b > 0`), fixing `axis₂ = b` and varying `axis₁`. -/
def ray (B : Biray W) (b : ℕ) (hb : 0 < b) : LatticeRay d where
  axis := B.axis₁
  coords := Function.update B.fixed B.axis₂ b
  coords_axis := by rw [Function.update_of_ne B.axis_ne, B.fixed_axis₁]
  coords_pos j hj := by
    by_cases hj2 : j = B.axis₂
    · subst hj2; simpa using hb
    · rw [Function.update_of_ne hj2]; exact B.fixed_pos j hj hj2

/-- Column lattice ray fixing `axis₁ = a` (`a > 0`) and varying `axis₂`. -/
def colRay (B : Biray W) (a : ℕ) (ha : 0 < a) : LatticeRay d :=
  B.symm.ray a ha

private lemma coords_mem_atMostOneZero (B : Biray W) (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    Function.update (Function.update B.fixed B.axis₂ n) B.axis₁ m ∈ AtMostOneZero d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm : 0 < m := Nat.pos_of_ne_zero (hmn.resolve_right (by simp))
    have heq : Function.update (Function.update B.fixed B.axis₂ 0) B.axis₁ m =
        ((B.colRay m hm).point 0).1 := by
      rw [(B.colRay m hm).point_val]
      exact Function.update_comm B.axis_ne.symm 0 m B.fixed
    rw [heq]; exact ((B.colRay m hm).point 0).2
  · change Function.update (B.ray n hn).coords (B.ray n hn).axis m ∈ AtMostOneZero d
    rw [← (B.ray n hn).point_val]
    exact ((B.ray n hn).point m).2

/-- Lattice coordinate tuple `B_{m, n}` of `B` for `(m, n) ≠ (0, 0)`. -/
def coords (B : Biray W) (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) : LatticeCoords d :=
  ⟨Function.update (Function.update B.fixed B.axis₂ n) B.axis₁ m,
    B.coords_mem_atMostOneZero m n hmn⟩

@[simp]
theorem coords_apply_axis₁ (B : Biray W) (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    (B.coords m n hmn).1 B.axis₁ = m := by simp [coords]

@[simp]
theorem coords_apply_axis₂ (B : Biray W) (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    (B.coords m n hmn).1 B.axis₂ = n := by simp [coords, B.axis_ne.symm]

theorem coords_apply_of_ne (B : Biray W) (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) {j : Fin d}
    (hj₁ : j ≠ B.axis₁) (hj₂ : j ≠ B.axis₂) :
    (B.coords m n hmn).1 j = B.fixed j := by simp [coords, hj₁, hj₂]

/-- Position `B_{m, n} = l_W⁻¹(m, n, a_3, …, a_d)` of biray `B` (`(m, n) ≠ (0, 0)`). -/
noncomputable def pos (B : Biray W) (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) : ForestNimPos U :=
  W.posOf (B.coords m n hmn)

theorem pos_def (B : Biray W) (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    B.pos m n hmn = W.posOf (B.coords m n hmn) := by rfl

/-- Underlying subset of `W.world` traced by `B`. -/
def carrier (B : Biray W) : Set (ForestNimPos U) :=
  {p | ∃ (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0), B.pos m n hmn = p}

theorem carrier_def (B : Biray W) :
    B.carrier = {p | ∃ (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0), B.pos m n hmn = p} := by rfl

@[simp]
theorem mem_carrier_iff (B : Biray W) {p : ForestNimPos U} :
    p ∈ B.carrier ↔ ∃ (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0), B.pos m n hmn = p := by rfl

@[simp] theorem ray_axis (B : Biray W) (b : ℕ) (hb : 0 < b) : (B.ray b hb).axis = B.axis₁ := by rfl

@[simp]
theorem ray_point (B : Biray W) (b : ℕ) (hb : 0 < b) (m : ℕ) :
    (B.ray b hb).point m = B.coords m b (Or.inr (Nat.ne_of_gt hb)) :=
  Subtype.ext ((B.ray b hb).point_val m)

/-- The `m`-th position along the row world ray `W.rayOf (B.ray b hb)` is `B.pos m b`. -/
theorem rayOf_ray_seq (B : Biray W) (b : ℕ) (hb : 0 < b) (m : ℕ) :
    (W.rayOf (B.ray b hb)).seq m = B.pos m b (Or.inr (Nat.ne_of_gt hb)) := by
  rw [W.rayOf_seq, ray_point, pos_def]

@[simp]
theorem colRay_axis (B : Biray W) (a : ℕ) (ha : 0 < a) : (B.colRay a ha).axis = B.axis₂ := by rfl

@[simp]
theorem symm_coords (B : Biray W) (n m : ℕ) (hnm : n ≠ 0 ∨ m ≠ 0) :
    B.symm.coords n m hnm = B.coords m n hnm.symm := by
  ext j; simp [symm, coords, Function.update_comm B.axis_ne]

@[simp]
theorem colRay_point (B : Biray W) (a : ℕ) (ha : 0 < a) (n : ℕ) :
    (B.colRay a ha).point n = B.coords a n (Or.inl (Nat.ne_of_gt ha)) := by
  change (B.symm.ray a ha).point n = _; rw [ray_point, symm_coords]

/-- The `n`-th position along the column world ray `W.rayOf (B.colRay a ha)` is `B.pos a n`. -/
theorem rayOf_colRay_seq (B : Biray W) (a : ℕ) (ha : 0 < a) (n : ℕ) :
    (W.rayOf (B.colRay a ha)).seq n = B.pos a n (Or.inl (Nat.ne_of_gt ha)) := by
  rw [W.rayOf_seq, colRay_point, pos_def]

/-- **Definition 4.2 (Biray seeing, cross-world)**: `B₁` sees `B₂` along `e : U₂ ↪ U₁` if
`B₁.pos b c` sees `(B₂.pos b c).mapEmbedding e` for all `(b, c) ≠ (0, 0)`. -/
def Sees {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] {d₁ d₂ : ℕ}
    {W₁ : NimWorld U₁ d₁} {W₂ : NimWorld U₂ d₂} (e : U₂ ↪ U₁)
    (B₁ : Biray W₁) (B₂ : Biray W₂) : Prop :=
  ∀ b c : ℕ, ∀ hbc : b ≠ 0 ∨ c ≠ 0,
    (forestNimDigraph U₁).Adj (B₁.pos b c hbc) ((B₂.pos b c hbc).mapEmbedding e)

theorem sees_def {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] {d₁ d₂ : ℕ}
    {W₁ : NimWorld U₁ d₁} {W₂ : NimWorld U₂ d₂} (e : U₂ ↪ U₁)
    (B₁ : Biray W₁) (B₂ : Biray W₂) :
    B₁.Sees e B₂ = ∀ b c : ℕ, ∀ hbc : b ≠ 0 ∨ c ≠ 0,
      (forestNimDigraph U₁).Adj (B₁.pos b c hbc) ((B₂.pos b c hbc).mapEmbedding e) := by rfl

@[simp]
theorem sees_iff {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] {d₁ d₂ : ℕ}
    {W₁ : NimWorld U₁ d₁} {W₂ : NimWorld U₂ d₂} {e : U₂ ↪ U₁}
    {B₁ : Biray W₁} {B₂ : Biray W₂} :
    B₁.Sees e B₂ ↔ ∀ b c : ℕ, ∀ hbc : b ≠ 0 ∨ c ≠ 0,
      (forestNimDigraph U₁).Adj (B₁.pos b c hbc) ((B₂.pos b c hbc).mapEmbedding e) := by rfl

/-- Same-world biray seeing `B₁ → B₂` inside `W`. -/
def SeesInWorld (B₁ B₂ : Biray W) : Prop :=
  B₁.Sees (Function.Embedding.refl U) B₂

theorem seesInWorld_def (B₁ B₂ : Biray W) :
    B₁.SeesInWorld B₂ = B₁.Sees (Function.Embedding.refl U) B₂ := by rfl

private lemma mapEmbedding_refl {V : Type*} (p : ForestNimPos V) :
    p.mapEmbedding (Function.Embedding.refl V) = p := by
  ext u w
  · simp
  · simp only [ForestNimPos.mapEmbedding_graph]
    exact ⟨fun ⟨_, _, _, hab, rfl, rfl⟩ ↦ hab,
      fun hab ↦ ⟨p.graph.ne_of_adj hab, u, w, hab, rfl, rfl⟩⟩

@[simp]
theorem seesInWorld_iff {B₁ B₂ : Biray W} :
    B₁.SeesInWorld B₂ ↔ ∀ b c : ℕ, ∀ hbc : b ≠ 0 ∨ c ≠ 0,
      (forestNimDigraph U).Adj (B₁.pos b c hbc) (B₂.pos b c hbc) := by
  simp [seesInWorld_def, mapEmbedding_refl]

/-- **Definition 4.3 (Size of a biray)**: `|B| = ∑_{j ∉ {axis₁, axis₂}} fixed j`. -/
def size (B : Biray W) : ℕ :=
  ∑ j ∈ (Finset.univ.erase B.axis₁).erase B.axis₂, B.fixed j

theorem size_def (B : Biray W) :
    B.size = ∑ j ∈ (Finset.univ.erase B.axis₁).erase B.axis₂, B.fixed j := by rfl

@[simp]
theorem symm_size (B : Biray W) : B.symm.size = B.size := by
  classical simp [size_def, symm, Finset.erase_right_comm]

private lemma sum_coords_eq (B : Biray W) (m n : ℕ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    (∑ j : Fin d, (B.coords m n hmn).1 j) = m + n + B.size := by
  classical
  have h1 : B.axis₁ ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  have h2 : B.axis₂ ∈ (Finset.univ : Finset (Fin d)).erase B.axis₁ :=
    Finset.mem_erase.mpr ⟨B.axis_ne.symm, Finset.mem_univ _⟩
  rw [← Finset.insert_erase h1, Finset.sum_insert (Finset.notMem_erase _ _),
    ← Finset.insert_erase h2, Finset.sum_insert (Finset.notMem_erase _ _),
    B.coords_apply_axis₁, B.coords_apply_axis₂, size_def, Nat.add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j hj ↦ B.coords_apply_of_ne m n hmn
    (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1

private lemma totalCoins_posOf_interior
    [DecidablePred fun u : U ↦ (W.graph.neighborSet u).Subsingleton]
    (x : LatticeCoords d) (hx : ∀ j : Fin d, 0 < x.1 j) :
    (W.posOf x).totalCoins =
      (∑ u ∈ Finset.univ.filter (fun u : U ↦ ¬ (W.graph.neighborSet u).Subsingleton),
        W.innerSize u) + ∑ j : Fin d, x.1 j := by
  classical
  have hverts : (W.posOf x).verts = Finset.univ := by
    ext u
    simp only [ForestNimPos.mem_verts_iff, Finset.mem_univ, iff_true]
    exact (W.mem_interior_iff.mp (W.mem_interior_iff_exists_pos.mpr ⟨x, hx, rfl⟩)).2.1 u
  rw [ForestNimPos.totalCoins_eq_sum_verts, hverts,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : U ↦ (W.graph.neighborSet u).Subsingleton), add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun u hu ↦
      (W.posOf_size_apply x u).trans (W.sizeFn_of_not_subsingleton _ (Finset.mem_filter.mp hu).2)
  · have himg : Finset.univ.filter (fun u : U ↦ (W.graph.neighborSet u).Subsingleton) =
        Finset.univ.image W.leaf := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨W.exists_leaf_of_subsingleton, fun ⟨j, hj⟩ ↦ hj ▸ W.subsingleton_neighborSet_leaf j⟩
    rw [himg, Finset.sum_image fun _ _ _ _ h ↦ W.leaf_injective h]
    exact Finset.sum_congr rfl fun j _ ↦ W.posOf_size_leaf x j

private lemma coords_pos_of_pos (B : Biray W) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m ≠ 0 ∨ n ≠ 0) (j : Fin d) : 0 < (B.coords m n hmn).1 j := by
  by_cases hj1 : j = B.axis₁
  · subst hj1; simpa using hm
  · by_cases hj2 : j = B.axis₂
    · subst hj2; simpa using hn
    · rw [B.coords_apply_of_ne m n hmn hj1 hj2]; exact B.fixed_pos j hj1 hj2

/-- Same-world seeing strictly decreases biray size (`main.tex`, line 613): if `B₁ → B₂` inside
`W`, then `B₂.size < B₁.size`. -/
theorem size_lt_of_seesInWorld {B₁ B₂ : Biray W} (h : B₁.SeesInWorld B₂) :
    B₂.size < B₁.size := by
  classical
  have h11 : (1 : ℕ) ≠ 0 ∨ (1 : ℕ) ≠ 0 := Or.inl Nat.one_ne_zero
  obtain ⟨u, _, m, hm, hmove⟩ := forestNimDigraph_adj.mp (seesInWorld_iff.mp h 1 1 h11)
  have hlt : (B₂.pos 1 1 h11).totalCoins < (B₁.pos 1 1 h11).totalCoins :=
    hmove ▸ ForestNimPos.totalCoins_move_lt hm
  rw [pos_def, pos_def,
    totalCoins_posOf_interior _ (B₂.coords_pos_of_pos Nat.one_pos Nat.one_pos _),
    totalCoins_posOf_interior _ (B₁.coords_pos_of_pos Nat.one_pos Nat.one_pos _),
    B₂.sum_coords_eq, B₁.sum_coords_eq] at hlt
  omega

/-- **Definition 4.4 (Completion sequence)**: `n ↦ P(B_{n + 1})` (`n = 0, 1, …`). -/
noncomputable def completionSeq (B : Biray W) (n : ℕ) : ℕ :=
  (W.rayOf (B.ray (n + 1) (Nat.succ_pos n))).pCompletion

theorem completionSeq_def (B : Biray W) (n : ℕ) :
    B.completionSeq n = (W.rayOf (B.ray (n + 1) (Nat.succ_pos n))).pCompletion := by rfl

theorem isP_pos_iff_eq_completionSeq (B : Biray W) (m n : ℕ) :
    (B.pos m (n + 1) (Or.inr (Nat.succ_ne_zero n))).IsP ↔ m = B.completionSeq n := by
  rw [completionSeq_def, ← B.rayOf_ray_seq (n + 1) (Nat.succ_pos n) m]
  exact (W.rayOf (B.ray (n + 1) (Nat.succ_pos n))).isP_seq_iff_eq_pCompletion

end API

/-! ### 4. Equivalence of Periodicity Formulations and Theorem 5 -/

section PeriodicityTheorem

universe u

variable {U : Type u} [Fintype U] {d : ℕ} {W : NimWorld U d}

private lemma pos_graph_eq (B : Biray W) (b c : ℕ) (hbc : b ≠ 0 ∨ c ≠ 0) :
    (B.pos b c hbc).graph =
      if b = 0 then W.graph.deleteIncidenceSet (W.leaf B.axis₁)
      else if c = 0 then W.graph.deleteIncidenceSet (W.leaf B.axis₂)
      else W.graph := by
  rw [pos_def]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [↓reduceIte]
    exact W.posOf_graph_of_eq_zero (B.coords_apply_axis₁ 0 c hbc)
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp only [Nat.ne_of_gt hb, ↓reduceIte]
      exact W.posOf_graph_of_eq_zero (B.coords_apply_axis₂ b 0 hbc)
    · simp only [Nat.ne_of_gt hb, Nat.ne_of_gt hc, ↓reduceIte]
      exact W.posOf_graph_of_pos (B.coords_pos_of_pos hb hc hbc)

private lemma colForestRay_seq (B : Biray W) (m : ℕ) {b : ℕ} (hb : 0 < b) :
    (ForestRay.ofPlayable (B.pos m 1 (Or.inr Nat.one_ne_zero)) (W.leaf B.axis₂)).seq b =
      B.pos m b (Or.inr (Nat.ne_of_gt hb)) := by
  have hplay : (B.pos m 1 (Or.inr Nat.one_ne_zero)).IsPlayable (W.leaf B.axis₂) :=
    W.isPlayable_posOf_leaf_of_pos (by simp)
  rw [ForestRay.ofPlayable_seq hplay]
  ext u w
  · by_cases hu : u = W.leaf B.axis₂
    · subst hu
      rw [ForestNimPos.move_size_self, pos_def, W.posOf_size_leaf, B.coords_apply_axis₂]
    · rw [ForestNimPos.move_size_of_ne _ hu, pos_def, pos_def, W.posOf_size_apply,
        W.posOf_size_apply]
      by_cases hsub : (W.graph.neighborSet u).Subsingleton
      · obtain ⟨j, rfl⟩ := W.exists_leaf_of_subsingleton hsub
        have hj2 : j ≠ B.axis₂ := fun h ↦ hu (congrArg W.leaf h)
        rw [W.sizeFn_leaf, W.sizeFn_leaf]
        by_cases hj1 : j = B.axis₁
        · subst hj1; simp
        · rw [B.coords_apply_of_ne _ _ _ hj1 hj2, B.coords_apply_of_ne _ _ _ hj1 hj2]
      · rw [W.sizeFn_of_not_subsingleton _ hsub, W.sizeFn_of_not_subsingleton _ hsub]
  · simp [ForestNimPos.move_graph, Nat.ne_of_gt hb, pos_graph_eq]

/-- **Equivalence of the two statements in Theorem 5** (`main.tex`, lines 619–621):
`B.completionSeq` is eventually additively periodic iff there exist `N` and `π > 0` such that
P-position status on `B` is invariant under diagonal shifts `(m, n) ↦ (m + π, n + π)` for all
`m, n > N`. -/
theorem isAddPeriodic_completionSeq_iff (B : Biray W) :
    IsAddPeriodic B.completionSeq ↔
      ∃ N π : ℕ, 0 < π ∧ ∀ (m : ℕ) (hm : m > N) (n : ℕ) (_ : n > N),
        (B.pos m n (Or.inl (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hm)))).IsP ↔
          (B.pos (m + π) (n + π) (Or.inl (by omega))).IsP := by
  constructor
  · rintro ⟨N₀, π, hπ, hper⟩
    refine ⟨N₀ + 1, π, hπ, fun m hm n hn ↦ ?_⟩
    set k := n - 1
    have hp1 : B.pos m n (Or.inl (Nat.ne_of_gt (Nat.zero_le (N₀ + 1) |>.trans_lt hm))) =
        B.pos m (k + 1) (Or.inr (Nat.succ_ne_zero k)) := by
      simp only [pos_def]; congr 1; ext j; simp [coords, show k + 1 = n by omega]
    have hp2 : B.pos (m + π) (n + π) (Or.inl (by omega)) =
        B.pos (m + π) (k + π + 1) (Or.inr (Nat.succ_ne_zero (k + π))) := by
      simp only [pos_def]; congr 1; ext j; simp [coords, show k + π + 1 = n + π by omega]
    rw [hp1, hp2, B.isP_pos_iff_eq_completionSeq, B.isP_pos_iff_eq_completionSeq,
      hper k (by omega)]
    omega
  · rintro ⟨N, π, hπ, hshift⟩
    let R : ℕ → ForestRay U := fun m ↦
      ForestRay.ofPlayable (B.pos m 1 (Or.inr Nat.one_ne_zero)) (W.leaf B.axis₂)
    let M : ℕ := max N ((Finset.range (N + 1)).sup fun m ↦ (R m).pCompletion)
    refine ⟨M, π, hπ, fun k hk ↦ ?_⟩
    set m := B.completionSeq k
    have hmP : (B.pos m (k + 1) (Or.inr (Nat.succ_ne_zero k))).IsP :=
      (B.isP_pos_iff_eq_completionSeq m k).mpr rfl
    have hmN : N < m := by
      by_contra hle
      have hmem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hRseq : ((R m).seq (k + 1)).IsP := (colForestRay_seq B m (Nat.succ_pos k)).symm ▸ hmP
      have hk_eq : k + 1 = (R m).pCompletion := (R m).isP_seq_iff_eq_pCompletion.mp hRseq
      have hsup : (R m).pCompletion ≤ M :=
        (Finset.le_sup (f := fun r ↦ (R r).pCompletion) hmem).trans (le_max_right _ _)
      omega
    have hp2 : B.pos (m + π) (k + 1 + π) (Or.inl (by omega)) =
        B.pos (m + π) (k + π + 1) (Or.inr (Nat.succ_ne_zero (k + π))) := by
      simp only [pos_def]; congr 1; ext j; simp [coords, show k + 1 + π = k + π + 1 by omega]
    have hshiftedP : (B.pos (m + π) (k + π + 1) (Or.inr (Nat.succ_ne_zero (k + π)))).IsP := by
      rw [← hp2, ← hshift m hmN (k + 1) (by omega)]; exact hmP
    exact ((B.isP_pos_iff_eq_completionSeq (m + π) (k + π)).mp hshiftedP).symm

/-- Same-world biray obtained by decreasing fixed leaf `j ∉ {axis₁, axis₂}` to `0 < m`. -/
private def updateFixed (B : Biray W) (j : Fin d) (hj₁ : j ≠ B.axis₁) (hj₂ : j ≠ B.axis₂)
    (m : ℕ) (hm : 0 < m) : Biray W where
  axis₁ := B.axis₁
  axis₂ := B.axis₂
  axis_ne := B.axis_ne
  fixed := Function.update B.fixed j m
  fixed_axis₁ := by rw [Function.update_of_ne hj₁.symm, B.fixed_axis₁]
  fixed_axis₂ := by rw [Function.update_of_ne hj₂.symm, B.fixed_axis₂]
  fixed_pos k hk₁ hk₂ := by
    by_cases hkj : k = j
    · subst hkj; simpa using hm
    · rw [Function.update_of_ne hkj]; exact B.fixed_pos k hk₁ hk₂

private lemma updateFixed_pos_eq_move (B : Biray W) {j : Fin d} (hj₁ : j ≠ B.axis₁)
    (hj₂ : j ≠ B.axis₂) {m : ℕ} (hm : 0 < m) (b c : ℕ) (hbc : b ≠ 0 ∨ c ≠ 0) :
    (B.updateFixed j hj₁ hj₂ m hm).pos b c hbc = (B.pos b c hbc).move (W.leaf j) m := by
  ext u w
  · by_cases hu : u = W.leaf j
    · subst hu
      rw [ForestNimPos.move_size_self, pos_def, W.posOf_size_leaf,
        coords_apply_of_ne (B.updateFixed j hj₁ hj₂ m hm) b c hbc hj₁ hj₂]
      simp [updateFixed]
    · rw [ForestNimPos.move_size_of_ne _ hu, pos_def, pos_def, W.posOf_size_apply,
        W.posOf_size_apply]
      by_cases hsub : (W.graph.neighborSet u).Subsingleton
      · obtain ⟨k, rfl⟩ := W.exists_leaf_of_subsingleton hsub
        have hkj : k ≠ j := fun h ↦ hu (congrArg W.leaf h)
        rw [W.sizeFn_leaf, W.sizeFn_leaf]
        by_cases hk1 : k = B.axis₁
        · subst hk1; simp [updateFixed]
        · by_cases hk2 : k = B.axis₂
          · subst hk2; simp [updateFixed]
          · rw [coords_apply_of_ne (B.updateFixed j hj₁ hj₂ m hm) b c hbc hk1 hk2,
              coords_apply_of_ne B b c hbc hk1 hk2]
            simp [updateFixed, hkj]
      · rw [W.sizeFn_of_not_subsingleton _ hsub, W.sizeFn_of_not_subsingleton _ hsub]
  · simp [ForestNimPos.move_graph, Nat.ne_of_gt hm, pos_graph_eq, updateFixed]

private lemma updateFixed_size_lt (B : Biray W) {j : Fin d} (hj₁ : j ≠ B.axis₁)
    (hj₂ : j ≠ B.axis₂) {m : ℕ} (hm_pos : 0 < m) (hm_lt : m < B.fixed j) :
    (B.updateFixed j hj₁ hj₂ m hm_pos).size < B.size := by
  refine size_lt_of_seesInWorld (seesInWorld_iff.mpr fun b c hbc ↦ ?_)
  rw [updateFixed_pos_eq_move, forestNimDigraph_adj]
  refine ⟨W.leaf j, W.isPlayable_posOf_leaf_of_pos ?_, m, ?_, rfl⟩
  · rw [B.coords_apply_of_ne b c hbc hj₁ hj₂]; exact B.fixed_pos j hj₁ hj₂
  · rw [pos_def, W.posOf_size_leaf, B.coords_apply_of_ne b c hbc hj₁ hj₂]; exact hm_lt

/-- Exhausting fixed leaf `j ∉ {axis₁, axis₂}` to `0` realizes `(B.pos b c).move (W.leaf j) 0` as
an embedded biray `B'` in a world on a smaller vertex type (`Fintype.card U' < Fintype.card U`). -/
private lemma exists_eraseLeaf_biray (B : Biray W) {j : Fin d} (hj₁ : j ≠ B.axis₁)
    (hj₂ : j ≠ B.axis₂) :
    ∃ (U' : Type u) (_ : Fintype U') (e : U' ↪ U) (d' : ℕ) (W' : NimWorld U' d') (B' : Biray W'),
      Fintype.card U' < Fintype.card U ∧ B.Sees e B' ∧
        ∀ (b c : ℕ) (hbc : b ≠ 0 ∨ c ≠ 0),
          (B'.pos b c hbc).mapEmbedding e = (B.pos b c hbc).move (W.leaf j) 0 := by
  classical
  let U' : Type u := {u : U // u ≠ W.leaf j}
  let emb : U' ↪ U := Function.Embedding.subtype _
  let G' : SimpleGraph U' := W.graph.induce {u : U | u ≠ W.leaf j}
  let L' := {u : U' // (G'.neighborSet u).Subsingleton}
  let W' : NimWorld U' (Fintype.card L') :=
    { graph := G'
      acyclic := W.acyclic.induce _
      innerSize := fun u ↦ W.innerSize u.1
      innerSize_pos := fun u hu ↦ W.innerSize_pos u.1 fun hsub ↦ hu fun a ha b hb ↦
        Subtype.ext (hsub ha hb)
      leafEquiv := (Fintype.equivFin L').symm }
  let u₁ : U' := ⟨W.leaf B.axis₁, W.leaf_injective.ne hj₁.symm⟩
  let u₂ : U' := ⟨W.leaf B.axis₂, W.leaf_injective.ne hj₂.symm⟩
  obtain ⟨ax₁', hleaf_ax₁⟩ := W'.exists_leaf_of_subsingleton (u := u₁) fun a ha b hb ↦
    Subtype.ext (W.subsingleton_neighborSet_leaf B.axis₁ ha hb)
  obtain ⟨ax₂', hleaf_ax₂⟩ := W'.exists_leaf_of_subsingleton (u := u₂) fun a ha b hb ↦
    Subtype.ext (W.subsingleton_neighborSet_leaf B.axis₂ ha hb)
  have hax_ne : ax₁' ≠ ax₂' := fun h ↦ B.axis_ne <| W.leaf_injective <| congrArg Subtype.val <|
    hleaf_ax₁.symm.trans ((congrArg W'.leaf h).trans hleaf_ax₂)
  let B' : Biray W' :=
    { axis₁ := ax₁'
      axis₂ := ax₂'
      axis_ne := hax_ne
      fixed := fun k ↦ W.sizeFn B.fixed (W'.leaf k).1
      fixed_axis₁ := by rw [hleaf_ax₁]; exact (W.sizeFn_leaf B.fixed B.axis₁).trans B.fixed_axis₁
      fixed_axis₂ := by rw [hleaf_ax₂]; exact (W.sizeFn_leaf B.fixed B.axis₂).trans B.fixed_axis₂
      fixed_pos := fun k hk₁ hk₂ ↦ by
        set z := (W'.leaf k).1
        have hz1 : z ≠ W.leaf B.axis₁ := fun hz ↦ hk₁ <| W'.leaf_injective <| Subtype.ext <|
          hz.trans (congrArg Subtype.val hleaf_ax₁).symm
        have hz2 : z ≠ W.leaf B.axis₂ := fun hz ↦ hk₂ <| W'.leaf_injective <| Subtype.ext <|
          hz.trans (congrArg Subtype.val hleaf_ax₂).symm
        by_cases hsub : (W.graph.neighborSet z).Subsingleton
        · obtain ⟨r, hr⟩ := W.exists_leaf_of_subsingleton hsub
          rw [← hr, W.sizeFn_leaf]
          exact B.fixed_pos r (fun h ↦ hz1 (hr.symm.trans (congrArg W.leaf h)))
            (fun h ↦ hz2 (hr.symm.trans (congrArg W.leaf h)))
        · rw [W.sizeFn_of_not_subsingleton _ hsub]; exact W.innerSize_pos z hsub }
  have hmap : ∀ (b c : ℕ) (hbc : b ≠ 0 ∨ c ≠ 0),
      (B'.pos b c hbc).mapEmbedding emb = (B.pos b c hbc).move (W.leaf j) 0 := by
    intro b c hbc
    refine ForestNimPos.ext (Finsupp.ext fun z ↦ ?_)
      (SimpleGraph.ext (funext fun z ↦ funext fun w ↦ propext ?_))
    · by_cases hz : z = W.leaf j
      · subst hz
        have hnot : W.leaf j ∉ Set.range emb := by rintro ⟨⟨_, hne⟩, rfl⟩; exact hne rfl
        rw [ForestNimPos.move_size_self, ForestNimPos.mapEmbedding_size,
          Finsupp.embDomain_of_notMem_range _ _ _ hnot]
      · rw [ForestNimPos.move_size_of_ne _ hz]
        let u : U' := ⟨z, hz⟩
        change ((B'.pos b c hbc).mapEmbedding emb).size (emb u) = (B.pos b c hbc).size z
        rw [ForestNimPos.mapEmbedding_size_apply, pos_def, pos_def,
          W'.posOf_size_apply, W.posOf_size_apply]
        by_cases hsub' : (W'.graph.neighborSet u).Subsingleton
        · obtain ⟨k, hk⟩ := W'.exists_leaf_of_subsingleton hsub'
          rw [← hk, W'.sizeFn_leaf]
          by_cases hk1 : k = ax₁'
          · have hzu : z = W.leaf B.axis₁ :=
              congrArg Subtype.val (hk.symm.trans (hk1 ▸ hleaf_ax₁))
            rw [hk1, show ax₁' = B'.axis₁ from rfl, B'.coords_apply_axis₁, hzu,
              W.sizeFn_leaf, B.coords_apply_axis₁]
          · by_cases hk2 : k = ax₂'
            · have hzu : z = W.leaf B.axis₂ :=
                congrArg Subtype.val (hk.symm.trans (hk2 ▸ hleaf_ax₂))
              rw [hk2, show ax₂' = B'.axis₂ from rfl, B'.coords_apply_axis₂, hzu,
                W.sizeFn_leaf, B.coords_apply_axis₂]
            · rw [B'.coords_apply_of_ne b c hbc hk1 hk2]
              change W.sizeFn B.fixed (W'.leaf k).1 = W.sizeFn (B.coords b c hbc).1 z
              rw [show (W'.leaf k).1 = z from congrArg Subtype.val hk]
              have hz1 : z ≠ W.leaf B.axis₁ := fun h ↦ hk1 <| W'.leaf_injective <|
                hk.trans <| Subtype.ext <| h.trans (congrArg Subtype.val hleaf_ax₁).symm
              have hz2 : z ≠ W.leaf B.axis₂ := fun h ↦ hk2 <| W'.leaf_injective <|
                hk.trans <| Subtype.ext <| h.trans (congrArg Subtype.val hleaf_ax₂).symm
              by_cases hsubW : (W.graph.neighborSet z).Subsingleton
              · obtain ⟨r, hr⟩ := W.exists_leaf_of_subsingleton hsubW
                rw [← hr, W.sizeFn_leaf, W.sizeFn_leaf,
                  B.coords_apply_of_ne b c hbc (fun h ↦ hz1 (hr.symm.trans (congrArg W.leaf h)))
                    (fun h ↦ hz2 (hr.symm.trans (congrArg W.leaf h)))]
              · rw [W.sizeFn_of_not_subsingleton _ hsubW, W.sizeFn_of_not_subsingleton _ hsubW]
        · have hsubW : ¬ (W.graph.neighborSet z).Subsingleton := fun h ↦
            hsub' fun a ha b hb ↦ Subtype.ext (h ha hb)
          rw [W'.sizeFn_of_not_subsingleton _ hsub', W.sizeFn_of_not_subsingleton _ hsubW]
    · simp only [ForestNimPos.mapEmbedding_graph, SimpleGraph.map_adj, ForestNimPos.move_graph,
        ↓reduceIte, B'.pos_graph_eq, B.pos_graph_eq, show B'.axis₁ = ax₁' from rfl,
        show B'.axis₂ = ax₂' from rfl, hleaf_ax₁, hleaf_ax₂]
      split_ifs with hb0 hc0
      · simp only [deleteIncidenceSet_adj]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, d₀, ⟨had, ha1, hd1⟩, hza, hwd⟩
          subst hza hwd
          exact ⟨⟨had, fun h ↦ ha1 (Subtype.ext h), fun h ↦ hd1 (Subtype.ext h)⟩, a.2, d₀.2⟩
        · rintro ⟨⟨had, hz1, hw1⟩, hzj, hwj⟩
          exact ⟨⟨z, hzj⟩, ⟨w, hwj⟩,
            ⟨had, mt (congrArg Subtype.val) hz1, mt (congrArg Subtype.val) hw1⟩, rfl, rfl⟩
      · simp only [deleteIncidenceSet_adj]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, d₀, ⟨had, ha2, hd2⟩, hza, hwd⟩
          subst hza hwd
          exact ⟨⟨had, fun h ↦ ha2 (Subtype.ext h), fun h ↦ hd2 (Subtype.ext h)⟩, a.2, d₀.2⟩
        · rintro ⟨⟨had, hz2, hw2⟩, hzj, hwj⟩
          exact ⟨⟨z, hzj⟩, ⟨w, hwj⟩,
            ⟨had, mt (congrArg Subtype.val) hz2, mt (congrArg Subtype.val) hw2⟩, rfl, rfl⟩
      · simp only [deleteIncidenceSet_adj]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, d₀, had, hza, hwd⟩
          subst hza hwd
          exact ⟨had, a.2, d₀.2⟩
        · rintro ⟨had, hzj, hwj⟩
          exact ⟨⟨z, hzj⟩, ⟨w, hwj⟩, had, rfl, rfl⟩
  have hcard : Fintype.card U' < Fintype.card U := by
    have hlt : (Finset.univ.map emb).card < (Finset.univ : Finset U).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h ↦ by
          have hmem : W.leaf j ∈ Finset.univ.map emb := h.symm ▸ Finset.mem_univ _
          obtain ⟨⟨_, hne⟩, _, rfl⟩ := Finset.mem_map.mp hmem
          exact hne rfl⟩)
    simpa only [Finset.card_map, Finset.card_univ] using hlt
  refine ⟨U', inferInstance, emb, Fintype.card L', W', B', hcard, sees_iff.mpr fun b c hbc ↦ ?_,
    hmap⟩
  rw [hmap b c hbc, forestNimDigraph_adj]
  refine ⟨W.leaf j, W.isPlayable_posOf_leaf_of_pos ?_, 0, ?_, rfl⟩
  · rw [B.coords_apply_of_ne b c hbc hj₁ hj₂]; exact B.fixed_pos j hj₁ hj₂
  · rw [pos_def, W.posOf_size_leaf, B.coords_apply_of_ne b c hbc hj₁ hj₂]
    exact B.fixed_pos j hj₁ hj₂

private lemma finset_lcm_pos {ι : Type*} (s : Finset ι) {f : ι → ℕ}
    (hf : ∀ x ∈ s, 0 < f x) : 0 < s.lcm f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_pos (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma shift_isP_mul {P : ℕ → ℕ → Prop} {N π : ℕ}
    (h : ∀ m > N, ∀ n > N, P m n ↔ P (m + π) (n + π)) {m n : ℕ} (hm : N < m) (hn : N < n)
    (q : ℕ) : P m n ↔ P (m + q * π) (n + q * π) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show m + (q + 1) * π = m + q * π + π by rw [Nat.succ_mul, Nat.add_assoc],
      show n + (q + 1) * π = n + q * π + π by rw [Nat.succ_mul, Nat.add_assoc],
      ← h (m + q * π) (by omega) (n + q * π) (by omega)]
    exact ih

/-- Lower-set coordinate condition for the barrier `B*_s` at threshold `T`. -/
private def InLowerCoords (B : Biray W) (T : ℕ) (x : Fin d → ℕ) : Prop :=
  T ≤ x B.axis₁ ∧ T ≤ x B.axis₂ ∧ ∀ j : Fin d, j ≠ B.axis₁ → j ≠ B.axis₂ → B.fixed j ≤ x j

/-- Middle-set coordinate condition `M_s = B ∩ L_{B*_s}` at threshold `T`. -/
private def InMiddleCoords (B : Biray W) (T : ℕ) (x : Fin d → ℕ) : Prop :=
  T ≤ x B.axis₁ ∧ T ≤ x B.axis₂ ∧ ∀ j : Fin d, j ≠ B.axis₁ → j ≠ B.axis₂ → x j = B.fixed j

/-- Hennessey's barrier `B*_T` (`T ≥ 1`) with lower set `[T, ∞) × [T, ∞) × ∏_{j≥3} [a_j, ∞)`. -/
private def periodBarrier (B : Biray W) (T : ℕ) (hT : 0 < T) : Barrier W where
  upper := {p ∈ W.world | ¬ ∃ x : LatticeCoords d, InLowerCoords B T x.1 ∧ W.posOf x = p}
  upper_subset _ hp := hp.1
  exterior_subset p hp := by
    have hpw : p ∈ W.world := (NimWorld.mem_exterior_iff W).mp hp |>.1
    refine ⟨hpw, fun ⟨x, hlow, hpx⟩ ↦ ?_⟩
    subst hpx
    obtain ⟨j, hj0⟩ := W.posOf_mem_exterior_iff.mp hp
    by_cases hj1 : j = B.axis₁
    · subst hj1; have := hlow.1; omega
    · by_cases hj2 : j = B.axis₂
      · subst hj2; have := hlow.2.1; omega
      · have := hlow.2.2 j hj1 hj2; have := B.fixed_pos j hj1 hj2; omega
  adj_mem_upper p q hp hq hadj := ⟨hq, fun ⟨y, hlow_y, hqy⟩ ↦ hp.2 <| by
    obtain ⟨x, rfl⟩ := W.world_eq_range_posOf ▸ hp.1
    subst hqy
    obtain ⟨u, _, m, hm, hmove⟩ := forestNimDigraph_adj.mp hadj
    have hle : ∀ j : Fin d, y.1 j ≤ x.1 j := fun j ↦ by
      have hsz := congrArg (fun r : ForestNimPos U ↦ r.size (W.leaf j)) hmove
      rw [W.posOf_size_leaf] at hsz
      by_cases hj : W.leaf j = u
      · rw [hj, ForestNimPos.move_size_self] at hsz
        have hx_u : (W.posOf x).size u = x.1 j := hj ▸ W.posOf_size_leaf x j
        omega
      · rw [ForestNimPos.move_size_of_ne _ hj, W.posOf_size_leaf] at hsz; omega
    exact ⟨x, ⟨hlow_y.1.trans (hle B.axis₁), hlow_y.2.1.trans (hle B.axis₂),
      fun j hj1 hj2 ↦ (hlow_y.2.2 j hj1 hj2).trans (hle j)⟩, rfl⟩⟩

private lemma posOf_mem_periodBarrier_upper_iff (B : Biray W) {T : ℕ} (hT : 0 < T)
    (x : LatticeCoords d) :
    W.posOf x ∈ (periodBarrier B T hT).upper ↔ ¬ InLowerCoords B T x.1 := by
  simp only [periodBarrier, Set.mem_ofPred_eq, W.posOf_mem_world, true_and]
  exact not_congr ⟨fun ⟨_, hy, heq⟩ ↦ W.posOf_injective heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma posOf_mem_periodBarrier_lower_iff (B : Biray W) {T : ℕ} (hT : 0 < T)
    (x : LatticeCoords d) :
    W.posOf x ∈ (periodBarrier B T hT).lower ↔ InLowerCoords B T x.1 := by
  rw [Barrier.mem_lower_iff, posOf_mem_periodBarrier_upper_iff, not_not]
  exact and_iff_right (W.posOf_mem_world x)

private lemma symm_periodBarrier (B : Biray W) (T : ℕ) (hT : 0 < T) :
    periodBarrier B.symm T hT = periodBarrier B T hT := by
  have hin : ∀ x : Fin d → ℕ, InLowerCoords B.symm T x ↔ InLowerCoords B T x := fun x ↦
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun j hj1 hj2 ↦ h3 j hj2 hj1⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun j hj1 hj2 ↦ h3 j hj2 hj1⟩⟩
  simp only [periodBarrier, hin]

/-- Middle set `M_T = B ∩ L_{B*_T}` for `periodBarrier B T hT`. -/
private def periodMiddle (B : Biray W) (T : ℕ) : Set (ForestNimPos U) :=
  {p | ∃ x : LatticeCoords d, InMiddleCoords B T x.1 ∧ W.posOf x = p}

private lemma posOf_mem_periodMiddle_iff (B : Biray W) (T : ℕ) (x : LatticeCoords d) :
    W.posOf x ∈ periodMiddle B T ↔ InMiddleCoords B T x.1 :=
  ⟨fun ⟨_, hy, heq⟩ ↦ W.posOf_injective heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma isMiddleSet_periodMiddle (B : Biray W) {T : ℕ} (hT : 0 < T) :
    (periodBarrier B T hT).IsMiddleSet (periodMiddle B T) := by
  rw [Barrier.isMiddleSet_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hmid, rfl⟩
    rw [posOf_mem_periodBarrier_lower_iff]
    exact ⟨hmid.1, hmid.2.1, fun j hj1 hj2 ↦ (hmid.2.2 j hj1 hj2).symm.le⟩
  · rintro _ q ⟨x, hmid, rfl⟩ _ hadj
    have hx_pos : ∀ j : Fin d, 0 < x.1 j := fun j ↦ by
      by_cases hj1 : j = B.axis₁
      · subst hj1; have := hmid.1; omega
      · by_cases hj2 : j = B.axis₂
        · subst hj2; have := hmid.2.1; omega
        · rw [hmid.2.2 j hj1 hj2]; exact B.fixed_pos j hj1 hj2
    obtain ⟨i, m, hm, rfl⟩ := (W.adj_posOf_iff_of_pos hx_pos).mp hadj
    set x' : LatticeCoords d := ⟨Function.update x.1 i m, atMostOneZero_update hx_pos i m⟩
    by_cases hlow : InLowerCoords B T x'.1
    · refine Or.inr ((posOf_mem_periodMiddle_iff B T x').mpr ⟨hlow.1, hlow.2.1, fun j hj1 hj2 ↦ ?_⟩)
      by_cases hji : j = i
      · subst hji
        have h1 : m < B.fixed j := by rwa [hmid.2.2 j hj1 hj2] at hm
        have h2 : B.fixed j ≤ m := by simpa [x'] using hlow.2.2 j hj1 hj2
        omega
      · simpa [x', hji] using hmid.2.2 j hj1 hj2
    · exact Or.inl ((posOf_mem_periodBarrier_upper_iff B hT x').mpr hlow)

/-- Type-1 ray shadow window bound (`main.tex`, lines 645–649): if `B.ray (T + δ)` is shadowed by
`periodBarrier B T hT`, then `δ ≤ (∑ u : U, W.innerSize u) + B.size`. -/
private lemma delta_le_of_isShadowed_ray (B : Biray W) {T : ℕ} (hT : 0 < T) {δ : ℕ}
    (hshad : (periodBarrier B T hT).IsShadowed (B.ray (T + δ) (by omega))) :
    δ ≤ (∑ u : U, W.innerSize u) + B.size := by
  classical
  set L := B.ray (T + δ) (by omega)
  set m := (W.rayOf L).pCompletion
  obtain ⟨_, hup⟩ := ((periodBarrier B T hT).isShadowed_iff L).mp hshad
  have hmP : (W.posOf (L.point m)).IsP := (W.rayOf_seq L m) ▸ (W.rayOf L).isP_seq_pCompletion
  rw [W.rayOf_seq, posOf_mem_periodBarrier_upper_iff] at hup
  have hm_lt : m < T := by
    by_contra hge
    exact hup ⟨by simpa [L] using Nat.le_of_not_lt hge, by simp [L],
      fun j hj1 hj2 ↦ by simp [L, B.coords_apply_of_ne _ _ _ hj1 hj2]⟩
  have hbound := W.coord_le_one_add_inner_add_sum_erase_of_isP hmP B.axis₂
  have hax1 : B.axis₁ ∈ (Finset.univ : Finset (Fin d)).erase B.axis₂ :=
    Finset.mem_erase.mpr ⟨B.axis_ne, Finset.mem_univ _⟩
  rw [← Finset.insert_erase hax1, Finset.sum_insert (Finset.notMem_erase _ _),
    Finset.erase_right_comm] at hbound
  simp only [L, ray_point, coords_apply_axis₂, coords_apply_axis₁] at hbound
  have hsum : ∑ j ∈ (Finset.univ.erase B.axis₁).erase B.axis₂,
      (B.coords m (T + δ) (Or.inr (by omega))).1 j = B.size := by
    rw [size_def]
    exact Finset.sum_congr rfl fun j hj ↦ B.coords_apply_of_ne _ _ _
      (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  rw [hsum] at hbound
  omega

/-- Dual Type-1 column-ray shadow window bound (`B.colRay (T + δ)`). -/
private lemma delta_le_of_isShadowed_colRay (B : Biray W) {T : ℕ} (hT : 0 < T) {δ : ℕ}
    (hshad : (periodBarrier B T hT).IsShadowed (B.colRay (T + δ) (by omega))) :
    δ ≤ (∑ u : U, W.innerSize u) + B.size := by
  rw [← B.symm_size]
  exact delta_le_of_isShadowed_ray B.symm hT (by rwa [symm_periodBarrier])

private lemma ray_eq_of_mem_middle (B : Biray W) {T : ℕ} (hT : 0 < T) {L₁ L₂ : LatticeRay d}
    {n₀ Δ : ℕ} (hn₀ : InMiddleCoords B T (L₁.point n₀).1) (hax1 : L₁.axis = B.axis₁)
    (hax : L₁.axis = L₂.axis)
    (hsh : ∀ j : Fin d, j ≠ L₁.axis → (L₂.coords j : ℤ) = (L₁.coords j : ℤ) +
      if j = B.axis₁ ∨ j = B.axis₂ then (Δ : ℤ) else 0) :
    ∃ δ : ℕ, L₁ = B.ray (T + δ) (by omega) ∧ L₂ = B.ray (T + Δ + δ) (by omega) := by
  have hc2 : T ≤ L₁.coords B.axis₂ := by
    have := hn₀.2.1; rwa [L₁.point_apply_of_ne (hax1 ▸ B.axis_ne.symm)] at this
  refine ⟨L₁.coords B.axis₂ - T, ?_, ?_⟩
  · ext : 1
    · exact hax1
    · ext j
      by_cases hj1 : j = B.axis₁
      · subst hj1
        rw [show L₁.coords B.axis₁ = 0 by rw [← hax1]; exact L₁.coords_axis]
        dsimp [ray]; rw [Function.update_of_ne B.axis_ne, B.fixed_axis₁]
      · by_cases hj2 : j = B.axis₂
        · subst hj2; simp only [ray, Function.update_self]; omega
        · have hpt := hn₀.2.2 j hj1 hj2
          rw [L₁.point_apply_of_ne (hax1 ▸ hj1)] at hpt
          simp [ray, hj2, hpt]
  · ext : 1
    · exact hax.symm.trans hax1
    · ext j
      by_cases hj1 : j = B.axis₁
      · subst hj1
        rw [show L₂.coords B.axis₁ = 0 by rw [← hax1, hax]; exact L₂.coords_axis]
        dsimp [ray]; rw [Function.update_of_ne B.axis_ne, B.fixed_axis₁]
      · have hshj := hsh j (hax1 ▸ hj1)
        by_cases hj2 : j = B.axis₂
        · subst hj2
          simp only [or_true, ↓reduceIte, ray, Function.update_self] at hshj ⊢
          omega
        · have hpt := hn₀.2.2 j hj1 hj2
          rw [L₁.point_apply_of_ne (hax1 ▸ hj1)] at hpt
          simp only [hj1, hj2, or_self, ↓reduceIte, add_zero, Nat.cast_inj, ray,
            Function.update_of_ne hj2] at hshj ⊢
          exact hshj.trans hpt

/-- Inductive step of Theorem 5: given diagonal shift-periodicity on all biray options `(j, m)` for
`j ∉ {axis₁, axis₂}` and `m < B.fixed j`, deduce diagonal shift-periodicity on `B`. -/
private lemma exists_shift_isP_of_seen_periodic (B : Biray W)
    (hseen : ∀ (j : Fin d), j ≠ B.axis₁ → j ≠ B.axis₂ → ∀ m < B.fixed j,
      ∃ N' π' : ℕ, 0 < π' ∧ ∀ (b : ℕ) (hb : b > N') (c : ℕ) (_ : c > N'),
        ((B.pos b c (Or.inl (Nat.ne_of_gt (Nat.zero_le N' |>.trans_lt hb)))).move
          (W.leaf j) m).IsP ↔
          ((B.pos (b + π') (c + π') (Or.inl (by omega))).move (W.leaf j) m).IsP) :
    ∃ N π : ℕ, 0 < π ∧ ∀ (m : ℕ) (hm : m > N) (n : ℕ) (_ : n > N),
      (B.pos m n (Or.inl (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hm)))).IsP ↔
        (B.pos (m + π) (n + π) (Or.inl (by omega))).IsP := by
  classical
  let idxSet : Finset (Σ _ : Fin d, ℕ) :=
    ((Finset.univ.erase B.axis₁).erase B.axis₂).sigma fun j ↦ Finset.range (B.fixed j)
  have hidx : ∀ p ∈ idxSet, p.1 ≠ B.axis₁ ∧ p.1 ≠ B.axis₂ ∧ p.2 < B.fixed p.1 := by
    intro p hp
    obtain ⟨hj, hm⟩ := Finset.mem_sigma.mp hp
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
      (Finset.mem_erase.mp hj).1, Finset.mem_range.mp hm⟩
  choose fN fπ hfπ_pos hf_per using fun p : {p // p ∈ idxSet} ↦
    hseen p.1.1 (hidx p.1 p.2).1 (hidx p.1 p.2).2.1 p.1.2 (hidx p.1 p.2).2.2
  set N : ℕ := idxSet.attach.sup fN
  set π : ℕ := idxSet.attach.lcm fπ
  have hπ_pos : 0 < π := finset_lcm_pos idxSet.attach fun p _ ↦ hfπ_pos p
  have hcommon : ∀ (j : Fin d), j ≠ B.axis₁ → j ≠ B.axis₂ → ∀ m < B.fixed j,
      ∀ (b : ℕ) (hb : N < b) (c : ℕ) (_ : N < c) (k : ℕ),
        ((B.pos b c (Or.inl (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hb)))).move
          (W.leaf j) m).IsP ↔
          ((B.pos (b + k * π) (c + k * π) (Or.inl (by omega))).move (W.leaf j) m).IsP := by
    intro j hj1 hj2 m hm b hb c hc k
    let p : {p // p ∈ idxSet} := ⟨⟨j, m⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩,
        Finset.mem_range.mpr hm⟩⟩
    have hN_le : fN p ≤ N := Finset.le_sup (f := fN) (Finset.mem_attach _ p)
    obtain ⟨r, hr⟩ := Finset.dvd_lcm (f := fπ) (Finset.mem_attach _ p)
    have hmul : k * π = k * r * fπ p := by change k * idxSet.attach.lcm fπ = _; rw [hr]; ring
    let P : ℕ → ℕ → Prop := fun x y ↦
      if hx : x = 0 then True else ((B.pos x y (Or.inl hx)).move (W.leaf j) m).IsP
    have hP : ∀ x > fN p, ∀ y > fN p, P x y ↔ P (x + fπ p) (y + fπ p) := by
      intro x hx y hy
      have hx0 : x ≠ 0 := by omega
      have hxp0 : x + fπ p ≠ 0 := by omega
      simp only [P, hx0, hxp0, ↓reduceDIte]
      exact hf_per p x hx y hy
    have hres := shift_isP_mul hP (m := b) (n := c) (by omega) (by omega) (k * r)
    have hb0 : b ≠ 0 := by omega
    have hbp0 : b + k * π ≠ 0 := by omega
    rw [← hmul] at hres
    simpa only [P, hb0, hbp0, ↓reduceDIte] using hres
  let T : ℕ → ℕ := fun s ↦ N + 1 + s * π
  have hT_pos : ∀ s : ℕ, 0 < T s := fun s ↦ by dsimp [T]; omega
  let Bstar : ∀ s : ℕ, Barrier W := fun s ↦ periodBarrier B (T s) (hT_pos s)
  let Mset : ℕ → Set (ForestNimPos U) := fun s ↦ periodMiddle B (T s)
  let K : ℕ := (∑ u : U, W.innerSize u) + B.size
  let sig : ℕ → Set (Fin (K + 1)) × Set (Fin (K + 1)) := fun s ↦
    ({δ | (Bstar s).IsShadowed (B.ray (T s + δ.1) (by have := hT_pos s; omega))},
     {δ | (Bstar s).IsShadowed (B.colRay (T s + δ.1) (by have := hT_pos s; omega))})
  obtain ⟨a, b, hab_ne, hsig⟩ := Finite.exists_ne_map_eq_of_infinite sig
  obtain ⟨s₁, s₂, hs_lt, hsig_eq⟩ : ∃ s₁ s₂ : ℕ, s₁ < s₂ ∧ sig s₁ = sig s₂ := by
    rcases lt_or_gt_of_ne hab_ne with h | h
    · exact ⟨a, b, h, hsig⟩
    · exact ⟨b, a, h, hsig.symm⟩
  set Δ : ℕ := (s₂ - s₁) * π
  have hΔ_pos : 0 < Δ := Nat.mul_pos (by omega) hπ_pos
  have hT_shift : T s₂ = T s₁ + Δ := by
    dsimp [T]; rw [show Δ = (s₂ - s₁) * π from rfl, Nat.sub_mul, Nat.add_assoc]
    have : s₁ * π ≤ s₂ * π := Nat.mul_le_mul_right π (by omega)
    omega
  let t : Fin d → ℤ := fun j ↦ if j = B.axis₁ ∨ j = B.axis₂ then (Δ : ℤ) else 0
  have hiso : IsPartialBarrierIsometry (Bstar s₁) (Mset s₁) (Bstar s₂) (Mset s₂) t := by
    refine ⟨isMiddleSet_periodMiddle B (hT_pos s₁), isMiddleSet_periodMiddle B (hT_pos s₂),
      ?_, ?_, ?_⟩
    · intro x₁ hx₁
      rw [posOf_mem_periodMiddle_iff] at hx₁
      let x₂ := B.coords (x₁.1 B.axis₁ + Δ) (x₁.1 B.axis₂ + Δ) (Or.inl (by omega))
      refine ⟨x₂, (posOf_mem_periodMiddle_iff B (T s₂) x₂).mpr ?_,
        LatticeRay.shiftCoords_iff.mpr fun j ↦ ?_⟩
      · refine ⟨by simp only [x₂, coords_apply_axis₁, hT_shift]; have := hx₁.1; omega,
          by simp only [x₂, coords_apply_axis₂, hT_shift]; have := hx₁.2.1; omega,
          fun j hj1 hj2 ↦ B.coords_apply_of_ne _ _ _ hj1 hj2⟩
      · by_cases hj1 : j = B.axis₁
        · subst hj1; simp [x₂, t]
        · by_cases hj2 : j = B.axis₂
          · subst hj2; simp [x₂, t]
          · simp [x₂, t, hj1, hj2, B.coords_apply_of_ne _ _ _ hj1 hj2, hx₁.2.2 j hj1 hj2]
    · intro x₂ hx₂
      rw [posOf_mem_periodMiddle_iff] at hx₂
      have h1 : T s₁ + Δ ≤ x₂.1 B.axis₁ := hT_shift ▸ hx₂.1
      have h2 : T s₁ + Δ ≤ x₂.1 B.axis₂ := hT_shift ▸ hx₂.2.1
      have hT1 : 0 < T s₁ := hT_pos s₁
      let x₁ := B.coords (x₂.1 B.axis₁ - Δ) (x₂.1 B.axis₂ - Δ) (Or.inl (by omega))
      refine ⟨x₁, (posOf_mem_periodMiddle_iff B (T s₁) x₁).mpr ?_,
        LatticeRay.shiftCoords_iff.mpr fun j ↦ ?_⟩
      · refine ⟨by simp only [x₁, coords_apply_axis₁]; omega,
          by simp only [x₁, coords_apply_axis₂]; omega,
          fun j hj1 hj2 ↦ B.coords_apply_of_ne _ _ _ hj1 hj2⟩
      · by_cases hj1 : j = B.axis₁
        · subst hj1; simp only [x₁, coords_apply_axis₁, t, true_or, ↓reduceIte]; omega
        · by_cases hj2 : j = B.axis₂
          · subst hj2; simp only [x₁, coords_apply_axis₂, t, or_true, ↓reduceIte]; omega
          · simp [x₁, t, hj1, hj2, B.coords_apply_of_ne _ _ _ hj1 hj2, hx₂.2.2 j hj1 hj2]
    · intro L₁ L₂ ⟨n₀, hn₀⟩ hshift_L
      obtain ⟨hax, hsh⟩ := LatticeRay.isShift_iff.mp hshift_L
      rw [W.rayOf_seq, posOf_mem_periodMiddle_iff] at hn₀
      by_cases htype1 : L₁.axis = B.axis₁ ∨ L₁.axis = B.axis₂
      · rcases htype1 with hax1 | hax2
        · obtain ⟨δ, hL₁_eq, hL₂_eq⟩ := ray_eq_of_mem_middle B (hT_pos s₁) hn₀ hax1 hax hsh
          have hL₂_eq' : L₂ = B.ray (T s₂ + δ) (by have := hT_pos s₂; omega) := by
            rw [hL₂_eq]; congr 1; omega
          rw [hL₁_eq, hL₂_eq']
          by_cases hδ : δ ≤ K
          · simpa [sig] using
              Set.ext_iff.mp (congrArg Prod.fst hsig_eq) ⟨δ, Nat.lt_succ_of_le hδ⟩
          · exact ⟨fun hs ↦ absurd (delta_le_of_isShadowed_ray B (hT_pos s₁) hs) hδ,
              fun hs ↦ absurd (delta_le_of_isShadowed_ray B (hT_pos s₂) hs) hδ⟩
        · have hn₀' : InMiddleCoords B.symm (T s₁) (L₁.point n₀).1 :=
            ⟨hn₀.2.1, hn₀.1, fun j hj1 hj2 ↦ hn₀.2.2 j hj2 hj1⟩
          have hsh' : ∀ j : Fin d, j ≠ L₁.axis → (L₂.coords j : ℤ) = (L₁.coords j : ℤ) +
              if j = B.symm.axis₁ ∨ j = B.symm.axis₂ then (Δ : ℤ) else 0 := fun j hj ↦ by
            simpa [symm, or_comm] using hsh j hj
          obtain ⟨δ, hL₁_eq, hL₂_eq⟩ := ray_eq_of_mem_middle B.symm (hT_pos s₁) hn₀' hax2 hax hsh'
          have hL₁_c : L₁ = B.colRay (T s₁ + δ) (by have := hT_pos s₁; omega) := hL₁_eq
          have hL₂_c : L₂ = B.colRay (T s₂ + δ) (by have := hT_pos s₂; omega) := by
            rw [hL₂_eq]; change B.colRay (T s₁ + Δ + δ) _ = _; congr 1; omega
          rw [hL₁_c, hL₂_c]
          by_cases hδ : δ ≤ K
          · simpa [sig] using
              Set.ext_iff.mp (congrArg Prod.snd hsig_eq) ⟨δ, Nat.lt_succ_of_le hδ⟩
          · exact ⟨fun hs ↦ absurd (delta_le_of_isShadowed_colRay B (hT_pos s₁) hs) hδ,
              fun hs ↦ absurd (delta_le_of_isShadowed_colRay B (hT_pos s₂) hs) hδ⟩
      · push Not at htype1
        obtain ⟨hj1, hj2⟩ := htype1
        set j := L₁.axis
        set b₀ := L₁.coords B.axis₁
        set c₀ := L₁.coords B.axis₂
        have hb₀ : T s₁ ≤ b₀ := by have := hn₀.1; rwa [L₁.point_apply_of_ne hj1.symm] at this
        have hc₀ : T s₁ ≤ c₀ := by have := hn₀.2.1; rwa [L₁.point_apply_of_ne hj2.symm] at this
        have hb₀N : N < b₀ := by dsimp [T] at hb₀; omega
        have hc₀N : N < c₀ := by dsimp [T] at hc₀; omega
        have hL₁_other : ∀ k : Fin d, k ≠ B.axis₁ → k ≠ B.axis₂ → k ≠ j →
            L₁.coords k = B.fixed k := fun k hk1 hk2 hkj ↦ by
          have := hn₀.2.2 k hk1 hk2; rwa [L₁.point_apply_of_ne hkj] at this
        have hL₂_b : L₂.coords B.axis₁ = b₀ + Δ := by
          have := hsh B.axis₁ hj1.symm; simp only [t, true_or, ↓reduceIte] at this; omega
        have hL₂_c : L₂.coords B.axis₂ = c₀ + Δ := by
          have := hsh B.axis₂ hj2.symm; simp only [t, or_true, ↓reduceIte] at this; omega
        have hL₂_other : ∀ k : Fin d, k ≠ B.axis₁ → k ≠ B.axis₂ → k ≠ j →
            L₂.coords k = B.fixed k := fun k hk1 hk2 hkj ↦ by
          have := hsh k hkj
          simp only [t, hk1, hk2, or_self, ↓reduceIte, add_zero, Nat.cast_inj] at this
          exact this.trans (hL₁_other k hk1 hk2 hkj)
        have hseq₁_eq : ∀ m : ℕ, (W.rayOf L₁).seq m =
            (B.pos b₀ c₀ (Or.inl (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hb₀N)))).move
              (W.leaf j) m := by
          intro m
          rw [W.rayOf_seq, pos_def, W.move_posOf_leaf_of_pos
            (B.coords_pos_of_pos (by omega) (by omega) _) j m]
          congr 1; ext k; dsimp only
          by_cases hkj : k = j
          · rw [hkj, Function.update_self]; exact L₁.point_apply_axis m
          · rw [L₁.point_apply_of_ne hkj, Function.update_of_ne hkj]
            by_cases hk1 : k = B.axis₁
            · subst hk1; simp [b₀]
            · by_cases hk2 : k = B.axis₂
              · subst hk2; simp [c₀]
              · rw [hL₁_other k hk1 hk2 hkj, B.coords_apply_of_ne _ _ _ hk1 hk2]
        have hseq₂_eq : ∀ m : ℕ, (W.rayOf L₂).seq m =
            (B.pos (b₀ + Δ) (c₀ + Δ) (Or.inl (by omega))).move (W.leaf j) m := by
          intro m
          rw [W.rayOf_seq, pos_def, W.move_posOf_leaf_of_pos
            (B.coords_pos_of_pos (by omega) (by omega) _) j m]
          congr 1; ext k; dsimp only
          have hax' : L₂.axis = j := hax.symm
          by_cases hkj : k = j
          · rw [hkj, Function.update_self, ← hax']; exact L₂.point_apply_axis m
          · rw [L₂.point_apply_of_ne (hax' ▸ hkj), Function.update_of_ne hkj]
            by_cases hk1 : k = B.axis₁
            · subst hk1; simp [hL₂_b]
            · by_cases hk2 : k = B.axis₂
              · subst hk2; simp [hL₂_c]
              · rw [hL₂_other k hk1 hk2 hkj, B.coords_apply_of_ne _ _ _ hk1 hk2]
        have hup₁_iff : (∃ n, (W.rayOf L₁).seq n ∈ (Bstar s₁).lower) ∧
            ∀ m : ℕ, (W.rayOf L₁).seq m ∈ (Bstar s₁).upper ↔ m < B.fixed j := by
          refine ⟨⟨B.fixed j, ?_⟩, fun m ↦ ?_⟩
          · rw [W.rayOf_seq, posOf_mem_periodBarrier_lower_iff]
            refine ⟨by rw [L₁.point_apply_of_ne hj1.symm]; exact hb₀,
              by rw [L₁.point_apply_of_ne hj2.symm]; exact hc₀, fun k hk1 hk2 ↦ ?_⟩
            by_cases hkj : k = j
            · rw [hkj]; exact (L₁.point_apply_axis _).symm.le
            · rw [L₁.point_apply_of_ne hkj, hL₁_other k hk1 hk2 hkj]
          · rw [W.rayOf_seq, posOf_mem_periodBarrier_upper_iff]
            refine ⟨fun hnot ↦ ?_, fun hlt hlow ↦ ?_⟩
            · by_contra hge; apply hnot
              refine ⟨by rw [L₁.point_apply_of_ne hj1.symm]; exact hb₀,
                by rw [L₁.point_apply_of_ne hj2.symm]; exact hc₀, fun k hk1 hk2 ↦ ?_⟩
              by_cases hkj : k = j
              · rw [hkj, show (L₁.point m).1 j = m from L₁.point_apply_axis m]; omega
              · rw [L₁.point_apply_of_ne hkj, hL₁_other k hk1 hk2 hkj]
            · have := hlow.2.2 j hj1 hj2
              rw [show (L₁.point m).1 j = m from L₁.point_apply_axis m] at this
              omega
        have hup₂_iff : (∃ n, (W.rayOf L₂).seq n ∈ (Bstar s₂).lower) ∧
            ∀ m : ℕ, (W.rayOf L₂).seq m ∈ (Bstar s₂).upper ↔ m < B.fixed j := by
          have hax' : L₂.axis = j := hax.symm
          refine ⟨⟨B.fixed j, ?_⟩, fun m ↦ ?_⟩
          · rw [W.rayOf_seq, posOf_mem_periodBarrier_lower_iff]
            refine ⟨by rw [L₂.point_apply_of_ne (hax' ▸ hj1.symm), hL₂_b, hT_shift]; omega,
              by rw [L₂.point_apply_of_ne (hax' ▸ hj2.symm), hL₂_c, hT_shift]; omega,
              fun k hk1 hk2 ↦ ?_⟩
            by_cases hkj : k = j
            · rw [hkj, ← hax', L₂.point_apply_axis, hax']
            · rw [L₂.point_apply_of_ne (hax' ▸ hkj), hL₂_other k hk1 hk2 hkj]
          · rw [W.rayOf_seq, posOf_mem_periodBarrier_upper_iff]
            refine ⟨fun hnot ↦ ?_, fun hlt hlow ↦ ?_⟩
            · by_contra hge; apply hnot
              refine ⟨by rw [L₂.point_apply_of_ne (hax' ▸ hj1.symm), hL₂_b, hT_shift]; omega,
                by rw [L₂.point_apply_of_ne (hax' ▸ hj2.symm), hL₂_c, hT_shift]; omega,
                fun k hk1 hk2 ↦ ?_⟩
              by_cases hkj : k = j
              · rw [hkj, ← hax', L₂.point_apply_axis, hax']; omega
              · rw [L₂.point_apply_of_ne (hax' ▸ hkj), hL₂_other k hk1 hk2 hkj]
            · have hpt : (L₂.point m).1 j = m := hax' ▸ L₂.point_apply_axis m
              have := hlow.2.2 j hj1 hj2; rw [hpt] at this; omega
        rw [(Bstar s₁).isShadowed_iff, (Bstar s₂).isShadowed_iff]
        simp only [hup₁_iff.1, hup₂_iff.1, true_and, hup₁_iff.2, hup₂_iff.2]
        constructor
        · intro hm₁
          set m := (W.rayOf L₁).pCompletion
          have hmP := (W.rayOf L₁).isP_seq_pCompletion
          rw [hseq₁_eq m, hcommon j hj1 hj2 m hm₁ b₀ hb₀N c₀ hc₀N (s₂ - s₁), ← hseq₂_eq m] at hmP
          rwa [← (W.rayOf L₂).isP_seq_iff_eq_pCompletion.mp hmP]
        · intro hm₂
          set m := (W.rayOf L₂).pCompletion
          have hmP := (W.rayOf L₂).isP_seq_pCompletion
          rw [hseq₂_eq m, ← hcommon j hj1 hj2 m hm₂ b₀ hb₀N c₀ hc₀N (s₂ - s₁), ← hseq₁_eq m] at hmP
          rwa [← (W.rayOf L₁).isP_seq_iff_eq_pCompletion.mp hmP]
  refine ⟨N + s₁ * π, Δ, hΔ_pos, fun m hm n hn ↦ ?_⟩
  have hm_ge : T s₁ ≤ m := by dsimp [T]; omega
  have hn_ge : T s₁ ≤ n := by dsimp [T]; omega
  let x₁ := B.coords m n (Or.inl (Nat.ne_of_gt (Nat.zero_le (N + s₁ * π) |>.trans_lt hm)))
  let x₂ := B.coords (m + Δ) (n + Δ) (Or.inl (by omega))
  have hx₁ : W.posOf x₁ ∈ Mset s₁ := (posOf_mem_periodMiddle_iff B (T s₁) x₁).mpr
    ⟨by simpa [x₁] using hm_ge, by simpa [x₁] using hn_ge,
      fun j hj1 hj2 ↦ B.coords_apply_of_ne _ _ _ hj1 hj2⟩
  have hx₂ : W.posOf x₂ ∈ Mset s₂ := (posOf_mem_periodMiddle_iff B (T s₂) x₂).mpr
    ⟨by simp only [x₂, coords_apply_axis₁, hT_shift]; omega,
      by simp only [x₂, coords_apply_axis₂, hT_shift]; omega,
      fun j hj1 hj2 ↦ B.coords_apply_of_ne _ _ _ hj1 hj2⟩
  have hsh : LatticeRay.ShiftCoords t x₁.1 x₂.1 := LatticeRay.shiftCoords_iff.mpr fun j ↦ by
    by_cases hj1 : j = B.axis₁
    · subst hj1; simp [x₁, x₂, t]
    · by_cases hj2 : j = B.axis₂
      · subst hj2; simp [x₁, x₂, t]
      · simp [x₁, x₂, t, hj1, hj2, B.coords_apply_of_ne _ _ _ hj1 hj2]
  exact hiso.isP_iff hx₁ hx₂ hsh

/-- **Theorem 5 (Periodicity Theorem, diagonal shift form)** (`main.tex`, lines 619–621): for any
biray `B` in any `NimWorld`, there exist `N` and `π > 0` such that `(B.pos m n _).IsP ↔
(B.pos (m + π) (n + π) _).IsP` for all `m, n > N`. -/
theorem exists_shift_isP_iff (B : Biray W) :
    ∃ N π : ℕ, 0 < π ∧ ∀ (m : ℕ) (hm : m > N) (n : ℕ) (_ : n > N),
      (B.pos m n (Or.inl (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hm)))).IsP ↔
        (B.pos (m + π) (n + π) (Or.inl (by omega))).IsP := by
  suffices ∀ (v : ℕ) (U₀ : Type u) [Fintype U₀], Fintype.card U₀ = v →
      ∀ (s : ℕ) {d₀ : ℕ} {W₀ : NimWorld U₀ d₀} (B₀ : Biray W₀), B₀.size = s →
        ∃ N π : ℕ, 0 < π ∧ ∀ (m : ℕ) (hm : m > N) (n : ℕ) (_ : n > N),
          (B₀.pos m n (Or.inl (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hm)))).IsP ↔
            (B₀.pos (m + π) (n + π) (Or.inl (by omega))).IsP from
    this (Fintype.card U) U rfl B.size B rfl
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih_v =>
    intro U₀ _ hcard s
    induction s using Nat.strongRecOn with
    | ind s ih_s =>
      intro d₀ W₀ B₀ hsize
      refine exists_shift_isP_of_seen_periodic B₀ fun j hj1 hj2 m hm ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · obtain ⟨U', _, emb, d', W', B', hcard_lt, _, hmap⟩ := exists_eraseLeaf_biray B₀ hj1 hj2
        obtain ⟨N', π', hπ', hper'⟩ := ih_v (Fintype.card U') (hcard ▸ hcard_lt) U' rfl
          B'.size B' rfl
        refine ⟨N', π', hπ', fun b hb c hc ↦ ?_⟩
        rw [← hmap b c _, ← hmap (b + π') (c + π') _,
          ForestNimPos.isP_mapEmbedding_iff, ForestNimPos.isP_mapEmbedding_iff]
        exact hper' b hb c hc
      · let B' := B₀.updateFixed j hj1 hj2 m hm_pos
        have hsize_lt : B'.size < s := hsize ▸ B₀.updateFixed_size_lt hj1 hj2 hm_pos hm
        obtain ⟨N', π', hπ', hper'⟩ := ih_s B'.size hsize_lt B' rfl
        refine ⟨N', π', hπ', fun b hb c hc ↦ ?_⟩
        rw [← B₀.updateFixed_pos_eq_move hj1 hj2 hm_pos b c _,
          ← B₀.updateFixed_pos_eq_move hj1 hj2 hm_pos (b + π') (c + π') _]
        exact hper' b hb c hc

/-- **Theorem 5 (Periodicity Theorem)**: the completion sequence of every biray in a `NimWorld` is
eventually additively periodic. -/
theorem isAddPeriodic_completionSeq (B : Biray W) : IsAddPeriodic B.completionSeq :=
  B.isAddPeriodic_completionSeq_iff.mpr B.exists_shift_isP_iff

end PeriodicityTheorem

end Biray

end Papers.arxiv_2401_07943
