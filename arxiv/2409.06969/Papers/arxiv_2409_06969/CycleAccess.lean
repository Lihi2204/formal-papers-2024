module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Bordihn, Helena Schulz,
   "Determinism in Multi-Soliton Automata", arXiv:2409.06969, https://arxiv.org/abs/2409.06969,
   DOI: https://doi.org/10.4204/EPTCS.407.4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06969.EvenLasso
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Simple Cycles and Lasso-Free Edge Accessibility

This module provides the `SimpleCycle` representation (with rotations, reversals, and corner
counting) and proves lasso-free directed-edge accessibility: in a connected soliton graph with no
alternating lasso, every directed edge is the final step of a simple alternating path starting at
an exterior node (`accessible_all_edges_of_noLasso`).

## Main definitions

- `Papers.arxiv_2409_06969.SimpleCycle`: simple cycle as a `Nodup` vertex list of length `≥ 3`.
- `Papers.arxiv_2409_06969.AccessibleEdge`: directed edge reachable by a simple alternating path.

## Main results

- `Papers.arxiv_2409_06969.alt_extend_no_revisit`: alternating extension never revisits a path.
- `Papers.arxiv_2409_06969.extend_altSimplePath_to_exterior`: every simple alternating path
  extends to an exterior node.
- `Papers.arxiv_2409_06969.accessible_all_edges_of_noLasso`: every directed edge in a connected
  lasso-free soliton graph is accessible.
-/

public section

namespace Papers.arxiv_2409_06969

/-! ### Simple Cycles, Rotations, Reversals, and Corners -/

/-- A simple cycle in `G` represented as a `Nodup` list of at least `3` cyclically adjacent
vertices. -/
public structure SimpleCycle {N : Type*} (G : WeightedGraph N) where
  /-- The list of distinct vertices of the cycle in cyclic order. -/
  verts : List N
  /-- A simple cycle has at least three vertices. -/
  length_ge_three : 3 ≤ verts.length
  /-- All vertices on the cycle are pairwise distinct. -/
  nodup : verts.Nodup
  /-- Consecutive vertices (modulo cycle length) are adjacent in `G`. -/
  adj : ∀ j (hj : j < verts.length),
    G.graph.Adj (verts[j]'hj) (verts[(j + 1) % verts.length]'(Nat.mod_lt _ (by omega)))

namespace SimpleCycle

variable {N : Type*} {G : WeightedGraph N} (C : SimpleCycle G)

public theorem getElem_eq {a b : ℕ} (ha : a < C.verts.length) (hb : b < C.verts.length)
    (h : a = b) : C.verts[a]'ha = C.verts[b]'hb := by
  subst h; rfl

public theorem inj {a b : ℕ} (ha : a < C.verts.length) (hb : b < C.verts.length)
    (h : C.verts[a]'ha = C.verts[b]'hb) : a = b :=
  (List.Nodup.getElem_inj_iff C.nodup).mp h

/-- Previous vertex index on `C`. -/
public def prevIdx (j : ℕ) : ℕ :=
  (j + C.verts.length - 1) % C.verts.length

/-- Next vertex index on `C`. -/
public def nextIdx (j : ℕ) : ℕ :=
  (j + 1) % C.verts.length

public theorem prevIdx_lt (j : ℕ) : C.prevIdx j < C.verts.length :=
  Nat.mod_lt _ (by have := C.length_ge_three; omega)

public theorem nextIdx_lt (j : ℕ) : C.nextIdx j < C.verts.length :=
  Nat.mod_lt _ (by have := C.length_ge_three; omega)

public theorem nextIdx_prevIdx {j : ℕ} (hj : j < C.verts.length) :
    C.nextIdx (C.prevIdx j) = j := by
  have hL := C.length_ge_three
  unfold nextIdx prevIdx
  by_cases h0 : j = 0
  · subst h0
    have h1 : (0 + C.verts.length - 1) % C.verts.length = C.verts.length - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show C.verts.length - 1 + 1 = C.verts.length by omega, Nat.mod_self]
  · have h1 : (j + C.verts.length - 1) % C.verts.length = j - 1 := by
      have hadd : j + C.verts.length - 1 = (j - 1) + C.verts.length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]

public theorem prevIdx_eq_sub_one {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < C.verts.length) :
    C.prevIdx j = j - 1 := by
  unfold prevIdx
  have hadd : j + C.verts.length - 1 = (j - 1) + C.verts.length := by omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

public theorem prevIdx_zero : C.prevIdx 0 = C.verts.length - 1 := by
  have hL := C.length_ge_three
  unfold prevIdx
  rw [Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

public theorem prevIdx_ne_nextIdx {j : ℕ} (hj : j < C.verts.length) :
    C.prevIdx j ≠ C.nextIdx j := by
  have hL := C.length_ge_three
  unfold prevIdx nextIdx
  by_cases h0 : j = 0
  · subst h0
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (j + C.verts.length - 1) % C.verts.length = j - 1 := by
      have hadd : j + C.verts.length - 1 = (j - 1) + C.verts.length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    by_cases hlast : j + 1 = C.verts.length
    · rw [hlast, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

public theorem adj_prev {j : ℕ} (hj : j < C.verts.length) :
    G.graph.Adj (C.verts[C.prevIdx j]'(C.prevIdx_lt j)) (C.verts[j]'hj) := by
  have h := C.adj (C.prevIdx j) (C.prevIdx_lt j)
  have hnxt : C.nextIdx (C.prevIdx j) = j := C.nextIdx_prevIdx hj
  unfold nextIdx at hnxt
  simpa only [hnxt] using h

/-- Every vertex on a simple cycle in a soliton graph is interior. -/
public theorem isInterior (hG : G.IsSolitonGraph) {j : ℕ} (hj : j < C.verts.length) :
    G.IsInterior (C.verts[j]'hj) := by
  have := hG.finite_nodes
  rcases hG.isExterior_or_isInterior (C.verts[j]'hj) with hex | hint
  · exfalso
    have huniq := (G.isExterior_iff_existsUnique_adj (C.verts[j]'hj)).mp hex
    have h1 := (C.adj_prev hj).symm
    have h2 := C.adj j hj
    exact C.prevIdx_ne_nextIdx hj (C.inj (C.prevIdx_lt j) (C.nextIdx_lt j) (huniq.unique h1 h2))
  · exact hint

/-- A vertex `C.verts[j]` is a *corner* of `C` in `G` if both incident cycle edges have weight
`1`. -/
public def isCorner (j : ℕ) (hj : j < C.verts.length) : Prop :=
  G.weight (C.verts[C.prevIdx j]'(C.prevIdx_lt j)) (C.verts[j]'hj) = 1 ∧
  G.weight (C.verts[j]'hj) (C.verts[C.nextIdx j]'(C.nextIdx_lt j)) = 1

/-- At any non-corner vertex of `C` in a soliton graph, the two incident cycle edges have distinct
weights (`{1, 2}`). -/
public theorem weight_ne_of_not_isCorner (hG : G.IsSolitonGraph) {j : ℕ} (hj : j < C.verts.length)
    (hnc : ¬ C.isCorner j hj) :
    G.weight (C.verts[C.prevIdx j]'(C.prevIdx_lt j)) (C.verts[j]'hj) ≠
      G.weight (C.verts[j]'hj) (C.verts[C.nextIdx j]'(C.nextIdx_lt j)) := by
  have hint := C.isInterior hG hj
  rcases hG.existsUnique_weight_two hint with ⟨⟨v₂, ⟨_, _⟩, hv₂uniq⟩, hbin⟩
  have h1 := hbin _ (C.adj_prev hj).symm
  have h2 : G.weight (C.verts[j]'hj) (C.verts[C.nextIdx j]'(C.nextIdx_lt j)) = 1 ∨
      G.weight (C.verts[j]'hj) (C.verts[C.nextIdx j]'(C.nextIdx_lt j)) = 2 :=
    hbin _ (C.adj j hj)
  rw [G.weight_symm (C.verts[C.prevIdx j]'(C.prevIdx_lt j)) (C.verts[j]'hj)]
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · exfalso; apply hnc; unfold isCorner; rw [G.weight_symm]; exact ⟨h1a, h2a⟩
  · rw [h1a, h2b]; omega
  · rw [h1b, h2a]; omega
  · exfalso
    have heq1 := hv₂uniq _ ⟨(C.adj_prev hj).symm, h1b⟩
    have heq2 := hv₂uniq _ ⟨C.adj j hj, h2b⟩
    exact C.prevIdx_ne_nextIdx hj (C.inj (C.prevIdx_lt j) (C.nextIdx_lt j) (heq1.trans heq2.symm))

/-- The set of corner indices of `C`. -/
public noncomputable def corners : Finset (Fin C.verts.length) := by
  classical
  exact Finset.univ.filter fun j ↦ C.isCorner j.val j.isLt

/-- The number of corners of `C`. -/
public noncomputable def cornerCount : ℕ :=
  C.corners.card

public theorem mem_corners_iff {j : Fin C.verts.length} :
    j ∈ C.corners ↔ C.isCorner j.val j.isLt := by
  classical
  simp [corners]

/-- Transport a simple cycle along an equality of underlying simple graphs. -/
public def transfer {H : WeightedGraph N} (hgraph : H.graph = G.graph) : SimpleCycle H where
  verts := C.verts
  length_ge_three := C.length_ge_three
  nodup := C.nodup
  adj j hj := hgraph ▸ C.adj j hj

/-- Rotate a simple cycle so that `C.verts[s]` becomes index `0`. -/
public def rotate (s : ℕ) : SimpleCycle G where
  verts := (List.finRange C.verts.length).map fun i ↦
    C.verts[(s + i.val) % C.verts.length]'(Nat.mod_lt _ (by have := C.length_ge_three; omega))
  length_ge_three := by simpa using C.length_ge_three
  nodup := by
    have hL := C.length_ge_three
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro a _ b _ hab
    have hmod := C.inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hab
    ext
    have hda : (s + a.val) % C.verts.length =
        (s % C.verts.length + a.val) % C.verts.length :=
      ((Nat.mod_modEq s C.verts.length).add_right a.val).symm
    have hdb : (s + b.val) % C.verts.length =
        (s % C.verts.length + b.val) % C.verts.length :=
      ((Nat.mod_modEq s C.verts.length).add_right b.val).symm
    rw [hda, hdb] at hmod
    set r := s % C.verts.length
    have hr : r < C.verts.length := Nat.mod_lt _ (by omega)
    have ha := a.isLt
    have hb := b.isLt
    have hmod_val : ∀ x < C.verts.length, (r + x) % C.verts.length =
        if r + x < C.verts.length then r + x else r + x - C.verts.length := by
      intro x hx
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hadd : r + x = (r + x - C.verts.length) + C.verts.length := by omega
        conv_lhs => rw [hadd]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_val a.val ha, hmod_val b.val hb] at hmod
    split_ifs at hmod <;> omega
  adj j hj := by
    have hL := C.length_ge_three
    simp only [List.length_map, List.length_finRange] at hj ⊢
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hmod : (s + (j + 1) % C.verts.length) % C.verts.length =
        ((s + j) % C.verts.length + 1) % C.verts.length := by
      have h1 : (s + (j + 1) % C.verts.length) % C.verts.length =
          (s + (j + 1)) % C.verts.length :=
        (Nat.ModEq.add_left s (Nat.mod_modEq (j + 1) C.verts.length))
      have h2 : (s + (j + 1)) % C.verts.length = ((s + j) + 1) % C.verts.length := by
        rw [Nat.add_assoc]
      have h3 : ((s + j) + 1) % C.verts.length =
          ((s + j) % C.verts.length + 1) % C.verts.length :=
        ((Nat.mod_modEq (s + j) C.verts.length).add_right 1).symm
      exact h1.trans (h2.trans h3)
    rw [C.getElem_eq (b := ((s + j) % C.verts.length + 1) % C.verts.length)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod]
    exact C.adj ((s + j) % C.verts.length) (Nat.mod_lt _ (by omega))

public theorem rotate_length (s : ℕ) : (C.rotate s).verts.length = C.verts.length := by
  simp [rotate]

public theorem rotate_getElem (s j : ℕ) (hj : j < (C.rotate s).verts.length) :
    (C.rotate s).verts[j]'hj =
      C.verts[(s + j) % C.verts.length]'(Nat.mod_lt _ (by have := C.length_ge_three; omega)) := by
  simp [rotate]

public theorem mem_rotate_verts_iff (s : ℕ) (v : N) :
    v ∈ (C.rotate s).verts ↔ v ∈ C.verts := by
  have hL := C.length_ge_three
  constructor
  · intro hv
    rw [List.mem_iff_getElem] at hv
    rcases hv with ⟨j, hj, rfl⟩
    rw [C.rotate_getElem s j hj]
    exact List.getElem_mem _
  · intro hv
    rw [List.mem_iff_getElem] at hv
    rcases hv with ⟨k, hk, rfl⟩
    rw [List.mem_iff_getElem]
    let j := (k + C.verts.length - s % C.verts.length) % C.verts.length
    refine ⟨j, by rw [C.rotate_length]; exact Nat.mod_lt _ (by omega), ?_⟩
    rw [C.rotate_getElem]
    apply C.getElem_eq
    have h1 : (s + j) % C.verts.length =
        (s % C.verts.length + (k + C.verts.length - s % C.verts.length)) % C.verts.length := by
      have hm1 : (s + j) % C.verts.length =
          (s % C.verts.length + j) % C.verts.length :=
        ((Nat.mod_modEq s C.verts.length).add_right j).symm
      have hm2 : (s % C.verts.length + j) % C.verts.length =
          (s % C.verts.length + (k + C.verts.length - s % C.verts.length)) % C.verts.length :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      exact hm1.trans hm2
    rw [h1]
    have hr : s % C.verts.length < C.verts.length := Nat.mod_lt _ (by omega)
    have hadd : s % C.verts.length + (k + C.verts.length - s % C.verts.length) =
        k + C.verts.length := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

public theorem rotate_isCorner_iff (s j : ℕ) (hj : j < (C.rotate s).verts.length) :
    (C.rotate s).isCorner j hj ↔
      C.isCorner ((s + j) % C.verts.length)
        (Nat.mod_lt _ (by have := C.length_ge_three; omega)) := by
  have hL := C.length_ge_three
  have hj' : j < C.verts.length := by rw [C.rotate_length] at hj; exact hj
  unfold isCorner
  rw [C.rotate_getElem, C.rotate_getElem, C.rotate_getElem]
  have hprev : (s + (C.rotate s).prevIdx j) % C.verts.length =
      C.prevIdx ((s + j) % C.verts.length) := by
    unfold prevIdx
    rw [C.rotate_length]
    have h1 : (s + (j + C.verts.length - 1) % C.verts.length) % C.verts.length =
        (s + (j + C.verts.length - 1)) % C.verts.length :=
      Nat.ModEq.add_left s (Nat.mod_modEq _ _)
    have h2 : (s + (j + C.verts.length - 1)) % C.verts.length =
        ((s + j) + C.verts.length - 1) % C.verts.length := by
      congr 1; omega
    have h3 : (((s + j) % C.verts.length) + C.verts.length - 1) % C.verts.length =
        ((s + j) + C.verts.length - 1) % C.verts.length := by
      have hm := (Nat.mod_modEq (s + j) C.verts.length).add_right (C.verts.length - 1)
      have hl : (s + j) % C.verts.length + C.verts.length - 1 =
          (s + j) % C.verts.length + (C.verts.length - 1) := by omega
      have hr : (s + j) + C.verts.length - 1 = (s + j) + (C.verts.length - 1) := by omega
      rw [hl, hr]; exact hm
    exact h1.trans (h2.trans h3.symm)
  have hnext : (s + (C.rotate s).nextIdx j) % C.verts.length =
      C.nextIdx ((s + j) % C.verts.length) := by
    unfold nextIdx
    rw [C.rotate_length]
    have h1 : (s + (j + 1) % C.verts.length) % C.verts.length =
        (s + (j + 1)) % C.verts.length := Nat.ModEq.add_left s (Nat.mod_modEq _ _)
    have h2 : (s + (j + 1)) % C.verts.length = ((s + j) + 1) % C.verts.length := by
      rw [Nat.add_assoc]
    have h3 : ((s + j) + 1) % C.verts.length =
        ((s + j) % C.verts.length + 1) % C.verts.length :=
      ((Nat.mod_modEq (s + j) C.verts.length).add_right 1).symm
    exact h1.trans (h2.trans h3)
  rw [C.getElem_eq _ (C.prevIdx_lt _) hprev, C.getElem_eq _ (C.nextIdx_lt _) hnext]

public theorem rotate_cornerCount (s : ℕ) : (C.rotate s).cornerCount = C.cornerCount := by
  have hL := C.length_ge_three
  unfold cornerCount
  refine Finset.card_bij (fun j _ ↦ ⟨(s + j.val) % C.verts.length, Nat.mod_lt _ (by omega)⟩)
    (fun j hj ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun k hk ↦ ?_)
  · rw [mem_corners_iff] at hj ⊢
    exact (C.rotate_isCorner_iff s j.val j.isLt).mp hj
  · have hmod : (s + a.val) % C.verts.length = (s + b.val) % C.verts.length :=
      congrArg Fin.val hab
    have hha : a.val < C.verts.length := by rw [← C.rotate_length s]; exact a.isLt
    have hhb : b.val < C.verts.length := by rw [← C.rotate_length s]; exact b.isLt
    have hae : (C.rotate s).verts[a.val]'a.isLt = (C.rotate s).verts[b.val]'b.isLt := by
      rw [C.rotate_getElem, C.rotate_getElem]
      exact C.getElem_eq _ _ hmod
    ext; exact (C.rotate s).inj a.isLt b.isLt hae
  · let jval := (k.val + C.verts.length - s % C.verts.length) % C.verts.length
    have hjlt : jval < (C.rotate s).verts.length := by
      rw [C.rotate_length]; exact Nat.mod_lt _ (by omega)
    have hsum : (s + jval) % C.verts.length = k.val := by
      have hm1 : (s + jval) % C.verts.length = (s % C.verts.length + jval) % C.verts.length :=
        ((Nat.mod_modEq s C.verts.length).add_right jval).symm
      have hm2 : (s % C.verts.length + jval) % C.verts.length =
          (s % C.verts.length + (k.val + C.verts.length - s % C.verts.length)) % C.verts.length :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      rw [hm1.trans hm2]
      have hr : s % C.verts.length < C.verts.length := Nat.mod_lt _ (by omega)
      have hadd : s % C.verts.length + (k.val + C.verts.length - s % C.verts.length) =
          k.val + C.verts.length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    refine ⟨⟨jval, hjlt⟩, ?_, Fin.ext hsum⟩
    rw [mem_corners_iff] at hk ⊢
    rw [C.rotate_isCorner_iff]
    simpa only [hsum] using hk

/-- Reverse a simple cycle while keeping `verts[0]` fixed. -/
public def reverse : SimpleCycle G where
  verts := (List.finRange C.verts.length).map fun i ↦
    C.verts[(C.verts.length - i.val) % C.verts.length]'
      (Nat.mod_lt _ (by have := C.length_ge_three; omega))
  length_ge_three := by simpa using C.length_ge_three
  nodup := by
    have hL := C.length_ge_three
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro a _ b _ hab
    have hmod := C.inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hab
    ext
    have ha := a.isLt
    have hb := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · omega
    · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  adj j hj := by
    have hL := C.length_ge_three
    simp only [List.length_map, List.length_finRange] at hj ⊢
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    set k := (C.verts.length - (j + 1) % C.verts.length) % C.verts.length
    have hk : k < C.verts.length := Nat.mod_lt _ (by omega)
    have hnext : (k + 1) % C.verts.length = (C.verts.length - j) % C.verts.length := by
      dsimp only [k]
      by_cases hj0 : j = 0
      · subst hj0
        rw [Nat.mod_eq_of_lt (show 0 + 1 < C.verts.length by omega),
          Nat.mod_eq_of_lt (show C.verts.length - (0 + 1) < C.verts.length by omega),
          show C.verts.length - (0 + 1) + 1 = C.verts.length by omega, Nat.sub_zero, Nat.mod_self]
      · by_cases hlast : j + 1 = C.verts.length
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
            Nat.mod_eq_of_lt (show 1 < C.verts.length by omega),
            Nat.mod_eq_of_lt (show C.verts.length - j < C.verts.length by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (show j + 1 < C.verts.length by omega),
            Nat.mod_eq_of_lt (show C.verts.length - (j + 1) < C.verts.length by omega),
            show C.verts.length - (j + 1) + 1 = C.verts.length - j by omega]
    rw [C.getElem_eq _ (Nat.mod_lt _ (by omega)) hnext.symm]
    exact (C.adj k hk).symm

public theorem reverse_length : C.reverse.verts.length = C.verts.length := by
  simp [reverse]

public theorem reverse_getElem (j : ℕ) (hj : j < C.reverse.verts.length) :
    C.reverse.verts[j]'hj =
      C.verts[(C.verts.length - j) % C.verts.length]'
        (Nat.mod_lt _ (by have := C.length_ge_three; omega)) := by
  simp [reverse]

public theorem reverse_getElem_zero :
    C.reverse.verts[0]'(by have := C.length_ge_three; rw [C.reverse_length]; omega) =
      C.verts[0]'(by have := C.length_ge_three; omega) := by
  rw [C.reverse_getElem]
  exact C.getElem_eq _ _ (by rw [Nat.sub_zero, Nat.mod_self])

public theorem reverse_getElem_pos {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < C.reverse.verts.length) :
    C.reverse.verts[j]'hj2 =
      C.verts[C.verts.length - j]'(by rw [C.reverse_length] at hj2; omega) := by
  rw [C.reverse_length] at hj2
  rw [C.reverse_getElem]
  exact C.getElem_eq _ _ (Nat.mod_eq_of_lt (by omega))

public theorem mem_reverse_verts_iff (v : N) : v ∈ C.reverse.verts ↔ v ∈ C.verts := by
  have hL := C.length_ge_three
  constructor
  · intro hv
    rw [List.mem_iff_getElem] at hv
    rcases hv with ⟨j, hj, rfl⟩
    rw [C.reverse_getElem]; exact List.getElem_mem _
  · intro hv
    rw [List.mem_iff_getElem] at hv
    rcases hv with ⟨k, hk, rfl⟩
    rw [List.mem_iff_getElem]
    let j := (C.verts.length - k) % C.verts.length
    refine ⟨j, by rw [C.reverse_length]; exact Nat.mod_lt _ (by omega), ?_⟩
    rw [C.reverse_getElem]
    apply C.getElem_eq
    dsimp only [j]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [Nat.mod_eq_of_lt (show C.verts.length - k < C.verts.length by omega),
        show C.verts.length - (C.verts.length - k) = k by omega, Nat.mod_eq_of_lt hk]

public theorem reverse_isCorner_iff (j : ℕ) (hj : j < C.reverse.verts.length) :
    C.reverse.isCorner j hj ↔
      C.isCorner ((C.verts.length - j) % C.verts.length)
        (Nat.mod_lt _ (by have := C.length_ge_three; omega)) := by
  have hL := C.length_ge_three
  have hj' : j < C.verts.length := by rw [C.reverse_length] at hj; exact hj
  unfold isCorner
  rw [C.reverse_getElem, C.reverse_getElem, C.reverse_getElem]
  set k := (C.verts.length - j) % C.verts.length
  have hk : k < C.verts.length := Nat.mod_lt _ (by omega)
  have hp_eq : (C.verts.length - C.reverse.prevIdx j) % C.verts.length = C.nextIdx k := by
    unfold prevIdx nextIdx
    rw [C.reverse_length]
    dsimp only [k]
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.mod_eq_of_lt (show 0 + C.verts.length - 1 < C.verts.length by omega),
        show C.verts.length - (0 + C.verts.length - 1) = 1 by omega,
        Nat.sub_zero, Nat.mod_self, Nat.zero_add]
    · have h1 : (j + C.verts.length - 1) % C.verts.length = j - 1 := by
        have hadd : j + C.verts.length - 1 = (j - 1) + C.verts.length := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mod_eq_of_lt (show C.verts.length - j < C.verts.length by omega)]
      congr 1; omega
  have hn_eq : (C.verts.length - C.reverse.nextIdx j) % C.verts.length = C.prevIdx k := by
    unfold prevIdx nextIdx
    rw [C.reverse_length]
    dsimp only [k]
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (show 0 + 1 < C.verts.length by omega), Nat.zero_add]
      congr 1; omega
    · by_cases hlast : j + 1 = C.verts.length
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self,
          Nat.mod_eq_of_lt (show C.verts.length - j < C.verts.length by omega),
          show C.verts.length - j = 1 by omega,
          show 1 + C.verts.length - 1 = C.verts.length by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (show j + 1 < C.verts.length by omega),
          Nat.mod_eq_of_lt (show C.verts.length - j < C.verts.length by omega),
          show C.verts.length - j + C.verts.length - 1 =
            (C.verts.length - (j + 1)) + C.verts.length by omega,
          Nat.add_mod_right]
  rw [C.getElem_eq _ (C.nextIdx_lt k) hp_eq, C.getElem_eq _ (C.prevIdx_lt k) hn_eq,
    G.weight_symm (C.verts[C.nextIdx k]'(C.nextIdx_lt k)),
    G.weight_symm (C.verts[k]'hk) (C.verts[C.prevIdx k]'(C.prevIdx_lt k))]
  exact and_comm

public theorem reverse_cornerCount : C.reverse.cornerCount = C.cornerCount := by
  have hL := C.length_ge_three
  unfold cornerCount
  refine Finset.card_bij
    (fun j _ ↦ ⟨(C.verts.length - j.val) % C.verts.length, Nat.mod_lt _ (by omega)⟩)
    (fun j hj ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun k hk ↦ ?_)
  · rw [mem_corners_iff] at hj ⊢
    exact (C.reverse_isCorner_iff j.val j.isLt).mp hj
  · have hmod : (C.verts.length - a.val) % C.verts.length =
        (C.verts.length - b.val) % C.verts.length := congrArg Fin.val hab
    have hae : C.reverse.verts[a.val]'a.isLt = C.reverse.verts[b.val]'b.isLt := by
      rw [C.reverse_getElem, C.reverse_getElem]
      exact C.getElem_eq _ _ hmod
    ext; exact C.reverse.inj a.isLt b.isLt hae
  · let jval := (C.verts.length - k.val) % C.verts.length
    have hjlt : jval < C.reverse.verts.length := by
      rw [C.reverse_length]; exact Nat.mod_lt _ (by omega)
    have hinv : (C.verts.length - jval) % C.verts.length = k.val := by
      dsimp only [jval]
      by_cases hk0 : k.val = 0
      · rw [hk0]; simp
      · rw [Nat.mod_eq_of_lt (show C.verts.length - k.val < C.verts.length by omega),
          show C.verts.length - (C.verts.length - k.val) = k.val by omega,
          Nat.mod_eq_of_lt k.isLt]
    refine ⟨⟨jval, hjlt⟩, ?_, Fin.ext hinv⟩
    rw [mem_corners_iff] at hk ⊢
    rw [C.reverse_isCorner_iff]
    simpa only [hinv] using hk


public theorem isCorner_iff {j : ℕ} (hj : j < C.verts.length) :
    C.isCorner j hj ↔
      G.weight (C.verts[C.prevIdx j]'(C.prevIdx_lt j)) (C.verts[j]'hj) = 1 ∧
      G.weight (C.verts[j]'hj) (C.verts[C.nextIdx j]'(C.nextIdx_lt j)) = 1 := by
  rfl

public theorem nextIdx_eq (j : ℕ) : C.nextIdx j = (j + 1) % C.verts.length := by
  rfl

public theorem prevIdx_eq (j : ℕ) :
    C.prevIdx j = (j + C.verts.length - 1) % C.verts.length := by
  rfl

public theorem cornerCount_eq : C.cornerCount = C.corners.card := by
  rfl

public theorem transfer_verts {H : WeightedGraph N} (hgraph : H.graph = G.graph) :
    (C.transfer hgraph).verts = C.verts := by
  rfl

end SimpleCycle

private theorem walk_support_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (k : ℕ) (hk : k < p.support.length) :
    p.support[k]'hk = p.getVert k := by
  induction p generalizing k with
  | nil =>
    have : k = 0 := by simp at hk; omega
    subst this; rfl
  | cons hadj p ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (by simpa using hk)

/-- Extract a `SimpleCycle G` from a Mathlib `SimpleGraph.Walk.IsCycle`. -/
public def simpleCycle_of_walk_isCycle {N : Type*} {G : WeightedGraph N} {v₀ : N}
    {c : G.graph.Walk v₀ v₀} (hc : c.IsCycle) : SimpleCycle G where
  verts := c.support.tail
  length_ge_three := by
    rw [List.length_tail, c.length_support]
    have := hc.three_le_length; omega
  nodup := hc.support_nodup
  adj j hj := by
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, c.length_support]; omega
    have hj' : j < c.length := hlen ▸ hj
    have hget : ∀ k (hk : k < c.length),
        c.support.tail[k]'(hlen.symm ▸ hk) = c.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, walk_support_getElem]
    rw [hget j hj']
    by_cases hlast : j + 1 = c.length
    · have hmod : (j + 1) % c.support.tail.length = 0 := by rw [hlen, hlast, Nat.mod_self]
      have hget0 : c.support.tail[(j + 1) % c.support.tail.length]'
          (Nat.mod_lt _ (by rw [hlen]; omega)) = c.getVert 1 := by
        simp only [hmod]; exact hget 0 (by omega)
      rw [hget0, hlast, c.getVert_length]
      have hadj0 := c.adj_getVert_succ (by omega : 0 < c.length)
      simpa [SimpleGraph.Walk.getVert_zero] using hadj0
    · have hmod : (j + 1) % c.support.tail.length = j + 1 := by
        rw [hlen]; exact Nat.mod_eq_of_lt (by omega)
      have hget1 : c.support.tail[(j + 1) % c.support.tail.length]'
          (Nat.mod_lt _ (by rw [hlen]; omega)) = c.getVert (j + 2) := by
        simp only [hmod]; exact hget (j + 1) (by omega)
      rw [hget1]
      exact c.adj_getVert_succ (by omega : j + 1 < c.length)

/-! ### Lasso-Free Simple Alternating Path Calculus -/

public theorem isAltSimplePath_take {N : Type*} {G : WeightedGraph N} {P : List N}
    (hP : IsAltSimplePath G P) {k : ℕ} (hk2 : 2 ≤ k) (hkle : k ≤ P.length) :
    IsAltSimplePath G (P.take k) where
  length_ge_two := by rw [List.length_take]; omega
  nodup := hP.nodup.sublist (List.take_sublist k P)
  first_exterior := by
    have : (P.take k)[0]'(by rw [List.length_take]; omega) =
        P[0]'(by have := hP.length_ge_two; omega) :=
      List.getElem_take
    rw [this]; exact hP.first_exterior
  adj j hj := by
    rw [List.length_take] at hj
    simp only [List.getElem_take]
    exact hP.adj j (by omega)
  alt j hj := by
    rw [List.length_take] at hj
    simp only [List.getElem_take]
    exact hP.alt j (by omega)

public theorem isAltSimplePath_reverse {N : Type*} {G : WeightedGraph N} {P : List N}
    (hP : IsAltSimplePath G P)
    (hlast : G.IsExterior (P[P.length - 1]'(by have := hP.length_ge_two; omega))) :
    IsAltSimplePath G P.reverse where
  length_ge_two := by rw [List.length_reverse]; exact hP.length_ge_two
  nodup := List.nodup_reverse.mpr hP.nodup
  first_exterior := by
    have h0 : P.reverse[0]'(by rw [List.length_reverse]; have := hP.length_ge_two; omega) =
        P[P.length - 1]'(by have := hP.length_ge_two; omega) := by
      simp [List.getElem_reverse]
    rw [h0]; exact hlast
  adj j hj := by
    rw [List.length_reverse] at hj
    simp only [List.getElem_reverse]
    have hidx : P.length - 1 - j = (P.length - 1 - (j + 1)) + 1 := by omega
    have h := (hP.adj (P.length - 1 - (j + 1)) (by omega)).symm
    simpa only [hidx] using h
  alt j hj := by
    rw [List.length_reverse] at hj
    simp only [List.getElem_reverse]
    have h1 : P.length - 1 - j = (P.length - 1 - (j + 2)) + 2 := by omega
    have h2 : P.length - 1 - (j + 1) = (P.length - 1 - (j + 2)) + 1 := by omega
    have h := hP.alt (P.length - 1 - (j + 2)) (by omega)
    simp only [h1, h2]
    rw [G.weight_symm (P[P.length - 1 - (j + 2) + 2]'(by omega))
        (P[P.length - 1 - (j + 2) + 1]'(by omega)),
      G.weight_symm (P[P.length - 1 - (j + 2) + 1]'(by omega))
        (P[P.length - 1 - (j + 2)]'(by omega))]
    exact h.symm

public theorem isAltSimplePath_append_singleton {N : Type*} {G : WeightedGraph N} {P : List N}
    (hP : IsAltSimplePath G P) {w : N} (hw_not : w ∉ P)
    (hadj : G.graph.Adj (P[P.length - 1]'(by have := hP.length_ge_two; omega)) w)
    (halt : G.weight (P[P.length - 2]'(by have := hP.length_ge_two; omega))
        (P[P.length - 1]'(by have := hP.length_ge_two; omega)) ≠
      G.weight (P[P.length - 1]'(by have := hP.length_ge_two; omega)) w) :
    IsAltSimplePath G (P ++ [w]) where
  length_ge_two := by simp; have := hP.length_ge_two; omega
  nodup := by
    rw [List.nodup_append]
    exact ⟨hP.nodup, List.nodup_singleton w, fun x hx y hy hxy ↦ by
      subst hxy; rw [List.mem_singleton] at hy; subst hy; exact hw_not hx⟩
  first_exterior := by
    have h0 : (P ++ [w])[0]'(by simp) =
        P[0]'(by have := hP.length_ge_two; omega) :=
      List.getElem_append_left (by have := hP.length_ge_two; omega)
    rw [h0]; exact hP.first_exterior
  adj j hj := by
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j + 1 < P.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hP.adj j hlt
    · have hj_eq : j = P.length - 1 := by have := hP.length_ge_two; omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [hj_eq, show P.length - 1 + 1 - P.length = 0 by have := hP.length_ge_two; omega,
        List.getElem_cons_zero]
      exact hadj
  alt j hj := by
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j + 2 < P.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left hlt]
      exact hP.alt j hlt
    · have hj_eq : j = P.length - 2 := by have := hP.length_ge_two; omega
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_right (by omega)]
      simp only [hj_eq, show P.length - 2 + 1 = P.length - 1 by have := hP.length_ge_two; omega,
        show P.length - 2 + 2 - P.length = 0 by have := hP.length_ge_two; omega,
        List.getElem_cons_zero]
      exact halt

/-- In a soliton graph without alternating lassos, extending a simple alternating path by an
alternating edge never revisits a vertex already on the path. -/
public theorem alt_extend_no_revisit {N : Type*} {G : WeightedGraph N} (hG : G.IsSolitonGraph)
    (hNoL : ¬ HasAlternatingLasso G) {P : List N} (hP : IsAltSimplePath G P) {w : N}
    (hadj : G.graph.Adj (P[P.length - 1]'(by have := hP.length_ge_two; omega)) w)
    (halt : G.weight (P[P.length - 2]'(by have := hP.length_ge_two; omega))
        (P[P.length - 1]'(by have := hP.length_ge_two; omega)) ≠
      G.weight (P[P.length - 1]'(by have := hP.length_ge_two; omega)) w) :
    w ∉ P := by
  have hlen := hP.length_ge_two
  intro hw
  rw [List.mem_iff_getElem] at hw
  rcases hw with ⟨k, hk, rfl⟩
  have hne1 : k ≠ P.length - 1 := by
    intro heq; subst heq; exact G.graph.loopless.irrefl _ hadj
  have hne2 : k ≠ P.length - 2 := by
    intro heq; subst heq
    rw [G.weight_symm (P[P.length - 1]'(by omega))] at halt
    exact halt rfl
  have hne0 : k ≠ 0 := by
    intro heq; subst heq
    have := hG.finite_nodes
    have huniq := (G.isExterior_iff_existsUnique_adj (P[0]'(by omega))).mp hP.first_exterior
    have h1 : G.graph.Adj (P[0]'(by omega)) (P[1]'(by omega)) := hP.adj 0 (by omega)
    have h2 : G.graph.Adj (P[0]'(by omega)) (P[P.length - 1]'(by omega)) := hadj.symm
    have hidx := (List.Nodup.getElem_inj_iff hP.nodup).mp (huniq.unique h1 h2)
    omega
  apply hNoL
  rw [hasAlternatingLasso_iff]
  refine ⟨{
    tail := P.take k
    cyc := P.drop k
    tail_pos := by rw [List.length_take]; omega
    cyc_ge_three := by rw [List.length_drop]; omega
    nodup := by rw [List.take_append_drop]; exact hP.nodup
    first_exterior := by
      have : (P.take k)[0]'(by rw [List.length_take]; omega) = P[0]'(by omega) := List.getElem_take
      rw [this]; exact hP.first_exterior
    tail_adj := fun i hi ↦ by
      rw [List.length_take] at hi
      simp only [List.getElem_take]
      exact hP.adj i (by omega)
    attach_adj := by
      have htl : (P.take k).length = k := by rw [List.length_take]; omega
      simp only [htl, List.getElem_take, List.getElem_drop, Nat.add_zero]
      have h := hP.adj (k - 1) (by omega)
      simpa only [show k - 1 + 1 = k by omega] using h
    cyc_adj := fun j hj ↦ by
      have hcl : (P.drop k).length = P.length - k := List.length_drop
      simp only [hcl] at hj ⊢
      simp only [List.getElem_drop]
      by_cases hlast : j + 1 = P.length - k
      · have hmod : (j + 1) % (P.length - k) = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod, Nat.add_zero]
        have hidx : k + j = P.length - 1 := by omega
        simpa only [hidx] using hadj
      · have hmod : (j + 1) % (P.length - k) = j + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, ← Nat.add_assoc]
        exact hP.adj (k + j) (by omega)
    tail_alt := fun i hi ↦ by
      rw [List.length_take] at hi
      simp only [List.getElem_take]
      exact hP.alt i (by omega)
    tail_attach_alt := fun hp ↦ by
      have htl : (P.take k).length = k := by rw [List.length_take]; omega
      rw [htl] at hp
      simp only [htl, List.getElem_take, List.getElem_drop, Nat.add_zero]
      have h := hP.alt (k - 2) (by omega)
      simpa only [show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega] using h
    attach_cyc_alt := by
      have htl : (P.take k).length = k := by rw [List.length_take]; omega
      simp only [htl, List.getElem_take, List.getElem_drop, Nat.add_zero]
      have h := hP.alt (k - 1) (by omega)
      simpa only [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] using h
    cyc_alt := fun j hj1 hj2 ↦ by
      have hcl : (P.drop k).length = P.length - k := List.length_drop
      simp only [hcl] at hj2 ⊢
      simp only [List.getElem_drop]
      by_cases hlast : j + 1 = P.length - k
      · have hmod : (j + 1) % (P.length - k) = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod, Nat.add_zero]
        have h1 : k + (j - 1) = P.length - 2 := by omega
        have h2 : k + j = P.length - 1 := by omega
        simpa only [h1, h2] using halt
      · have hmod : (j + 1) % (P.length - k) = j + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        have h := hP.alt (k + j - 1) (by omega)
        have h1 : k + (j - 1) = k + j - 1 := by omega
        have h2 : k + j - 1 + 1 = k + j := by omega
        have h3 : k + j - 1 + 2 = k + (j + 1) := by omega
        simpa only [h1, h2, h3] using h
  }⟩

/-- In a lasso-free soliton graph, every simple alternating path extends to one ending at an
exterior vertex. -/
public theorem extend_altSimplePath_to_exterior {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (hNoL : ¬ HasAlternatingLasso G) {P : List N}
    (hP : IsAltSimplePath G P) :
    ∃ (Q : List N) (hQ : IsAltSimplePath G Q), P <+: Q ∧
      G.IsExterior (Q[Q.length - 1]'(by have := hQ.length_ge_two; omega)) := by
  have := hG.finite_nodes
  let _ := Fintype.ofFinite N
  have haux : ∀ d (P : List N), IsAltSimplePath G P → Fintype.card N - P.length ≤ d →
      ∃ (Q : List N) (hQ : IsAltSimplePath G Q), P <+: Q ∧
        G.IsExterior (Q[Q.length - 1]'(by have := hQ.length_ge_two; omega)) := by
    intro d
    induction d with
    | zero =>
      intro P hP hd
      have hlen := hP.length_ge_two
      have hcard_le : P.length ≤ Fintype.card N := hP.nodup.length_le_card
      rcases hG.isExterior_or_isInterior (P[P.length - 1]'(by omega)) with hex | hint
      · exact ⟨P, hP, List.prefix_refl P, hex⟩
      · exfalso
        have hadj_last : G.graph.Adj (P[P.length - 2]'(by omega)) (P[P.length - 1]'(by omega)) :=
          by simpa only [show P.length - 2 + 1 = P.length - 1 by omega] using
            hP.adj (P.length - 2) (by omega)
        obtain ⟨w, _, hwadj, hwalt⟩ := hG.exists_adj_ne_weight hint hadj_last
        have hw_not := alt_extend_no_revisit hG hNoL hP hwadj hwalt
        have hP' := isAltSimplePath_append_singleton hP hw_not hwadj hwalt
        have hle' := hP'.nodup.length_le_card
        simp only [List.length_append, List.length_singleton] at hle'
        omega
    | succ d ih =>
      intro P hP hd
      have hlen := hP.length_ge_two
      rcases hG.isExterior_or_isInterior (P[P.length - 1]'(by omega)) with hex | hint
      · exact ⟨P, hP, List.prefix_refl P, hex⟩
      · have hadj_last : G.graph.Adj (P[P.length - 2]'(by omega)) (P[P.length - 1]'(by omega)) :=
          by simpa only [show P.length - 2 + 1 = P.length - 1 by omega] using
            hP.adj (P.length - 2) (by omega)
        obtain ⟨w, _, hwadj, hwalt⟩ := hG.exists_adj_ne_weight hint hadj_last
        have hw_not := alt_extend_no_revisit hG hNoL hP hwadj hwalt
        have hP' := isAltSimplePath_append_singleton hP hw_not hwadj hwalt
        have hcard' : Fintype.card N - (P ++ [w]).length ≤ d := by
          have := hP'.nodup.length_le_card
          simp only [List.length_append, List.length_singleton] at this ⊢
          omega
        obtain ⟨Q, hQ, hpre, hex⟩ := ih (P ++ [w]) hP' hcard'
        exact ⟨Q, hQ, (List.prefix_append P [w]).trans hpre, hex⟩
  exact haux (Fintype.card N - P.length) P hP le_rfl

/-- Directed edge `(u, v)` is *accessible* in `G` if some simple alternating path starting at an
exterior node ends with the step `u → v`. -/
public def AccessibleEdge {N : Type*} (G : WeightedGraph N) (u v : N) : Prop :=
  ∃ (P : List N) (hP : IsAltSimplePath G P),
    P[P.length - 2]'(by have := hP.length_ge_two; omega) = u ∧
    P[P.length - 1]'(by have := hP.length_ge_two; omega) = v

public theorem accessibleEdge_from_exterior {N : Type*} {G : WeightedGraph N} {e v : N}
    (hex : G.IsExterior e) (hadj : G.graph.Adj e v) : AccessibleEdge G e v := by
  refine ⟨[e, v], {
    length_ge_two := le_rfl
    nodup := by
      rw [List.nodup_cons, List.mem_singleton]
      exact ⟨fun h ↦ G.graph.loopless.irrefl e (h ▸ hadj), List.nodup_singleton v⟩
    first_exterior := hex
    adj := fun j hj ↦ by
      have : j = 0 := by simp at hj; omega
      subst this; exact hadj
    alt := fun j hj ↦ by simp at hj
  }, rfl, rfl⟩

public theorem accessibleEdge_step {N : Type*} {G : WeightedGraph N} (hG : G.IsSolitonGraph)
    (hNoL : ¬ HasAlternatingLasso G) {u v w : N} (hacc : AccessibleEdge G u v)
    (hadj : G.graph.Adj v w) (halt : G.weight u v ≠ G.weight v w) :
    AccessibleEdge G v w := by
  rcases hacc with ⟨P, hP, hu, hv⟩
  have hlen := hP.length_ge_two
  have hwadj : G.graph.Adj (P[P.length - 1]'(by omega)) w := hv ▸ hadj
  have hwalt : G.weight (P[P.length - 2]'(by omega)) (P[P.length - 1]'(by omega)) ≠
      G.weight (P[P.length - 1]'(by omega)) w := by rw [hu, hv]; exact halt
  have hw_not := alt_extend_no_revisit hG hNoL hP hwadj hwalt
  refine ⟨P ++ [w], isAltSimplePath_append_singleton hP hw_not hwadj hwalt, ?_, ?_⟩
  · have hidx : (P ++ [w]).length - 2 = P.length - 1 := by simp
    simp only [hidx, List.getElem_append_left (by omega : P.length - 1 < P.length), hv]
  · have hidx : (P ++ [w]).length - 1 = P.length := by simp
    simp only [hidx, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

public theorem accessibleEdge_symm {N : Type*} {G : WeightedGraph N} (hG : G.IsSolitonGraph)
    (hNoL : ¬ HasAlternatingLasso G) {u v : N} (hacc : AccessibleEdge G u v) :
    AccessibleEdge G v u := by
  rcases hacc with ⟨P, hP, hu, hv⟩
  have hPlen := hP.length_ge_two
  obtain ⟨Q, hQ, hpre, hex⟩ := extend_altSimplePath_to_exterior hG hNoL hP
  have hPQ : P.length ≤ Q.length := hpre.length_le
  have hQrev := isAltSimplePath_reverse hQ hex
  let k := Q.length - P.length + 2
  have hk2 : 2 ≤ k := by omega
  have hkle : k ≤ Q.reverse.length := by rw [List.length_reverse]; omega
  refine ⟨Q.reverse.take k, isAltSimplePath_take hQrev hk2 hkle, ?_, ?_⟩
  · have hlenR : (Q.reverse.take k).length = k := by rw [List.length_take]; omega
    simp only [hlenR, List.getElem_take, List.getElem_reverse]
    have hidx : Q.length - 1 - (k - 2) = P.length - 1 := by omega
    simp only [hidx]
    exact (hpre.getElem (i := P.length - 1) (by omega)).symm.trans hv
  · have hlenR : (Q.reverse.take k).length = k := by rw [List.length_take]; omega
    simp only [hlenR, List.getElem_take, List.getElem_reverse]
    have hidx : Q.length - 1 - (k - 1) = P.length - 2 := by omega
    simp only [hidx]
    exact (hpre.getElem (i := P.length - 2) (by omega)).symm.trans hu

public theorem accessibleEdge_of_adj {N : Type*} {G : WeightedGraph N} (hG : G.IsSolitonGraph)
    (hNoL : ¬ HasAlternatingLasso G) {u v w : N} (hacc : AccessibleEdge G u v)
    (hadj : G.graph.Adj v w) : AccessibleEdge G v w := by
  by_cases hwu : w = u
  · subst hwu; exact accessibleEdge_symm hG hNoL hacc
  · have := hG.finite_nodes
    rcases hacc with ⟨P, hP, hu, hv⟩
    have huv : G.graph.Adj u v := by
      have h := hP.adj (P.length - 2) (by have := hP.length_ge_two; omega)
      have h1 : P.length - 2 + 1 = P.length - 1 := by have := hP.length_ge_two; omega
      simpa only [h1, hu, hv] using h
    have hint : G.IsInterior v := by
      rcases hG.isExterior_or_isInterior v with hex | hint
      · exfalso
        have huniq := (G.isExterior_iff_existsUnique_adj v).mp hex
        exact hwu (huniq.unique hadj huv.symm)
      · exact hint
    rcases hG.existsUnique_weight_two hint with ⟨⟨v₂, ⟨hv₂adj, hv₂w⟩, hv₂uniq⟩, hbin⟩
    have hacc' : AccessibleEdge G u v := ⟨P, hP, hu, hv⟩
    by_cases huv₂ : u = v₂
    · subst huv₂
      have hw1 : G.weight v w = 1 := by
        rcases hbin w hadj with h1 | h2
        · exact h1
        · exact absurd (hv₂uniq w ⟨hadj, h2⟩) hwu
      have halt : G.weight u v ≠ G.weight v w := by rw [G.weight_symm, hv₂w, hw1]; omega
      exact accessibleEdge_step hG hNoL hacc' hadj halt
    · have hu1 : G.weight u v = 1 := by
        rw [G.weight_symm]
        rcases hbin u huv.symm with h1 | h2
        · exact h1
        · exact absurd (hv₂uniq u ⟨huv.symm, h2⟩) huv₂
      have hstep_v₂ : AccessibleEdge G v v₂ :=
        accessibleEdge_step hG hNoL hacc' hv₂adj (by rw [hu1, hv₂w]; omega)
      by_cases hwv₂ : w = v₂
      · subst hwv₂; exact hstep_v₂
      · have hrev : AccessibleEdge G v₂ v := accessibleEdge_symm hG hNoL hstep_v₂
        have hw1 : G.weight v w = 1 := by
          rcases hbin w hadj with h1 | h2
          · exact h1
          · exact absurd (hv₂uniq w ⟨hadj, h2⟩) hwv₂
        exact accessibleEdge_step hG hNoL hrev hadj (by rw [G.weight_symm, hv₂w, hw1]; omega)

/-- In a connected soliton graph with no alternating lasso, every directed edge is accessible. -/
public theorem accessible_all_edges_of_noLasso {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (hConn : G.graph.Connected) (hNoL : ¬ HasAlternatingLasso G) :
    ∀ u v, G.graph.Adj u v → AccessibleEdge G u v := by
  have := hG.finite_nodes
  obtain ⟨e₀, he₀⟩ := hG.exists_exterior
  obtain ⟨v₀, hv₀adj, _⟩ := (G.isExterior_iff_existsUnique_adj e₀).mp he₀
  have hbase : ∃ x, AccessibleEdge G e₀ x := ⟨v₀, accessibleEdge_from_exterior he₀ hv₀adj⟩
  have hwalk : ∀ {a b : N}, G.graph.Walk a b → (∃ x, AccessibleEdge G a x) →
      ∃ y, AccessibleEdge G b y := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ⟨x, hx⟩
      have hba : AccessibleEdge G x a := accessibleEdge_symm hG hNoL hx
      have hab_acc : AccessibleEdge G a b := accessibleEdge_of_adj hG hNoL hba hab
      exact ih ⟨a, accessibleEdge_symm hG hNoL hab_acc⟩
  intro u v huv
  obtain ⟨x, hx⟩ := hwalk (hConn e₀ u).some hbase
  exact accessibleEdge_of_adj hG hNoL (accessibleEdge_symm hG hNoL hx) huv


public theorem accessibleEdge_iff {N : Type*} (G : WeightedGraph N) (u v : N) :
    AccessibleEdge G u v ↔
      ∃ (P : List N) (hP : IsAltSimplePath G P),
        P[P.length - 2]'(by have := hP.length_ge_two; omega) = u ∧
        P[P.length - 1]'(by have := hP.length_ge_two; omega) = v := by
  rfl

end Papers.arxiv_2409_06969

end
