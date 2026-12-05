module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Combinatorics.TopologicalIndex.Connection
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Polyomino Chains, Segment Representations, and Zagreb Connection Indices

This module formalizes the combinatorial model of polyomino chains $PC_n = PC(L_3, \dots, L_n)$ on
the planar square grid `Combinatorics.Grid.gridGraphZ2`, proves that their cell configurations are
genuine lattice polyominoes ($n$-ominoes) in `PaperLib.Combinatorics.Grid.Polyomino`, attaches
the first and second Zagreb connection indices from
`PaperLib.Combinatorics.TopologicalIndex.Connection` to their corner-vertex graphs, formalizes
the bijection between link sequences and segment-length decompositions, defines the special chain
families ($Li_n$, $Z_n$, $PC_n^1$, $PC_n^2$, $PC_{n,k}$), and verifies all 31 entries of Table 1
($2 \le n \le 6$).

## Main declarations

* `Papers.arxiv_2405_12389.LinkType`, `Papers.arxiv_2405_12389.ChainDir`: binary link choices
  (`1` = collinear extension, `2` = $90^\circ$ kink turn) and monotone staircase directions.
* `Papers.arxiv_2405_12389.polyominoCells`, `Papers.arxiv_2405_12389.polyominoCellFinset`,
  `Papers.arxiv_2405_12389.isPolyomino_polyominoCellFinset`,
  `Papers.arxiv_2405_12389.isNOmino_polyominoCellFinset`: cell sequence and proof of
  `Combinatorics.Grid.IsNOmino (links.length + 2)`.
* `Papers.arxiv_2405_12389.polyominoVertexFinset`,
  `Papers.arxiv_2405_12389.polyominoChainGraph`: corner-vertex graph $PC_n$ of the polyomino
  chain, proved equal to the induced subgraph of `gridGraphZ2` on `polyominoVertexFinset`.
* `Papers.arxiv_2405_12389.zc1Chain`, `Papers.arxiv_2405_12389.zc2Chain`,
  `Papers.arxiv_2405_12389.zc1ChainReal`, `Papers.arxiv_2405_12389.zc2ChainReal`: first and
  second Zagreb connection indices on `polyominoChainGraph`.
* `Papers.arxiv_2405_12389.segmentsOfLinks`, `Papers.arxiv_2405_12389.linksOfSegments`:
  bijection between link lists and segment lengths $(l_1, \dots, l_m)$ satisfying
  $\sum_{i=1}^m l_i = n + m - 1$.
* `Papers.arxiv_2405_12389.linearLinks`, `Papers.arxiv_2405_12389.zigzagLinks`,
  `Papers.arxiv_2405_12389.pc1Links`, `Papers.arxiv_2405_12389.pc2Links`,
  `Papers.arxiv_2405_12389.unitPeriodicLinks`: canonical families $Li_n$, $Z_n$, $PC_n^1$,
  $PC_n^2$, and $PC_{n,k}$.
* `Papers.arxiv_2405_12389.zc1Chain_two` through
  `Papers.arxiv_2405_12389.zc2Chain_six_2222`: all 31 Table 1 values ($2 \le n \le 6$).

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 1 (`L114–116`, `L214`, Figures `\ref{f0}`, `\ref{f1}`, `\ref{f2}`): `LinkType`,
    `polyominoCells`, `polyominoChainGraph`, `linearLinks`, `zigzagLinks`.
  * Section 2 (`L327–328`, Figure `\ref{f5}`, Table `\ref{table1}`, `L659–795`, Figure `\ref{f3}`,
    `L859`): `segmentsOfLinks`, `linksOfSegments`, `pc1Links`, `pc2Links`, `unitPeriodicLinks`,
    and all 31 Table 1 evaluations.

## Formalization Notes

None.
-/

public section

open Combinatorics.Grid SimpleGraph

namespace Papers.arxiv_2405_12389

/-! ### Link Types, Directions, and Cell Configurations -/

/-- Binary link choice at step $k \ge 3$ in a polyomino chain: `.one` extends collinearly in the
current segment direction, while `.two` makes a perpendicular kink turn. -/
inductive LinkType : Type where
  | one : LinkType
  | two : LinkType
  deriving DecidableEq, Repr

instance : Fintype LinkType where
  elems := {.one, .two}
  complete := by rintro (_ | _) <;> simp

instance : MeasurableSpace LinkType := ⊤

instance : MeasurableSingletonClass LinkType := ⟨fun _ ↦ trivial⟩

/-- Numeric code $1$ or $2$ for `LinkType`. -/
def LinkType.toNat : LinkType → ℕ
  | .one => 1
  | .two => 2

@[simp] theorem LinkType.toNat_one : LinkType.one.toNat = 1 := by unfold toNat; rfl
@[simp] theorem LinkType.toNat_two : LinkType.two.toNat = 2 := by unfold toNat; rfl

theorem LinkType.toNat_pos (L : LinkType) : 1 ≤ L.toNat := by cases L <;> decide
theorem LinkType.toNat_le_two (L : LinkType) : L.toNat ≤ 2 := by cases L <;> decide

/-- Monotone staircase step directions (`east` = $(+1, 0)$, `south` = $(0, -1)$) matching
Figures `\ref{f0}`, `\ref{f2}`, `\ref{f5}`, and `\ref{f3}`. -/
inductive ChainDir : Type where
  | east : ChainDir
  | south : ChainDir
  deriving DecidableEq, Repr

/-- Unit grid vector corresponding to a staircase direction. -/
def ChainDir.step : ChainDir → ℤ × ℤ
  | .east => (1, 0)
  | .south => (0, -1)

@[simp] theorem ChainDir.step_east : ChainDir.east.step = (1, 0) := by unfold step; rfl
@[simp] theorem ChainDir.step_south : ChainDir.south.step = (0, -1) := by unfold step; rfl

/-- Perpendicular $90^\circ$ alternation between `.east` and `.south`. -/
def ChainDir.turn : ChainDir → ChainDir
  | .east => .south
  | .south => .east

@[simp] theorem ChainDir.turn_east : ChainDir.east.turn = .south := by unfold turn; rfl
@[simp] theorem ChainDir.turn_south : ChainDir.south.turn = .east := by unfold turn; rfl
@[simp] theorem ChainDir.turn_turn (d : ChainDir) : d.turn.turn = d := by
  cases d <;> simp

/-- Direction update induced by `LinkType`. -/
def LinkType.applyDir : LinkType → ChainDir → ChainDir
  | .one, d => d
  | .two, d => d.turn

@[simp] theorem LinkType.applyDir_one (d : ChainDir) : LinkType.one.applyDir d = d := by
  unfold applyDir; rfl
@[simp] theorem LinkType.applyDir_two (d : ChainDir) : LinkType.two.applyDir d = d.turn := by
  unfold applyDir; rfl

private def stepState (st : (ℤ × ℤ) × ChainDir) (L : LinkType) : (ℤ × ℤ) × ChainDir :=
  let d' := L.applyDir st.2
  ((st.1.1 + d'.step.1, st.1.2 + d'.step.2), d')

private def stepStateList (acc : List ((ℤ × ℤ) × ChainDir)) (L : LinkType) :
    List ((ℤ × ℤ) × ChainDir) :=
  let cur := acc.headD ((1, 0), .east)
  stepState cur L :: acc

/-- Last square position and direction after processing `links` starting from `((1, 0), .east)`. -/
def chainLastState (links : List LinkType) : (ℤ × ℤ) × ChainDir :=
  links.foldl stepState ((1, 0), .east)

theorem chainLastState_nil : chainLastState [] = ((1, 0), .east) := by
  unfold chainLastState; rfl

theorem chainLastState_append_singleton (links : List LinkType) (L : LinkType) :
    chainLastState (links ++ [L]) =
      let st := chainLastState links
      let d' := L.applyDir st.2
      ((st.1.1 + d'.step.1, st.1.2 + d'.step.2), d') := by
  simp [chainLastState, List.foldl_append, stepState]

/-- Ordered list of unit square coordinates $(x, y) \in \mathbb{Z} \times \mathbb{Z}$ forming the
polyomino chain $PC(L_3, \dots, L_n)$, starting from $(0, 0)$ and $(1, 0)$. -/
def polyominoCells (links : List LinkType) : List (ℤ × ℤ) :=
  ((links.foldl stepStateList [((1, 0), .east), ((0, 0), .east)]).reverse).map Prod.fst

private lemma foldl_stepStateList_head (links : List LinkType)
    (acc : List ((ℤ × ℤ) × ChainDir)) (hacc : acc ≠ []) :
    (links.foldl stepStateList acc).headD ((1, 0), .east) =
      links.foldl stepState (acc.head hacc) := by
  induction links generalizing acc with
  | nil =>
    cases acc with
    | nil => exact absurd rfl hacc
    | cons x xs => rfl
  | cons L ls ih =>
    simp only [List.foldl_cons]
    have hne : stepStateList acc L ≠ [] := by simp [stepStateList]
    have hhead : (stepStateList acc L).head hne = stepState (acc.head hacc) L := by
      cases acc with
      | nil => exact absurd rfl hacc
      | cons x xs => rfl
    rw [ih _ hne, hhead]

@[simp] theorem polyominoCells_nil : polyominoCells [] = [(0, 0), (1, 0)] := by
  unfold polyominoCells; rfl

theorem polyominoCells_append_singleton (links : List LinkType) (L : LinkType) :
    polyominoCells (links ++ [L]) =
      polyominoCells links ++ [(chainLastState (links ++ [L])).1] := by
  simp only [polyominoCells, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hhd := foldl_stepStateList_head links [((1, 0), .east), ((0, 0), .east)] (by simp)
  have hhd' :
      (links.foldl stepStateList [((1, 0), .east), ((0, 0), .east)]).headD ((1, 0), .east) =
        chainLastState links := by
    simpa [chainLastState] using hhd
  simp only [stepStateList, hhd', List.reverse_cons, List.map_append, List.map_cons,
    List.map_nil]
  rw [chainLastState_append_singleton]
  rfl

@[simp] theorem polyominoCells_length (links : List LinkType) :
    (polyominoCells links).length = links.length + 2 := by
  induction links using List.reverseRecOn with
  | nil => simp
  | append_singleton ls L ih =>
    rw [polyominoCells_append_singleton, List.length_append, List.length_singleton,
      List.length_append, List.length_singleton, ih]

/-- Finite set of lattice cells of the polyomino chain $PC(L_3, \dots, L_n)$. -/
def polyominoCellFinset (links : List LinkType) : Finset (ℤ × ℤ) :=
  (polyominoCells links).toFinset

theorem polyominoCellFinset_def (links : List LinkType) :
    polyominoCellFinset links = (polyominoCells links).toFinset := by
  unfold polyominoCellFinset; rfl

@[simp] theorem mem_polyominoCellFinset {links : List LinkType} {c : ℤ × ℤ} :
    c ∈ polyominoCellFinset links ↔ c ∈ polyominoCells links := by
  rw [polyominoCellFinset_def, List.mem_toFinset]

private lemma polyominoCells_last (links : List LinkType) :
    (polyominoCells links)[(polyominoCells links).length - 1]'(by
      rw [polyominoCells_length]; omega) = (chainLastState links).1 := by
  induction links using List.reverseRecOn with
  | nil => simp [chainLastState_nil]
  | append_singleton ls L _ =>
    simp only [polyominoCells_append_singleton, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]

private lemma polyominoCells_zero (links : List LinkType) :
    (polyominoCells links)[0]'(by rw [polyominoCells_length]; omega) = (0, 0) := by
  induction links using List.reverseRecOn with
  | nil => simp
  | append_singleton ls L ih =>
    simp only [polyominoCells_append_singleton]
    rw [List.getElem_append_left]
    exact ih

private lemma polyominoCells_diag (links : List LinkType) :
    ∀ (i : ℕ) (hi : i < (polyominoCells links).length),
      (polyominoCells links)[i].1 - (polyominoCells links)[i].2 = (i : ℤ) := by
  induction links using List.reverseRecOn with
  | nil =>
    intro i hi
    simp only [polyominoCells_nil, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  | append_singleton ls L ih =>
    intro i hi
    have hlen : (polyominoCells ls).length = ls.length + 2 := polyominoCells_length ls
    have hlt_or : i < (polyominoCells ls).length ∨ i = (polyominoCells ls).length := by
      rw [polyominoCells_length, List.length_append, List.length_singleton] at hi
      omega
    rcases hlt_or with hlt | heq
    · simp only [polyominoCells_append_singleton, List.getElem_append_left hlt]
      exact ih i hlt
    · subst heq
      simp only [polyominoCells_append_singleton, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_singleton]
      have hlast := polyominoCells_last ls
      have hprev := ih ((polyominoCells ls).length - 1) (by omega)
      rw [hlast] at hprev
      rw [chainLastState_append_singleton]
      rcases hdir : L.applyDir (chainLastState ls).2 with _ | _ <;> simp [hdir] <;> omega

private lemma polyominoCells_step_adj (links : List LinkType) :
    ∀ (i : ℕ) (hi : i + 1 < (polyominoCells links).length),
      let a := (polyominoCells links)[i]
      let b := (polyominoCells links)[i + 1]
      (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 = a.2 - 1) := by
  induction links using List.reverseRecOn with
  | nil =>
    intro i hi
    simp only [polyominoCells_nil, List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    left; simp
  | append_singleton ls L ih =>
    intro i hi
    have hlen : (polyominoCells ls).length = ls.length + 2 := polyominoCells_length ls
    have hlt_or : i + 1 < (polyominoCells ls).length ∨ i + 1 = (polyominoCells ls).length := by
      rw [polyominoCells_length, List.length_append, List.length_singleton] at hi
      omega
    rcases hlt_or with hlt | heq
    · have hlt' : i < (polyominoCells ls).length := by omega
      simp only [polyominoCells_append_singleton, List.getElem_append_left hlt',
        List.getElem_append_left hlt]
      exact ih i hlt
    · have hlt' : i < (polyominoCells ls).length := by omega
      have hi_eq : i = (polyominoCells ls).length - 1 := by omega
      simp only [polyominoCells_append_singleton, List.getElem_append_left hlt',
        List.getElem_append_right (by omega : (polyominoCells ls).length ≤ i + 1)]
      have hsub : i + 1 - (polyominoCells ls).length = 0 := by omega
      simp only [hsub, List.getElem_singleton]
      have hlast : (polyominoCells ls)[i] = (chainLastState ls).1 := by
        subst hi_eq
        exact polyominoCells_last ls
      rw [hlast, chainLastState_append_singleton]
      rcases hdir : L.applyDir (chainLastState ls).2 with _ | _
      · left; simp [hdir]
      · right; simp [hdir]; omega

private lemma polyominoCells_mono (links : List LinkType) :
    ∀ {i j : ℕ} (_ : i ≤ j) (hj : j < (polyominoCells links).length),
      (polyominoCells links)[i].1 ≤ (polyominoCells links)[j].1 ∧
        (polyominoCells links)[j].2 ≤ (polyominoCells links)[i].2 := by
  intro i j hij hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := polyominoCells_step_adj links (i + k) (by omega)
    dsimp only at h2
    have hidx : (polyominoCells links)[i + (k + 1)] = (polyominoCells links)[i + k + 1] := by
      congr 1
    rw [hidx]
    rcases h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega

theorem polyominoCells_nodup (links : List LinkType) : (polyominoCells links).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  have h1 := polyominoCells_diag links i.1 i.2
  have h2 := polyominoCells_diag links j.1 j.2
  have hx : (polyominoCells links)[i.1].1 = (polyominoCells links)[j.1].1 := congrArg Prod.fst heq
  have hy : (polyominoCells links)[i.1].2 = (polyominoCells links)[j.1].2 := congrArg Prod.snd heq
  exact Fin.ext (by omega)

@[simp] theorem card_polyominoCellFinset (links : List LinkType) :
    (polyominoCellFinset links).card = links.length + 2 := by
  rw [polyominoCellFinset_def, List.toFinset_card_of_nodup (polyominoCells_nodup links),
    polyominoCells_length]

private lemma zero_mem_polyominoCells (links : List LinkType) :
    (0, 0) ∈ polyominoCells links := by
  rw [← polyominoCells_zero links]
  exact List.getElem_mem _

/-- Every polyomino chain cell set is a genuine lattice polyomino in `Combinatorics.Grid`. -/
theorem isPolyomino_polyominoCellFinset (links : List LinkType) :
    IsPolyomino (polyominoCellFinset links) := by
  have h0mem : (0, 0) ∈ polyominoCellFinset links :=
    mem_polyominoCellFinset.mpr (zero_mem_polyominoCells links)
  refine ⟨⟨(0, 0), h0mem⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(0, 0), h0mem⟩, fun u ↦ ?_⟩
  obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp (mem_polyominoCellFinset.mp u.2)
  have hreach : ∀ k (hk : k < (polyominoCells links).length),
      (polyominoGraph (polyominoCellFinset links)).Reachable
        ⟨(0, 0), h0mem⟩
        ⟨(polyominoCells links)[k], mem_polyominoCellFinset.mpr (List.getElem_mem hk)⟩ := by
    intro k hk
    induction k with
    | zero =>
      have hsub : (⟨(polyominoCells links)[0],
          mem_polyominoCellFinset.mpr (List.getElem_mem hk)⟩ : polyominoCellFinset links) =
          ⟨(0, 0), h0mem⟩ := Subtype.ext (polyominoCells_zero links)
      rw [hsub]
    | succ k ih =>
      have hadj_step := polyominoCells_step_adj links k hk
      dsimp only at hadj_step
      have hadj : (polyominoGraph (polyominoCellFinset links)).Adj
          ⟨(polyominoCells links)[k], mem_polyominoCellFinset.mpr (List.getElem_mem (by omega))⟩
          ⟨(polyominoCells links)[k + 1], mem_polyominoCellFinset.mpr (List.getElem_mem hk)⟩ := by
        rw [polyominoGraph_adj, gridGraphZ2_adj]
        rcases hadj_step with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> dsimp only <;> omega
      exact (ih (by omega)).trans hadj.reachable
  have hueq : u = ⟨(polyominoCells links)[i],
      mem_polyominoCellFinset.mpr (List.getElem_mem hi)⟩ := Subtype.ext hiu.symm
  rw [hueq]
  exact hreach i hi

/-- Every polyomino chain with `links` of length $n - 2$ is an $n$-omino in `Combinatorics.Grid`. -/
theorem isNOmino_polyominoCellFinset (links : List LinkType) :
    IsNOmino (links.length + 2) (polyominoCellFinset links) :=
  ⟨isPolyomino_polyominoCellFinset links, card_polyominoCellFinset links⟩

/-! ### Corner-Vertex Graph and Zagreb Connection Indices -/

/-- The four integer corners of unit square `[c.1, c.1 + 1] × [c.2, c.2 + 1]`. -/
def cellCorners (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}

@[simp] theorem mem_cellCorners {c v : ℤ × ℤ} :
    v ∈ cellCorners c ↔
      (v.1 = c.1 ∨ v.1 = c.1 + 1) ∧ (v.2 = c.2 ∨ v.2 = c.2 + 1) := by
  unfold cellCorners
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

/-- Finite set of corner vertices of the polyomino chain $PC(L_3, \dots, L_n)$. -/
def polyominoVertexFinset (links : List LinkType) : Finset (ℤ × ℤ) :=
  (polyominoCellFinset links).biUnion cellCorners

theorem polyominoVertexFinset_def (links : List LinkType) :
    polyominoVertexFinset links = (polyominoCellFinset links).biUnion cellCorners := by
  unfold polyominoVertexFinset; rfl

@[simp] theorem mem_polyominoVertexFinset {links : List LinkType} {v : ℤ × ℤ} :
    v ∈ polyominoVertexFinset links ↔ ∃ c ∈ polyominoCellFinset links, v ∈ cellCorners c := by
  simp [polyominoVertexFinset_def]

/-- The polyomino chain graph $PC_n = PC(L_3, \dots, L_n)$ on the corner vertices of its unit
squares, where two corners are adjacent iff they share a unit square side. -/
def polyominoChainGraph (links : List LinkType) : SimpleGraph (polyominoVertexFinset links) where
  Adj u v :=
    gridGraphZ2.Adj u.1 v.1 ∧
      ∃ c ∈ polyominoCellFinset links, u.1 ∈ cellCorners c ∧ v.1 ∈ cellCorners c
  symm := ⟨fun _ _ ⟨hadj, c, hc, hu, hv⟩ ↦ ⟨hadj.symm, c, hc, hv, hu⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ gridGraphZ2.loopless.irrefl u.1 hadj⟩

@[simp] theorem polyominoChainGraph_adj {links : List LinkType}
    {u v : polyominoVertexFinset links} :
    (polyominoChainGraph links).Adj u v ↔
      gridGraphZ2.Adj u.1 v.1 ∧
        ∃ c ∈ polyominoCellFinset links, u.1 ∈ cellCorners c ∧ v.1 ∈ cellCorners c :=
  Iff.rfl

instance instDecidableRelPolyominoChainGraphAdj (links : List LinkType) :
    DecidableRel (polyominoChainGraph links).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (gridGraphZ2.Adj u.1 v.1 ∧
    ∃ c ∈ polyominoCellFinset links, u.1 ∈ cellCorners c ∧ v.1 ∈ cellCorners c))

private lemma polyominoCells_exists_between_fst (links : List LinkType) (i₁ d : ℕ)
    (hi₁ : i₁ < (polyominoCells links).length)
    (hi₂ : i₁ + d < (polyominoCells links).length) {x : ℤ}
    (hx₁ : (polyominoCells links)[i₁].1 ≤ x)
    (hx₂ : x ≤ (polyominoCells links)[i₁ + d].1) :
    ∃ k, ∃ hk : k < (polyominoCells links).length,
      i₁ ≤ k ∧ k ≤ i₁ + d ∧ (polyominoCells links)[k].1 = x := by
  induction d generalizing x with
  | zero =>
    simp only [Nat.add_zero] at hx₂
    exact ⟨i₁, hi₁, le_rfl, by omega, by omega⟩
  | succ d ih =>
    have hstep := polyominoCells_step_adj links (i₁ + d) (by omega)
    dsimp only at hstep
    by_cases hx_last : (polyominoCells links)[i₁ + d + 1].1 = x
    · exact ⟨i₁ + d + 1, by simpa [Nat.add_assoc] using hi₂,
        Nat.le_trans (Nat.le_add_right i₁ d) (Nat.le_succ (i₁ + d)), by omega, hx_last⟩
    · have hne : (polyominoCells links)[i₁ + (d + 1)].1 ≠ x := by
        simpa [Nat.add_assoc] using hx_last
      have hle_prev : x ≤ (polyominoCells links)[i₁ + d].1 := by
        rcases hstep with ⟨hx, _⟩ | ⟨hx, _⟩
        · have : (polyominoCells links)[i₁ + (d + 1)].1 =
              (polyominoCells links)[i₁ + d].1 + 1 := by simpa [Nat.add_assoc] using hx
          omega
        · have : (polyominoCells links)[i₁ + (d + 1)].1 =
              (polyominoCells links)[i₁ + d].1 := by simpa [Nat.add_assoc] using hx
          omega
      obtain ⟨k, hk, hk1, hk2, hkx⟩ := ih (by omega) hx₁ hle_prev
      exact ⟨k, hk, hk1, hk2.trans (Nat.le_succ _), hkx⟩

private lemma polyominoCells_exists_between_snd (links : List LinkType) (i₁ d : ℕ)
    (hi₁ : i₁ < (polyominoCells links).length)
    (hi₂ : i₁ + d < (polyominoCells links).length) {y : ℤ}
    (hy₁ : y ≤ (polyominoCells links)[i₁].2)
    (hy₂ : (polyominoCells links)[i₁ + d].2 ≤ y) :
    ∃ k, ∃ hk : k < (polyominoCells links).length,
      i₁ ≤ k ∧ k ≤ i₁ + d ∧ (polyominoCells links)[k].2 = y := by
  induction d generalizing y with
  | zero =>
    simp only [Nat.add_zero] at hy₂
    exact ⟨i₁, hi₁, le_rfl, by omega, by omega⟩
  | succ d ih =>
    have hstep := polyominoCells_step_adj links (i₁ + d) (by omega)
    dsimp only at hstep
    by_cases hy_last : (polyominoCells links)[i₁ + d + 1].2 = y
    · exact ⟨i₁ + d + 1, by simpa [Nat.add_assoc] using hi₂,
        Nat.le_trans (Nat.le_add_right i₁ d) (Nat.le_succ (i₁ + d)), by omega, hy_last⟩
    · have hne : (polyominoCells links)[i₁ + (d + 1)].2 ≠ y := by
        simpa [Nat.add_assoc] using hy_last
      have hge_prev : (polyominoCells links)[i₁ + d].2 ≤ y := by
        rcases hstep with ⟨_, hy⟩ | ⟨_, hy⟩
        · have : (polyominoCells links)[i₁ + (d + 1)].2 =
              (polyominoCells links)[i₁ + d].2 := by simpa [Nat.add_assoc] using hy
          omega
        · have : (polyominoCells links)[i₁ + (d + 1)].2 =
              (polyominoCells links)[i₁ + d].2 - 1 := by simpa [Nat.add_assoc] using hy
          omega
      obtain ⟨k, hk, hk1, hk2, hky⟩ := ih (by omega) hy₁ hge_prev
      exact ⟨k, hk, hk1, hk2.trans (Nat.le_succ _), hky⟩

/-- `polyominoChainGraph links` equals the induced subgraph of `gridGraphZ2` on the corner vertex
set `polyominoVertexFinset links`. -/
theorem polyominoChainGraph_eq_induce (links : List LinkType) :
    polyominoChainGraph links = gridGraphZ2.induce (polyominoVertexFinset links : Set (ℤ × ℤ)) := by
  ext u v
  simp only [polyominoChainGraph_adj, SimpleGraph.induce_adj, and_iff_left_iff_imp]
  intro hadj
  obtain ⟨c₁, hc₁, hu₁⟩ := mem_polyominoVertexFinset.mp u.2
  obtain ⟨c₂, hc₂, hv₂⟩ := mem_polyominoVertexFinset.mp v.2
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp (mem_polyominoCellFinset.mp hc₁)
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp (mem_polyominoCellFinset.mp hc₂)
  rw [mem_cellCorners] at hu₁ hv₂
  rw [gridGraphZ2_adj_iff] at hadj
  have hhoriz : ∀ (a b : ℤ) (j₁ j₂ : ℕ) (hj₁ : j₁ < (polyominoCells links).length)
      (hj₂ : j₂ < (polyominoCells links).length),
      ((polyominoCells links)[j₁].1 = a - 1 ∨ (polyominoCells links)[j₁].1 = a) →
      ((polyominoCells links)[j₁].2 = b - 1 ∨ (polyominoCells links)[j₁].2 = b) →
      ((polyominoCells links)[j₂].1 = a ∨ (polyominoCells links)[j₂].1 = a + 1) →
      ((polyominoCells links)[j₂].2 = b - 1 ∨ (polyominoCells links)[j₂].2 = b) →
      ∃ c ∈ polyominoCellFinset links, (a, b) ∈ cellCorners c ∧ (a + 1, b) ∈ cellCorners c := by
    intro a b j₁ j₂ hj₁ hj₂ hx₁ hy₁ hx₂ hy₂
    by_cases h1 : (polyominoCells links)[j₁].1 = a
    · exact ⟨_, mem_polyominoCellFinset.mpr (List.getElem_mem hj₁),
        by simp only [mem_cellCorners]; omega, by simp only [mem_cellCorners]; omega⟩
    · by_cases h2 : (polyominoCells links)[j₂].1 = a
      · exact ⟨_, mem_polyominoCellFinset.mpr (List.getElem_mem hj₂),
          by simp only [mem_cellCorners]; omega, by simp only [mem_cellCorners]; omega⟩
      · have hjle : j₁ ≤ j₂ := by
          by_contra hlt
          have hm := (polyominoCells_mono links (Nat.le_of_not_ge hlt) hj₁).1
          omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjle
        obtain ⟨k, hk, hjk₁, hjk₂, hkx⟩ := polyominoCells_exists_between_fst links j₁ d hj₁ hj₂
          (x := a) (by omega) (by omega)
        have hmy₁ := (polyominoCells_mono links hjk₁ hk).2
        have hmy₂ := (polyominoCells_mono links hjk₂ hj₂).2
        exact ⟨_, mem_polyominoCellFinset.mpr (List.getElem_mem hk),
          by simp only [mem_cellCorners]; omega, by simp only [mem_cellCorners]; omega⟩
  have hvert : ∀ (a b : ℤ) (j₁ j₂ : ℕ) (hj₁ : j₁ < (polyominoCells links).length)
      (hj₂ : j₂ < (polyominoCells links).length),
      ((polyominoCells links)[j₁].1 = a - 1 ∨ (polyominoCells links)[j₁].1 = a) →
      ((polyominoCells links)[j₁].2 = b - 1 ∨ (polyominoCells links)[j₁].2 = b) →
      ((polyominoCells links)[j₂].1 = a - 1 ∨ (polyominoCells links)[j₂].1 = a) →
      ((polyominoCells links)[j₂].2 = b ∨ (polyominoCells links)[j₂].2 = b + 1) →
      ∃ c ∈ polyominoCellFinset links, (a, b) ∈ cellCorners c ∧ (a, b + 1) ∈ cellCorners c := by
    intro a b j₁ j₂ hj₁ hj₂ hx₁ hy₁ hx₂ hy₂
    by_cases h1 : (polyominoCells links)[j₁].2 = b
    · exact ⟨_, mem_polyominoCellFinset.mpr (List.getElem_mem hj₁),
        by simp only [mem_cellCorners]; omega, by simp only [mem_cellCorners]; omega⟩
    · by_cases h2 : (polyominoCells links)[j₂].2 = b
      · exact ⟨_, mem_polyominoCellFinset.mpr (List.getElem_mem hj₂),
          by simp only [mem_cellCorners]; omega, by simp only [mem_cellCorners]; omega⟩
      · have hjle : j₂ ≤ j₁ := by
          by_contra hlt
          have hm := (polyominoCells_mono links (Nat.le_of_not_ge hlt) hj₂).2
          omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjle
        obtain ⟨k, hk, hjk₂, hjk₁, hky⟩ := polyominoCells_exists_between_snd links j₂ d hj₂ hj₁
          (y := b) (by omega) (by omega)
        have hmx₂ := (polyominoCells_mono links hjk₂ hk).1
        have hmx₁ := (polyominoCells_mono links hjk₁ hj₁).1
        exact ⟨_, mem_polyominoCellFinset.mpr (List.getElem_mem hk),
          by simp only [mem_cellCorners]; omega, by simp only [mem_cellCorners]; omega⟩
  rcases hadj with ⟨hxuv, hyuv⟩ | ⟨hyuv, hxuv⟩
  · rcases hyuv with hy1 | hy1
    · have huv : u.1 = (v.1.1, v.1.2 + 1) := Prod.ext hxuv hy1
      obtain ⟨c, hc, hv', hu'⟩ :=
        hvert v.1.1 v.1.2 i₂ i₁ hi₂ hi₁ (by omega) (by omega) (by omega) (by omega)
      exact ⟨c, hc, by simpa only [huv] using hu', hv'⟩
    · have hvu : v.1 = (u.1.1, u.1.2 + 1) := Prod.ext hxuv.symm (by omega)
      obtain ⟨c, hc, hu', hv'⟩ :=
        hvert u.1.1 u.1.2 i₁ i₂ hi₁ hi₂ (by omega) (by omega) (by omega) (by omega)
      exact ⟨c, hc, hu', by simpa only [hvu] using hv'⟩
  · rcases hxuv with hx1 | hx1
    · have huv : u.1 = (v.1.1 + 1, v.1.2) := Prod.ext hx1 hyuv
      obtain ⟨c, hc, hv', hu'⟩ :=
        hhoriz v.1.1 v.1.2 i₂ i₁ hi₂ hi₁ (by omega) (by omega) (by omega) (by omega)
      exact ⟨c, hc, by simpa only [huv] using hu', hv'⟩
    · have hvu : v.1 = (u.1.1 + 1, u.1.2) := Prod.ext (by omega) hyuv.symm
      obtain ⟨c, hc, hu', hv'⟩ :=
        hhoriz u.1.1 u.1.2 i₁ i₂ hi₁ hi₂ (by omega) (by omega) (by omega) (by omega)
      exact ⟨c, hc, hu', by simpa only [hvu] using hv'⟩

/-- First Zagreb connection index $ZC_1(PC_n)$ as a natural number. -/
noncomputable def zc1Chain (links : List LinkType) : ℕ :=
  (polyominoChainGraph links).firstZagrebConnectionIndexNat

theorem zc1Chain_def (links : List LinkType) :
    zc1Chain links = (polyominoChainGraph links).firstZagrebConnectionIndexNat := by
  unfold zc1Chain; rfl

/-- Second Zagreb connection index $ZC_2(PC_n)$ as a natural number. -/
noncomputable def zc2Chain (links : List LinkType) : ℕ :=
  (polyominoChainGraph links).secondZagrebConnectionIndexNat

theorem zc2Chain_def (links : List LinkType) :
    zc2Chain links = (polyominoChainGraph links).secondZagrebConnectionIndexNat := by
  unfold zc2Chain; rfl

/-- First Zagreb connection index $ZC_1(PC_n)$ in $\mathbb{R}$. -/
noncomputable def zc1ChainReal (links : List LinkType) : ℝ :=
  (polyominoChainGraph links).firstZagrebConnectionIndex

theorem zc1ChainReal_def (links : List LinkType) :
    zc1ChainReal links = (polyominoChainGraph links).firstZagrebConnectionIndex := by
  unfold zc1ChainReal; rfl

/-- Second Zagreb connection index $ZC_2(PC_n)$ in $\mathbb{R}$. -/
noncomputable def zc2ChainReal (links : List LinkType) : ℝ :=
  (polyominoChainGraph links).secondZagrebConnectionIndex

theorem zc2ChainReal_def (links : List LinkType) :
    zc2ChainReal links = (polyominoChainGraph links).secondZagrebConnectionIndex := by
  unfold zc2ChainReal; rfl

@[simp] theorem natCast_zc1Chain (links : List LinkType) :
    (zc1Chain links : ℝ) = zc1ChainReal links := by
  rw [zc1Chain_def, zc1ChainReal_def]
  exact (polyominoChainGraph links).natCast_firstZagrebConnectionIndexNat

@[simp] theorem natCast_zc2Chain (links : List LinkType) :
    (zc2Chain links : ℝ) = zc2ChainReal links := by
  rw [zc2Chain_def, zc2ChainReal_def]
  exact (polyominoChainGraph links).natCast_secondZagrebConnectionIndexNat

/-! ### Segment Decomposition and Special Chain Families -/

/-- Segment lengths $(l_1, l_2, \dots, l_m)$ of a polyomino chain `PC(links)`. -/
def segmentsOfLinks (links : List LinkType) : List ℕ :=
  let rec go (cur : ℕ) (acc : List ℕ) : List LinkType → List ℕ
    | [] => (cur :: acc).reverse
    | .one :: ls => go (cur + 1) acc ls
    | .two :: ls => go 2 (cur :: acc) ls
  go 2 [] links

private lemma segmentsOfLinks_go_ne_nil (cur : ℕ) (acc : List ℕ) (ls : List LinkType) :
    segmentsOfLinks.go cur acc ls ≠ [] := by
  induction ls generalizing cur acc with
  | nil => simp [segmentsOfLinks.go]
  | cons L ls ih =>
    cases L <;> simp only [segmentsOfLinks.go] <;> exact ih _ _

theorem segmentsOfLinks_ne_nil (links : List LinkType) : segmentsOfLinks links ≠ [] :=
  segmentsOfLinks_go_ne_nil 2 [] links

@[simp] theorem segmentsOfLinks_nil : segmentsOfLinks [] = [2] := by
  simp [segmentsOfLinks, segmentsOfLinks.go]

private lemma segmentsOfLinks_go_append_singleton (cur : ℕ) (acc : List ℕ)
    (ls : List LinkType) (L : LinkType) :
    segmentsOfLinks.go cur acc (ls ++ [L]) =
      match L with
      | .one =>
        (segmentsOfLinks.go cur acc ls).dropLast ++
          [(segmentsOfLinks.go cur acc ls).getLast (segmentsOfLinks_go_ne_nil cur acc ls) + 1]
      | .two =>
        segmentsOfLinks.go cur acc ls ++ [2] := by
  induction ls generalizing cur acc with
  | nil =>
    cases L <;> simp [segmentsOfLinks.go]
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append, segmentsOfLinks.go] <;> exact ih _ _

theorem segmentsOfLinks_append_one (links : List LinkType) :
    segmentsOfLinks (links ++ [.one]) =
      (segmentsOfLinks links).dropLast ++
        [(segmentsOfLinks links).getLast (segmentsOfLinks_ne_nil links) + 1] :=
  segmentsOfLinks_go_append_singleton 2 [] links .one

theorem segmentsOfLinks_append_two (links : List LinkType) :
    segmentsOfLinks (links ++ [.two]) = segmentsOfLinks links ++ [2] :=
  segmentsOfLinks_go_append_singleton 2 [] links .two

private lemma segmentsOfLinks_go_ge_two (cur : ℕ) (hcur : 2 ≤ cur) (acc : List ℕ)
    (hacc : ∀ x ∈ acc, 2 ≤ x) (ls : List LinkType) :
    ∀ x ∈ segmentsOfLinks.go cur acc ls, 2 ≤ x := by
  induction ls generalizing cur acc with
  | nil =>
    intro x hx
    simp only [segmentsOfLinks.go, List.mem_reverse, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hcur
    · exact hacc x hx
  | cons L ls ih =>
    cases L with
    | one =>
      exact ih (cur + 1) (by omega) acc hacc
    | two =>
      exact ih 2 le_rfl (cur :: acc) (fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hcur
        · exact hacc x hx)

theorem two_le_of_mem_segmentsOfLinks {links : List LinkType} {l : ℕ}
    (hl : l ∈ segmentsOfLinks links) : 2 ≤ l :=
  segmentsOfLinks_go_ge_two 2 le_rfl [] (by simp) links l hl

private lemma segmentsOfLinks_go_props (cur : ℕ) (acc : List ℕ) (ls : List LinkType) :
    (segmentsOfLinks.go cur acc ls).length = acc.length + ls.count .two + 1 ∧
      (segmentsOfLinks.go cur acc ls).sum =
        cur + acc.sum + 2 * ls.count .two + ls.count .one := by
  induction ls generalizing cur acc with
  | nil =>
    simp [segmentsOfLinks.go, Nat.add_comm]
  | cons L ls ih =>
    cases L with
    | one =>
      have ⟨hl, hs⟩ := ih (cur + 1) acc
      simp [segmentsOfLinks.go] at hl hs ⊢
      omega
    | two =>
      have ⟨hl, hs⟩ := ih 2 (cur :: acc)
      simp [segmentsOfLinks.go] at hl hs ⊢
      omega

private lemma list_count_one_add_two (links : List LinkType) :
    links.count .one + links.count .two = links.length := by
  induction links with
  | nil => rfl
  | cons L ls ih =>
    cases L
    · rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.length_cons]; omega
    · rw [List.count_cons_of_ne (by decide), List.count_cons_self, List.length_cons]; omega

theorem length_segmentsOfLinks (links : List LinkType) :
    (segmentsOfLinks links).length = links.count .two + 1 := by
  unfold segmentsOfLinks
  have h := (segmentsOfLinks_go_props 2 [] links).1
  simpa using h

theorem sum_segmentsOfLinks (links : List LinkType) :
    (segmentsOfLinks links).sum =
      links.length + 2 + (segmentsOfLinks links).length - 1 := by
  unfold segmentsOfLinks
  have ⟨hl, hs⟩ := segmentsOfLinks_go_props 2 [] links
  have hcnt := list_count_one_add_two links
  simp only [List.length_nil, List.sum_nil] at hl hs
  omega

/-- Reconstructs the link list from a list of segment lengths `(l₁, ..., lₘ)` (with `lᵢ ≥ 2`). -/
def linksOfSegments : List ℕ → List LinkType
  | [] => []
  | [l] => List.replicate (l - 2) .one
  | l :: ls => List.replicate (l - 2) .one ++ [.two] ++ linksOfSegments ls

@[simp] theorem linksOfSegments_nil : linksOfSegments [] = [] := by
  unfold linksOfSegments; rfl

theorem linksOfSegments_singleton (l : ℕ) :
    linksOfSegments [l] = List.replicate (l - 2) .one := by
  unfold linksOfSegments; rfl

theorem linksOfSegments_cons_cons (l₁ l₂ : ℕ) (ls : List ℕ) :
    linksOfSegments (l₁ :: l₂ :: ls) =
      List.replicate (l₁ - 2) .one ++ [.two] ++ linksOfSegments (l₂ :: ls) := by
  cases ls <;> rfl

private lemma segmentsOfLinks_go_append_ones (cur : ℕ) (acc : List ℕ) (k : ℕ)
    (ls : List LinkType) :
    segmentsOfLinks.go cur acc (List.replicate k .one ++ ls) =
      segmentsOfLinks.go (cur + k) acc ls := by
  induction k generalizing cur with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, segmentsOfLinks.go, ih]
    congr 1; omega

private lemma segmentsOfLinks_go_acc (cur : ℕ) (acc : List ℕ) (ls : List LinkType) :
    segmentsOfLinks.go cur acc ls = acc.reverse ++ segmentsOfLinks.go cur [] ls := by
  induction ls generalizing cur acc with
  | nil => simp [segmentsOfLinks.go]
  | cons L ls ih =>
    cases L with
    | one =>
      simp only [segmentsOfLinks.go]
      exact ih (cur + 1) acc
    | two =>
      simp only [segmentsOfLinks.go]
      rw [ih 2 (cur :: acc), ih 2 [cur]]
      simp

theorem segmentsOfLinks_linksOfSegments {segs : List ℕ} (hne : segs ≠ [])
    (hge : ∀ l ∈ segs, 2 ≤ l) :
    segmentsOfLinks (linksOfSegments segs) = segs := by
  induction segs with
  | nil => exact absurd rfl hne
  | cons l ls ih =>
    cases ls with
    | nil =>
      have hl : 2 ≤ l := hge l (List.mem_cons_self)
      simp only [linksOfSegments, segmentsOfLinks]
      rw [show List.replicate (l - 2) LinkType.one =
          List.replicate (l - 2) LinkType.one ++ [] from (List.append_nil _).symm,
        segmentsOfLinks_go_append_ones, segmentsOfLinks.go]
      simp [show 2 + (l - 2) = l by omega]
    | cons l' ls' =>
      have hl : 2 ≤ l := hge l (List.mem_cons_self)
      have hsub := ih (by simp) (fun x hx ↦ hge x (List.mem_cons_of_mem _ hx))
      simp only [linksOfSegments, segmentsOfLinks, List.append_assoc] at hsub ⊢
      rw [segmentsOfLinks_go_append_ones, List.cons_append, segmentsOfLinks.go,
        segmentsOfLinks_go_acc, List.reverse_singleton, List.singleton_append]
      rw [show 2 + (l - 2) = l by omega]
      exact congrArg (l :: ·) hsub

/-- Linear polyomino chain $Li_n$ ($n \ge 2$ squares, $1$ segment). -/
def linearLinks (n : ℕ) : List LinkType := List.replicate (n - 2) .one

theorem linearLinks_def (n : ℕ) : linearLinks n = List.replicate (n - 2) .one := by
  unfold linearLinks; rfl

/-- Zigzag polyomino chain $Z_n$ ($n \ge 2$ squares, all segments of length $2$). -/
def zigzagLinks (n : ℕ) : List LinkType := List.replicate (n - 2) .two

theorem zigzagLinks_def (n : ℕ) : zigzagLinks n = List.replicate (n - 2) .two := by
  unfold zigzagLinks; rfl

/-- Special chain $PC_n^1$ with $2$ segments $l_1 = 2$ and $l_2 = n - 1$ ($n \ge 3$). -/
def pc1Links (n : ℕ) : List LinkType := .two :: List.replicate (n - 3) .one

theorem pc1Links_def (n : ℕ) : pc1Links n = .two :: List.replicate (n - 3) .one := by
  unfold pc1Links; rfl

/-- Special chain $PC_n^2$ from interior segment lengths `inner` ($l_1 = l_m = 2$). -/
def pc2Links (inner : List ℕ) : List LinkType := linksOfSegments ([2] ++ inner ++ [2])

theorem pc2Links_def (inner : List ℕ) :
    pc2Links inner = linksOfSegments ([2] ++ inner ++ [2]) := by
  unfold pc2Links; rfl

/-- Periodic chain $PC_{n, k}$ with $n \ge 1$ units of $k$ squares each (`k = 1` gives $Li_n$,
`k = 2` gives $Z_{2n}$, and `k ≥ 3` gives segments $(k-1, 2, k, 2, \dots, k, 2)$). -/
def unitPeriodicLinks (n k : ℕ) : List LinkType :=
  if k ≤ 1 then linearLinks n
  else if k = 2 then zigzagLinks (2 * n)
  else linksOfSegments ([k - 1, 2] ++ (List.replicate (n - 1) [k, 2]).flatten)

theorem unitPeriodicLinks_def (n k : ℕ) :
    unitPeriodicLinks n k =
      if k ≤ 1 then linearLinks n
      else if k = 2 then zigzagLinks (2 * n)
      else linksOfSegments ([k - 1, 2] ++ (List.replicate (n - 1) [k, 2]).flatten) := by
  unfold unitPeriodicLinks; rfl

@[simp] theorem unitPeriodicLinks_one (n : ℕ) : unitPeriodicLinks n 1 = linearLinks n := by
  simp [unitPeriodicLinks]

@[simp] theorem unitPeriodicLinks_two (n : ℕ) : unitPeriodicLinks n 2 = zigzagLinks (2 * n) := by
  simp [unitPeriodicLinks]

/-! ### Fast Computable Evaluation and Table 1 ($2 \le n \le 6$) -/

private def cellCornersList (c : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)]

private lemma mem_cellCornersList {c v : ℤ × ℤ} : v ∈ cellCornersList c ↔ v ∈ cellCorners c := by
  simp only [cellCornersList, List.mem_cons, List.not_mem_nil, or_false, mem_cellCorners,
    Prod.ext_iff]
  omega

private def inCellCornersBool (c v : ℤ × ℤ) : Bool :=
  (v.1 == c.1 || v.1 == c.1 + 1) && (v.2 == c.2 || v.2 == c.2 + 1)

private lemma inCellCornersBool_eq_true {c v : ℤ × ℤ} :
    inCellCornersBool c v = true ↔ v ∈ cellCorners c := by
  simp only [inCellCornersBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, mem_cellCorners]

private def polyominoVertexList (links : List LinkType) : List (ℤ × ℤ) :=
  ((polyominoCells links).flatMap cellCornersList).dedup

private def gridNeighborsList (v : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)]

private lemma mem_gridNeighborsList {v w : ℤ × ℤ} :
    w ∈ gridNeighborsList v ↔ w ∈ gridNeighbors v := by
  simp only [gridNeighborsList, List.mem_cons, List.not_mem_nil, or_false, mem_gridNeighbors_iff]

private lemma nodup_gridNeighborsList (v : ℤ × ℤ) : (gridNeighborsList v).Nodup := by
  unfold gridNeighborsList
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true, Prod.ext_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

private def chainNeighborsList (cells : List (ℤ × ℤ)) (v : ℤ × ℤ) : List (ℤ × ℤ) :=
  (gridNeighborsList v).filter fun w ↦
    cells.any fun c ↦ inCellCornersBool c v && inCellCornersBool c w

private def twoHopList (cells : List (ℤ × ℤ)) (v : ℤ × ℤ) : List (ℤ × ℤ) :=
  let n1 := chainNeighborsList cells v
  ((n1.flatMap (chainNeighborsList cells)).dedup).filter fun w ↦
    !(w == v) && !(n1.contains w)

private def twoHopCountList (cells : List (ℤ × ℤ)) (v : ℤ × ℤ) : ℕ :=
  (twoHopList cells v).length

/-- Fast pure-`List` evaluator for `zc1Chain links`. -/
def zc1ListCompute (links : List LinkType) : ℕ :=
  let cells := polyominoCells links
  ((polyominoVertexList links).map fun v ↦ twoHopCountList cells v ^ 2).sum

/-- Fast pure-`List` evaluator for `2 * zc2Chain links`. -/
def twoMulZc2ListCompute (links : List LinkType) : ℕ :=
  let cells := polyominoCells links
  ((polyominoVertexList links).map fun u ↦
    ((chainNeighborsList cells u).map fun v ↦
      twoHopCountList cells u * twoHopCountList cells v).sum).sum

/-- Direct unit-step neighbors of vertex `v` in `polyominoChainGraph` for cell set `cells`. -/
def chainNeighbors (cells : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (gridNeighbors v).filter fun w ↦ ∃ c ∈ cells, v ∈ cellCorners c ∧ w ∈ cellCorners c

theorem chainNeighbors_def (cells : Finset (ℤ × ℤ)) (v : ℤ × ℤ) :
    chainNeighbors cells v =
      (gridNeighbors v).filter fun w ↦ ∃ c ∈ cells, v ∈ cellCorners c ∧ w ∈ cellCorners c := by
  unfold chainNeighbors; rfl

/-- Distance-2 neighborhood count $\tau_v$ computed directly from `chainNeighbors`. -/
def twoHopCount (cells : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : ℕ :=
  (((chainNeighbors cells v).biUnion (chainNeighbors cells)) \
    insert v (chainNeighbors cells v)).card

theorem twoHopCount_def (cells : Finset (ℤ × ℤ)) (v : ℤ × ℤ) :
    twoHopCount cells v =
      (((chainNeighbors cells v).biUnion (chainNeighbors cells)) \
        insert v (chainNeighbors cells v)).card := by
  unfold twoHopCount; rfl

@[simp] theorem mem_chainNeighbors {cells : Finset (ℤ × ℤ)} {u w : ℤ × ℤ} :
    w ∈ chainNeighbors cells u ↔
      gridGraphZ2.Adj u w ∧ ∃ c ∈ cells, u ∈ cellCorners c ∧ w ∈ cellCorners c := by
  simp [chainNeighbors, mem_gridNeighbors]

private lemma toFinset_polyominoVertexList (links : List LinkType) :
    (polyominoVertexList links).toFinset = polyominoVertexFinset links := by
  ext v
  simp only [polyominoVertexList, List.mem_toFinset, List.mem_dedup, List.mem_flatMap,
    mem_cellCornersList, mem_polyominoVertexFinset, mem_polyominoCellFinset]

private lemma nodup_polyominoVertexList (links : List LinkType) :
    (polyominoVertexList links).Nodup := by
  unfold polyominoVertexList
  exact List.nodup_dedup _

private lemma mem_chainNeighborsList {cells : List (ℤ × ℤ)} {v w : ℤ × ℤ} :
    w ∈ chainNeighborsList cells v ↔ w ∈ chainNeighbors cells.toFinset v := by
  simp only [chainNeighborsList, List.mem_filter, mem_gridNeighborsList, List.any_eq_true,
    Bool.and_eq_true, inCellCornersBool_eq_true, chainNeighbors, Finset.mem_filter,
    List.mem_toFinset]

private lemma toFinset_chainNeighborsList (cells : List (ℤ × ℤ)) (v : ℤ × ℤ) :
    (chainNeighborsList cells v).toFinset = chainNeighbors cells.toFinset v := by
  ext w
  rw [List.mem_toFinset, mem_chainNeighborsList]

private lemma nodup_chainNeighborsList (cells : List (ℤ × ℤ)) (v : ℤ × ℤ) :
    (chainNeighborsList cells v).Nodup :=
  (nodup_gridNeighborsList v).filter _

private lemma contains_eq_true_iff {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (a : α) :
    l.contains a = true ↔ a ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

private lemma twoHopCountList_eq_twoHopCount (cells : List (ℤ × ℤ)) (v : ℤ × ℤ) :
    twoHopCountList cells v = twoHopCount cells.toFinset v := by
  have hnd : (twoHopList cells v).Nodup := (List.nodup_dedup _).filter _
  rw [twoHopCountList, ← List.toFinset_card_of_nodup hnd, twoHopCount]
  congr 1
  ext w
  simp only [twoHopList, List.mem_toFinset, List.mem_filter, List.mem_dedup, List.mem_flatMap,
    Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff_eq,
    contains_eq_true_iff, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, not_or,
    mem_chainNeighborsList]

private lemma sum_toFinset_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → ℕ) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1),
      List.map_cons, List.sum_cons, ih hl.2]

private lemma map_subtype_neighborFinset_chain (links : List LinkType)
    (u : polyominoVertexFinset links) :
    ((polyominoChainGraph links).neighborFinset u).map
        (Function.Embedding.subtype (· ∈ polyominoVertexFinset links)) =
      chainNeighbors (polyominoCellFinset links) u.1 := by
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, polyominoChainGraph_adj,
    Function.Embedding.coe_subtype, Subtype.exists, mem_chainNeighbors]
  constructor
  · rintro ⟨w', _, ⟨hadj, c, hc, hu, hw⟩, rfl⟩
    exact ⟨hadj, c, hc, hu, hw⟩
  · rintro ⟨hadj, c, hc, hu, hw⟩
    exact ⟨w, mem_polyominoVertexFinset.mpr ⟨c, hc, hw⟩, ⟨hadj, c, hc, hu, hw⟩, rfl⟩

theorem secondDegree_polyominoChainGraph (links : List LinkType)
    (u : polyominoVertexFinset links) :
    (polyominoChainGraph links).secondDegree u =
      twoHopCount (polyominoCellFinset links) u.1 := by
  rw [secondDegree_eq_card_biUnion_sdiff]
  let emb := Function.Embedding.subtype (· ∈ polyominoVertexFinset links)
  rw [← Finset.card_map emb]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset, Finset.mem_insert, polyominoChainGraph_adj, emb,
    Function.Embedding.coe_subtype, Subtype.exists, mem_chainNeighbors]
  constructor
  · rintro ⟨x', hx', ⟨⟨y, hy, huy, hyx⟩, hnot⟩, rfl⟩
    refine ⟨⟨y, huy, hyx⟩, ?_⟩
    rintro (rfl | hux)
    · exact hnot (Or.inl (Subtype.ext rfl))
    · exact hnot (Or.inr hux)
  · rintro ⟨⟨y, ⟨huy_adj, c₁, hc₁, hu₁, hy₁⟩, ⟨hyx_adj, c₂, hc₂, hy₂, hx₂⟩⟩, hnot⟩
    refine ⟨x, mem_polyominoVertexFinset.mpr ⟨c₂, hc₂, hx₂⟩,
      ⟨⟨y, mem_polyominoVertexFinset.mpr ⟨c₁, hc₁, hy₁⟩,
        ⟨huy_adj, c₁, hc₁, hu₁, hy₁⟩, ⟨hyx_adj, c₂, hc₂, hy₂, hx₂⟩⟩, ?_⟩, rfl⟩
    rintro (hxu | hux)
    · exact hnot (Or.inl (congrArg Subtype.val hxu))
    · exact hnot (Or.inr hux)

theorem zc1Chain_eq_zc1ListCompute (links : List LinkType) :
    zc1Chain links = zc1ListCompute links := by
  rw [zc1Chain_def, firstZagrebConnectionIndexNat_def]
  have huniv :
      (∑ u : polyominoVertexFinset links, (polyominoChainGraph links).secondDegree u ^ 2) =
        ∑ u ∈ polyominoVertexFinset links, twoHopCount (polyominoCellFinset links) u ^ 2 := by
    rw [Finset.univ_eq_attach]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (Finset.sum_attach _ _)
    rw [secondDegree_polyominoChainGraph]
  rw [huniv, ← toFinset_polyominoVertexList,
    sum_toFinset_of_nodup (nodup_polyominoVertexList links), zc1ListCompute]
  congr 1
  refine List.map_congr_left fun v _ ↦ ?_
  rw [twoHopCountList_eq_twoHopCount, polyominoCellFinset_def]

private lemma two_mul_secondZagrebConnectionIndexNat {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.secondZagrebConnectionIndexNat =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, G.secondDegree u * G.secondDegree v := by
  classical
  rw [secondZagrebConnectionIndexNat_def]
  let f : V → V → ℕ := fun u v ↦ G.secondDegree u * G.secondDegree v
  have hf : ∀ u v, f u v = f v u := fun u v ↦ Nat.mul_comm _ _
  have h1 :
      (2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ G.secondDegree u * G.secondDegree v,
          fun _ _ ↦ Nat.mul_comm _ _⟩ e : ℝ) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, (f u v : ℝ) := by
    have h2 :
        (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (G.secondDegree u : ℝ) * (G.secondDegree v : ℝ),
            fun _ _ ↦ mul_comm _ _⟩ e) =
        G.edgeWeightSum (fun u v ↦ (f u v : ℝ)) (fun u v ↦ by exact_mod_cast hf u v) := by
      rw [edgeWeightSum_def]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ u v => simp [f]
    rw [Nat.cast_sum]
    have hcast_sum :
        (∑ e ∈ G.edgeFinset,
          ((Sym2.lift ⟨fun u v ↦ G.secondDegree u * G.secondDegree v,
            fun _ _ ↦ Nat.mul_comm _ _⟩ e : ℕ) : ℝ)) =
        G.edgeWeightSum (fun u v ↦ (f u v : ℝ)) (fun u v ↦ by exact_mod_cast hf u v) := by
      rw [← h2]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ u v => simp
    rw [hcast_sum, edgeWeightSum_def]
    have hdart_sum :
        ∑ d : G.Dart, (f d.fst d.snd : ℝ) =
          2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u v : ℝ),
            fun u v ↦ congrArg Nat.cast (hf u v)⟩ e := by
      have hfib : ∀ e ∈ G.edgeFinset,
          ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), (f d.fst d.snd : ℝ) =
            2 * Sym2.lift ⟨fun u v ↦ (f u v : ℝ), fun u v ↦ congrArg Nat.cast (hf u v)⟩ e := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he
          have hne : u ≠ v := G.ne_of_adj huv
          let d₁ : G.Dart := ⟨(u, v), huv⟩
          let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
          have hd12 : d₁ ≠ d₂ := fun h ↦ hne (congrArg (fun d : G.Dart ↦ d.fst) h)
          have hset : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Dart.edge, Sym2.eq_iff, d₁, d₂, Dart.ext_iff, Prod.ext_iff]
          rw [hset, Finset.sum_pair hd12]
          simp [d₁, d₂, hf u v, two_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := Dart.edge)
        (fun d _ ↦ G.mem_edgeFinset.mpr d.adj), Finset.mul_sum]
      exact Finset.sum_congr rfl hfib
    rw [← hdart_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun d : G.Dart ↦ d.fst) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_bij (fun d _ ↦ d.snd) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
      (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩, by simp, rfl⟩) (fun d hd ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact (G.mem_neighborFinset u d.snd).mpr (hd ▸ d.adj)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      ext <;> simp [hd₁, hd₂, h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      simp [hd]
  exact_mod_cast h1

theorem two_mul_zc2Chain_eq_twoMulZc2ListCompute (links : List LinkType) :
    2 * zc2Chain links = twoMulZc2ListCompute links := by
  rw [zc2Chain_def, two_mul_secondZagrebConnectionIndexNat]
  have huniv :
      (∑ u : polyominoVertexFinset links,
          ∑ v ∈ (polyominoChainGraph links).neighborFinset u,
            (polyominoChainGraph links).secondDegree u *
              (polyominoChainGraph links).secondDegree v) =
        ∑ u ∈ polyominoVertexFinset links,
          ∑ v ∈ chainNeighbors (polyominoCellFinset links) u,
            twoHopCount (polyominoCellFinset links) u *
              twoHopCount (polyominoCellFinset links) v := by
    rw [Finset.univ_eq_attach]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (Finset.sum_attach _ _)
    rw [← map_subtype_neighborFinset_chain links u, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [secondDegree_polyominoChainGraph]
  rw [huniv, ← toFinset_polyominoVertexList,
    sum_toFinset_of_nodup (nodup_polyominoVertexList links), twoMulZc2ListCompute]
  congr 1
  refine List.map_congr_left fun u _ ↦ ?_
  rw [polyominoCellFinset_def, ← toFinset_chainNeighborsList,
    sum_toFinset_of_nodup (nodup_chainNeighborsList _ _)]
  congr 1
  refine List.map_congr_left fun v _ ↦ ?_
  rw [twoHopCountList_eq_twoHopCount, twoHopCountList_eq_twoHopCount]

private lemma zc2Chain_of_compute {links : List LinkType} {m : ℕ}
    (h : twoMulZc2ListCompute links = 2 * m) : zc2Chain links = m := by
  have h2 := two_mul_zc2Chain_eq_twoMulZc2ListCompute links
  omega

theorem zc1Chain_two : zc1Chain [] = 24 := by rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_two : zc2Chain [] = 28 := zc2Chain_of_compute rfl

theorem zc1Chain_three_1 : zc1Chain [.one] = 52 := by rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_three_1 : zc2Chain [.one] = 68 := zc2Chain_of_compute rfl

theorem zc1Chain_three_2 : zc1Chain [.two] = 62 := by rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_three_2 : zc2Chain [.two] = 78 := zc2Chain_of_compute rfl

theorem zc1Chain_four_11 : zc1Chain [.one, .one] = 84 := by rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_four_11 : zc2Chain [.one, .one] = 114 := zc2Chain_of_compute rfl

theorem zc1Chain_four_12 : zc1Chain [.one, .two] = 96 := by rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_four_12 : zc2Chain [.one, .two] = 131 := zc2Chain_of_compute rfl

theorem zc1Chain_four_21 : zc1Chain [.two, .one] = 96 := by rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_four_21 : zc2Chain [.two, .one] = 131 := zc2Chain_of_compute rfl

theorem zc1Chain_four_22 : zc1Chain [.two, .two] = 108 := by rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_four_22 : zc2Chain [.two, .two] = 144 := zc2Chain_of_compute rfl

theorem zc1Chain_five_111 : zc1Chain [.one, .one, .one] = 116 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_five_111 : zc2Chain [.one, .one, .one] = 162 := zc2Chain_of_compute rfl

theorem zc1Chain_five_112 : zc1Chain [.one, .one, .two] = 130 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_five_112 : zc2Chain [.one, .one, .two] = 181 := zc2Chain_of_compute rfl

theorem zc1Chain_five_211 : zc1Chain [.two, .one, .one] = 130 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_five_211 : zc2Chain [.two, .one, .one] = 181 := zc2Chain_of_compute rfl

theorem zc1Chain_five_121 : zc1Chain [.one, .two, .one] = 132 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_five_121 : zc2Chain [.one, .two, .one] = 188 := zc2Chain_of_compute rfl

theorem zc1Chain_five_212 : zc1Chain [.two, .one, .two] = 144 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_five_212 : zc2Chain [.two, .one, .two] = 200 := zc2Chain_of_compute rfl

theorem zc1Chain_five_122 : zc1Chain [.one, .two, .two] = 144 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_five_122 : zc2Chain [.one, .two, .two] = 202 := zc2Chain_of_compute rfl

theorem zc1Chain_five_221 : zc1Chain [.two, .two, .one] = 144 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_five_221 : zc2Chain [.two, .two, .one] = 202 := zc2Chain_of_compute rfl

theorem zc1Chain_five_222 : zc1Chain [.two, .two, .two] = 158 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_five_222 : zc2Chain [.two, .two, .two] = 216 := zc2Chain_of_compute rfl

theorem zc1Chain_six_1111 : zc1Chain [.one, .one, .one, .one] = 148 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_1111 : zc2Chain [.one, .one, .one, .one] = 210 := zc2Chain_of_compute rfl

theorem zc1Chain_six_1112 : zc1Chain [.one, .one, .one, .two] = 162 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_1112 : zc2Chain [.one, .one, .one, .two] = 230 := zc2Chain_of_compute rfl

theorem zc1Chain_six_2111 : zc1Chain [.two, .one, .one, .one] = 162 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_2111 : zc2Chain [.two, .one, .one, .one] = 230 := zc2Chain_of_compute rfl

theorem zc1Chain_six_1121 : zc1Chain [.one, .one, .two, .one] = 166 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_1121 : zc2Chain [.one, .one, .two, .one] = 239 := zc2Chain_of_compute rfl

theorem zc1Chain_six_1211 : zc1Chain [.one, .two, .one, .one] = 166 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_1211 : zc2Chain [.one, .two, .one, .one] = 239 := zc2Chain_of_compute rfl

theorem zc1Chain_six_2112 : zc1Chain [.two, .one, .one, .two] = 176 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_2112 : zc2Chain [.two, .one, .one, .two] = 251 := zc2Chain_of_compute rfl

theorem zc1Chain_six_1122 : zc1Chain [.one, .one, .two, .two] = 178 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_1122 : zc2Chain [.one, .one, .two, .two] = 253 := zc2Chain_of_compute rfl

theorem zc1Chain_six_2211 : zc1Chain [.two, .two, .one, .one] = 178 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_2211 : zc2Chain [.two, .two, .one, .one] = 253 := zc2Chain_of_compute rfl

theorem zc1Chain_six_1212 : zc1Chain [.one, .two, .one, .two] = 180 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_1212 : zc2Chain [.one, .two, .one, .two] = 259 := zc2Chain_of_compute rfl

theorem zc1Chain_six_2121 : zc1Chain [.two, .one, .two, .one] = 180 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_2121 : zc2Chain [.two, .one, .two, .one] = 259 := zc2Chain_of_compute rfl

theorem zc1Chain_six_1221 : zc1Chain [.one, .two, .two, .one] = 180 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_1221 : zc2Chain [.one, .two, .two, .one] = 261 := zc2Chain_of_compute rfl

theorem zc1Chain_six_2122 : zc1Chain [.two, .one, .two, .two] = 192 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_2122 : zc2Chain [.two, .one, .two, .two] = 274 := zc2Chain_of_compute rfl

theorem zc1Chain_six_2212 : zc1Chain [.two, .two, .one, .two] = 192 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_2212 : zc2Chain [.two, .two, .one, .two] = 274 := zc2Chain_of_compute rfl

theorem zc1Chain_six_1222 : zc1Chain [.one, .two, .two, .two] = 194 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_1222 : zc2Chain [.one, .two, .two, .two] = 276 := zc2Chain_of_compute rfl

theorem zc1Chain_six_2221 : zc1Chain [.two, .two, .two, .one] = 194 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_2221 : zc2Chain [.two, .two, .two, .one] = 276 := zc2Chain_of_compute rfl

theorem zc1Chain_six_2222 : zc1Chain [.two, .two, .two, .two] = 208 := by
  rw [zc1Chain_eq_zc1ListCompute]; rfl
theorem zc2Chain_six_2222 : zc2Chain [.two, .two, .two, .two] = 291 := zc2Chain_of_compute rfl

theorem zc2Chain_seven_11111 : zc2Chain [.one, .one, .one, .one, .one] = 258 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_11112 : zc2Chain [.one, .one, .one, .one, .two] = 278 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_11121 : zc2Chain [.one, .one, .one, .two, .one] = 288 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_11122 : zc2Chain [.one, .one, .one, .two, .two] = 302 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_11211 : zc2Chain [.one, .one, .two, .one, .one] = 290 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_11212 : zc2Chain [.one, .one, .two, .one, .two] = 310 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_11221 : zc2Chain [.one, .one, .two, .two, .one] = 312 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_11222 : zc2Chain [.one, .one, .two, .two, .two] = 327 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_12111 : zc2Chain [.one, .two, .one, .one, .one] = 288 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_12112 : zc2Chain [.one, .two, .one, .one, .two] = 309 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_12121 : zc2Chain [.one, .two, .one, .two, .one] = 318 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_12122 : zc2Chain [.one, .two, .one, .two, .two] = 333 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_12211 : zc2Chain [.one, .two, .two, .one, .one] = 312 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_12212 : zc2Chain [.one, .two, .two, .one, .two] = 333 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_12221 : zc2Chain [.one, .two, .two, .two, .one] = 336 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_12222 : zc2Chain [.one, .two, .two, .two, .two] = 351 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_21111 : zc2Chain [.two, .one, .one, .one, .one] = 278 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_21112 : zc2Chain [.two, .one, .one, .one, .two] = 298 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_21121 : zc2Chain [.two, .one, .one, .two, .one] = 309 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_21122 : zc2Chain [.two, .one, .one, .two, .two] = 323 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_21211 : zc2Chain [.two, .one, .two, .one, .one] = 310 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_21212 : zc2Chain [.two, .one, .two, .one, .two] = 330 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_21221 : zc2Chain [.two, .one, .two, .two, .one] = 333 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_21222 : zc2Chain [.two, .one, .two, .two, .two] = 348 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_22111 : zc2Chain [.two, .two, .one, .one, .one] = 302 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_22112 : zc2Chain [.two, .two, .one, .one, .two] = 323 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_22121 : zc2Chain [.two, .two, .one, .two, .one] = 333 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_22122 : zc2Chain [.two, .two, .one, .two, .two] = 348 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_22211 : zc2Chain [.two, .two, .two, .one, .one] = 327 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_22212 : zc2Chain [.two, .two, .two, .one, .two] = 348 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_22221 : zc2Chain [.two, .two, .two, .two, .one] = 351 :=
  zc2Chain_of_compute rfl
theorem zc2Chain_seven_22222 : zc2Chain [.two, .two, .two, .two, .two] = 366 :=
  zc2Chain_of_compute rfl

end Papers.arxiv_2405_12389
