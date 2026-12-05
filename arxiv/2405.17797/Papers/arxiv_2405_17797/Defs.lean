module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dania Mezher, Moussa Daamouch, "A note on
   the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs",
   arXiv:2405.17797, https://arxiv.org/abs/2405.17797. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.SecondNeighborhood

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Restricted Neighborhood APIs for $k$-Anti-Transitive Digraphs

This module establishes the paper-specific definitions, Seymour-neighborhood bridge lemmas, and
auxiliary path/cycle utilities for Mezher and Daamouch (`arXiv:2405.17797`, Section 1), built on
the canonical carriers `Digraph.secondOutNeighborSet`, `Digraph.secondOutDegree`,
`Digraph.IsSeymourVertex`, and `Digraph.SecondNeighborhoodConjecture` from
`PaperLib.Combinatorics.Digraph.SecondNeighborhood`:

1. **Seymour-vertex and oriented second-neighborhood helpers**:
   `HasSeymourVertex` (existence of a Seymour vertex in `D`), together with oriented digraph
   characterizations `mem_secondOutNeighborSet_iff_of_isOriented`,
   `secondOutNeighborSet_disjoint_of_isOriented`, `not_mem_secondOutNeighborSet_self_of_isOriented`,
   `outNeighborCompl_subset_secondOutNeighborSet`, and `outNeighborCompl_ncard_le_secondOutDegree`.
2. **$k$-anti-transitive and $m$-free digraphs**:
   `IsKAntiTransitive` (forbidding arcs `(u, v)` whenever a directed path of length `k` from `u` to
   `v` exists) and `IsMFree` (forbidding directed cycles of length at most `m`), including induced
   subdigraph closure and automatic `2`-freeness of oriented digraphs.
3. **Restricted out-neighborhoods**:
   `outNeighborIn`, `outNeighborCompl`, `outDegreeIn`, `outDegreeCompl`, degree-splitting
   identities, and induced out-degree correspondence.
4. **Finite longest-path and cycle-extraction utilities**:
   existence of longest directed paths in finite nonempty digraphs and cycle extraction from paths
   with a back-arc.

## Main declarations

- `HasSeymourVertex`, `mem_secondOutNeighborSet_iff_of_isOriented`,
  `secondOutNeighborSet_disjoint_of_isOriented`, `not_mem_secondOutNeighborSet_self_of_isOriented`,
  `outNeighborCompl_subset_secondOutNeighborSet`, `outNeighborCompl_ncard_le_secondOutDegree`
- `IsKAntiTransitive`, `IsMFree`, `isMFree_two_of_isOriented`
- `outNeighborIn`, `outNeighborCompl`, `outDegreeIn`, `outDegreeCompl`
- `outDegreeIn_add_outDegreeCompl`, `outDegree_induce_eq_outDegreeIn`
- `exists_longest_isDirectedPath`, `exists_isDirectedCycle_of_mem_of_adj_getLast`,
  `exists_isDirectedCycle_of_forall_adj`

## Source correspondence

- `main.tex` (Section 1, lines 53–62, 76):
  - Second out-neighborhood $N_D^{++}(v)$ and Seymour vertex:
    `Digraph.secondOutNeighborSet`, `Digraph.secondOutDegree`, `Digraph.IsSeymourVertex`,
    `Digraph.SecondNeighborhoodConjecture`, `HasSeymourVertex`.
  - $k$-anti-transitive digraph: `IsKAntiTransitive`.
  - $m$-free digraph: `IsMFree`.
  - Restricted out-neighborhood $N_R^+(v)$ and $N_{\overline{R}}^+(v)$:
    `outNeighborIn`, `outNeighborCompl`, `outDegreeIn`, `outDegreeCompl`.
-/

public section

open Finset Function

namespace Papers.arxiv_2405_17797

section SeymourNeighborhoodBridge

variable {V : Type*}

/-- A finite digraph `D` has a Seymour vertex if there exists `v : V` satisfying
`D.IsSeymourVertex v`. -/
@[expose] def HasSeymourVertex [Fintype V] (D : Digraph V) : Prop :=
  ∃ v : V, D.IsSeymourVertex v

/-- Definitional unfolding of `HasSeymourVertex`. -/
lemma hasSeymourVertex_def [Fintype V] (D : Digraph V) :
    HasSeymourVertex D = ∃ v : V, D.IsSeymourVertex v := rfl

/-- Characterization of `HasSeymourVertex`. -/
@[simp, grind =] theorem hasSeymourVertex_iff [Fintype V] {D : Digraph V} :
    HasSeymourVertex D ↔ ∃ v : V, D.IsSeymourVertex v := .rfl

/-- In an oriented digraph `D`, `w ∈ D.secondOutNeighborSet v` holds if and only if there is a
two-step path `v → u → w` and no direct arc `v → w`. -/
theorem mem_secondOutNeighborSet_iff_of_isOriented {D : Digraph V} (hD : D.IsOriented)
    {v w : V} :
    w ∈ D.secondOutNeighborSet v ↔ (∃ u : V, D.Adj v u ∧ D.Adj u w) ∧ ¬ D.Adj v w := by
  rw [Digraph.mem_secondOutNeighborSet_iff]
  refine ⟨fun ⟨_, hvw, h2⟩ ↦ ⟨h2, hvw⟩, fun ⟨⟨u, hvu, huw⟩, hvw⟩ ↦ ⟨?_, hvw, u, hvu, huw⟩⟩
  rintro rfl
  exact hD hvu huw

/-- In an oriented digraph, `D.secondOutNeighborSet v` is disjoint from `D.outNeighborSet v`. -/
theorem secondOutNeighborSet_disjoint_of_isOriented {D : Digraph V} (hD : D.IsOriented) (v : V) :
    Disjoint (D.secondOutNeighborSet v) (D.outNeighborSet v) := by
  rw [Set.disjoint_left]
  intro w hw2 hw1
  exact ((mem_secondOutNeighborSet_iff_of_isOriented hD).mp hw2).2 hw1

/-- In an oriented digraph, a vertex never belongs to its own second out-neighborhood. -/
theorem not_mem_secondOutNeighborSet_self_of_isOriented {D : Digraph V} (hD : D.IsOriented)
    (v : V) : v ∉ D.secondOutNeighborSet v := by
  intro hv
  obtain ⟨⟨u, hvu, huv⟩, -⟩ := (mem_secondOutNeighborSet_iff_of_isOriented hD).mp hv
  exact hD hvu huv

/-- For any out-neighbor `u` of `v` in an oriented digraph `D`, every out-neighbor of `u` outside
`D.outNeighborSet v` belongs to `D.secondOutNeighborSet v`. -/
theorem outNeighborCompl_subset_secondOutNeighborSet {D : Digraph V} (hD : D.IsOriented)
    {v u : V} (hvu : D.Adj v u) :
    D.outNeighborSet u \ D.outNeighborSet v ⊆ D.secondOutNeighborSet v := by
  intro w hw
  exact (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨u, hvu, hw.1⟩, hw.2⟩

/-- For any out-neighbor `u` of `v` in a finite oriented digraph `D`,
`(D.outNeighborSet u \ D.outNeighborSet v).ncard ≤ D.secondOutDegree v`. -/
theorem outNeighborCompl_ncard_le_secondOutDegree [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {v u : V} (hvu : D.Adj v u) :
    (D.outNeighborSet u \ D.outNeighborSet v).ncard ≤ D.secondOutDegree v := by
  rw [Digraph.secondOutDegree_def]
  exact Set.ncard_le_ncard (outNeighborCompl_subset_secondOutNeighborSet hD hvu) (Set.toFinite _)

end SeymourNeighborhoodBridge

section AntiTransitiveAndMFree

variable {V : Type*}

/-- A digraph `D` is **$k$-anti-transitive** if whenever there is a directed path of length `k`
(i.e. `k + 1` vertices) from `u` to `v`, there is no arc `(u, v)` in `D`. -/
@[expose] def IsKAntiTransitive (D : Digraph V) (k : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, (∃ P : List V, D.IsDirectedPathFromTo P u v ∧ P.length = k + 1) → ¬ D.Adj u v

/-- Definitional unfolding of `IsKAntiTransitive`. -/
lemma isKAntiTransitive_def (D : Digraph V) (k : ℕ) :
    IsKAntiTransitive D k =
      ∀ ⦃u v : V⦄, (∃ P : List V, D.IsDirectedPathFromTo P u v ∧ P.length = k + 1) → ¬ D.Adj u v :=
  rfl

/-- Characterization of `IsKAntiTransitive`. -/
@[simp, grind =] theorem isKAntiTransitive_iff {D : Digraph V} {k : ℕ} :
    IsKAntiTransitive D k ↔
      ∀ ⦃u v : V⦄, (∃ P : List V, D.IsDirectedPathFromTo P u v ∧ P.length = k + 1) → ¬ D.Adj u v :=
  .rfl

/-- Contrapositive form of `IsKAntiTransitive`: a directed path of length `k` from `u` to `v`
forbids `D.Adj u v`. -/
theorem IsKAntiTransitive.not_adj_of_path {D : Digraph V} {k : ℕ} (hk : IsKAntiTransitive D k)
    {P : List V} {u v : V} (hP : D.IsDirectedPathFromTo P u v) (hlen : P.length = k + 1) :
    ¬ D.Adj u v :=
  hk ⟨P, hP, hlen⟩

/-- A digraph `D` is **$m$-free** if it contains no directed cycle of length at most `m`. -/
@[expose] def IsMFree (D : Digraph V) (m : ℕ) : Prop :=
  ¬ ∃ C : List V, D.IsDirectedCycle C ∧ C.length ≤ m

/-- Definitional unfolding of `IsMFree`. -/
lemma isMFree_def (D : Digraph V) (m : ℕ) :
    IsMFree D m = ¬ ∃ C : List V, D.IsDirectedCycle C ∧ C.length ≤ m := rfl

/-- Characterization of `IsMFree`. -/
@[simp, grind =] theorem isMFree_iff {D : Digraph V} {m : ℕ} :
    IsMFree D m ↔ ¬ ∃ C : List V, D.IsDirectedCycle C ∧ C.length ≤ m := .rfl

/-- In an `m`-free digraph, every directed cycle has length strictly greater than `m`. -/
theorem IsMFree.lt_length_of_cycle {D : Digraph V} {m : ℕ} (hm : IsMFree D m) {C : List V}
    (hC : D.IsDirectedCycle C) : m < C.length := by
  by_contra hle
  exact hm ⟨C, hC, by omega⟩

/-- Monotonicity of `IsMFree` in `m`: an `m`-free digraph is `m'`-free for any `m' ≤ m`. -/
theorem IsMFree.mono {D : Digraph V} {m m' : ℕ} (hm : IsMFree D m) (hle : m' ≤ m) :
    IsMFree D m' := by
  rintro ⟨C, hC, hlen⟩
  exact hm ⟨C, hC, hlen.trans hle⟩

/-- Induced subdigraphs of an `m`-free digraph are `m`-free. -/
theorem IsMFree.induce {D : Digraph V} {m : ℕ} (hm : IsMFree D m) (S : Set V) :
    IsMFree (D.induce S) m := by
  rintro ⟨C, hC, hlen⟩
  exact hm ⟨C.map Subtype.val, hC.map_subtypeVal, by simpa using hlen⟩

/-- Every oriented digraph is `2`-free (contains no directed cycle of length at most `2`). -/
theorem isMFree_two_of_isOriented {D : Digraph V} (hD : D.IsOriented) : IsMFree D 2 := by
  rintro ⟨C, hC, hlen⟩
  have h2 := hC.two_le_length_of_isLoopless hD.isLoopless
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a t =>
    cases t with
    | nil => simp at h2
    | cons b t' =>
      cases t' with
      | nil =>
        have hab : D.Adj a b := (List.isChain_cons_cons.mp hC.isChain).1
        have hba : D.Adj b a := by simpa using hC.adj_getLast_head
        exact hD hab hba
      | cons c t'' =>
        simp at hlen

/-- Every oriented digraph is `m`-free for any `m ≤ 2`. -/
theorem isMFree_of_le_two_of_isOriented {D : Digraph V} (hD : D.IsOriented) {m : ℕ} (hm : m ≤ 2) :
    IsMFree D m :=
  (isMFree_two_of_isOriented hD).mono hm

end AntiTransitiveAndMFree

section RestrictedNeighborhoods

variable {V : Type*}

/-- The restricted out-neighborhood $N_R^+(u) = N_D^+(u) \cap R$ of `u` inside `R : Set V`. -/
@[expose] def outNeighborIn (D : Digraph V) (R : Set V) (u : V) : Set V :=
  D.outNeighborSet u ∩ R

/-- Definitional unfolding of `outNeighborIn`. -/
lemma outNeighborIn_def (D : Digraph V) (R : Set V) (u : V) :
    outNeighborIn D R u = D.outNeighborSet u ∩ R := rfl

/-- Membership characterization of `outNeighborIn`. -/
@[simp, grind =] theorem mem_outNeighborIn_iff {D : Digraph V} {R : Set V} {u w : V} :
    w ∈ outNeighborIn D R u ↔ D.Adj u w ∧ w ∈ R := .rfl

/-- The complementary restricted out-neighborhood $N_{\overline{R}}^+(u) = N_D^+(u) \setminus R$
of `u` outside `R : Set V`. -/
@[expose] def outNeighborCompl (D : Digraph V) (R : Set V) (u : V) : Set V :=
  D.outNeighborSet u \ R

/-- Definitional unfolding of `outNeighborCompl`. -/
lemma outNeighborCompl_def (D : Digraph V) (R : Set V) (u : V) :
    outNeighborCompl D R u = D.outNeighborSet u \ R := rfl

/-- Membership characterization of `outNeighborCompl`. -/
@[simp, grind =] theorem mem_outNeighborCompl_iff {D : Digraph V} {R : Set V} {u w : V} :
    w ∈ outNeighborCompl D R u ↔ D.Adj u w ∧ w ∉ R := .rfl

/-- The restricted out-degree $d_R^+(u) = |N_R^+(u)|$ of `u` inside `R : Set V`. -/
noncomputable def outDegreeIn [Fintype V] (D : Digraph V) (R : Set V) (u : V) : ℕ := by
  classical exact #{w : V | w ∈ outNeighborIn D R u}

/-- Definitional `Set.ncard` characterization of `outDegreeIn`. -/
lemma outDegreeIn_def [Fintype V] (D : Digraph V) (R : Set V) (u : V) :
    outDegreeIn D R u = (outNeighborIn D R u).ncard := by
  classical
  rw [outDegreeIn, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-- The complementary restricted out-degree $d_{\overline{R}}^+(u) = |N_{\overline{R}}^+(u)|$
of `u` outside `R : Set V`. -/
noncomputable def outDegreeCompl [Fintype V] (D : Digraph V) (R : Set V) (u : V) : ℕ := by
  classical exact #{w : V | w ∈ outNeighborCompl D R u}

/-- Definitional `Set.ncard` characterization of `outDegreeCompl`. -/
lemma outDegreeCompl_def [Fintype V] (D : Digraph V) (R : Set V) (u : V) :
    outDegreeCompl D R u = (outNeighborCompl D R u).ncard := by
  classical
  rw [outDegreeCompl, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-- Partition of `D.outDegree u` into `outDegreeIn D R u` and `outDegreeCompl D R u`. -/
theorem outDegreeIn_add_outDegreeCompl [Fintype V] (D : Digraph V) (R : Set V) (u : V) :
    outDegreeIn D R u + outDegreeCompl D R u = D.outDegree u := by
  rw [outDegreeIn_def, outDegreeCompl_def, outNeighborIn_def, outNeighborCompl_def,
    D.outDegree_def, Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)]

/-- For `u : R`, the out-degree of `u` in `D.induce R` equals `outDegreeIn D R u.1`. -/
theorem outDegree_induce_eq_outDegreeIn [Fintype V] (D : Digraph V) (R : Set V) [Fintype R]
    (u : R) : (D.induce R).outDegree u = outDegreeIn D R u.1 := by
  rw [(D.induce R).outDegree_def, outDegreeIn_def, outNeighborIn_def,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, Set.mem_inter_iff]
  exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ ⟨hx, x.2⟩, fun ⟨huw, hwR⟩ ↦ ⟨⟨w, hwR⟩, huw, rfl⟩⟩

end RestrictedNeighborhoods

section PathAndCycleHelpers

variable {V : Type*}

/-- Every finite nonempty digraph contains a directed path of maximum length. -/
theorem exists_longest_isDirectedPath [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ P : List V, D.IsDirectedPath P ∧ ∀ Q : List V, D.IsDirectedPath Q → Q.length ≤ P.length := by
  cases nonempty_fintype V
  let S : Set ℕ := {n | ∃ P : List V, D.IsDirectedPath P ∧ P.length = n}
  have hne : S.Nonempty := ⟨1, [Classical.arbitrary V], D.isDirectedPath_singleton _, rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card V, fun n ⟨P, hP, hn⟩ ↦ hn ▸ hP.nodup.length_le_card⟩
  obtain ⟨P, hP, hlen⟩ := Nat.sSup_mem hne hbdd
  exact ⟨P, hP, fun Q hQ ↦ hlen ▸ le_csSup hbdd ⟨Q, hQ, rfl⟩⟩

/-- If `P` is a directed path in `D` whose last vertex has an arc to a vertex `y ∈ P`, then the
suffix of `P` starting at `y` is a directed cycle in `D` of length at most `P.length`. -/
theorem exists_isDirectedCycle_of_mem_of_adj_getLast {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) {y : V} (hy : y ∈ P) (hadj : D.Adj (P.getLast hP.ne_nil) y) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length ≤ P.length ∧ ∀ w ∈ C, w ∈ P := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  let C : List V := y :: B
  have hCne : C ≠ [] := List.cons_ne_nil y B
  have hsub : C <:+ A ++ y :: B := ⟨A, rfl⟩
  have hCnd : C.Nodup := hP.nodup.sublist hsub.sublist
  have hCchain : C.IsChain D.Adj := hP.isChain.suffix hsub
  have hlast : C.getLast hCne = (A ++ y :: B).getLast hP.ne_nil :=
    (List.getLast_append_of_ne_nil (l := A) (l' := y :: B) hP.ne_nil hCne).symm
  have hhead : C.head hCne = y := rfl
  refine ⟨C, ⟨hCne, hCnd, hCchain, ?_⟩, hsub.sublist.length_le, fun w hw ↦ hsub.subset hw⟩
  rw [hlast, hhead]
  exact hadj

/-- Every finite nonempty digraph in which every vertex has at least one out-neighbor contains a
directed cycle. -/
theorem exists_isDirectedCycle_of_forall_adj [Finite V] [Nonempty V] {D : Digraph V}
    (hout : ∀ u : V, ∃ w : V, D.Adj u w) : ∃ C : List V, D.IsDirectedCycle C := by
  obtain ⟨P, hP, hmax⟩ := exists_longest_isDirectedPath D
  obtain ⟨y, hy⟩ := hout (P.getLast hP.ne_nil)
  by_cases hyP : y ∈ P
  · obtain ⟨C, hC, -⟩ := exists_isDirectedCycle_of_mem_of_adj_getLast hP hyP hy
    exact ⟨C, hC⟩
  · exfalso
    let Q : List V := P ++ [y]
    have hQne : Q ≠ [] := by simp [Q]
    have hQnd : Q.Nodup := by
      rw [List.nodup_append]
      exact ⟨hP.nodup, List.nodup_singleton y, fun a ha b hb ↦ by
        rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ hyP (h ▸ ha)⟩
    have hQchain : Q.IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨hP.isChain, List.isChain_singleton y, fun a ha b hb ↦ ?_⟩
      have hb' : y = b := by simpa using hb
      subst hb'
      have ha' : P.getLast hP.ne_nil = a := by
        simpa [List.getLast?_eq_some_getLast hP.ne_nil] using ha
      rw [← ha']
      exact hy
    have hle := hmax Q ⟨hQne, hQnd, hQchain⟩
    simp only [Q, List.length_append, List.length_singleton] at hle
    omega

end PathAndCycleHelpers

end Papers.arxiv_2405_17797
