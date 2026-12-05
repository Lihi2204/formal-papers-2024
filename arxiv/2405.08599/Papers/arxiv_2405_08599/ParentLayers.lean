module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2405_08599.ShortestPath

import Mathlib.Tactic.Linarith

/-!
# True Parent Sets, Effective Diameter, Layer Partition, and Non-Parent Gain Ratio

This module formalizes Definitions 2–3, Remark 1, Eq. (4), and the non-parent
ratio bound Eq. (44) of Yuanqiu Mo and He Wang, *"The distributed biased
min-consensus protocol revisited: pre-specified finite time control strategies and small-gain
based analysis"* (`arXiv:2405.08599v1`).

## Main declarations

- `Papers.arxiv_2405_08599.trueParents`: set $\mathcal{P}(i)$ of true parent nodes of `i`
  (Definition 2).
- `Papers.arxiv_2405_08599.IsTrueParentChain`,
  `Papers.arxiv_2405_08599.IsShortestPathToSource`: true-parent chains and shortest paths to
  the source set `S` (Definitions 2–3).
- `Papers.arxiv_2405_08599.maxShortestPathHops`,
  `Papers.arxiv_2405_08599.effectiveDiameter`: maximum shortest-path hop count and effective
  diameter $\mathcal{D}(G)$ (Definition 2).
- `Papers.arxiv_2405_08599.longestShortestPathLayer`,
  `Papers.arxiv_2405_08599.biUnion_longestShortestPathLayer`,
  `Papers.arxiv_2405_08599.disjoint_longestShortestPathLayer`: longest-shortest-path layers
  $\mathcal{F}_\ell$ (Definition 3) and the partition properties of
  Remark 1 and Eq. (4).
- `Papers.arxiv_2405_08599.IsNonParentGainRatio`,
  `Papers.arxiv_2405_08599.exists_isNonParentGainRatio`: the non-parent edge ratio bound
  $\zeta \in (0, 1)$ of Eq. (44).

## Source correspondence

Corresponds to `manuscript.tex`:
- Definition 2, Definition 3, Remark 1, and
  Eq. (4): lines 403–420.
- Non-parent edge ratio bound $\zeta \in (0, 1)$ Eq. (44): lines 781–784.
-/

public section

namespace Papers.arxiv_2405_08599

open SimpleGraph

section TrueParentsAndLayers

variable {V : Type*}

/-- The set $\mathcal{P}(i)$ of true parent nodes of vertex `i` (Definition 2):
for a non-source node `i ∉ S`, the neighbors `j` attaining $x_i = x_j + w_{ij}$; for a source node
`i ∈ S`, the empty set. -/
def trueParents (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (i : V) : Set V :=
  {j : V | i ∉ S ∧ G.Adj i j ∧ sourceDist G w S i = sourceDist G w S j + w i j}

lemma trueParents_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (i : V) :
    trueParents G w S i =
      {j : V | i ∉ S ∧ G.Adj i j ∧ sourceDist G w S i = sourceDist G w S j + w i j} := by
  rfl

@[grind =]
lemma mem_trueParents_iff (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (i j : V) :
    j ∈ trueParents G w S i ↔
      i ∉ S ∧ G.Adj i j ∧ sourceDist G w S i = sourceDist G w S j + w i j := by
  exact Iff.rfl

/-- A source node `i ∈ S` has no true parent nodes (Definition 2). -/
@[simp, grind =]
theorem trueParents_eq_empty_of_mem (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    {i : V} (hi : i ∈ S) :
    trueParents G w S i = ∅ := by
  ext j
  simp [trueParents, hi]

/-- Under `IsDBMCGraph`, every non-source node `i ∉ S` has at least one true parent node. -/
theorem trueParents_nonempty_of_notMem {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {i : V} (hi : i ∉ S) :
    (trueParents G w S i).Nonempty := by
  obtain ⟨j, hadj, heq⟩ := exists_adj_sourceDist_eq_add_weight hG hi
  exact ⟨j, hi, hadj, heq⟩

lemma notMem_sources_of_mem_trueParents {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    {i j : V} (hj : j ∈ trueParents G w S i) : i ∉ S :=
  hj.1

lemma adj_of_mem_trueParents {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    {i j : V} (hj : j ∈ trueParents G w S i) : G.Adj i j :=
  hj.2.1

lemma sourceDist_eq_add_weight_of_mem_trueParents {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    {i j : V} (hj : j ∈ trueParents G w S i) :
    sourceDist G w S i = sourceDist G w S j + w i j :=
  hj.2.2

/-- Every true parent `j ∈ trueParents G w S i` has strictly smaller shortest path distance to `S`
than `i`. -/
theorem sourceDist_lt_of_mem_trueParents {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {i j : V} (hj : j ∈ trueParents G w S i) :
    sourceDist G w S j < sourceDist G w S i := by
  have hw : 0 < w i j := hG.isPosEdgeWeight.pos hj.2.1
  have heq := hj.2.2
  linarith

/-- A nonempty sequence of nodes `l` in which each successive node is a true parent of its
predecessor (Definition 2). -/
def IsTrueParentChain (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (l : List V) : Prop :=
  l ≠ [] ∧ l.IsChain (fun u v ↦ v ∈ trueParents G w S u)

lemma isTrueParentChain_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (l : List V) :
    IsTrueParentChain G w S l =
      (l ≠ [] ∧ l.IsChain (fun u v ↦ v ∈ trueParents G w S u)) := by
  rfl

@[grind =]
lemma isTrueParentChain_iff (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (l : List V) :
    IsTrueParentChain G w S l ↔
      l ≠ [] ∧ l.IsChain (fun u v ↦ v ∈ trueParents G w S u) := by
  exact Iff.rfl

lemma isTrueParentChain_singleton (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (i : V) :
    IsTrueParentChain G w S [i] :=
  ⟨List.cons_ne_nil i [], List.isChain_singleton i⟩

lemma isTrueParentChain_cons_cons (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    (u v : V) (l : List V) :
    IsTrueParentChain G w S (u :: v :: l) ↔
      v ∈ trueParents G w S u ∧ IsTrueParentChain G w S (v :: l) := by
  simp [IsTrueParentChain]

private lemma isChain_pairwise_sourceDist_lt {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {l : List V}
    (hchain : l.IsChain (fun u v ↦ v ∈ trueParents G w S u)) :
    List.Pairwise (fun u v ↦ sourceDist G w S v < sourceDist G w S u) l := by
  induction hchain with
  | nil => exact List.Pairwise.nil
  | singleton a => exact List.pairwise_singleton _ a
  | @cons_cons a b t hab _ ih =>
    have hab_lt : sourceDist G w S b < sourceDist G w S a :=
      sourceDist_lt_of_mem_trueParents hG hab
    refine List.Pairwise.cons (fun x hx ↦ ?_) ih
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hab_lt
    · exact ((List.pairwise_cons.mp ih).1 x hxt).trans hab_lt

/-- Along any true-parent chain, the shortest path distance `sourceDist G w S` is strictly
decreasing. -/
theorem IsTrueParentChain.pairwise_sourceDist_lt {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {l : List V} (hl : IsTrueParentChain G w S l) :
    List.Pairwise (fun u v ↦ sourceDist G w S v < sourceDist G w S u) l :=
  isChain_pairwise_sourceDist_lt hG hl.2

/-- Every true-parent chain is duplicate-free (`Nodup`). -/
theorem IsTrueParentChain.nodup {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {l : List V} (hl : IsTrueParentChain G w S l) :
    l.Nodup :=
  (hl.pairwise_sourceDist_lt hG).imp fun h heq ↦ (heq ▸ h).false

/-- Every true-parent chain has length at least `1` and at most `Fintype.card V`. -/
theorem IsTrueParentChain.length_le_card [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {l : List V} (hl : IsTrueParentChain G w S l) :
    1 ≤ l.length ∧ l.length ≤ Fintype.card V :=
  ⟨List.length_pos_iff.mpr hl.1, (hl.nodup hG).length_le_card⟩

/-- A shortest path from node `i` to the source set `S` in the sense of Definition 3: a
true-parent chain starting at `i` and ending at some source node
`s ∈ S`. -/
def IsShortestPathToSource (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    (i : V) (l : List V) : Prop :=
  IsTrueParentChain G w S l ∧ l.head? = some i ∧ ∃ s ∈ S, l.getLast? = some s

lemma isShortestPathToSource_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    (i : V) (l : List V) :
    IsShortestPathToSource G w S i l =
      (IsTrueParentChain G w S l ∧ l.head? = some i ∧ ∃ s ∈ S, l.getLast? = some s) := by
  rfl

@[grind =]
lemma isShortestPathToSource_iff (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    (i : V) (l : List V) :
    IsShortestPathToSource G w S i l ↔
      IsTrueParentChain G w S l ∧ l.head? = some i ∧ ∃ s ∈ S, l.getLast? = some s := by
  exact Iff.rfl

/-- For a source node `i ∈ S`, the unique shortest path to `S` is the singleton `[i]`. -/
theorem isShortestPathToSource_iff_eq_singleton_of_mem (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) {i : V} (hi : i ∈ S) (l : List V) :
    IsShortestPathToSource G w S i l ↔ l = [i] := by
  constructor
  · rintro ⟨⟨hne, hchain⟩, hhead, _⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons u t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases t with
      | nil => rfl
      | cons v t' =>
        rw [List.isChain_cons_cons] at hchain
        exact absurd hi hchain.1.1
  · rintro rfl
    exact ⟨isTrueParentChain_singleton G w S i, rfl, i, hi, rfl⟩

/-- For a non-source node `i ∉ S`, `i :: l` is a shortest path from `i` to `S` if and only if `l`
is a shortest path to `S` from some true parent `j ∈ trueParents G w S i`. -/
theorem isShortestPathToSource_cons_iff_of_notMem (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) {i : V} (hi : i ∉ S) (l : List V) :
    IsShortestPathToSource G w S i (i :: l) ↔
      ∃ j ∈ trueParents G w S i, IsShortestPathToSource G w S j l := by
  cases l with
  | nil =>
    simp [IsShortestPathToSource, hi]
  | cons j t =>
    constructor
    · rintro ⟨hchain, _, hlast⟩
      rw [isTrueParentChain_cons_cons] at hchain
      exact ⟨j, hchain.1, hchain.2, rfl, hlast⟩
    · rintro ⟨k, hk, hchain, hhead, hlast⟩
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨(isTrueParentChain_cons_cons G w S i _ t).mpr ⟨hk, hchain⟩, rfl, hlast⟩

/-- Every vertex `i : V` admits at least one shortest path to the source set `S`. -/
theorem exists_isShortestPathToSource {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) (i : V) :
    ∃ l : List V, IsShortestPathToSource G w S i l := by
  classical
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  let rank (u : V) : ℕ :=
    (Finset.univ.filter (fun v ↦ sourceDist G w S v < sourceDist G w S u)).card
  suffices ∀ n (u : V), rank u = n → ∃ l : List V, IsShortestPathToSource G w S u l from
    this (rank i) i rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hn
    by_cases hu : u ∈ S
    · exact ⟨[u], (isShortestPathToSource_iff_eq_singleton_of_mem G w S hu [u]).mpr rfl⟩
    · obtain ⟨j, hj⟩ := trueParents_nonempty_of_notMem hG hu
      have hlt : sourceDist G w S j < sourceDist G w S u :=
        sourceDist_lt_of_mem_trueParents hG hj
      have hrank : rank j < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun v hv ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hv.trans hlt
        · have hj_mem : j ∈ Finset.univ.filter (fun v ↦ sourceDist G w S v < sourceDist G w S u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          exact lt_irrefl _ (Finset.mem_filter.mp (hsub hj_mem)).2
      obtain ⟨l, hl⟩ := ih (rank j) hrank j rfl
      exact ⟨u :: l, (isShortestPathToSource_cons_iff_of_notMem G w S hu l).mpr ⟨j, hj, hl⟩⟩

private lemma isChain_exists_isShortestPathToSource_le_length
    {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S)
    {l : List V} (hne : l ≠ [])
    (hchain : l.IsChain (fun u v ↦ v ∈ trueParents G w S u)) :
    ∃ i p, l.head? = some i ∧ IsShortestPathToSource G w S i p ∧ l.length ≤ p.length := by
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  induction hchain with
  | nil => exact absurd rfl hne
  | singleton u =>
    obtain ⟨p, hp⟩ := exists_isShortestPathToSource hG u
    exact ⟨u, p, rfl, hp, (hp.1.length_le_card hG).1⟩
  | @cons_cons u v t huv _ ih =>
    obtain ⟨w₀, p, hhead, hp, hlen⟩ := ih (List.cons_ne_nil v t)
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hu : u ∉ S := notMem_sources_of_mem_trueParents huv
    refine ⟨u, u :: p, rfl,
      (isShortestPathToSource_cons_iff_of_notMem G w S hu p).mpr ⟨v, huv, hp⟩, ?_⟩
    simp only [List.length_cons] at hlen ⊢
    omega

/-- Any true-parent chain `l` can be extended to a shortest path to `S` starting from the head of
`l` of length at least `l.length`. -/
theorem IsTrueParentChain.exists_isShortestPathToSource_le_length
    {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S)
    {l : List V} (hl : IsTrueParentChain G w S l) :
    ∃ i p, l.head? = some i ∧ IsShortestPathToSource G w S i p ∧ l.length ≤ p.length :=
  isChain_exists_isShortestPathToSource_le_length hG hl.1 hl.2

/-- Maximum number of hops $\ell$ along a shortest path from vertex `i` to the source set `S`, so
that the longest shortest path from `i` to `S` contains $\ell + 1$ nodes (Definition 3). -/
noncomputable def maxShortestPathHops (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) (i : V) : ℕ :=
  sSup {ℓ : ℕ | ∃ l : List V, IsShortestPathToSource G w S i l ∧ l.length = ℓ + 1}

lemma maxShortestPathHops_def (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) (i : V) :
    maxShortestPathHops G w S i =
      sSup {ℓ : ℕ | ∃ l : List V, IsShortestPathToSource G w S i l ∧ l.length = ℓ + 1} := by
  rfl

private lemma bddAbove_shortestPathHops {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) (i : V) :
    BddAbove {ℓ : ℕ | ∃ l : List V, IsShortestPathToSource G w S i l ∧ l.length = ℓ + 1} := by
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun ℓ hℓ ↦ ?_⟩
  rcases hℓ with ⟨l, hl, hlen⟩
  have hcard := (hl.1.length_le_card hG).2
  omega

/-- Every vertex `i : V` has a longest shortest path to `S` with
`maxShortestPathHops G w S i + 1` nodes. -/
theorem exists_isShortestPathToSource_length_eq_maxShortestPathHops
    {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) (i : V) :
    ∃ l : List V, IsShortestPathToSource G w S i l ∧
      l.length = maxShortestPathHops G w S i + 1 := by
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨l₀, hl₀⟩ := exists_isShortestPathToSource hG i
  have hlen₀ : 1 ≤ l₀.length := (hl₀.1.length_le_card hG).1
  have hne :
      {ℓ : ℕ | ∃ l : List V, IsShortestPathToSource G w S i l ∧ l.length = ℓ + 1}.Nonempty :=
    ⟨l₀.length - 1, l₀, hl₀, by omega⟩
  exact Nat.sSup_mem hne (bddAbove_shortestPathHops hG i)

/-- Every shortest path `l` from `i` to `S` has length at most
`maxShortestPathHops G w S i + 1`. -/
theorem length_le_maxShortestPathHops_add_one {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {i : V} {l : List V}
    (hl : IsShortestPathToSource G w S i l) :
    l.length ≤ maxShortestPathHops G w S i + 1 := by
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  have hlen : 1 ≤ l.length := (hl.1.length_le_card hG).1
  have hle : l.length - 1 ≤ maxShortestPathHops G w S i :=
    le_csSup (bddAbove_shortestPathHops hG i) ⟨l, hl, by omega⟩
  omega

/-- A vertex `i` has `maxShortestPathHops G w S i = 0` if and only if `i ∈ S`. -/
@[simp, grind =]
theorem maxShortestPathHops_eq_zero_iff {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) (i : V) :
    maxShortestPathHops G w S i = 0 ↔ i ∈ S := by
  constructor
  · intro h0
    obtain ⟨l, ⟨_, hhead, s, hs, hlast⟩, hlen⟩ :=
      exists_isShortestPathToSource_length_eq_maxShortestPathHops hG i
    rw [h0] at hlen
    cases l with
    | nil => cases hlen
    | cons u t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        rwa [← hhead, hlast]
      | cons v t' =>
        simp only [List.length_cons] at hlen
        omega
  · intro hi
    obtain ⟨l, hl, hlen⟩ := exists_isShortestPathToSource_length_eq_maxShortestPathHops hG i
    rw [(isShortestPathToSource_iff_eq_singleton_of_mem G w S hi l).mp hl,
      List.length_singleton] at hlen
    omega

/-- Every non-source vertex `i ∉ S` has `0 < maxShortestPathHops G w S i`. -/
theorem maxShortestPathHops_pos_of_notMem {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {i : V} (hi : i ∉ S) :
    0 < maxShortestPathHops G w S i :=
  Nat.pos_of_ne_zero fun h0 ↦ hi ((maxShortestPathHops_eq_zero_iff hG i).mp h0)

/-- Every true parent `j ∈ trueParents G w S i` has strictly fewer maximum shortest-path hops to
`S` than `i`. -/
theorem maxShortestPathHops_lt_of_mem_trueParents {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {i j : V}
    (hj : j ∈ trueParents G w S i) :
    maxShortestPathHops G w S j < maxShortestPathHops G w S i := by
  obtain ⟨l, hl, hlen⟩ := exists_isShortestPathToSource_length_eq_maxShortestPathHops hG j
  have hi : i ∉ S := notMem_sources_of_mem_trueParents hj
  have hil : IsShortestPathToSource G w S i (i :: l) :=
    (isShortestPathToSource_cons_iff_of_notMem G w S hi l).mpr ⟨j, hj, hl⟩
  have hle := length_le_maxShortestPathHops_add_one hG hil
  simp only [List.length_cons] at hle
  omega

/-- Every non-source vertex `i ∉ S` has a true parent `j ∈ trueParents G w S i` satisfying
`maxShortestPathHops G w S i = maxShortestPathHops G w S j + 1`. -/
theorem exists_mem_trueParents_maxShortestPathHops_eq {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {i : V} (hi : i ∉ S) :
    ∃ j ∈ trueParents G w S i,
      maxShortestPathHops G w S i = maxShortestPathHops G w S j + 1 := by
  obtain ⟨l, hl, hlen⟩ := exists_isShortestPathToSource_length_eq_maxShortestPathHops hG i
  cases l with
  | nil => exact absurd rfl hl.1.1
  | cons u t =>
    have hu : u = i := by
      have hhead := hl.2.1
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact hhead
    subst hu
    obtain ⟨j, hj, hjt⟩ := (isShortestPathToSource_cons_iff_of_notMem G w S hi t).mp hl
    have htle := length_le_maxShortestPathHops_add_one hG hjt
    have hjlt := maxShortestPathHops_lt_of_mem_trueParents hG hj
    simp only [List.length_cons] at hlen
    exact ⟨j, hj, by omega⟩

/-- The effective diameter $\mathcal{D}(G)$ of the graph `G` (Definition 2):
the maximum number of nodes in any true-parent chain in `G`. -/
noncomputable def effectiveDiameter (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) : ℕ :=
  sSup {k : ℕ | ∃ l : List V, IsTrueParentChain G w S l ∧ l.length = k}

lemma effectiveDiameter_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) :
    effectiveDiameter G w S =
      sSup {k : ℕ | ∃ l : List V, IsTrueParentChain G w S l ∧ l.length = k} := by
  rfl

private lemma bddAbove_trueParentChainLengths {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) :
    BddAbove {k : ℕ | ∃ l : List V, IsTrueParentChain G w S l ∧ l.length = k} := by
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun k hk ↦ ?_⟩
  rcases hk with ⟨l, hl, rfl⟩
  exact (hl.length_le_card hG).2

/-- Every true-parent chain in `G` has length at most `effectiveDiameter G w S`. -/
theorem IsTrueParentChain.length_le_effectiveDiameter {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {l : List V}
    (hl : IsTrueParentChain G w S l) :
    l.length ≤ effectiveDiameter G w S :=
  le_csSup (bddAbove_trueParentChainLengths hG) ⟨l, hl, rfl⟩

/-- Under `IsDBMCGraph`, there exists a true-parent chain of length `effectiveDiameter G w S`. -/
theorem exists_isTrueParentChain_length_eq_effectiveDiameter {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) :
    ∃ l : List V, IsTrueParentChain G w S l ∧ l.length = effectiveDiameter G w S := by
  obtain ⟨s, _⟩ := hG.sources_nonempty
  have hne : {k : ℕ | ∃ l : List V, IsTrueParentChain G w S l ∧ l.length = k}.Nonempty :=
    ⟨1, [s], isTrueParentChain_singleton G w S s, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_trueParentChainLengths hG)

/-- For every vertex `i : V`, `maxShortestPathHops G w S i < effectiveDiameter G w S`
(Remark 1, line 417). -/
theorem maxShortestPathHops_lt_effectiveDiameter {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) (i : V) :
    maxShortestPathHops G w S i < effectiveDiameter G w S := by
  obtain ⟨l, hl, hlen⟩ := exists_isShortestPathToSource_length_eq_maxShortestPathHops hG i
  have hle := hl.1.length_le_effectiveDiameter hG
  omega

/-- Under `IsDBMCGraph`, the effective diameter is at least `2`. -/
theorem two_le_effectiveDiameter {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) :
    2 ≤ effectiveDiameter G w S := by
  obtain ⟨i, hi⟩ := hG.exists_notMem_sources
  have hpos := maxShortestPathHops_pos_of_notMem hG hi
  have hlt := maxShortestPathHops_lt_effectiveDiameter hG i
  omega

/-- Under `IsDBMCGraph`, the effective diameter is at most `Fintype.card V`. -/
theorem effectiveDiameter_le_card [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) :
    effectiveDiameter G w S ≤ Fintype.card V := by
  obtain ⟨l, hl, hlen⟩ := exists_isTrueParentChain_length_eq_effectiveDiameter hG
  rw [← hlen]
  exact (hl.length_le_card hG).2

/-- The effective diameter `effectiveDiameter G w S` is attained as
`maxShortestPathHops G w S i + 1` for some vertex `i : V`. -/
theorem exists_maxShortestPathHops_add_one_eq_effectiveDiameter {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) :
    ∃ i : V, maxShortestPathHops G w S i + 1 = effectiveDiameter G w S := by
  obtain ⟨l, hl, hlen⟩ := exists_isTrueParentChain_length_eq_effectiveDiameter hG
  obtain ⟨i, p, _, hp, hlp⟩ := hl.exists_isShortestPathToSource_le_length hG
  have hp_le := length_le_maxShortestPathHops_add_one hG hp
  have hi_lt := maxShortestPathHops_lt_effectiveDiameter hG i
  exact ⟨i, by omega⟩

/-- The $\ell$-th longest-shortest-path layer $\mathcal{F}_\ell$ (Definition 3): the set of
vertices whose longest shortest path to `S` has $\ell + 1$
nodes (i.e., `maxShortestPathHops G w S i = ℓ`). -/
def longestShortestPathLayer (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) (ℓ : ℕ) : Set V :=
  {i : V | maxShortestPathHops G w S i = ℓ}

lemma longestShortestPathLayer_def (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) (ℓ : ℕ) :
    longestShortestPathLayer G w S ℓ = {i : V | maxShortestPathHops G w S i = ℓ} := by
  rfl

@[simp, grind =]
lemma mem_longestShortestPathLayer_iff (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) (ℓ : ℕ) (i : V) :
    i ∈ longestShortestPathLayer G w S ℓ ↔ maxShortestPathHops G w S i = ℓ := by
  exact Iff.rfl

/-- Remark 1: the 0-th longest-shortest-path layer is the source set, $\mathcal{F}_0 = S$. -/
@[simp, grind =]
theorem longestShortestPathLayer_zero {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) :
    longestShortestPathLayer G w S 0 = S := by
  ext i
  simp [maxShortestPathHops_eq_zero_iff hG]

/-- Remark 1: for every $\ell \ge \mathcal{D}(G)$, the layer $\mathcal{F}_\ell$ is empty. -/
theorem longestShortestPathLayer_eq_empty_of_effectiveDiameter_le {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {ℓ : ℕ}
    (hℓ : effectiveDiameter G w S ≤ ℓ) :
    longestShortestPathLayer G w S ℓ = ∅ := by
  ext i
  simp only [mem_longestShortestPathLayer_iff, Set.mem_empty_iff_false, iff_false]
  have hlt := maxShortestPathHops_lt_effectiveDiameter hG i
  omega

/-- Remark 1: for every $\ell < \mathcal{D}(G)$, the layer $\mathcal{F}_\ell$ is nonempty. -/
theorem longestShortestPathLayer_nonempty {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {ℓ : ℕ} (hℓ : ℓ < effectiveDiameter G w S) :
    (longestShortestPathLayer G w S ℓ).Nonempty := by
  obtain ⟨i_max, hi_max⟩ := exists_maxShortestPathHops_add_one_eq_effectiveDiameter hG
  suffices ∀ k m, m + k = maxShortestPathHops G w S i_max →
      (longestShortestPathLayer G w S m).Nonempty from
    this (maxShortestPathHops G w S i_max - ℓ) ℓ (by omega)
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [Nat.add_zero] at hm
    exact ⟨i_max, hm.symm⟩
  | succ k ih =>
    intro m hm
    obtain ⟨u, hu⟩ := ih (m + 1) (by omega)
    rw [mem_longestShortestPathLayer_iff] at hu
    have huS : u ∉ S := by
      rw [← maxShortestPathHops_eq_zero_iff hG u]
      omega
    obtain ⟨j, _, hjeq⟩ := exists_mem_trueParents_maxShortestPathHops_eq hG huS
    refine ⟨j, ?_⟩
    rw [mem_longestShortestPathLayer_iff]
    omega

/-- Equation (4): the layers $\mathcal{F}_0, \dots, \mathcal{F}_{\mathcal{D}(G)-1}$
cover the entire vertex set $V$. -/
theorem biUnion_longestShortestPathLayer {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) :
    (⋃ ℓ < effectiveDiameter G w S, longestShortestPathLayer G w S ℓ) = Set.univ := by
  ext i
  simp [maxShortestPathHops_lt_effectiveDiameter hG i]

/-- Equation (4): distinct longest-shortest-path layers $\mathcal{F}_{\ell_1}$ and
$\mathcal{F}_{\ell_2}$ are disjoint. -/
theorem disjoint_longestShortestPathLayer (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≠ ℓ₂) :
    Disjoint (longestShortestPathLayer G w S ℓ₁) (longestShortestPathLayer G w S ℓ₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h (h1.symm.trans h2)

/-- Remark 1: every vertex $i \in \mathcal{F}_\ell$ with $\ell \ge 1$ has a true parent node
$j \in \mathcal{F}_{\ell - 1}$. -/
theorem exists_mem_trueParents_mem_longestShortestPathLayer {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {i : V} (hi : i ∈ longestShortestPathLayer G w S ℓ) :
    ∃ j ∈ trueParents G w S i, j ∈ longestShortestPathLayer G w S (ℓ - 1) := by
  rw [mem_longestShortestPathLayer_iff] at hi
  have hiS : i ∉ S := by
    rw [← maxShortestPathHops_eq_zero_iff hG i]
    omega
  obtain ⟨j, hj, hjeq⟩ := exists_mem_trueParents_maxShortestPathHops_eq hG hiS
  refine ⟨j, hj, ?_⟩
  rw [mem_longestShortestPathLayer_iff]
  omega

end TrueParentsAndLayers

section NonParentGainRatio

variable {V : Type*}

/-- Non-parent edge ratio condition Eq. (44): $\zeta \in (0, 1)$ bounds
$x_i / (x_l + w_{il}) \le \zeta$ for every vertex `i` and every neighbor `l ∈ N(i) \ P(i)`. -/
def IsNonParentGainRatio (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (ζ : ℝ) : Prop :=
  0 < ζ ∧ ζ < 1 ∧
    ∀ i l : V, G.Adj i l → l ∉ trueParents G w S i →
      sourceDist G w S i ≤ ζ * (sourceDist G w S l + w i l)

lemma isNonParentGainRatio_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (ζ : ℝ) :
    IsNonParentGainRatio G w S ζ = (0 < ζ ∧ ζ < 1 ∧
      ∀ i l : V, G.Adj i l → l ∉ trueParents G w S i →
        sourceDist G w S i ≤ ζ * (sourceDist G w S l + w i l)) := by
  rfl

@[grind =]
lemma isNonParentGainRatio_iff (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (ζ : ℝ) :
    IsNonParentGainRatio G w S ζ ↔ 0 < ζ ∧ ζ < 1 ∧
      ∀ i l : V, G.Adj i l → l ∉ trueParents G w S i →
        sourceDist G w S i ≤ ζ * (sourceDist G w S l + w i l) := by
  exact Iff.rfl

lemma IsNonParentGainRatio.pos {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V} {ζ : ℝ}
    (hζ : IsNonParentGainRatio G w S ζ) : 0 < ζ := hζ.1

lemma IsNonParentGainRatio.lt_one {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V} {ζ : ℝ}
    (hζ : IsNonParentGainRatio G w S ζ) : ζ < 1 := hζ.2.1

lemma IsNonParentGainRatio.le_mul {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V} {ζ : ℝ}
    (hζ : IsNonParentGainRatio G w S ζ) {i l : V} (hadj : G.Adj i l)
    (hnot : l ∉ trueParents G w S i) :
    sourceDist G w S i ≤ ζ * (sourceDist G w S l + w i l) :=
  hζ.2.2 i l hadj hnot

/-- On any finite DBMC graph, there exists $\zeta \in (0, 1)$ satisfying Eq. (44). -/
theorem exists_isNonParentGainRatio {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) :
    ∃ ζ : ℝ, IsNonParentGainRatio G w S ζ := by
  classical
  have : Finite V := hG.finite
  let : Fintype V := Fintype.ofFinite V
  let E : Finset (V × V) :=
    Finset.univ.filter fun p ↦ G.Adj p.1 p.2 ∧ p.2 ∉ trueParents G w S p.1
  let ratio : V × V → ℝ := fun p ↦ sourceDist G w S p.1 / (sourceDist G w S p.2 + w p.1 p.2)
  have hlt : ∀ p ∈ E, ratio p < 1 := by
    intro ⟨i, l⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hadj, hnot⟩
    have hden : 0 < sourceDist G w S l + w i l :=
      add_pos_of_nonneg_of_pos (sourceDist_nonneg hG l) (hG.isPosEdgeWeight.pos hadj)
    rw [div_lt_one hden]
    by_cases hi : i ∈ S
    · rwa [sourceDist_eq_zero_of_mem hG hi]
    · have hle := sourceDist_le_add_weight hG hadj
      have hne : sourceDist G w S i ≠ sourceDist G w S l + w i l :=
        fun heq ↦ hnot ⟨hi, hadj, heq⟩
      exact lt_of_le_of_ne hle hne
  let rmax : ℝ := if hE : E.Nonempty then E.sup' hE ratio else 0
  have hrmax_lt : rmax < 1 := by
    by_cases hE : E.Nonempty
    · simp only [rmax, dite_eq_left hE, Finset.sup'_lt_iff]
      exact hlt
    · simp only [rmax, dite_eq_right hE]
      norm_num
  refine ⟨max (1 / 2) rmax, by positivity, max_lt (by norm_num) hrmax_lt, fun i l hadj hnot ↦ ?_⟩
  have hden : 0 < sourceDist G w S l + w i l :=
    add_pos_of_nonneg_of_pos (sourceDist_nonneg hG l) (hG.isPosEdgeWeight.pos hadj)
  have hmem : (i, l) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hnot⟩
  have hE : E.Nonempty := ⟨(i, l), hmem⟩
  have hr : ratio (i, l) ≤ max (1 / 2) rmax := by
    have : ratio (i, l) ≤ rmax := by
      simp only [rmax, dite_eq_left hE]
      exact Finset.le_sup' ratio hmem
    exact this.trans (le_max_right _ _)
  exact (div_le_iff₀ hden).mp hr

end NonParentGainRatio

end Papers.arxiv_2405_08599
