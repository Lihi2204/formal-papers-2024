module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour, "A
   counterexample to the coarse Menger conjecture", arXiv:2401.06685,
   https://arxiv.org/abs/2401.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall

/-!
# Z-Incident Edge Subdivisions for Simple Graphs

This module develops general infrastructure for subdividing every edge incident with a specified
vertex subset `Z : Set V` in a simple graph `G : SimpleGraph V` into a path of length `m`
(containing `m - 1` internal vertices, for `2 ≤ m`, and isomorphic to `G` at `m = 1`).

1. **Incident-edge subtype and oriented endpoints**:
   `SimpleGraph.ZSubdivEdge` packages edges `e ∈ G.edgeSet` meeting `Z`, with noncomputable
   oriented endpoints `SimpleGraph.ZSubdivEdge.fst` and `SimpleGraph.ZSubdivEdge.snd`, smart
   constructor `SimpleGraph.ZSubdivEdge.ofAdj`, and endpoint/membership APIs.
2. **Subdivided vertex type, graph, and `m = 1` isomorphism**:
   `SimpleGraph.ZSubdivVertex`, `SimpleGraph.zSubdiv`, adjacency characterizations
   (`SimpleGraph.zSubdiv_adj_def`, `SimpleGraph.zSubdiv_adj_inl_inl`,
   `SimpleGraph.zSubdiv_adj_inl_inr`, `SimpleGraph.zSubdiv_adj_inr_inl`,
   `SimpleGraph.zSubdiv_adj_inr_inr`), and `SimpleGraph.zSubdivOneIso : G.zSubdiv Z 1 ≃g G`.
3. **Degree preservation (`2 ≤ m`)**:
   `SimpleGraph.zSubdiv_neighborSet_inr_encard`,
   `SimpleGraph.zSubdiv_neighborSet_inr_encard_le_three`,
   `SimpleGraph.zSubdiv_neighborSet_inl_encard`, and `SimpleGraph.zSubdiv_maxDegree_le`.
4. **Walk lifting and simple-path contraction**:
   `SimpleGraph.zSubdivLiftEdge`, `SimpleGraph.zSubdivLiftWalk`,
   `SimpleGraph.zSubdivLiftWalk_isPath`, `SimpleGraph.zSubdivLiftWalk_support_subset`,
   `SimpleGraph.zSubdiv_edist_le_two_of_nonZ`, and `SimpleGraph.exists_contractPath_of_isPath`.
5. **Metric lower bounds, dotted stars, and cut lemmas**:
   `SimpleGraph.edist_le_zSubdiv_edist`, `SimpleGraph.zSubdiv_exists_end_edist_lt_inr`,
   `SimpleGraph.dottedStar`, `SimpleGraph.zSubdiv_edist_ge_of_mem_Z_of_notMem_dottedStar`,
   `SimpleGraph.zSubdiv_exists_mem_Z_edist_le_of_notMem`, and
   `SimpleGraph.zSubdiv_exists_end_edist_le_of_inr`.
6. **Non-vacuity witnesses**:
   concrete verifications on `SimpleGraph.pathGraph 3` with `Z = {0}` and `m = 3`.

## Main declarations

* `SimpleGraph.ZSubdivEdge`, `SimpleGraph.ZSubdivEdge.ext`, `SimpleGraph.ZSubdivEdge.fst`,
  `SimpleGraph.ZSubdivEdge.snd`, `SimpleGraph.ZSubdivEdge.fst_ne_snd`,
  `SimpleGraph.ZSubdivEdge.adj_fst_snd`, `SimpleGraph.ZSubdivEdge.mk_fst_snd`,
  `SimpleGraph.ZSubdivEdge.fst_mem_Z_or_snd_mem_Z`, `SimpleGraph.ZSubdivEdge.ofAdj`,
  `SimpleGraph.ZSubdivEdge.val_ofAdj`.
* `SimpleGraph.ZSubdivVertex`, `SimpleGraph.zSubdiv`, `SimpleGraph.zSubdiv_adj_def`,
  `SimpleGraph.zSubdiv_adj_inl_inl`, `SimpleGraph.zSubdiv_adj_inl_inr`,
  `SimpleGraph.zSubdiv_adj_inr_inl`, `SimpleGraph.zSubdiv_adj_inr_inr`,
  `SimpleGraph.zSubdivOneIso`, `SimpleGraph.zSubdivOneIso_apply`,
  `SimpleGraph.zSubdivOneIso_symm_apply`.
* `SimpleGraph.zSubdiv_neighborSet_inr_encard`,
  `SimpleGraph.zSubdiv_neighborSet_inr_encard_le_three`,
  `SimpleGraph.zSubdiv_neighborSet_inl_encard`, `SimpleGraph.zSubdiv_maxDegree_le`.
* `SimpleGraph.zSubdivLiftEdge`, `SimpleGraph.zSubdivLiftEdge_isPath`,
  `SimpleGraph.zSubdivLiftEdge_support_subset`, `SimpleGraph.zSubdivLiftWalk`,
  `SimpleGraph.zSubdivLiftWalk_isPath`, `SimpleGraph.zSubdivLiftWalk_support_subset`,
  `SimpleGraph.zSubdiv_edist_le_two_of_nonZ`, `SimpleGraph.exists_contractPath_of_isPath`.
* `SimpleGraph.edist_le_zSubdiv_edist`, `SimpleGraph.zSubdiv_exists_end_edist_lt_inr`,
  `SimpleGraph.dottedStar`, `SimpleGraph.dottedStar_def`, `SimpleGraph.mem_dottedStar_iff`,
  `SimpleGraph.zSubdiv_edist_ge_of_mem_Z_of_notMem_dottedStar`,
  `SimpleGraph.zSubdiv_exists_mem_Z_edist_le_of_notMem`,
  `SimpleGraph.zSubdiv_exists_end_edist_le_of_inr`.
* `SimpleGraph.zSubdiv_pathGraph_three_deg_le_two_witness`,
  `SimpleGraph.zSubdiv_pathGraph_three_edist_ge_witness`,
  `SimpleGraph.zSubdiv_pathGraph_three_dottedStar_lt_witness`,
  `SimpleGraph.zSubdiv_pathGraph_three_liftWalk_isPath_witness`,
  `SimpleGraph.zSubdiv_pathGraph_three_contractPath_witness`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (lines 298–330 and
507–510):
* Subdividing every edge of a base graph incident with `Z` into paths of length `m` while
  preserving degree bounds (`zSubdiv`, `zSubdiv_maxDegree_le`).
* Path lifting, non-`Z` length-2 bridge preservation, and simple-path contraction
  (`zSubdivLiftWalk`, `zSubdiv_edist_le_two_of_nonZ`,
  `exists_contractPath_of_isPath`).
* Root-distance lower bounds, dotted stars, and `ℓ`-ball capture lemmas supporting
  `\label{countereasy}` and the deduction from `\label{counterbetter}`
  (`edist_le_zSubdiv_edist`, `zSubdiv_exists_end_edist_lt_inr`,
  `zSubdiv_edist_ge_of_mem_Z_of_notMem_dottedStar`,
  `zSubdiv_exists_mem_Z_edist_le_of_notMem`,
  `zSubdiv_exists_end_edist_le_of_inr`).
-/

@[expose] public section

namespace Papers.arxiv_2401_06685

open SimpleGraph

variable {V : Type*}

/-! ### 1. Incident-Edge Subtype and Oriented Endpoints -/

section ZSubdivEdgeSection

/-- The subtype of edges of `G` that have at least one endpoint in `Z`. -/
def ZSubdivEdge (G : SimpleGraph V) (Z : Set V) : Type _ :=
  { e : Sym2 V // e ∈ G.edgeSet ∧ ∃ z ∈ Z, z ∈ e }

namespace ZSubdivEdge

/-- Extensionality for `ZSubdivEdge`: equality holds if the underlying `Sym2 V` edges agree. -/
@[ext]
lemma ext {G : SimpleGraph V} {Z : Set V} {e₁ e₂ : ZSubdivEdge G Z} (h : e₁.1 = e₂.1) :
    e₁ = e₂ :=
  Subtype.ext h

/-- Decidable equality on `Z`-incident edges inherited from `Sym2 V`. -/
instance instDecidableEq {G : SimpleGraph V} {Z : Set V} [DecidableEq V] :
    DecidableEq (ZSubdivEdge G Z) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) ⟨fun h ↦ ext h, fun h ↦ congrArg (·.1) h⟩

/-- Finiteness of `Z`-incident edges when the ambient vertex type `V` is finite. -/
instance instFinite {G : SimpleGraph V} {Z : Set V} [Finite V] :
    Finite (ZSubdivEdge G Z) :=
  Finite.of_injective (·.1) (fun _ _ h ↦ ext h)

/-- The underlying unordered pair of `e : ZSubdivEdge G Z` belongs to `G.edgeSet`. -/
lemma mem_edgeSet {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) : e.1 ∈ G.edgeSet :=
  e.2.1

/-- Some vertex in `Z` belongs to `e.1`. -/
lemma exists_mem_Z {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) :
    ∃ z ∈ Z, z ∈ e.1 :=
  e.2.2

/-- Chosen first endpoint of a `Z`-incident edge `e`, given by `e.1.out.1`. -/
noncomputable def fst {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) : V :=
  e.1.out.1

/-- Chosen second endpoint of a `Z`-incident edge `e`, given by `e.1.out.2`. -/
noncomputable def snd {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) : V :=
  e.1.out.2

/-- Definitional expansion of `ZSubdivEdge.fst`. -/
lemma fst_def {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) :
    e.fst = e.1.out.1 := rfl

/-- Definitional expansion of `ZSubdivEdge.snd`. -/
lemma snd_def {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) :
    e.snd = e.1.out.2 := rfl

/-- Reconstructing `e.1` from its chosen oriented endpoints `e.fst` and `e.snd`. -/
@[simp]
lemma mk_fst_snd {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) :
    s(e.fst, e.snd) = e.1 :=
  Sym2.mk_fst_out_snd_out e.1

/-- The chosen oriented endpoints `e.fst` and `e.snd` are adjacent in `G`. -/
theorem adj_fst_snd {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) :
    G.Adj e.fst e.snd := by
  have hadj : e.1 ∈ G.edgeSet := e.mem_edgeSet
  rwa [← e.mk_fst_snd, G.mem_edgeSet] at hadj

/-- The chosen oriented endpoints `e.fst` and `e.snd` are distinct. -/
theorem fst_ne_snd {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) :
    e.fst ≠ e.snd :=
  e.adj_fst_snd.ne

/-- The first endpoint `e.fst` lies in `e.1`. -/
lemma fst_mem {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) : e.fst ∈ e.1 :=
  Sym2.out_fst_mem e.1

/-- The second endpoint `e.snd` lies in `e.1`. -/
lemma snd_mem {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) : e.snd ∈ e.1 :=
  Sym2.out_snd_mem e.1

/-- Membership in `e.1` is equivalent to equaling `e.fst` or `e.snd`. -/
lemma mem_iff {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) (x : V) :
    x ∈ e.1 ↔ x = e.fst ∨ x = e.snd := by
  rw [← e.mk_fst_snd, Sym2.mem_iff]

/-- At least one of `e.fst` or `e.snd` lies in `Z`. -/
theorem fst_mem_Z_or_snd_mem_Z {G : SimpleGraph V} {Z : Set V} (e : ZSubdivEdge G Z) :
    e.fst ∈ Z ∨ e.snd ∈ Z := by
  obtain ⟨z, hz, hze⟩ := e.exists_mem_Z
  rw [e.mem_iff] at hze
  rcases hze with rfl | rfl
  · exact Or.inl hz
  · exact Or.inr hz

/-- Smart constructor building a `ZSubdivEdge G Z` from an adjacency `G.Adj u v` and a witness
that `u ∈ Z ∨ v ∈ Z`. -/
def ofAdj (G : SimpleGraph V) (Z : Set V) {u v : V} (h : G.Adj u v) (hz : u ∈ Z ∨ v ∈ Z) :
    ZSubdivEdge G Z :=
  ⟨s(u, v), G.mem_edgeSet.mpr h, by
    rcases hz with hu | hv
    · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
    · exact ⟨v, hv, Sym2.mem_mk_right u v⟩⟩

/-- Underlying `Sym2 V` value of `SimpleGraph.ZSubdivEdge.ofAdj`. -/
@[simp, grind =]
lemma val_ofAdj (G : SimpleGraph V) (Z : Set V) {u v : V} (h : G.Adj u v)
    (hz : u ∈ Z ∨ v ∈ Z) :
    (ofAdj G Z h hz).1 = s(u, v) :=
  rfl

end ZSubdivEdge

private lemma sym2_other_eq_of_mk_eq {α : Type*} {a b c d : α} (hne : a ≠ b)
    (h : s(a, b) = s(c, d)) (hc : c = a) : d = b := by
  subst hc
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, hbd⟩ | ⟨_, hba⟩
  · exact hbd.symm
  · exact False.elim (hne hba.symm)

/-- Given `h : G.Adj u v` and `he : e.1 = s(u, v)`, characterizes `e.snd` and `e.fst` depending on
whether `e.fst = u`. -/
lemma ZSubdivEdge.endpoints_of_mk_eq {G : SimpleGraph V} {Z : Set V}
    {e : ZSubdivEdge G Z} {u v : V} (h : G.Adj u v) (he : e.1 = s(u, v)) :
    (e.fst = u → e.snd = v) ∧ (e.fst ≠ u → e.fst = v ∧ e.snd = u) := by
  have hmk : s(u, v) = s(e.fst, e.snd) := he.symm.trans e.mk_fst_snd.symm
  refine ⟨fun h1 ↦ sym2_other_eq_of_mk_eq h.ne hmk h1, fun h1 ↦ ?_⟩
  have hu : u ∈ e.1 := he ▸ Sym2.mem_mk_left u v
  rw [e.mem_iff] at hu
  have h2 : u = e.snd := hu.resolve_left (fun hu1 ↦ h1 hu1.symm)
  have hv : v ∈ e.1 := he ▸ Sym2.mem_mk_right u v
  rw [e.mem_iff] at hv
  have h1' : e.fst = v := (hv.resolve_right (fun hv2 ↦ h.ne (h2.trans hv2.symm))).symm
  exact ⟨h1', h2.symm⟩

end ZSubdivEdgeSection

/-! ### 2. Subdivided Vertex Type, Graph, and `m = 1` Isomorphism -/

section ZSubdivDef

/-- The vertex type of the `m`-subdivision of `Z`-incident edges of `G`: original vertices `V`
together with `m - 1` internal vertices per `Z`-incident edge. -/
abbrev ZSubdivVertex (G : SimpleGraph V) (Z : Set V) (m : ℕ) : Type _ :=
  V ⊕ (ZSubdivEdge G Z × Fin (m - 1))

/-- The simple graph obtained from `G` by replacing every edge with at least one endpoint in `Z`
by a path of length `m` (with `m - 1` internal vertices) when `2 ≤ m`. When `m = 1`, `zSubdiv G Z 1`
is isomorphic to `G`; when `m = 0`, it has no edges. -/
def zSubdiv (G : SimpleGraph V) (Z : Set V) (m : ℕ) : SimpleGraph (ZSubdivVertex G Z m) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => (m = 1 ∧ G.Adj u v) ∨ (2 ≤ m ∧ G.Adj u v ∧ u ∉ Z ∧ v ∉ Z)
    | Sum.inl u, Sum.inr (e, i) =>
      2 ≤ m ∧ ((u = e.fst ∧ i.1 = 0) ∨ (u = e.snd ∧ i.1 + 2 = m))
    | Sum.inr (e, i), Sum.inl u =>
      2 ≤ m ∧ ((u = e.fst ∧ i.1 = 0) ∨ (u = e.snd ∧ i.1 + 2 = m))
    | Sum.inr (e₁, i₁), Sum.inr (e₂, i₂) =>
      2 ≤ m ∧ e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)
  symm := ⟨fun x y h ↦ by
    rcases x with u | ⟨e₁, i₁⟩ <;> rcases y with v | ⟨e₂, i₂⟩
    · rcases h with ⟨hm1, hadj⟩ | ⟨hm2, hadj, hu, hv⟩
      · exact Or.inl ⟨hm1, hadj.symm⟩
      · exact Or.inr ⟨hm2, hadj.symm, hv, hu⟩
    · exact h
    · exact h
    · exact ⟨h.1, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | ⟨e, i⟩
    · rcases h with ⟨_, hadj⟩ | ⟨_, hadj, _⟩ <;> exact G.loopless.irrefl u hadj
    · omega⟩

/-- Definitional expansion of adjacency in `zSubdiv G Z m`. -/
lemma zSubdiv_adj_def (G : SimpleGraph V) (Z : Set V) (m : ℕ) (x y : ZSubdivVertex G Z m) :
    (zSubdiv G Z m).Adj x y =
      match x, y with
      | Sum.inl u, Sum.inl v => (m = 1 ∧ G.Adj u v) ∨ (2 ≤ m ∧ G.Adj u v ∧ u ∉ Z ∧ v ∉ Z)
      | Sum.inl u, Sum.inr (e, i) =>
        2 ≤ m ∧ ((u = e.fst ∧ i.1 = 0) ∨ (u = e.snd ∧ i.1 + 2 = m))
      | Sum.inr (e, i), Sum.inl u =>
        2 ≤ m ∧ ((u = e.fst ∧ i.1 = 0) ∨ (u = e.snd ∧ i.1 + 2 = m))
      | Sum.inr (e₁, i₁), Sum.inr (e₂, i₂) =>
        2 ≤ m ∧ e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) :=
  rfl

/-- Adjacency characterization between two original vertices `Sum.inl u` and `Sum.inl v` in
`zSubdiv G Z m`. -/
@[simp, grind =]
lemma zSubdiv_adj_inl_inl {G : SimpleGraph V} {Z : Set V} {m : ℕ} {u v : V} :
    (zSubdiv G Z m).Adj (Sum.inl u) (Sum.inl v) ↔
      (m = 1 ∧ G.Adj u v) ∨ (2 ≤ m ∧ G.Adj u v ∧ u ∉ Z ∧ v ∉ Z) := by
  simp [zSubdiv_adj_def]

/-- Adjacency characterization between `Sum.inl u` and `Sum.inr (e, i)` in `zSubdiv G Z m`. -/
@[simp, grind =]
lemma zSubdiv_adj_inl_inr {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    {u : V} {e : ZSubdivEdge G Z} {i : Fin (m - 1)} :
    (zSubdiv G Z m).Adj (Sum.inl u) (Sum.inr (e, i)) ↔
      2 ≤ m ∧ ((u = e.fst ∧ i.1 = 0) ∨ (u = e.snd ∧ i.1 + 2 = m)) := by
  simp [zSubdiv_adj_def]

/-- Adjacency characterization between `Sum.inr (e, i)` and `Sum.inl u` in `zSubdiv G Z m`. -/
@[simp, grind =]
lemma zSubdiv_adj_inr_inl {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    {e : ZSubdivEdge G Z} {i : Fin (m - 1)} {u : V} :
    (zSubdiv G Z m).Adj (Sum.inr (e, i)) (Sum.inl u) ↔
      2 ≤ m ∧ ((u = e.fst ∧ i.1 = 0) ∨ (u = e.snd ∧ i.1 + 2 = m)) := by
  simp [zSubdiv_adj_def]

/-- Adjacency characterization between two internal subdivision vertices in `zSubdiv G Z m`. -/
@[simp, grind =]
lemma zSubdiv_adj_inr_inr {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    {e₁ e₂ : ZSubdivEdge G Z} {i₁ i₂ : Fin (m - 1)} :
    (zSubdiv G Z m).Adj (Sum.inr (e₁, i₁)) (Sum.inr (e₂, i₂)) ↔
      2 ≤ m ∧ e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) := by
  simp [zSubdiv_adj_def]

/-- At `m = 1`, `zSubdiv G Z 1` is canonically isomorphic to `G`. -/
def zSubdivOneIso (G : SimpleGraph V) (Z : Set V) : zSubdiv G Z 1 ≃g G where
  toFun
    | Sum.inl u => u
    | Sum.inr (_, i) => Fin.elim0 i
  invFun := Sum.inl
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr (_, i) => Fin.elim0 i
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with u | ⟨_, i⟩
    · rcases b with v | ⟨_, j⟩
      · simp [zSubdiv_adj_def]
      · exact Fin.elim0 j
    · exact Fin.elim0 i

/-- Evaluation of `zSubdivOneIso` on `Sum.inl u`. -/
@[simp]
lemma zSubdivOneIso_apply (G : SimpleGraph V) (Z : Set V) (u : V) :
    zSubdivOneIso G Z (Sum.inl u) = u :=
  rfl

/-- Evaluation of `(zSubdivOneIso G Z).symm`. -/
@[simp]
lemma zSubdivOneIso_symm_apply (G : SimpleGraph V) (Z : Set V) (u : V) :
    (zSubdivOneIso G Z).symm u = Sum.inl u :=
  rfl

end ZSubdivDef

/-! ### 3. Degree Preservation (`2 ≤ m`) -/

section DegreePreservation

/-- For `2 ≤ m`, the neighbor set of `Sum.inl v` in `zSubdiv G Z m` bijects onto
`G.neighborSet v`. -/
private noncomputable def zSubdivNeighborInlEquiv (G : SimpleGraph V) (Z : Set V) {m : ℕ}
    (hm : 2 ≤ m) (v : V) :
    (zSubdiv G Z m).neighborSet (Sum.inl v) ≃ G.neighborSet v where
  toFun
    | ⟨Sum.inl w, hw⟩ =>
      ⟨w, by
        rcases zSubdiv_adj_inl_inl.mp hw with ⟨hm1, _⟩ | ⟨_, hadj, _⟩
        · omega
        · exact hadj⟩
    | ⟨Sum.inr (e, i), hi⟩ =>
      let _ := Classical.decEq V
      if h1 : v = e.fst then
        ⟨e.snd, h1 ▸ e.adj_fst_snd⟩
      else
        ⟨e.fst, by
          have hv2 : v = e.snd := by
            rcases (zSubdiv_adj_inl_inr.mp hi).2 with ⟨hu1, _⟩ | ⟨hu2, _⟩
            · exact False.elim (h1 hu1)
            · exact hu2
          exact hv2 ▸ e.adj_fst_snd.symm⟩
  invFun
    | ⟨w, hw⟩ =>
      let _ := Classical.decPred (· ∈ Z)
      let _ := Classical.decEq V
      if hZ : v ∈ Z ∨ w ∈ Z then
        let e := ZSubdivEdge.ofAdj G Z hw hZ
        if h1 : e.fst = v then
          ⟨Sum.inr (e, ⟨0, by omega⟩),
            zSubdiv_adj_inl_inr.mpr ⟨hm, Or.inl ⟨h1.symm, rfl⟩⟩⟩
        else
          have hv2 : v = e.snd :=
            ((ZSubdivEdge.endpoints_of_mk_eq hw (ZSubdivEdge.val_ofAdj G Z hw hZ)).2 h1).2.symm
          ⟨Sum.inr (e, ⟨m - 2, by omega⟩),
            zSubdiv_adj_inl_inr.mpr ⟨hm, Or.inr ⟨hv2, by dsimp; omega⟩⟩⟩
      else
        ⟨Sum.inl w, zSubdiv_adj_inl_inl.mpr (Or.inr ⟨hm, hw, not_or.mp hZ⟩)⟩
  left_inv x := by
    let _ := Classical.decPred (· ∈ Z)
    let _ := Classical.decEq V
    rcases x with ⟨w | ⟨e, i⟩, hx⟩
    · rcases zSubdiv_adj_inl_inl.mp hx with ⟨hm1, _⟩ | ⟨_, _, hv, hw⟩
      · omega
      · have hnot : ¬ (v ∈ Z ∨ w ∈ Z) := fun h ↦ h.elim hv hw
        dsimp only
        rw [dite_eq_right hnot]
    · have hne : e.fst ≠ e.snd := e.fst_ne_snd
      have hx' := (zSubdiv_adj_inl_inr.mp hx).2
      apply Subtype.ext
      dsimp only
      by_cases h1 : v = e.fst
      · have hi0 : i.1 = 0 := by
          rcases hx' with ⟨_, h0⟩ | ⟨hv2, _⟩
          · exact h0
          · exact False.elim (hne (h1.symm.trans hv2))
        have hZ : v ∈ Z ∨ e.snd ∈ Z := h1 ▸ e.fst_mem_Z_or_snd_mem_Z
        have hadj : G.Adj v e.snd := h1 ▸ e.adj_fst_snd
        have he_eq : ZSubdivEdge.ofAdj G Z hadj hZ = e := by
          apply ZSubdivEdge.ext
          rw [ZSubdivEdge.val_ofAdj, h1, e.mk_fst_snd]
        have h1' : (ZSubdivEdge.ofAdj G Z hadj hZ).fst = v := by
          rw [he_eq]
          exact h1.symm
        rw [dite_eq_left h1]
        dsimp only
        rw [dite_eq_left hZ, dite_eq_left h1']
        exact congrArg Sum.inr (Prod.ext he_eq (Fin.ext hi0.symm))
      · have h2 : v = e.snd ∧ i.1 + 2 = m := hx'.resolve_left fun h ↦ h1 h.1
        have hZ : v ∈ Z ∨ e.fst ∈ Z :=
          (or_comm.mp e.fst_mem_Z_or_snd_mem_Z).imp_left (h2.1 ▸ ·)
        have hadj : G.Adj v e.fst := h2.1 ▸ e.adj_fst_snd.symm
        have he_eq : ZSubdivEdge.ofAdj G Z hadj hZ = e := by
          apply ZSubdivEdge.ext
          rw [ZSubdivEdge.val_ofAdj, h2.1, Sym2.eq_swap, e.mk_fst_snd]
        have h1' : (ZSubdivEdge.ofAdj G Z hadj hZ).fst ≠ v := by
          rw [he_eq]
          exact Ne.symm h1
        rw [dite_eq_right h1]
        dsimp only
        rw [dite_eq_left hZ, dite_eq_right h1']
        exact congrArg Sum.inr (Prod.ext he_eq (Fin.ext (by dsimp; omega)))
  right_inv x := by
    let _ := Classical.decPred (· ∈ Z)
    let _ := Classical.decEq V
    rcases x with ⟨w, hw⟩
    by_cases hZ : v ∈ Z ∨ w ∈ Z
    · dsimp only
      rw [dite_eq_left hZ]
      split_ifs with h1
      · have h2 :=
          (ZSubdivEdge.endpoints_of_mk_eq hw (ZSubdivEdge.val_ofAdj G Z hw hZ)).1 h1
        dsimp only
        rw [dite_eq_left h1.symm]
        exact Subtype.ext h2
      · have hpair :=
          (ZSubdivEdge.endpoints_of_mk_eq hw (ZSubdivEdge.val_ofAdj G Z hw hZ)).2 h1
        have hv1 : v ≠ (ZSubdivEdge.ofAdj G Z hw hZ).fst := Ne.symm h1
        dsimp only
        rw [dite_eq_right hv1]
        exact Subtype.ext hpair.1
    · dsimp only
      rw [dite_eq_right hZ]

/-- For `2 ≤ m`, every internal subdivision vertex `Sum.inr p` has `encard` degree exactly `2` in
`zSubdiv G Z m`. -/
theorem zSubdiv_neighborSet_inr_encard {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    (hm : 2 ≤ m) (p : ZSubdivEdge G Z × Fin (m - 1)) :
    ((zSubdiv G Z m).neighborSet (Sum.inr p)).encard = 2 := by
  rcases p with ⟨e, i⟩
  let leftNbr : ZSubdivVertex G Z m :=
    if h0 : i.1 = 0 then Sum.inl e.fst
    else Sum.inr (e, ⟨i.1 - 1, by omega⟩)
  let rightNbr : ZSubdivVertex G Z m :=
    if hm2 : i.1 + 2 = m then Sum.inl e.snd
    else Sum.inr (e, ⟨i.1 + 1, by omega⟩)
  have hne : leftNbr ≠ rightNbr := by
    by_cases h0 : i.1 = 0 <;> by_cases hm2 : i.1 + 2 = m
    · dsimp only [leftNbr, rightNbr]
      rw [dite_eq_left h0, dite_eq_left hm2]
      exact fun h ↦ e.fst_ne_snd (Sum.inl.inj h)
    · dsimp only [leftNbr, rightNbr]
      rw [dite_eq_left h0, dite_eq_right hm2]
      exact fun h ↦ by cases h
    · dsimp only [leftNbr, rightNbr]
      rw [dite_eq_right h0, dite_eq_left hm2]
      exact fun h ↦ by cases h
    · dsimp only [leftNbr, rightNbr]
      rw [dite_eq_right h0, dite_eq_right hm2]
      simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, true_and]
      omega
  have hleft_mem : leftNbr ∈ (zSubdiv G Z m).neighborSet (Sum.inr (e, i)) := by
    by_cases h0 : i.1 = 0
    · dsimp only [leftNbr]
      rw [dite_eq_left h0, mem_neighborSet, zSubdiv_adj_inr_inl]
      exact ⟨hm, Or.inl ⟨rfl, h0⟩⟩
    · dsimp only [leftNbr]
      rw [dite_eq_right h0, mem_neighborSet, zSubdiv_adj_inr_inr]
      exact ⟨hm, rfl, Or.inr (by dsimp; omega)⟩
  have hright_mem : rightNbr ∈ (zSubdiv G Z m).neighborSet (Sum.inr (e, i)) := by
    by_cases hm2 : i.1 + 2 = m
    · dsimp only [rightNbr]
      rw [dite_eq_left hm2, mem_neighborSet, zSubdiv_adj_inr_inl]
      exact ⟨hm, Or.inr ⟨rfl, hm2⟩⟩
    · dsimp only [rightNbr]
      rw [dite_eq_right hm2, mem_neighborSet, zSubdiv_adj_inr_inr]
      exact ⟨hm, rfl, Or.inl rfl⟩
  have heq : (zSubdiv G Z m).neighborSet (Sum.inr (e, i)) = ({leftNbr, rightNbr} : Set _) := by
    ext w
    constructor
    · intro hw
      rcases w with u | ⟨e', j⟩
      · rw [mem_neighborSet, zSubdiv_adj_inr_inl] at hw
        rcases hw.2 with ⟨rfl, h0⟩ | ⟨rfl, hm2⟩
        · exact Or.inl (by dsimp only [leftNbr]; rw [dite_eq_left h0])
        · exact Or.inr (by dsimp only [rightNbr]; rw [dite_eq_left hm2]; rfl)
      · rw [mem_neighborSet, zSubdiv_adj_inr_inr] at hw
        rcases hw.2 with ⟨rfl, hij | hji⟩
        · have hm2 : i.1 + 2 ≠ m := by omega
          refine Or.inr ?_
          dsimp only [rightNbr]
          rw [dite_eq_right hm2, Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq]
          exact ⟨rfl, Fin.ext hij.symm⟩
        · have h0 : i.1 ≠ 0 := by omega
          refine Or.inl ?_
          dsimp only [leftNbr]
          rw [dite_eq_right h0, Sum.inr.injEq, Prod.mk.injEq]
          exact ⟨rfl, Fin.ext (by dsimp; omega)⟩
    · rintro (rfl | rfl)
      · exact hleft_mem
      · exact hright_mem
  rw [heq, Set.encard_pair hne]

/-- For `2 ≤ m`, every internal subdivision vertex `Sum.inr p` has `encard` degree at most `3`. -/
theorem zSubdiv_neighborSet_inr_encard_le_three {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    (hm : 2 ≤ m) (p : ZSubdivEdge G Z × Fin (m - 1)) :
    ((zSubdiv G Z m).neighborSet (Sum.inr p)).encard ≤ 3 :=
  (zSubdiv_neighborSet_inr_encard hm p).le.trans (Nat.cast_le.mpr (by decide))

/-- For `2 ≤ m`, the `encard` degree of an original vertex `Sum.inl v` in `zSubdiv G Z m` equals
`(G.neighborSet v).encard`. -/
theorem zSubdiv_neighborSet_inl_encard (G : SimpleGraph V) (Z : Set V) {m : ℕ}
    (hm : 2 ≤ m) (v : V) :
    ((zSubdiv G Z m).neighborSet (Sum.inl v)).encard = (G.neighborSet v).encard :=
  Set.encard_congr (zSubdivNeighborInlEquiv G Z hm v)

/-- If every vertex of `G` has `encard` degree at most `Δ` and `2 ≤ Δ`, then every vertex of
`zSubdiv G Z m` also has `encard` degree at most `Δ` (for every `m : ℕ`). -/
theorem zSubdiv_maxDegree_le (G : SimpleGraph V) (Z : Set V) (m : ℕ) {Δ : ℕ}
    (hΔ : ∀ v : V, (G.neighborSet v).encard ≤ Δ) (h2 : 2 ≤ Δ) :
    ∀ x : ZSubdivVertex G Z m, ((zSubdiv G Z m).neighborSet x).encard ≤ Δ := by
  intro x
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · have hm_eq : m = 0 := by omega
    subst hm_eq
    have hbot : (zSubdiv G Z 0).neighborSet x = ∅ := by
      ext y
      rcases x with u | ⟨_, i⟩ <;> rcases y with v | ⟨_, j⟩ <;> simp [zSubdiv_adj_def]
    rw [hbot, Set.encard_empty]
    exact zero_le
  · rcases x with v | ⟨_, i⟩
    · have hcongr : (zSubdiv G Z 1).neighborSet (Sum.inl v) ≃ G.neighborSet v :=
        (zSubdivOneIso G Z).mapNeighborSet (Sum.inl v)
      rw [Set.encard_congr hcongr]
      exact hΔ v
    · exact Fin.elim0 i
  · rcases x with v | p
    · rw [zSubdiv_neighborSet_inl_encard G Z hm2 v]
      exact hΔ v
    · exact (zSubdiv_neighborSet_inr_encard hm2 p).le.trans (Nat.cast_le.mpr h2)

end DegreePreservation

/-! ### 4. Walk Lifting, Short Non-`Z` Bridges, and Simple-Path Contraction -/

section WalkLiftingAndContraction

/-- Tail walk along internal subdivision vertices `k, k + 1, ..., m - 2` of edge `e` ending at
`Sum.inl e.snd`. -/
private noncomputable def subdivEdgeTail {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    (e : ZSubdivEdge G Z) :
    ∀ (d k : ℕ) (hk : k < m - 1), k + d + 2 = m →
      (zSubdiv G Z m).Walk (Sum.inr (e, ⟨k, hk⟩)) (Sum.inl e.snd)
  | 0, k, hk, hsum =>
    Walk.cons (zSubdiv_adj_inr_inl.mpr ⟨by omega, Or.inr ⟨rfl, hsum⟩⟩) Walk.nil
  | d + 1, k, hk, hsum =>
    have hk1 : k + 1 < m - 1 := by omega
    Walk.cons (zSubdiv_adj_inr_inr.mpr ⟨by omega, rfl, Or.inl rfl⟩)
      (subdivEdgeTail e d (k + 1) hk1 (by omega))

private lemma mem_subdivEdgeTail_support_iff {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    (e : ZSubdivEdge G Z) :
    ∀ (d k : ℕ) (hk : k < m - 1) (hsum : k + d + 2 = m) (w : ZSubdivVertex G Z m),
      w ∈ (subdivEdgeTail e d k hk hsum).support ↔
        w = Sum.inl e.snd ∨ ∃ j : Fin (m - 1), k ≤ j.1 ∧ w = Sum.inr (e, j)
  | 0, k, hk, hsum, w => by
    simp only [subdivEdgeTail, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr ⟨⟨k, hk⟩, le_rfl, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hkj, rfl⟩)
      · exact Or.inr rfl
      · have hjlt : j.1 < m - 1 := j.isLt
        have hkj' : k ≤ j.1 := hkj
        have hjk_val : j.1 = k := by omega
        exact Or.inl (congrArg (fun a ↦ Sum.inr (e, a)) (Fin.ext hjk_val))
  | d + 1, k, hk, hsum, w => by
    simp only [subdivEdgeTail, Walk.support_cons, List.mem_cons]
    rw [mem_subdivEdgeTail_support_iff e d (k + 1) (by omega) (by omega) w]
    constructor
    · rintro (rfl | h | ⟨j, hkj, rfl⟩)
      · exact Or.inr ⟨⟨k, hk⟩, le_rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, rfl⟩
    · rintro (rfl | ⟨j, hkj, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · rcases Nat.eq_or_lt_of_le hkj with h | h
        · have hjk : j = ⟨k, hk⟩ := Fin.ext h.symm
          exact Or.inl (congrArg (fun a ↦ Sum.inr (e, a)) hjk)
        · exact Or.inr (Or.inr ⟨j, h, rfl⟩)

private lemma subdivEdgeTail_isPath {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    (e : ZSubdivEdge G Z) :
    ∀ (d k : ℕ) (hk : k < m - 1) (hsum : k + d + 2 = m),
      (subdivEdgeTail e d k hk hsum).IsPath
  | 0, k, hk, hsum => Walk.IsPath.cons Walk.IsPath.nil (by simp)
  | d + 1, k, hk, hsum => by
    refine Walk.IsPath.cons (subdivEdgeTail_isPath e d (k + 1) (by omega) (by omega)) ?_
    rw [mem_subdivEdgeTail_support_iff]
    rintro (h | ⟨j, hkj, hj⟩)
    · cases h
    · have := Fin.mk.inj ((Prod.mk.inj (Sum.inr.inj hj)).2)
      omega

/-- For `2 ≤ m` and `e : ZSubdivEdge G Z`, the canonical subdivided path of length `m` in
`zSubdiv G Z m` from `Sum.inl e.fst` to `Sum.inl e.snd`. -/
private noncomputable def subdivEdgePath {G : SimpleGraph V} {Z : Set V} {m : ℕ} (hm : 2 ≤ m)
    (e : ZSubdivEdge G Z) :
    (zSubdiv G Z m).Walk (Sum.inl e.fst) (Sum.inl e.snd) :=
  Walk.cons (zSubdiv_adj_inl_inr.mpr ⟨hm, Or.inl ⟨rfl, rfl⟩⟩)
    (subdivEdgeTail e (m - 2) 0 (by omega) (by omega))

private lemma subdivEdgePath_isPath {G : SimpleGraph V} {Z : Set V} {m : ℕ} (hm : 2 ≤ m)
    (e : ZSubdivEdge G Z) : (subdivEdgePath hm e).IsPath := by
  refine Walk.IsPath.cons (subdivEdgeTail_isPath e (m - 2) 0 (by omega) (by omega)) ?_
  rw [mem_subdivEdgeTail_support_iff]
  rintro (h | ⟨_, _, h⟩)
  · exact e.fst_ne_snd (Sum.inl.inj h)
  · cases h

private lemma mem_subdivEdgePath_support_iff {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    (hm : 2 ≤ m) (e : ZSubdivEdge G Z) (w : ZSubdivVertex G Z m) :
    w ∈ (subdivEdgePath hm e).support ↔
      w = Sum.inl e.fst ∨ w = Sum.inl e.snd ∨ ∃ i : Fin (m - 1), w = Sum.inr (e, i) := by
  simp only [subdivEdgePath, Walk.support_cons, List.mem_cons, mem_subdivEdgeTail_support_iff,
    Nat.zero_le, true_and]

end WalkLiftingAndContraction

end Papers.arxiv_2401_06685

end

public section

namespace Papers.arxiv_2401_06685

open SimpleGraph

variable {V : Type*}

/-- For `1 ≤ m`, lifts a single edge `h : G.Adj u v` to a simple path in `zSubdiv G Z m` from
`Sum.inl u` to `Sum.inl v`. -/
noncomputable def zSubdivLiftEdge (G : SimpleGraph V) (Z : Set V) (m : ℕ) (hm : 1 ≤ m)
    {u v : V} (h : G.Adj u v) : (zSubdiv G Z m).Walk (Sum.inl u) (Sum.inl v) :=
  let _ := Classical.decPred (· ∈ Z)
  let _ := Classical.decEq V
  if hm1 : m = 1 then
    Adj.toWalk (zSubdiv_adj_inl_inl.mpr (Or.inl ⟨hm1, h⟩))
  else if hZ : u ∈ Z ∨ v ∈ Z then
    let e := ZSubdivEdge.ofAdj G Z h hZ
    if h1 : e.fst = u then
      (subdivEdgePath (by omega : 2 ≤ m) e).copy (congrArg Sum.inl h1)
        (congrArg Sum.inl
          ((ZSubdivEdge.endpoints_of_mk_eq h (ZSubdivEdge.val_ofAdj G Z h hZ)).1 h1))
    else
      have hpair := (ZSubdivEdge.endpoints_of_mk_eq h (ZSubdivEdge.val_ofAdj G Z h hZ)).2 h1
      ((subdivEdgePath (by omega : 2 ≤ m) e).reverse).copy
        (congrArg Sum.inl hpair.2) (congrArg Sum.inl hpair.1)
  else
    Adj.toWalk (zSubdiv_adj_inl_inl.mpr (Or.inr ⟨by omega, h, not_or.mp hZ⟩))

end Papers.arxiv_2401_06685

end

@[expose] public section

namespace Papers.arxiv_2401_06685

open SimpleGraph

variable {V : Type*}

section WalkLiftingAndContraction

/-- Every lifted edge walk `zSubdivLiftEdge G Z m hm h` is a simple path. -/
theorem zSubdivLiftEdge_isPath (G : SimpleGraph V) (Z : Set V) (m : ℕ) (hm : 1 ≤ m)
    {u v : V} (h : G.Adj u v) : (zSubdivLiftEdge G Z m hm h).IsPath := by
  let _ := Classical.decPred (· ∈ Z)
  let _ := Classical.decEq V
  dsimp only [zSubdivLiftEdge]
  split_ifs
  · exact Adj.isPath_toWalk _
  · exact (Walk.isPath_copy _ _ _).mpr (subdivEdgePath_isPath _ _)
  · exact (Walk.isPath_copy _ _ _).mpr (subdivEdgePath_isPath _ _).reverse
  · exact Adj.isPath_toWalk _

/-- Support characterization for `zSubdivLiftEdge`: every vertex is `Sum.inl u`,
`Sum.inl v`, or `Sum.inr (e, i)` with `e.1 = s(u, v)`. -/
theorem zSubdivLiftEdge_support_subset (G : SimpleGraph V) (Z : Set V) (m : ℕ) (hm : 1 ≤ m)
    {u v : V} (h : G.Adj u v) {w : ZSubdivVertex G Z m}
    (hw : w ∈ (zSubdivLiftEdge G Z m hm h).support) :
    w = Sum.inl u ∨ w = Sum.inl v ∨
      ∃ (e : ZSubdivEdge G Z) (i : Fin (m - 1)), w = Sum.inr (e, i) ∧ e.1 = s(u, v) := by
  let _ := Classical.decPred (· ∈ Z)
  let _ := Classical.decEq V
  dsimp only [zSubdivLiftEdge] at hw
  split_ifs at hw with hm1 hZ h1
  · simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp
  · have h2 := (ZSubdivEdge.endpoints_of_mk_eq h (ZSubdivEdge.val_ofAdj G Z h hZ)).1 h1
    rw [Walk.support_copy, mem_subdivEdgePath_support_iff] at hw
    rcases hw with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (by simp [h1])
    · exact Or.inr (Or.inl (by simp [h2]))
    · exact Or.inr (Or.inr ⟨_, i, rfl, ZSubdivEdge.val_ofAdj G Z h hZ⟩)
  · have hpair := (ZSubdivEdge.endpoints_of_mk_eq h (ZSubdivEdge.val_ofAdj G Z h hZ)).2 h1
    rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse,
      mem_subdivEdgePath_support_iff] at hw
    rcases hw with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inr (Or.inl (by simp [hpair.1]))
    · exact Or.inl (by simp [hpair.2])
    · exact Or.inr (Or.inr ⟨_, i, rfl, ZSubdivEdge.val_ofAdj G Z h hZ⟩)
  · simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp

private lemma inl_mem_zSubdivLiftEdge_support_iff (G : SimpleGraph V) (Z : Set V) (m : ℕ)
    (hm : 1 ≤ m) {u v x : V} (h : G.Adj u v) :
    Sum.inl x ∈ (zSubdivLiftEdge G Z m hm h).support ↔ x = u ∨ x = v := by
  constructor
  · intro hx
    rcases zSubdivLiftEdge_support_subset G Z m hm h hx with h' | h' | ⟨_, _, h', _⟩
    · exact Or.inl (Sum.inl.inj h')
    · exact Or.inr (Sum.inl.inj h')
    · cases h'
  · rintro (rfl | rfl)
    · exact (zSubdivLiftEdge G Z m hm h).start_mem_support
    · exact (zSubdivLiftEdge G Z m hm h).end_mem_support

private lemma inr_mem_zSubdivLiftEdge_support (G : SimpleGraph V) (Z : Set V) (m : ℕ)
    (hm : 1 ≤ m) {u v : V} (h : G.Adj u v) {e : ZSubdivEdge G Z} {i : Fin (m - 1)}
    (hi : Sum.inr (e, i) ∈ (zSubdivLiftEdge G Z m hm h).support) :
    e.1 = s(u, v) := by
  rcases zSubdivLiftEdge_support_subset G Z m hm h hi with h' | h' | ⟨e', _, h', he'⟩
  · cases h'
  · cases h'
  · have he_eq : e = e' := (Prod.mk.inj (Sum.inr.inj h')).1
    exact he_eq ▸ he'

/-- For `1 ≤ m`, lifts a walk `p : G.Walk u v` to a walk `(zSubdiv G Z m).Walk (Sum.inl u)
(Sum.inl v)` by replacing each edge step with `zSubdivLiftEdge`. -/
noncomputable def zSubdivLiftWalk (G : SimpleGraph V) (Z : Set V) (m : ℕ) (hm : 1 ≤ m) :
    ∀ {u v : V}, G.Walk u v → (zSubdiv G Z m).Walk (Sum.inl u) (Sum.inl v)
  | _, _, Walk.nil => Walk.nil
  | _, _, Walk.cons h q => (zSubdivLiftEdge G Z m hm h).append (zSubdivLiftWalk G Z m hm q)

/-- Simplification of `zSubdivLiftWalk` on `Walk.nil`. -/
@[simp]
lemma zSubdivLiftWalk_nil (G : SimpleGraph V) (Z : Set V) (m : ℕ) (hm : 1 ≤ m) (u : V) :
    zSubdivLiftWalk G Z m hm (Walk.nil : G.Walk u u) = Walk.nil :=
  rfl

/-- Simplification of `zSubdivLiftWalk` on `Walk.cons`. -/
@[simp]
lemma zSubdivLiftWalk_cons (G : SimpleGraph V) (Z : Set V) (m : ℕ) (hm : 1 ≤ m)
    {u v w : V} (h : G.Adj u v) (q : G.Walk v w) :
    zSubdivLiftWalk G Z m hm (Walk.cons h q) =
      (zSubdivLiftEdge G Z m hm h).append (zSubdivLiftWalk G Z m hm q) :=
  rfl

private lemma inl_mem_zSubdivLiftWalk_support_iff (G : SimpleGraph V) (Z : Set V) (m : ℕ)
    (hm : 1 ≤ m) {u v x : V} (p : G.Walk u v) :
    Sum.inl x ∈ (zSubdivLiftWalk G Z m hm p).support ↔ x ∈ p.support := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [zSubdivLiftWalk_cons, Walk.mem_support_append_iff,
      inl_mem_zSubdivLiftEdge_support_iff, ih, Walk.support_cons, List.mem_cons]
    constructor
    · rintro ((rfl | rfl) | hq)
      · exact Or.inl rfl
      · exact Or.inr q.start_mem_support
      · exact Or.inr hq
    · rintro (rfl | hq)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hq

private lemma inr_mem_zSubdivLiftWalk_support (G : SimpleGraph V) (Z : Set V) (m : ℕ)
    (hm : 1 ≤ m) {u v : V} {p : G.Walk u v} {e : ZSubdivEdge G Z} {i : Fin (m - 1)}
    (hi : Sum.inr (e, i) ∈ (zSubdivLiftWalk G Z m hm p).support) :
    e.1 ∈ p.edges := by
  induction p with
  | nil => simp at hi
  | @cons a b c hadj q ih =>
    rw [zSubdivLiftWalk_cons, Walk.mem_support_append_iff] at hi
    rw [Walk.edges_cons, List.mem_cons]
    rcases hi with h1 | h2
    · exact Or.inl (inr_mem_zSubdivLiftEdge_support G Z m hm hadj h1)
    · exact Or.inr (ih h2)

/-- Support characterization for `zSubdivLiftWalk`: every vertex in
`(zSubdivLiftWalk G Z m hm p).support` is either `Sum.inl x` with `x ∈ p.support` or
`Sum.inr (e, i)` with `e.1 ∈ p.edges`. -/
theorem zSubdivLiftWalk_support_subset {G : SimpleGraph V} {Z : Set V} {m : ℕ} (hm : 1 ≤ m)
    {u v : V} (p : G.Walk u v) {w : ZSubdivVertex G Z m}
    (hw : w ∈ (zSubdivLiftWalk G Z m hm p).support) :
    (∃ x ∈ p.support, w = Sum.inl x) ∨
      ∃ (e : ZSubdivEdge G Z) (i : Fin (m - 1)), w = Sum.inr (e, i) ∧ e.1 ∈ p.edges := by
  rcases w with x | ⟨e, i⟩
  · exact Or.inl ⟨x, (inl_mem_zSubdivLiftWalk_support_iff G Z m hm p).mp hw, rfl⟩
  · exact Or.inr ⟨e, i, rfl, inr_mem_zSubdivLiftWalk_support G Z m hm hw⟩

/-- Lifting a simple path `p` via `zSubdivLiftWalk` produces a simple path in `zSubdiv G Z m`. -/
theorem zSubdivLiftWalk_isPath {G : SimpleGraph V} {Z : Set V} {m : ℕ} (hm : 1 ≤ m)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (zSubdivLiftWalk G Z m hm p).IsPath := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [Walk.cons_isPath_iff] at hp
    have hq_path : (zSubdivLiftWalk G Z m hm q).IsPath := ih hp.1
    rw [zSubdivLiftWalk_cons, Walk.isPath_append]
    refine ⟨zSubdivLiftEdge_isPath G Z m hm hadj, hq_path.tail, ?_⟩
    rw [List.disjoint_left]
    intro z hz1 hz2
    have hz2_sup : z ∈ (zSubdivLiftWalk G Z m hm q).support := List.tail_subset _ hz2
    rcases z with x | ⟨e, i⟩
    · rw [inl_mem_zSubdivLiftEdge_support_iff] at hz1
      rcases hz1 with rfl | rfl
      · exact hp.2 ((inl_mem_zSubdivLiftWalk_support_iff G Z m hm q).mp hz2_sup)
      · cases hqw : zSubdivLiftWalk G Z m hm q with
        | nil => simp [hqw] at hz2
        | cons h' r =>
          rw [hqw, Walk.support_cons, List.tail_cons] at hz2
          have hnodup := hq_path.support_nodup
          rw [hqw, Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 hz2
    · have he_eq := inr_mem_zSubdivLiftEdge_support G Z m hm hadj hz1
      have he_mem := inr_mem_zSubdivLiftWalk_support G Z m hm hz2_sup
      rw [he_eq] at he_mem
      exact hp.2 (q.fst_mem_support_of_mem_edges he_mem)

/-- Non-`Z` short paths of length at most `2` survive with extended distance at most `2` in
`zSubdiv G Z m` for every `1 ≤ m`. -/
theorem zSubdiv_edist_le_two_of_nonZ {G : SimpleGraph V} {Z : Set V} {m : ℕ} (hm : 1 ≤ m)
    {x y : V}
    (hxy : x = y ∨ (G.Adj x y ∧ x ∉ Z ∧ y ∉ Z) ∨
      ∃ z : V, G.Adj x z ∧ G.Adj z y ∧ x ∉ Z ∧ z ∉ Z ∧ y ∉ Z) :
    (zSubdiv G Z m).edist (Sum.inl x) (Sum.inl y) ≤ 2 := by
  have hadj_inl : ∀ {a b : V}, G.Adj a b → a ∉ Z → b ∉ Z →
      (zSubdiv G Z m).Adj (Sum.inl a) (Sum.inl b) := fun hab ha hb ↦ by
    rw [zSubdiv_adj_inl_inl]
    rcases hm.eq_or_lt with rfl | hm2
    · exact Or.inl ⟨rfl, hab⟩
    · exact Or.inr ⟨hm2, hab, ha, hb⟩
  rcases hxy with rfl | ⟨hxy, hx, hy⟩ | ⟨z, hxz, hzy, hx, hz, hy⟩
  · simp
  · exact (hadj_inl hxy hx hy).toWalk.edist_le.trans (Nat.cast_le.mpr (by simp))
  · let w : (zSubdiv G Z m).Walk (Sum.inl x) (Sum.inl y) :=
      Walk.cons (hadj_inl hxz hx hz) (Walk.cons (hadj_inl hzy hz hy) Walk.nil)
    have hwlen : w.length = 2 := rfl
    exact w.edist_le.trans (le_of_eq (congrArg Nat.cast hwlen))

private lemma walk_first_crossing {α : Type*} {H : SimpleGraph α} (P : α → Prop) :
    ∀ {u v : α} (p : H.Walk u v), P u → ¬ P v →
      ∃ (a b : α) (q₁ : H.Walk u a) (hadj : H.Adj a b) (q₂ : H.Walk b v),
        p = q₁.append (Walk.cons hadj q₂) ∧ P a ∧ ¬ P b ∧ ∀ z ∈ q₁.support, P z
  | u, _, Walk.nil, hu, hv => False.elim (hv hu)
  | u, _, @Walk.cons _ _ _ w _ h p', hu, hv => by
    classical
    by_cases hx : P w
    · obtain ⟨a, b, q₁, hadj, q₂, hde, ha, hb, hq₁⟩ := walk_first_crossing P p' hx hv
      refine ⟨a, b, Walk.cons h q₁, hadj, q₂, ?_, ha, hb, fun z hz ↦ ?_⟩
      · rw [hde, Walk.cons_append]
      · simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hu
        · exact hq₁ z hz'
    · exact ⟨u, w, Walk.nil, h, p', rfl, hu, hx, fun z hz ↦ by
        have hzu : z = u := by simpa using hz
        exact hzu ▸ hu⟩

private lemma walk_last_crossing {α : Type*} {H : SimpleGraph α} (P : α → Prop) {u v : α}
    (p : H.Walk u v) (hu : ¬ P u) (hv : P v) :
    ∃ (a b : α) (q₁ : H.Walk u a) (hadj : H.Adj a b) (q₂ : H.Walk b v),
      p = q₁.append (Walk.cons hadj q₂) ∧ ¬ P a ∧ P b ∧ ∀ z ∈ q₂.support, P z := by
  obtain ⟨b, a, r₁, hadj, r₂, hde, hb, ha, hr₁⟩ := walk_first_crossing P p.reverse hv hu
  refine ⟨a, b, r₂.reverse, hadj.symm, r₁.reverse, ?_, ha, hb, fun z hz ↦ ?_⟩
  · have hrev := congrArg Walk.reverse hde
    simp only [Walk.reverse_reverse, Walk.reverse_append, Walk.reverse_cons] at hrev
    rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] at hrev
    exact hrev
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hr₁ z hz

private lemma contractPath_of_isPath_aux {G : SimpleGraph V} {Z : Set V} {m : ℕ} (hm : 2 ≤ m) :
    ∀ (n : ℕ) {u v : V} (p' : (zSubdiv G Z m).Walk (Sum.inl u) (Sum.inl v)),
      p'.length ≤ n → p'.IsPath →
        ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ p'.length ∧
          ∀ w : V, w ∈ p.support ↔ Sum.inl w ∈ p'.support
  | 0, u, v, p', hlen, _ => by
    cases p' with
    | nil => exact ⟨Walk.nil, Walk.IsPath.nil, le_rfl, fun w ↦ by simp⟩
    | cons _ _ => simp at hlen
  | n + 1, u, v, p', hlen, hp' => by
    cases p' with
    | nil =>
      exact ⟨Walk.nil, Walk.IsPath.nil, le_rfl, fun w ↦ by simp⟩
    | @cons _ b _ hadj q' =>
      rcases b with w₁ | ⟨e, i⟩
      · have hadjG : G.Adj u w₁ := by
          rcases zSubdiv_adj_inl_inl.mp hadj with ⟨hm1, _⟩ | ⟨_, hadjG, _⟩
          · omega
          · exact hadjG
        have hq' : q'.IsPath := hp'.of_cons
        have hq'len : q'.length ≤ n := by simp only [Walk.length_cons] at hlen; omega
        obtain ⟨q, hq, hqlen, hqsup⟩ := contractPath_of_isPath_aux hm n q' hq'len hq'
        have hu_not_q' : Sum.inl u ∉ q'.support := (Walk.cons_isPath_iff hadj q').mp hp' |>.2
        have hu_not_q : u ∉ q.support := fun hu ↦ hu_not_q' ((hqsup u).mp hu)
        refine ⟨Walk.cons hadjG q, hq.cons hu_not_q, ?_, fun w ↦ ?_⟩
        · simp only [Walk.length_cons]
          omega
        · simp only [Walk.support_cons, List.mem_cons, Sum.inl.injEq, hqsup]
      · have hu_mem : u = e.fst ∨ u = e.snd := by
          rcases (zSubdiv_adj_inl_inr.mp hadj).2 with ⟨hu1, _⟩ | ⟨hu2, _⟩
          · exact Or.inl hu1
          · exact Or.inr hu2
        let Se : Set (ZSubdivVertex G Z m) := { z | ∃ j : Fin (m - 1), z = Sum.inr (e, j) }
        have hin : Sum.inr (e, i) ∈ Se := ⟨i, rfl⟩
        have hout : Sum.inl v ∉ Se := by rintro ⟨_, hj⟩; cases hj
        obtain ⟨a, b, r₁, hadj₂, r₂, hq'_eq, ha, hb, hr₁⟩ :=
          walk_first_crossing (· ∈ Se) q' hin hout
        obtain ⟨k, rfl⟩ := ha
        have hb_inl : ∃ w₁ : V, b = Sum.inl w₁ ∧ (w₁ = e.fst ∨ w₁ = e.snd) := by
          rcases b with w₁ | ⟨e', j⟩
          · rcases (zSubdiv_adj_inr_inl.mp hadj₂).2 with ⟨hw1, _⟩ | ⟨hw2, _⟩
            · exact ⟨w₁, rfl, Or.inl hw1⟩
            · exact ⟨w₁, rfl, Or.inr hw2⟩
          · exfalso
            have hee' := (zSubdiv_adj_inr_inr.mp hadj₂).2.1
            exact hb ⟨j, congrArg (fun a ↦ Sum.inr (a, j)) hee'.symm⟩
        obtain ⟨w₁, rfl, hw₁_mem⟩ := hb_inl
        have hu_not_q' : Sum.inl u ∉ q'.support := (Walk.cons_isPath_iff hadj q').mp hp' |>.2
        have hsub_r2_q' : r₂.support ⊆ q'.support := by
          rw [hq'_eq]
          exact fun z hz ↦
            Walk.support_subset_support_append_right r₁ _
              (Walk.support_subset_support_cons r₂ hadj₂ hz)
        have hne_uw : u ≠ w₁ := by
          intro heq
          subst heq
          exact hu_not_q' (hsub_r2_q' r₂.start_mem_support)
        have hadjG : G.Adj u w₁ := by
          rcases hu_mem with rfl | rfl <;> rcases hw₁_mem with h1 | h2
          · exact False.elim (hne_uw h1.symm)
          · exact h2 ▸ e.adj_fst_snd
          · exact h1 ▸ e.adj_fst_snd.symm
          · exact False.elim (hne_uw h2.symm)
        have hr2_path : r₂.IsPath := by
          have hp_eq : Walk.cons hadj q' = (Walk.cons hadj r₁).append (Walk.cons hadj₂ r₂) := by
            rw [hq'_eq, Walk.cons_append]
          exact (Walk.IsPath.of_append_right (hp_eq ▸ hp')).of_cons
        have hq'_len : q'.length = r₁.length + 1 + r₂.length := by
          rw [hq'_eq, Walk.length_append, Walk.length_cons]
          omega
        have hr2_len : r₂.length ≤ n := by
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨q, hq, hqlen, hqsup⟩ := contractPath_of_isPath_aux hm n r₂ hr2_len hr2_path
        have hu_not_q : u ∉ q.support := fun hu ↦ hu_not_q' (hsub_r2_q' ((hqsup u).mp hu))
        refine ⟨Walk.cons hadjG q, hq.cons hu_not_q, ?_, fun w ↦ ?_⟩
        · simp only [Walk.length_cons]
          omega
        · have hinl_q' : Sum.inl w ∈ q'.support ↔ Sum.inl w ∈ r₂.support := by
            rw [hq'_eq, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
            constructor
            · rintro (h | h | h)
              · cases (hr₁ _ h).choose_spec
              · cases h
              · exact h
            · intro h
              exact Or.inr (Or.inr h)
          simp only [Walk.support_cons, List.mem_cons, Sum.inl.injEq, hqsup, hinl_q']

/-- For `2 ≤ m`, any simple path in `zSubdiv G Z m` between original vertices `Sum.inl u` and
`Sum.inl v` contracts to a simple path `p : G.Walk u v` of no greater length visiting the exact
same original vertices. -/
theorem exists_contractPath_of_isPath {G : SimpleGraph V} {Z : Set V} {m : ℕ} (hm : 2 ≤ m)
    {u v : V} {p' : (zSubdiv G Z m).Walk (Sum.inl u) (Sum.inl v)} (hp' : p'.IsPath) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ p'.length ∧
      ∀ w : V, w ∈ p.support ↔ Sum.inl w ∈ p'.support :=
  contractPath_of_isPath_aux hm p'.length p' le_rfl hp'

end WalkLiftingAndContraction

/-! ### 5. Metric Lower Bounds, Dotted Stars, and Cut Lemmas -/

section MetricBounds

/-- For `1 ≤ m`, extended distance in `G` between `u` and `v` is at most the extended distance
between `Sum.inl u` and `Sum.inl v` in `zSubdiv G Z m`. -/
theorem edist_le_zSubdiv_edist {G : SimpleGraph V} {Z : Set V} {m : ℕ} (hm : 1 ≤ m) (u v : V) :
    G.edist u v ≤ (zSubdiv G Z m).edist (Sum.inl u) (Sum.inl v) := by
  by_cases htop : (zSubdiv G Z m).edist (Sum.inl u) (Sum.inl v) = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨p', hp'⟩ := exists_walk_of_edist_ne_top htop
    classical
    let q' := p'.bypass
    have hq'_path : q'.IsPath := p'.bypass_isPath
    have hq'_len : q'.length ≤ p'.length := p'.length_bypass_le_length
    rcases hm.eq_or_lt with rfl | hm2
    · let p := q'.map (zSubdivOneIso G Z).toHom
      have hlen : p.length ≤ p'.length := by simpa [p] using hq'_len
      rw [← hp']
      exact p.edist_le.trans (Nat.cast_le.mpr hlen)
    · obtain ⟨p, _, hplen, _⟩ := exists_contractPath_of_isPath hm2 hq'_path
      rw [← hp']
      exact p.edist_le.trans (Nat.cast_le.mpr (hplen.trans hq'_len))

/-- Any shortest walk from `Sum.inl x` to an internal subdivision vertex `Sum.inr (e, i)` must
first reach one of the endpoints `e.fst` or `e.snd` strictly earlier. -/
theorem zSubdiv_exists_end_edist_lt_inr {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    (x : V) (e : ZSubdivEdge G Z) (i : Fin (m - 1)) :
    ∃ u ∈ ({e.fst, e.snd} : Set V),
      (zSubdiv G Z m).edist (Sum.inl x) (Sum.inl u) + 1 ≤
        (zSubdiv G Z m).edist (Sum.inl x) (Sum.inr (e, i)) := by
  by_cases htop : (zSubdiv G Z m).edist (Sum.inl x) (Sum.inr (e, i)) = ⊤
  · refine ⟨e.fst, Or.inl rfl, ?_⟩
    rw [htop]
    exact le_top
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
    let Se : Set (ZSubdivVertex G Z m) := { w | ∃ j : Fin (m - 1), w = Sum.inr (e, j) }
    have hout : Sum.inl x ∉ Se := by rintro ⟨_, hj⟩; cases hj
    have hin : Sum.inr (e, i) ∈ Se := ⟨i, rfl⟩
    obtain ⟨a, b, q₁, hadj, q₂, hp_eq, ha, hb, _⟩ := walk_last_crossing (· ∈ Se) p hout hin
    obtain ⟨j, rfl⟩ := hb
    have ha_inl : ∃ u : V, a = Sum.inl u ∧ u ∈ ({e.fst, e.snd} : Set V) := by
      rcases a with u | ⟨e', k⟩
      · rcases (zSubdiv_adj_inl_inr.mp hadj).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨e.fst, rfl, Or.inl rfl⟩
        · exact ⟨e.snd, rfl, Or.inr rfl⟩
      · exfalso
        have hee' := (zSubdiv_adj_inr_inr.mp hadj).2.1
        exact ha ⟨k, congrArg (fun a ↦ Sum.inr (a, k)) hee'⟩
    obtain ⟨u, rfl, hu⟩ := ha_inl
    have hlen : q₁.length + 1 ≤ p.length := by
      rw [hp_eq, Walk.length_append, Walk.length_cons]
      omega
    refine ⟨u, hu, ?_⟩
    have hstep :
        (zSubdiv G Z m).edist (Sum.inl x) (Sum.inl u) + 1 ≤ ((q₁.length + 1 : ℕ) : ℕ∞) := by
      calc (zSubdiv G Z m).edist (Sum.inl x) (Sum.inl u) + 1
          ≤ (q₁.length : ℕ∞) + 1 := add_le_add q₁.edist_le le_rfl
        _ = ((q₁.length + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    exact hstep.trans ((Nat.cast_le.mpr hlen).trans (le_of_eq hp))

/-- The dotted star in `zSubdiv G Z m` around a vertex `v : V`, consisting of `Sum.inl v`
together with all internal subdivision vertices along `Z`-incident edges containing `v`. -/
def dottedStar (G : SimpleGraph V) (Z : Set V) (m : ℕ) (v : V) :
    Set (ZSubdivVertex G Z m) :=
  { x | x = Sum.inl v ∨ ∃ (e : ZSubdivEdge G Z) (i : Fin (m - 1)), x = Sum.inr (e, i) ∧ v ∈ e.1 }

/-- Definitional expansion of `dottedStar`. -/
lemma dottedStar_def (G : SimpleGraph V) (Z : Set V) (m : ℕ) (v : V) :
    dottedStar G Z m v =
      { x | x = Sum.inl v ∨
        ∃ (e : ZSubdivEdge G Z) (i : Fin (m - 1)), x = Sum.inr (e, i) ∧ v ∈ e.1 } :=
  rfl

/-- Membership characterization of `dottedStar`. -/
@[simp, grind =]
lemma mem_dottedStar_iff {G : SimpleGraph V} {Z : Set V} {m : ℕ} {v : V}
    {x : ZSubdivVertex G Z m} :
    x ∈ dottedStar G Z m v ↔
      x = Sum.inl v ∨
        ∃ (e : ZSubdivEdge G Z) (i : Fin (m - 1)), x = Sum.inr (e, i) ∧ v ∈ e.1 :=
  Iff.rfl

private noncomputable def dottedStarDist {G : SimpleGraph V} {Z : Set V} {m : ℕ} (v : V) :
    ZSubdivVertex G Z m → ℕ
  | Sum.inl _ => 0
  | Sum.inr (e, i) =>
    let _ := Classical.decEq V
    if v = e.fst then i.1 + 1 else m - 1 - i.1

private lemma dottedStarDist_step_le {G : SimpleGraph V} {Z : Set V} {m : ℕ} {v : V}
    {x y : ZSubdivVertex G Z m} (hx : x ∈ dottedStar G Z m v)
    (hy : y ∈ dottedStar G Z m v) (hadj : (zSubdiv G Z m).Adj x y) :
    dottedStarDist v y ≤ dottedStarDist v x + 1 := by
  let _ := Classical.decEq V
  rw [mem_dottedStar_iff] at hx hy
  rcases x with u | ⟨e, i⟩ <;> rcases y with w | ⟨e', j⟩
  · have hu : u = v := by rcases hx with h | ⟨_, _, h, _⟩ <;> simp_all
    have hw : w = v := by rcases hy with h | ⟨_, _, h, _⟩ <;> simp_all
    subst u; subst w
    rcases zSubdiv_adj_inl_inl.mp hadj with ⟨_, h⟩ | ⟨_, h, _⟩ <;>
      exact False.elim (G.loopless.irrefl v h)
  · have hu : u = v := by rcases hx with h | ⟨_, _, h, _⟩ <;> simp_all
    subst u
    rcases (zSubdiv_adj_inl_inr.mp hadj).2 with ⟨hv1, hj0⟩ | ⟨hv2, hjm⟩
    · simp only [dottedStarDist, hv1, ↓reduceIte, hj0, zero_add, le_refl]
    · have hne : v ≠ e'.fst := hv2 ▸ e'.fst_ne_snd.symm
      dsimp only [dottedStarDist]
      rw [ite_eq_right hne]
      have hjlt := j.isLt
      omega
  · simp [dottedStarDist]
  · rcases zSubdiv_adj_inr_inr.mp hadj with ⟨_, rfl, hij | hji⟩
    · simp only [dottedStarDist]
      split_ifs <;> omega
    · simp only [dottedStarDist]
      split_ifs <;> omega

private lemma dottedStarDist_walk_le {G : SimpleGraph V} {Z : Set V} {m : ℕ} {v : V} :
    ∀ {x y : ZSubdivVertex G Z m} (q : (zSubdiv G Z m).Walk x y),
      (∀ z ∈ q.support, z ∈ dottedStar G Z m v) →
      dottedStarDist v y ≤ dottedStarDist v x + q.length
  | _, _, Walk.nil, _ => le_rfl
  | _, _, Walk.cons hadj q, hsup => by
    have hx : _ ∈ dottedStar G Z m v := hsup _ (Walk.start_mem_support _)
    have hq : ∀ z ∈ q.support, z ∈ dottedStar G Z m v :=
      fun z hz ↦ hsup z (List.mem_cons_of_mem _ hz)
    have hmid : _ ∈ dottedStar G Z m v := hq _ q.start_mem_support
    have hstep := dottedStarDist_step_le hx hmid hadj
    have ih := dottedStarDist_walk_le q hq
    rw [Walk.length_cons]
    omega

private lemma walk_length_ge_of_mem_Z_of_notMem_dottedStar {G : SimpleGraph V} {Z : Set V}
    {m : ℕ} (hm : 2 ≤ m) {v : V} (hv : v ∈ Z) {w : ZSubdivVertex G Z m}
    (hw : w ∉ dottedStar G Z m v) (p : (zSubdiv G Z m).Walk (Sum.inl v) w) :
    m ≤ p.length := by
  have hv_in : Sum.inl v ∈ dottedStar G Z m v := by simp
  obtain ⟨a, b, q₁, hadj, q₂, hp_eq, ha, hb, hq₁⟩ :=
    walk_first_crossing (· ∈ dottedStar G Z m v) p hv_in hw
  have hlen : p.length = q₁.length + 1 + q₂.length := by
    rw [hp_eq, Walk.length_append, Walk.length_cons]
    omega
  rw [mem_dottedStar_iff] at ha
  rcases a with u | ⟨e, i⟩
  · have hu : u = v := by rcases ha with h | ⟨_, _, h, _⟩ <;> simp_all
    subst u
    rcases b with w' | ⟨e', j⟩
    · exfalso
      rcases zSubdiv_adj_inl_inl.mp hadj with ⟨hm1, _⟩ | ⟨_, _, hvnot, _⟩
      · omega
      · exact hvnot hv
    · exfalso
      apply hb
      rw [mem_dottedStar_iff]
      refine Or.inr ⟨e', j, rfl, ?_⟩
      rcases (zSubdiv_adj_inl_inr.mp hadj).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact e'.fst_mem
      · exact e'.snd_mem
  · obtain ⟨e', i', heq, hv_mem⟩ := ha.resolve_left (fun h ↦ by cases h)
    have hee' : e = e' := (Prod.mk.inj (Sum.inr.inj heq)).1
    have hii' : i = i' := (Prod.mk.inj (Sum.inr.inj heq)).2
    subst hee'; subst hii'
    rcases b with u | ⟨e', j⟩
    · have hq₁_le := dottedStarDist_walk_le q₁ hq₁
      have hsd0 : dottedStarDist (G := G) (Z := Z) (m := m) v (Sum.inl v) = 0 := rfl
      rw [hsd0, zero_add] at hq₁_le
      have hne_uv : u ≠ v := fun h ↦ hb (by simp [h])
      have hadj' := (zSubdiv_adj_inr_inl.mp hadj).2
      have hsd_m : dottedStarDist v (Sum.inr (e, i)) = m - 1 := by
        let _ := Classical.decEq V
        dsimp only [dottedStarDist]
        by_cases hv1 : v = e.fst
        · rw [ite_eq_left hv1]
          rcases hadj' with ⟨rfl, _⟩ | ⟨_, him⟩
          · exact False.elim (hne_uv hv1.symm)
          · omega
        · rw [ite_eq_right hv1]
          rw [e.mem_iff] at hv_mem
          have hv2 : v = e.snd := hv_mem.resolve_left hv1
          rcases hadj' with ⟨_, hi0⟩ | ⟨rfl, _⟩
          · omega
          · exact False.elim (hne_uv hv2.symm)
      omega
    · exfalso
      have hee' := (zSubdiv_adj_inr_inr.mp hadj).2.1
      apply hb
      rw [mem_dottedStar_iff]
      exact Or.inr ⟨e', j, rfl, hee' ▸ hv_mem⟩

/-- For `2 ≤ m` and `v ∈ Z`, every vertex outside `dottedStar G Z m v` lies at extended distance
at least `m` from `Sum.inl v` in `zSubdiv G Z m`. -/
theorem zSubdiv_edist_ge_of_mem_Z_of_notMem_dottedStar {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    (hm : 2 ≤ m) {v : V} (hv : v ∈ Z) {w : ZSubdivVertex G Z m} (hw : w ∉ dottedStar G Z m v) :
    (m : ℕ∞) ≤ (zSubdiv G Z m).edist (Sum.inl v) w := by
  by_cases htop : (zSubdiv G Z m).edist (Sum.inl v) w = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
    rw [← hp]
    exact Nat.cast_le.mpr (walk_length_ge_of_mem_Z_of_notMem_dottedStar hm hv hw p)

/-- Cut lemma for vertices outside the `Z`-spanned region: if `x` is neither `Sum.inl z`
(`z ∈ Z`) nor `Sum.inr (e, i)` with `e.fst ∈ Z ∧ e.snd ∈ Z`, and `y` is of one of those two forms,
then some `z ∈ Z` satisfies `(zSubdiv G Z m).edist x (Sum.inl z) ≤ (zSubdiv G Z m).edist x y`. -/
theorem zSubdiv_exists_mem_Z_edist_le_of_notMem {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    {x y : ZSubdivVertex G Z m}
    (hx : ¬ ((∃ z ∈ Z, x = Sum.inl z) ∨
      ∃ (e : ZSubdivEdge G Z) (i : Fin (m - 1)), x = Sum.inr (e, i) ∧ e.fst ∈ Z ∧ e.snd ∈ Z))
    (hy : (∃ z ∈ Z, y = Sum.inl z) ∨
      ∃ (e : ZSubdivEdge G Z) (i : Fin (m - 1)), y = Sum.inr (e, i) ∧ e.fst ∈ Z ∧ e.snd ∈ Z) :
    ∃ z ∈ Z, (zSubdiv G Z m).edist x (Sum.inl z) ≤ (zSubdiv G Z m).edist x y := by
  by_cases htop : (zSubdiv G Z m).edist x y = ⊤
  · rw [htop]
    rcases hy with ⟨z, hz, _⟩ | ⟨e, _, _, he1, _⟩
    · exact ⟨z, hz, le_top⟩
    · exact ⟨e.fst, he1, le_top⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
    let R : Set (ZSubdivVertex G Z m) :=
      { w | (∃ z ∈ Z, w = Sum.inl z) ∨
        ∃ (e : ZSubdivEdge G Z) (i : Fin (m - 1)), w = Sum.inr (e, i) ∧ e.fst ∈ Z ∧ e.snd ∈ Z }
    have hx_out : x ∉ R := hx
    have hy_in : y ∈ R := hy
    obtain ⟨a, b, q₁, hadj, q₂, hp_eq, ha, hb, _⟩ :=
      walk_first_crossing (fun w ↦ w ∉ R) p hx_out (not_not.mpr hy_in)
    have hb_in : b ∈ R := not_not.mp hb
    have hb_inl : ∃ z ∈ Z, b = Sum.inl z := by
      rcases hb_in with ⟨z, hz, rfl⟩ | ⟨e, i, rfl, he1, he2⟩
      · exact ⟨z, hz, rfl⟩
      · exfalso
        rcases a with u | ⟨e', j⟩
        · rcases (zSubdiv_adj_inl_inr.mp hadj).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact ha (Or.inl ⟨e.fst, he1, rfl⟩)
          · exact ha (Or.inl ⟨e.snd, he2, rfl⟩)
        · have hee' := (zSubdiv_adj_inr_inr.mp hadj).2.1
          exact ha (Or.inr ⟨e', j, rfl, hee' ▸ he1, hee' ▸ he2⟩)
    obtain ⟨z, hz, rfl⟩ := hb_inl
    have hlen : (q₁.concat hadj).length ≤ p.length := by
      rw [hp_eq, Walk.length_append, Walk.length_concat, Walk.length_cons]
      omega
    refine ⟨z, hz, ?_⟩
    rw [← hp]
    exact (q₁.concat hadj).edist_le.trans (Nat.cast_le.mpr hlen)

/-- Cut lemma for an internal subdivision vertex `Sum.inr (e, i)`: if `y` does not lie on the
same subdivided edge `e`, then one of the endpoints `u ∈ {e.fst, e.snd}` is at least as close to
`Sum.inr (e, i)` as `y` is. -/
theorem zSubdiv_exists_end_edist_le_of_inr {G : SimpleGraph V} {Z : Set V} {m : ℕ}
    (e : ZSubdivEdge G Z) (i : Fin (m - 1)) {y : ZSubdivVertex G Z m}
    (hy : ∀ j : Fin (m - 1), y ≠ Sum.inr (e, j)) :
    ∃ u ∈ ({e.fst, e.snd} : Set V),
      (zSubdiv G Z m).edist (Sum.inr (e, i)) (Sum.inl u) ≤
        (zSubdiv G Z m).edist (Sum.inr (e, i)) y := by
  by_cases htop : (zSubdiv G Z m).edist (Sum.inr (e, i)) y = ⊤
  · refine ⟨e.fst, Or.inl rfl, ?_⟩
    rw [htop]
    exact le_top
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
    let Se : Set (ZSubdivVertex G Z m) := { w | ∃ j : Fin (m - 1), w = Sum.inr (e, j) }
    have hin : Sum.inr (e, i) ∈ Se := ⟨i, rfl⟩
    have hout : y ∉ Se := by rintro ⟨j, hj⟩; exact hy j hj
    obtain ⟨a, b, q₁, hadj, q₂, hp_eq, ha, hb, _⟩ := walk_first_crossing (· ∈ Se) p hin hout
    obtain ⟨k, rfl⟩ := ha
    have hb_inl : ∃ u : V, b = Sum.inl u ∧ u ∈ ({e.fst, e.snd} : Set V) := by
      rcases b with u | ⟨e', j⟩
      · rcases (zSubdiv_adj_inr_inl.mp hadj).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨e.fst, rfl, Or.inl rfl⟩
        · exact ⟨e.snd, rfl, Or.inr rfl⟩
      · exfalso
        have hee' := (zSubdiv_adj_inr_inr.mp hadj).2.1
        exact hb ⟨j, congrArg (fun a ↦ Sum.inr (a, j)) hee'.symm⟩
    obtain ⟨u, rfl, hu⟩ := hb_inl
    have hlen : (q₁.concat hadj).length ≤ p.length := by
      rw [hp_eq, Walk.length_append, Walk.length_concat, Walk.length_cons]
      omega
    refine ⟨u, hu, ?_⟩
    rw [← hp]
    exact (q₁.concat hadj).edist_le.trans (Nat.cast_le.mpr hlen)

end MetricBounds

/-! ### 6. Non-Vacuity Witnesses (`pathGraph 3`, `Z = {0}`, `m = 3`) -/

section Witnesses

/-- Positive degree-preservation and adjacency-separation witness on `pathGraph 3` with
`Z = {0}` and `m = 3`: the non-`Z` edge `1 — 2` stays directly adjacent, the `Z`-incident edge
`0 — 1` is subdivided, and every vertex of `(pathGraph 3).zSubdiv {0} 3` has `encard` degree
at most `2`. -/
theorem zSubdiv_pathGraph_three_deg_le_two_witness :
    (zSubdiv (pathGraph 3) ({0} : Set (Fin 3)) 3).Adj (Sum.inl 1) (Sum.inl 2) ∧
      ¬ (zSubdiv (pathGraph 3) ({0} : Set (Fin 3)) 3).Adj (Sum.inl 0) (Sum.inl 1) ∧
      ∀ x : ZSubdivVertex (pathGraph 3) ({0} : Set (Fin 3)) 3,
        ((zSubdiv (pathGraph 3) ({0} : Set (Fin 3)) 3).neighborSet x).encard ≤ 2 := by
  refine ⟨zSubdiv_adj_inl_inl.mpr (Or.inr ⟨by decide, by simp [pathGraph_adj],
      by simp, by simp⟩), ?_, ?_⟩
  · intro h
    rcases zSubdiv_adj_inl_inl.mp h with ⟨hm1, _⟩ | ⟨_, _, h0, _⟩
    · omega
    · exact h0 rfl
  · refine zSubdiv_maxDegree_le (pathGraph 3) ({0} : Set (Fin 3)) 3 (fun v ↦ ?_) (by decide)
    have hdeg1 : ∀ v : Fin 3, (pathGraph 3).neighborSet v ⊆ ({0, 2} : Set (Fin 3)) ∨
        (pathGraph 3).neighborSet v ⊆ ({1} : Set (Fin 3)) := fun v ↦ by
      fin_cases v
      · refine Or.inr fun w hw ↦ ?_
        fin_cases w <;> simp [pathGraph_adj] at hw ⊢
      · refine Or.inl fun w hw ↦ ?_
        fin_cases w <;> simp [pathGraph_adj] at hw ⊢
      · refine Or.inr fun w hw ↦ ?_
        fin_cases w <;> simp [pathGraph_adj] at hw ⊢
    rcases hdeg1 v with hv | hv
    · calc ((pathGraph 3).neighborSet v).encard
          ≤ ({0, 2} : Set (Fin 3)).encard := Set.encard_le_encard hv
        _ = 2 := Set.encard_pair (by decide)
    · calc ((pathGraph 3).neighborSet v).encard
          ≤ ({1} : Set (Fin 3)).encard := Set.encard_le_encard hv
        _ = 1 := Set.encard_singleton 1
        _ ≤ 2 := Nat.cast_le.mpr (by decide)

/-- Positive `dottedStar` distance lower-bound witness on `pathGraph 3` with `Z = {0}` and `m = 3`:
since `Sum.inl 1 ∉ dottedStar (pathGraph 3) {0} 3 0`, its distance from `Sum.inl 0` is at least
`3`. -/
theorem zSubdiv_pathGraph_three_edist_ge_witness :
    (3 : ℕ∞) ≤ (zSubdiv (pathGraph 3) ({0} : Set (Fin 3)) 3).edist (Sum.inl 0) (Sum.inl 1) := by
  have hw : (Sum.inl (1 : Fin 3) : ZSubdivVertex (pathGraph 3) ({0} : Set (Fin 3)) 3) ∉
      dottedStar (pathGraph 3) ({0} : Set (Fin 3)) 3 0 := by
    rintro (h | ⟨_, _, h, _⟩)
    · exact absurd (Sum.inl.inj h) (by decide)
    · cases h
  exact zSubdiv_edist_ge_of_mem_Z_of_notMem_dottedStar (by decide : 2 ≤ 3) rfl hw

/-- Negative / sharpness witness for `dottedStar` on `pathGraph 3` with `Z = {0}` and `m = 3`:
there exists a vertex inside `dottedStar (pathGraph 3) {0} 3 0` at distance strictly less than
`3` from `Sum.inl 0`. -/
theorem zSubdiv_pathGraph_three_dottedStar_lt_witness :
    ∃ w ∈ dottedStar (pathGraph 3) ({0} : Set (Fin 3)) 3 0,
      (zSubdiv (pathGraph 3) ({0} : Set (Fin 3)) 3).edist (Sum.inl 0) w < 3 := by
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  let e := ZSubdivEdge.ofAdj (pathGraph 3) ({0} : Set (Fin 3)) h01 (Or.inl rfl)
  let i₀ : Fin (3 - 1) := if e.fst = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have hadj : (zSubdiv (pathGraph 3) ({0} : Set (Fin 3)) 3).Adj (Sum.inl 0) (Sum.inr (e, i₀)) := by
    rw [zSubdiv_adj_inl_inr]
    refine ⟨by decide, ?_⟩
    by_cases h1 : e.fst = 0
    · exact Or.inl ⟨h1.symm, by simp [i₀, h1]⟩
    · have h2 : e.snd = 0 :=
        ((ZSubdivEdge.endpoints_of_mk_eq h01 (ZSubdivEdge.val_ofAdj _ _ _ _)).2 h1).2
      exact Or.inr ⟨h2.symm, by simp [i₀, h1]⟩
  refine ⟨Sum.inr (e, i₀), mem_dottedStar_iff.mpr (Or.inr ⟨e, i₀, rfl, ?_⟩), ?_⟩
  · rw [ZSubdivEdge.val_ofAdj]
    exact Sym2.mem_mk_left 0 1
  · rw [edist_eq_one_iff_adj.mpr hadj]
    exact Nat.cast_lt.mpr (by decide : 1 < 3)

/-- Positive lifted simple-path witness on `pathGraph 3` with `Z = {0}` and `m = 3`: lifting the
path `0 — 1 — 2` yields a simple path in `zSubdiv (pathGraph 3) {0} 3`. -/
theorem zSubdiv_pathGraph_three_liftWalk_isPath_witness :
    let h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    let h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
    (zSubdivLiftWalk (pathGraph 3) ({0} : Set (Fin 3)) 3 (by decide)
      (Walk.cons h01 h12.toWalk)).IsPath := by
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  refine zSubdivLiftWalk_isPath (by decide : 1 ≤ 3) ?_
  rw [Walk.cons_isPath_iff]
  exact ⟨h12.isPath_toWalk, by simp⟩

/-- Positive contraction witness on `pathGraph 3` with `Z = {0}` and `m = 3`: contracting the
lifted simple path of `0 — 1 — 2` produces a simple path in `pathGraph 3` of no greater length
that still visits `1`. -/
theorem zSubdiv_pathGraph_three_contractPath_witness :
    let h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    let h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
    let p' := zSubdivLiftWalk (pathGraph 3) ({0} : Set (Fin 3)) 3 (by decide)
      (Walk.cons h01 h12.toWalk)
    ∃ p : (pathGraph 3).Walk 0 2, p.IsPath ∧ p.length ≤ p'.length ∧ (1 : Fin 3) ∈ p.support := by
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  let p₀ := Walk.cons h01 h12.toWalk
  let p' := zSubdivLiftWalk (pathGraph 3) ({0} : Set (Fin 3)) 3 (by decide) p₀
  have hp' : p'.IsPath := zSubdiv_pathGraph_three_liftWalk_isPath_witness
  obtain ⟨p, hp, hlen, hsup⟩ := exists_contractPath_of_isPath (by decide : 2 ≤ 3) hp'
  refine ⟨p, hp, hlen, (hsup 1).mpr ?_⟩
  exact (inl_mem_zSubdivLiftWalk_support_iff (pathGraph 3) ({0} : Set (Fin 3)) 3
    (by decide) p₀).mpr (by simp [p₀])

end Witnesses

end Papers.arxiv_2401_06685
