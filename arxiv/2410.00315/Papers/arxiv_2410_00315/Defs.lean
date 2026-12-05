module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ghrist, Julian Gould, Miguel Lopez,
   "Lattice-Valued Bottleneck Duality", arXiv:2410.00315, https://arxiv.org/abs/2410.00315.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Dicut

/-!
# Flow Networks, Cuts, Paths, and Lattice-Valued Bottleneck Flows

Core definitions and combinatorial path-cut duality primitives for
*Lattice-Valued Bottleneck Duality* (`arXiv:2410.00315` by Robert Ghrist, Julian Gould, and
Miguel Lopez), developed under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_00315.Arc`: directed edges `{e : V × V // D.Adj e.1 e.2}` of a digraph `D`,
  with finite arc sets `arcFinset`, `inArcs`, and `outArcs`.
* `Papers.arxiv_2410_00315.STCut`: directed $s$-$t$ cuts partitioning `V` into `left` and
  `right`, together with `STCut.IsMinimal` and minimal-cut refinement.
* `Papers.arxiv_2410_00315.STPath`: simple directed $s$-$t$ paths in `D`, together with the four
  combinatorial path-cut intersection and realization lemmas on general digraphs.
* `Papers.arxiv_2410_00315.FlowNetwork`: finite loopless acyclic directed networks with source
  and sink and two-sided reachability of intermediate vertices.
* `Papers.arxiv_2410_00315.pathBottleneck`, `Papers.arxiv_2410_00315.cutBottleneckCap`,
  `Papers.arxiv_2410_00315.LatticeFlow`, `Papers.arxiv_2410_00315.LatticeFlowBot`:
  lattice-valued path bottleneck values, cut bottleneck capacities, and join-conserving flows.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.00315`):
* Section 1.2: `FlowNetwork`, `STCut`, `STCut.IsMinimal`, `STPath`.
* Section 2.1: `pathBottleneck`, `cutBottleneckCap`,
  `cutBottleneckCapBot`, and the path-cut duality primitives `STPath.inter_cut_nonempty`,
  `STPath.exists_cut_inter_eq_singleton`, `STCut.IsMinimal.exists_path_mem_arcSet`.
* Section 3.1: `LatticeFlow`,
  `LatticeFlow.val`, `LatticeFlowBot`, `LatticeFlowBot.val`.

## Formalization Notes

None (core definitions).
-/

public section

namespace Papers.arxiv_2410_00315

open Relation TauCeti

/-! ### Directed arcs -/

/-- The type of directed arcs `(u, v)` of a digraph `D`. -/
abbrev Arc {V : Type*} (D : Digraph V) : Type _ := {e : V × V // D.Adj e.1 e.2}

/-- The finite set of all directed arcs of `D` on a finite vertex type. -/
noncomputable def arcFinset {V : Type*} [Finite V] (D : Digraph V) : Finset (Arc D) :=
  (Set.toFinite (Set.univ : Set (Arc D))).toFinset

lemma arcFinset_def {V : Type*} [Finite V] (D : Digraph V) :
    arcFinset D = (Set.toFinite (Set.univ : Set (Arc D))).toFinset := by rfl

@[simp] theorem mem_arcFinset {V : Type*} [Finite V] {D : Digraph V} (e : Arc D) :
    e ∈ arcFinset D := by simp [arcFinset]

/-- The finite set of directed arcs entering a vertex `v`. -/
noncomputable def inArcs {V : Type*} [Finite V] (D : Digraph V) (v : V) : Finset (Arc D) :=
  (Set.toFinite {e : Arc D | e.1.2 = v}).toFinset

lemma inArcs_def {V : Type*} [Finite V] (D : Digraph V) (v : V) :
    inArcs D v = (Set.toFinite {e : Arc D | e.1.2 = v}).toFinset := by rfl

@[simp] theorem mem_inArcs_iff {V : Type*} [Finite V] {D : Digraph V} {v : V} {e : Arc D} :
    e ∈ inArcs D v ↔ e.1.2 = v := by simp [inArcs]

/-- The finite set of directed arcs leaving a vertex `v`. -/
noncomputable def outArcs {V : Type*} [Finite V] (D : Digraph V) (v : V) : Finset (Arc D) :=
  (Set.toFinite {e : Arc D | e.1.1 = v}).toFinset

lemma outArcs_def {V : Type*} [Finite V] (D : Digraph V) (v : V) :
    outArcs D v = (Set.toFinite {e : Arc D | e.1.1 = v}).toFinset := by rfl

@[simp] theorem mem_outArcs_iff {V : Type*} [Finite V] {D : Digraph V} {v : V} {e : Arc D} :
    e ∈ outArcs D v ↔ e.1.1 = v := by simp [outArcs]

/-! ### Directed $s$-$t$ cuts -/

/-- A directed $s$-$t$ cut `C = (S, T)` partitioning `V` with `s ∈ S` and `t ∈ T`. -/
@[ext]
structure STCut {V : Type*} (D : Digraph V) (s t : V) where
  /-- Source side `S` of the vertex partition. -/
  left : Set V
  /-- Sink side `T` of the vertex partition. -/
  right : Set V
  /-- The source `s` lies in `left`. -/
  source_mem : s ∈ left
  /-- The sink `t` lies in `right`. -/
  sink_mem : t ∈ right
  /-- The two sides `left` and `right` are disjoint. -/
  disjoint : Disjoint left right
  /-- The two sides cover `V`. -/
  union_eq_univ : left ∪ right = Set.univ

namespace STCut

variable {V : Type*} {D : Digraph V} {s t : V}

/-- The sink side `C.right` is the complement of `C.left`. -/
theorem right_eq_compl_left (C : STCut D s t) : C.right = C.leftᶜ := by
  ext v
  refine ⟨fun hv hvl ↦ Set.disjoint_left.mp C.disjoint hvl hv, fun hvl ↦ ?_⟩
  exact (C.union_eq_univ ▸ Set.mem_univ v).resolve_left hvl

/-- A vertex lies in `C.right` iff it does not lie in `C.left`. -/
theorem mem_right_iff_notMem_left (C : STCut D s t) {v : V} : v ∈ C.right ↔ v ∉ C.left := by
  rw [C.right_eq_compl_left, Set.mem_compl_iff]

/-- The source `s` never lies in `C.right`. -/
@[simp] theorem source_notMem_right (C : STCut D s t) : s ∉ C.right := by
  rw [C.mem_right_iff_notMem_left]; exact not_not.mpr C.source_mem

/-- The sink `t` never lies in `C.left`. -/
@[simp] theorem sink_notMem_left (C : STCut D s t) : t ∉ C.left :=
  C.mem_right_iff_notMem_left.mp C.sink_mem

/-- Existence of an $s$-$t$ cut implies `s ≠ t`. -/
theorem source_ne_sink (C : STCut D s t) : s ≠ t := by
  rintro rfl; exact C.sink_notMem_left C.source_mem

/-- Two $s$-$t$ cuts are equal iff their `left` sets coincide. -/
theorem left_ext_iff {C₁ C₂ : STCut D s t} : C₁ = C₂ ↔ C₁.left = C₂.left := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext v <;> simp [mem_right_iff_notMem_left, h]

/-- Construct an $s$-$t$ cut from its source side `S` with `s ∈ S` and `t ∉ S`. -/
def ofLeft (D : Digraph V) {s t : V} (S : Set V) (hs : s ∈ S) (ht : t ∉ S) : STCut D s t :=
  ⟨S, Sᶜ, hs, ht, disjoint_compl_right, Set.union_compl_self S⟩

lemma ofLeft_def (D : Digraph V) {s t : V} (S : Set V) (hs : s ∈ S) (ht : t ∉ S) :
    ofLeft D S hs ht = ⟨S, Sᶜ, hs, ht, disjoint_compl_right, Set.union_compl_self S⟩ := by rfl

@[simp] theorem ofLeft_left (D : Digraph V) {s t : V} (S : Set V) (hs : s ∈ S) (ht : t ∉ S) :
    (ofLeft D S hs ht).left = S := by rfl

@[simp] theorem ofLeft_right (D : Digraph V) {s t : V} (S : Set V) (hs : s ∈ S) (ht : t ∉ S) :
    (ofLeft D S hs ht).right = Sᶜ := by rfl

/-- Equivalence between $s$-$t$ cuts and subsets `S ⊆ V` containing `s` and excluding `t`. -/
def equivLeftSet (D : Digraph V) (s t : V) :
    STCut D s t ≃ {S : Set V // s ∈ S ∧ t ∉ S} where
  toFun C := ⟨C.left, C.source_mem, C.sink_notMem_left⟩
  invFun S := ofLeft D S.1 S.2.1 S.2.2
  left_inv _ := left_ext_iff.mpr rfl
  right_inv _ := rfl

@[simp] theorem equivLeftSet_apply_coe (C : STCut D s t) :
    (equivLeftSet D s t C : Set V) = C.left := by rfl

@[simp] theorem equivLeftSet_symm_apply (S : {S : Set V // s ∈ S ∧ t ∉ S}) :
    (equivLeftSet D s t).symm S = ofLeft D S.1 S.2.1 S.2.2 := by rfl

instance instFinite [Finite V] : Finite (STCut D s t) :=
  Finite.of_equiv _ (equivLeftSet D s t).symm

/-- The set of directed arcs crossing from `C.left` to `C.right`. -/
def arcSet (C : STCut D s t) : Set (Arc D) :=
  {e : Arc D | e.1.1 ∈ C.left ∧ e.1.2 ∈ C.right}

lemma arcSet_def (C : STCut D s t) :
    C.arcSet = {e : Arc D | e.1.1 ∈ C.left ∧ e.1.2 ∈ C.right} := by rfl

@[simp] theorem mem_arcSet_iff {C : STCut D s t} {e : Arc D} :
    e ∈ C.arcSet ↔ e.1.1 ∈ C.left ∧ e.1.2 ∈ C.right := by rfl

/-- The finite set of directed arcs crossing an $s$-$t$ cut `C`. -/
noncomputable def arcs [Finite V] (C : STCut D s t) : Finset (Arc D) :=
  (Set.toFinite C.arcSet).toFinset

lemma arcs_def [Finite V] (C : STCut D s t) : C.arcs = (Set.toFinite C.arcSet).toFinset := by rfl

@[simp] theorem mem_arcs_iff [Finite V] {C : STCut D s t} {e : Arc D} :
    e ∈ C.arcs ↔ e ∈ C.arcSet := by simp [arcs]

@[simp] theorem coe_arcs [Finite V] (C : STCut D s t) : (C.arcs : Set (Arc D)) = C.arcSet := by
  ext e; simp

/-- An $s$-$t$ cut `C` is minimal if no $s$-$t$ cut has a strictly smaller set of cut arcs. -/
def IsMinimal (C : STCut D s t) : Prop := ¬ ∃ C' : STCut D s t, C'.arcSet ⊂ C.arcSet

lemma isMinimal_def (C : STCut D s t) :
    C.IsMinimal = ¬ ∃ C' : STCut D s t, C'.arcSet ⊂ C.arcSet := by rfl

@[simp] theorem isMinimal_iff {C : STCut D s t} :
    C.IsMinimal ↔ ¬ ∃ C' : STCut D s t, C'.arcSet ⊂ C.arcSet := by rfl

/-- Any $s$-$t$ cut whose arc set is contained in a minimal cut `C` has the same arc set as `C`. -/
theorem IsMinimal.eq_of_subset {C C' : STCut D s t} (hC : C.IsMinimal)
    (hsub : C'.arcSet ⊆ C.arcSet) : C'.arcSet = C.arcSet := by
  by_contra hne; exact hC ⟨C', lt_of_le_of_ne hsub hne⟩

/-- Every $s$-$t$ cut on a finite vertex set contains a minimal $s$-$t$ cut as an arc subset. -/
theorem exists_isMinimal_subset [Finite V] (C : STCut D s t) :
    ∃ C' : STCut D s t, C'.IsMinimal ∧ C'.arcSet ⊆ C.arcSet := by
  classical
  let SF : Finset (STCut D s t) := (Set.toFinite {C' : STCut D s t | C'.arcSet ⊆ C.arcSet}).toFinset
  have hSF : SF.Nonempty := ⟨C, (Set.Finite.mem_toFinset _).mpr Set.Subset.rfl⟩
  obtain ⟨C', hC'mem, hC'min⟩ := SF.exists_minimalFor (fun X : STCut D s t ↦ X.arcs.card) hSF
  have hC'sub : C'.arcSet ⊆ C.arcSet := (Set.Finite.mem_toFinset _).mp hC'mem
  refine ⟨C', fun ⟨C'', hssub⟩ ↦ ?_, hC'sub⟩
  have hC''mem : C'' ∈ SF := (Set.Finite.mem_toFinset _).mpr (hssub.subset.trans hC'sub)
  have hlt : C''.arcs.card < C'.arcs.card :=
    Finset.card_lt_card (by rwa [← Finset.coe_ssubset, coe_arcs, coe_arcs])
  exact not_le_of_gt hlt (hC'min hC''mem (le_of_lt hlt))

end STCut

/-- The finite set of all $s$-$t$ cuts of `D`. -/
noncomputable def stCutsFinset {V : Type*} [Finite V] (D : Digraph V) (s t : V) :
    Finset (STCut D s t) :=
  (Set.toFinite (Set.univ : Set (STCut D s t))).toFinset

lemma stCutsFinset_def {V : Type*} [Finite V] (D : Digraph V) (s t : V) :
    stCutsFinset D s t = (Set.toFinite (Set.univ : Set (STCut D s t))).toFinset := by rfl

@[simp] theorem mem_stCutsFinset {V : Type*} [Finite V] {D : Digraph V} {s t : V}
    (C : STCut D s t) : C ∈ stCutsFinset D s t := by simp [stCutsFinset]

/-- Whenever `s ≠ t`, there is at least one $s$-$t$ cut in `D` (for instance `({s}, {s}ᶜ)`). -/
theorem stCutsFinset_nonempty {V : Type*} [Finite V] (D : Digraph V) {s t : V} (hst : s ≠ t) :
    (stCutsFinset D s t).Nonempty :=
  ⟨STCut.ofLeft D {s} rfl (Ne.symm hst), mem_stCutsFinset _⟩

/-! ### Simple $s$-$t$ paths and path-cut duality primitives -/

/-- The type of simple directed $s$-$t$ paths in `D`. -/
abbrev STPath {V : Type*} (D : Digraph V) (s t : V) : Type _ :=
  {p : ArrowWalk D.AdjHom s t // p.IsPath}

private theorem list_eq_of_length_eq_of_heq_get {V : Type*} {l₁ l₂ : List V}
    (hlen : l₁.length = l₂.length) (hfn : HEq l₁.get l₂.get) : l₁ = l₂ := by
  rw [← List.ofFn_get l₁, ← List.ofFn_get l₂]
  have h1 : ∀ (n₁ n₂ : ℕ) (g₁ : Fin n₁ → V) (g₂ : Fin n₂ → V),
      n₁ = n₂ → HEq g₁ g₂ → List.ofFn g₁ = List.ofFn g₂ := by
    rintro n _ g₁ g₂ rfl hg; cases eq_of_heq hg; rfl
  exact h1 l₁.length l₂.length l₁.get l₂.get hlen hfn

private theorem finite_subtype_nodup_list {V : Type*} [Finite V] :
    Finite {l : List V // l.Nodup} := by
  let _ := Fintype.ofFinite V
  refine Finite.of_injective
    (fun l : {l : List V // l.Nodup} ↦
      (⟨⟨l.1.length, Nat.lt_succ_of_le l.2.length_le_card⟩, l.1.get⟩ :
        Σ k : Fin (Fintype.card V + 1), Fin k.1 → V)) ?_
  rintro ⟨l₁, _⟩ ⟨l₂, _⟩ h
  ext1
  exact list_eq_of_length_eq_of_heq_get (Fin.mk.inj (congrArg Sigma.fst h))
    (Sigma.mk.inj_iff.mp h).2

/-- For any finite digraph `D` and vertices `s, t`, the subtype `STPath D s t` of simple
$s$-$t$ paths is finite. -/
theorem finite_stPath {V : Type*} [Finite V] {D : Digraph V} {s t : V} :
    Finite (STPath D s t) := by
  have _ : Finite {l : List V // l.Nodup} := finite_subtype_nodup_list
  refine Finite.of_injective
    (fun P : STPath D s t ↦ (⟨P.1.vertices, P.1.isPath_def.mp P.2⟩ : {l : List V // l.Nodup})) ?_
  intro P₁ P₂ h; ext1; exact ArrowWalk.vertices_injective (congrArg Subtype.val h)

/-- The finite set of all simple directed $s$-$t$ paths in `D`. -/
noncomputable def stPathsFinset {V : Type*} [Finite V] (D : Digraph V) (s t : V) :
    Finset (STPath D s t) :=
  let _ : Finite (STPath D s t) := finite_stPath
  (Set.toFinite (Set.univ : Set (STPath D s t))).toFinset

lemma stPathsFinset_def {V : Type*} [Finite V] (D : Digraph V) (s t : V) :
    stPathsFinset D s t =
      let _ : Finite (STPath D s t) := finite_stPath
      (Set.toFinite (Set.univ : Set (STPath D s t))).toFinset := by rfl

@[simp] theorem mem_stPathsFinset {V : Type*} [Finite V] {D : Digraph V} {s t : V}
    (P : STPath D s t) : P ∈ stPathsFinset D s t := by
  let _ : Finite (STPath D s t) := finite_stPath
  simp [stPathsFinset]

/-- Simple $s$-$t$ paths exist in a finite digraph `D` iff `t` is reachable from `s`. -/
theorem stPathsFinset_nonempty_iff {V : Type*} [Finite V] {D : Digraph V} {s t : V} :
    (stPathsFinset D s t).Nonempty ↔ ReflTransGen D.Adj s t := by
  rw [← Digraph.nonempty_arrowWalk_iff_reflTransGen]
  refine ⟨fun ⟨P, _⟩ ↦ ⟨P.1⟩, fun ⟨p⟩ ↦ ?_⟩
  obtain ⟨p', hp', -⟩ := ArrowWalk.exists_isPath_vertices_subset p
  exact ⟨⟨p', hp'⟩, mem_stPathsFinset _⟩

namespace STPath

variable {V : Type*} {D : Digraph V} {s t : V}

/-- The set of directed arcs traversed by a simple $s$-$t$ path `P`. -/
def arcSet (P : STPath D s t) : Set (Arc D) := {e : Arc D | ⟨e.1.1, e.1.2, ⟨e.2⟩⟩ ∈ P.1.arrows}

lemma arcSet_def (P : STPath D s t) :
    P.arcSet = {e : Arc D | ⟨e.1.1, e.1.2, ⟨e.2⟩⟩ ∈ P.1.arrows} := by rfl

@[simp] theorem mem_arcSet_iff {P : STPath D s t} {e : Arc D} :
    e ∈ P.arcSet ↔ ⟨e.1.1, e.1.2, ⟨e.2⟩⟩ ∈ P.1.arrows := by rfl

/-- The finite set of directed arcs traversed by a simple $s$-$t$ path `P`. -/
noncomputable def arcs [Finite V] (P : STPath D s t) : Finset (Arc D) :=
  (Set.toFinite P.arcSet).toFinset

lemma arcs_def [Finite V] (P : STPath D s t) : P.arcs = (Set.toFinite P.arcSet).toFinset := by rfl

@[simp] theorem mem_arcs_iff [Finite V] {P : STPath D s t} {e : Arc D} :
    e ∈ P.arcs ↔ e ∈ P.arcSet := by simp [arcs]

@[simp] theorem coe_arcs [Finite V] (P : STPath D s t) : (P.arcs : Set (Arc D)) = P.arcSet := by
  ext e; simp

/-- When `s ≠ t`, every simple $s$-$t$ path traverses at least one arc. -/
theorem arcSet_nonempty (hst : s ≠ t) (P : STPath D s t) : P.arcSet.Nonempty := by
  obtain ⟨⟨u, v, ⟨huv⟩⟩, ha⟩ := List.exists_mem_of_ne_nil P.1.arrows (P.1.arrows_ne_nil hst)
  exact ⟨⟨(u, v), huv⟩, ha⟩

/-- Finite-set version of `STPath.arcSet_nonempty`. -/
theorem arcs_nonempty [Finite V] (hst : s ≠ t) (P : STPath D s t) : P.arcs.Nonempty := by
  obtain ⟨e, he⟩ := P.arcSet_nonempty hst; exact ⟨e, P.mem_arcs_iff.mpr he⟩

/-- Weak duality intersection lemma: every $s$-$t$ path and $s$-$t$ cut share at least one arc. -/
theorem inter_cut_nonempty (P : STPath D s t) (C : STCut D s t) :
    (P.arcSet ∩ C.arcSet).Nonempty := by
  obtain ⟨u, v, ⟨huv⟩, ha, hu, hv⟩ :=
    P.1.exists_mem_arrows_source_mem_target_notMem C.source_mem C.sink_notMem_left
  exact ⟨⟨(u, v), huv⟩, ha, hu, C.mem_right_iff_notMem_left.mpr hv⟩

/-- Finite-set version of `STPath.inter_cut_nonempty`. -/
theorem arcs_inter_cut_nonempty [Finite V] [DecidableEq (Arc D)] (P : STPath D s t)
    (C : STCut D s t) : (P.arcs ∩ C.arcs).Nonempty := by
  obtain ⟨e, heP, heC⟩ := P.inter_cut_nonempty C
  exact ⟨e, Finset.mem_inter.mpr ⟨P.mem_arcs_iff.mpr heP, C.mem_arcs_iff.mpr heC⟩⟩

private theorem target_mem_vertices_of_mem_arrows {Q : V → V → Type*} {a b x y : V}
    (p : ArrowWalk Q a b) {e : Q x y} (he : ⟨x, y, e⟩ ∈ p.arrows) : y ∈ p.vertices := by
  rw [p.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨x, y, e⟩, he, rfl⟩)

/-- Every arc on a simple $s$-$t$ path is isolated as the unique intersection with some $s$-$t$
cut. -/
theorem exists_cut_inter_eq_singleton (P : STPath D s t) {e : Arc D} (he : e ∈ P.arcSet) :
    ∃ C : STCut D s t, P.arcSet ∩ C.arcSet = {e} := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  have he_arr : (⟨u, v, ⟨huv⟩⟩ : Σ x y, D.AdjHom x y) ∈ P.1.arrows := P.mem_arcSet_iff.mp he
  obtain ⟨p₁, p₂, hp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_arr
  have hnodup : P.1.vertices.Nodup := P.1.isPath_def.mp P.2
  rw [hp, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp] at hnodup
  have hdisj := (List.nodup_append.mp hnodup).2.2
  have hne₁ : p₁.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ s u p₁
  have hp₁_decomp : p₁.vertices = p₁.vertices.dropLast ++ [u] := by
    have h := (List.dropLast_concat_getLast hne₁).symm
    rwa [@Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ s u p₁ hne₁] at h
  have hdisj_p₁_p₂ : ∀ x ∈ p₁.vertices, x ∉ p₂.vertices := by
    intro x hx hxp₂
    have hx' : x ∈ p₁.vertices.dropLast ∨ x = u :=
      ((iff_of_eq (congrArg (x ∈ ·) hp₁_decomp)).trans
        (by rw [List.mem_append, List.mem_singleton])).mp hx
    rcases hx' with hxd | rfl
    · exact hdisj x hxd x (List.mem_cons_of_mem u hxp₂) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1 hxp₂
  let S : Set V := {x : V | x ∈ p₁.vertices}
  have hs : s ∈ S := @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ s u p₁
  have ht : t ∉ S := fun hts ↦
    hdisj_p₁_p₂ t hts (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ v t p₂)
  have huS : u ∈ S := @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ s u p₁
  have hvS : v ∉ S := fun hvs ↦
    hdisj_p₁_p₂ v hvs (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ v t p₂)
  refine ⟨STCut.ofLeft D S hs ht, ?_⟩
  ext ⟨⟨x, y⟩, hxy⟩
  simp only [Set.mem_inter_iff, mem_arcSet_iff, STCut.mem_arcSet_iff, STCut.ofLeft_left,
    STCut.ofLeft_right, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun heq ↦ by cases heq; exact ⟨he_arr, huS, hvS⟩⟩
  rintro ⟨he', hxS, hyS⟩
  rw [hp, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
    ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, List.mem_append,
    List.mem_cons] at he'
  rcases he' with hp₁_arr | (heq | hp₂_arr)
  · exact False.elim (hyS (target_mem_vertices_of_mem_arrows p₁ hp₁_arr))
  · obtain ⟨rfl, heq'⟩ := Sigma.mk.inj_iff.mp heq
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq heq')
    rfl
  · exact False.elim (hdisj_p₁_p₂ x hxS (p₂.source_mem_vertices_of_mem_arrows hp₂_arr))

/-- Every arc on a simple $s$-$t$ path on a finite vertex set is the unique intersection with some
minimal $s$-$t$ cut. -/
theorem exists_isMinimal_cut_inter_eq_singleton [Finite V] (P : STPath D s t) {e : Arc D}
    (he : e ∈ P.arcSet) :
    ∃ C : STCut D s t, C.IsMinimal ∧ P.arcSet ∩ C.arcSet = {e} := by
  obtain ⟨C₀, hC₀⟩ := P.exists_cut_inter_eq_singleton he
  obtain ⟨C, hCmin, hCsub⟩ := C₀.exists_isMinimal_subset
  have hsub : P.arcSet ∩ C.arcSet ⊆ {e} := hC₀ ▸ Set.inter_subset_inter_right P.arcSet hCsub
  obtain ⟨e', he'⟩ := P.inter_cut_nonempty C
  refine ⟨C, hCmin, Set.Subset.antisymm hsub ?_⟩
  rintro x rfl
  rwa [← Set.mem_singleton_iff.mp (hsub he')]

end STPath

/-- Whenever at least one $s$-$t$ path exists, every $s$-$t$ cut has a nonempty arc set. -/
theorem STCut.arcs_nonempty_of_paths_nonempty {V : Type*} [Finite V] {D : Digraph V} {s t : V}
    (hP : (stPathsFinset D s t).Nonempty) (C : STCut D s t) : C.arcs.Nonempty := by
  obtain ⟨P, -⟩ := hP
  obtain ⟨e, -, heC⟩ := P.inter_cut_nonempty C
  exact ⟨e, C.mem_arcs_iff.mpr heC⟩

/-- Every arc of a minimal $s$-$t$ cut lies on some simple $s$-$t$ path. -/
theorem STCut.IsMinimal.exists_path_mem_arcSet {V : Type*} {D : Digraph V} {s t : V}
    {C : STCut D s t} (hmin : C.IsMinimal) {e : Arc D} (he : e ∈ C.arcSet) :
    ∃ P : STPath D s t, e ∈ P.arcSet := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  have huL : u ∈ C.left := he.1
  have hvR : v ∈ C.right := he.2
  let S' : Set V :=
    {x : V | ∃ hx : x ∈ C.left, ReflTransGen (D.induce C.left).Adj ⟨s, C.source_mem⟩ ⟨x, hx⟩}
  have hsS' : s ∈ S' := ⟨C.source_mem, ReflTransGen.refl⟩
  have htS' : t ∉ S' := fun ⟨htL, _⟩ ↦ C.sink_notMem_left htL
  let C_L : STCut D s t := STCut.ofLeft D S' hsS' htS'
  have hCL_sub : C_L.arcSet ⊆ C.arcSet := by
    rintro ⟨⟨x, y⟩, hxy⟩ ⟨⟨hxL, hsx⟩, hyS'⟩
    exact ⟨hxL, C.mem_right_iff_notMem_left.mpr fun hyL ↦
      hyS' ⟨hyL, hsx.tail (Digraph.induce_adj.mpr hxy)⟩⟩
  have heCL : (⟨(u, v), huv⟩ : Arc D) ∈ C_L.arcSet :=
    (hmin.eq_of_subset hCL_sub).symm ▸ ⟨huL, hvR⟩
  obtain ⟨w₁, hw₁⟩ :=
    (Digraph.reflTransGen_induce_iff (D := D) (S := C.left)
      (s := ⟨s, C.source_mem⟩) (t := ⟨u, huL⟩)).mp heCL.1.2
  obtain ⟨p₁0, hp₁0, hp₁_sub⟩ := ArrowWalk.exists_isPath_vertices_subset w₁
  let p₁ : ArrowWalk D.AdjHom s u := p₁0
  let T' : Set V :=
    {y : V | ∃ hy : y ∈ C.right, ReflTransGen (D.induce C.right).Adj ⟨y, hy⟩ ⟨t, C.sink_mem⟩}
  have hsT'c : s ∈ T'ᶜ := fun ⟨hsR, _⟩ ↦ C.source_notMem_right hsR
  have htT'c : t ∉ T'ᶜ := not_not.mpr ⟨C.sink_mem, ReflTransGen.refl⟩
  let C_R : STCut D s t := STCut.ofLeft D T'ᶜ hsT'c htT'c
  have hCR_sub : C_R.arcSet ⊆ C.arcSet := by
    rintro ⟨⟨x, y⟩, hxy⟩ ⟨hxT'c, hyT'cc⟩
    obtain ⟨hyR, hyt⟩ := not_not.mp hyT'cc
    refine ⟨by_contra fun hxL ↦ hxT'c ⟨C.mem_right_iff_notMem_left.mpr hxL,
      ReflTransGen.head (Digraph.induce_adj.mpr hxy) hyt⟩, hyR⟩
  have heCR : (⟨(u, v), huv⟩ : Arc D) ∈ C_R.arcSet :=
    (hmin.eq_of_subset hCR_sub).symm ▸ ⟨huL, hvR⟩
  obtain ⟨w₂, hw₂⟩ :=
    (Digraph.reflTransGen_induce_iff (D := D) (S := C.right)
      (s := ⟨v, hvR⟩) (t := ⟨t, C.sink_mem⟩)).mp (not_not.mp heCR.2).2
  obtain ⟨p₂0, hp₂0, hp₂_sub⟩ := ArrowWalk.exists_isPath_vertices_subset w₂
  let p₂ : ArrowWalk D.AdjHom v t := p₂0
  let q : ArrowWalk D.AdjHom s t := p₁.comp (((ArrowWalk.nil u).cons ⟨huv⟩).comp p₂)
  have hq_path : q.IsPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
    have hne₁ : p₁.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ s u p₁
    have hp₁_eq : p₁.vertices = p₁.vertices.dropLast ++ [u] := by
      have h := (List.dropLast_concat_getLast hne₁).symm
      rwa [@Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ s u p₁ hne₁] at h
    have hconcat : p₁.vertices.dropLast ++ (u :: p₂.vertices) = p₁.vertices ++ p₂.vertices :=
      (List.append_assoc p₁.vertices.dropLast [u] p₂.vertices).symm.trans
        (congrArg (· ++ p₂.vertices) hp₁_eq.symm)
    rw [hconcat]
    refine List.nodup_append.mpr ⟨p₁.isPath_def.mp hp₁0, p₂.isPath_def.mp hp₂0, ?_⟩
    rintro a ha b hb rfl
    exact Set.disjoint_left.mp C.disjoint (hw₁ a (hp₁_sub ha)) (hw₂ a (hp₂_sub hb))
  refine ⟨⟨q, hq_path⟩, ?_⟩
  rw [STPath.mem_arcSet_iff]
  have hmem : (⟨u, v, ⟨huv⟩⟩ : Σ x y, D.AdjHom x y) ∈
      p₁.arrows ++ ((⟨u, v, ⟨huv⟩⟩ : Σ x y, D.AdjHom x y) :: p₂.arrows) :=
    List.mem_append_right _ (List.mem_cons_self ..)
  simpa only [q, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
    List.nil_append, List.singleton_append] using hmem

/-! ### Flow networks -/

/-- A finite flow network `(G, s, t)` without self-loops or directed cycles, with distinct source
`s` (all incident arcs outgoing) and sink `t` (all incident arcs incoming), such that every vertex
`v ∉ {s, t}` lies on directed walks `s ⇝ v` and `v ⇝ t`. -/
structure FlowNetwork (V : Type*) [Finite V] where
  /-- Underlying directed graph `G = (V, E)`. -/
  digraph : Digraph V
  /-- Source vertex `s`. -/
  source : V
  /-- Sink vertex `t`. -/
  sink : V
  /-- `G` has no self-loops. -/
  isLoopless : digraph.IsLoopless
  /-- `G` has no directed cycles. -/
  isAcyclic : digraph.IsAcyclic
  /-- The source and sink are distinct. -/
  source_ne_sink : source ≠ sink
  /-- All edges incident to `source` are outgoing. -/
  isSource_source : digraph.IsSource source
  /-- All edges incident to `sink` are incoming. -/
  isSink_sink : digraph.IsSink sink
  /-- Every intermediate vertex `v ∉ {source, sink}` is reachable from `source` and reaches `sink`.
  -/
  forall_other_reachable :
    ∀ v : V, v ≠ source → v ≠ sink →
      ReflTransGen digraph.Adj source v ∧ ReflTransGen digraph.Adj v sink

namespace FlowNetwork

variable {V : Type*} [Finite V] (N : FlowNetwork V)

/-- The finite set of all simple $s$-$t$ paths in `N`. -/
noncomputable def paths : Finset (STPath N.digraph N.source N.sink) :=
  stPathsFinset N.digraph N.source N.sink

lemma paths_def : N.paths = stPathsFinset N.digraph N.source N.sink := by rfl

@[simp] theorem mem_paths (P : STPath N.digraph N.source N.sink) : P ∈ N.paths :=
  mem_stPathsFinset P

/-- The finite set of all $s$-$t$ cuts in `N`. -/
noncomputable def cuts : Finset (STCut N.digraph N.source N.sink) :=
  stCutsFinset N.digraph N.source N.sink

lemma cuts_def : N.cuts = stCutsFinset N.digraph N.source N.sink := by rfl

@[simp] theorem mem_cuts (C : STCut N.digraph N.source N.sink) : C ∈ N.cuts := mem_stCutsFinset C

/-- Every flow network has at least one $s$-$t$ cut. -/
theorem cuts_nonempty : N.cuts.Nonempty := stCutsFinset_nonempty N.digraph N.source_ne_sink

/-- In a flow network, every directed walk is a simple path by acyclicity. -/
theorem isPath_of_arrowWalk {N : FlowNetwork V} {u v : V}
    (p : ArrowWalk N.digraph.AdjHom u v) : p.IsPath :=
  N.isAcyclic.isPath_arrowWalk p

/-- Every arc in a flow network lies on at least one simple $s$-$t$ path. -/
theorem exists_path_of_arc (e : Arc N.digraph) :
    ∃ P : STPath N.digraph N.source N.sink, e ∈ P.arcSet := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  have hut : u ≠ N.sink := fun h ↦ N.isSink_sink.not_adj v (h ▸ huv)
  have hvs : v ≠ N.source := fun h ↦ N.isSource_source.not_adj u (h ▸ huv)
  have hsu : ReflTransGen N.digraph.Adj N.source u := by
    by_cases hus : u = N.source
    · exact hus ▸ ReflTransGen.refl
    · exact (N.forall_other_reachable u hus hut).1
  have hvt : ReflTransGen N.digraph.Adj v N.sink := by
    by_cases hvt' : v = N.sink
    · exact hvt' ▸ ReflTransGen.refl
    · exact (N.forall_other_reachable v hvs hvt').2
  obtain ⟨p₁⟩ := N.digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hsu
  obtain ⟨p₂⟩ := N.digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvt
  let q : ArrowWalk N.digraph.AdjHom N.source N.sink :=
    p₁.comp (((ArrowWalk.nil u).cons ⟨huv⟩).comp p₂)
  refine ⟨⟨q, N.isPath_of_arrowWalk q⟩, ?_⟩
  rw [STPath.mem_arcSet_iff]
  have hmem : (⟨u, v, ⟨huv⟩⟩ : Σ x y, N.digraph.AdjHom x y) ∈
      p₁.arrows ++ ((⟨u, v, ⟨huv⟩⟩ : Σ x y, N.digraph.AdjHom x y) :: p₂.arrows) :=
    List.mem_append_right _ (List.mem_cons_self ..)
  simpa only [q, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
    List.nil_append, List.singleton_append] using hmem

/-- A flow network has an $s$-$t$ path iff it has at least one arc. -/
theorem paths_nonempty_iff_arcs_nonempty :
    N.paths.Nonempty ↔ (arcFinset N.digraph).Nonempty := by
  refine ⟨fun ⟨P, _⟩ ↦ ?_, fun ⟨e, _⟩ ↦ ?_⟩
  · obtain ⟨e, -⟩ := P.arcs_nonempty N.source_ne_sink; exact ⟨e, mem_arcFinset e⟩
  · obtain ⟨P, -⟩ := N.exists_path_of_arc e; exact ⟨P, N.mem_paths P⟩

/-- Every intermediate vertex `v ∉ {source, sink}` in a flow network has an incoming arc. -/
theorem inArcs_nonempty {N : FlowNetwork V} {v : V} (hvs : v ≠ N.source) (hvt : v ≠ N.sink) :
    (inArcs N.digraph v).Nonempty := by
  rcases ReflTransGen.cases_tail (N.forall_other_reachable v hvs hvt).1 with h | ⟨u, -, huv⟩
  · exact absurd h hvs
  · exact ⟨⟨(u, v), huv⟩, mem_inArcs_iff.mpr rfl⟩

/-- Every intermediate vertex `v ∉ {source, sink}` in a flow network has an outgoing arc. -/
theorem outArcs_nonempty {N : FlowNetwork V} {v : V} (hvs : v ≠ N.source) (hvt : v ≠ N.sink) :
    (outArcs N.digraph v).Nonempty := by
  rcases ReflTransGen.cases_head (N.forall_other_reachable v hvs hvt).2 with h | ⟨w, hvw, -⟩
  · exact absurd h hvt
  · exact ⟨⟨(v, w), hvw⟩, mem_outArcs_iff.mpr rfl⟩

/-- Whenever `N.paths` is nonempty, `N.source` has at least one outgoing arc. -/
theorem outArcs_source_nonempty {N : FlowNetwork V} (hP : N.paths.Nonempty) :
    (outArcs N.digraph N.source).Nonempty := by
  rcases ReflTransGen.cases_head (stPathsFinset_nonempty_iff.mp hP) with h | ⟨w, hsw, -⟩
  · exact absurd h N.source_ne_sink
  · exact ⟨⟨(N.source, w), hsw⟩, mem_outArcs_iff.mpr rfl⟩

/-- Whenever `N.paths` is nonempty, `N.sink` has at least one incoming arc. -/
theorem inArcs_sink_nonempty {N : FlowNetwork V} (hP : N.paths.Nonempty) :
    (inArcs N.digraph N.sink).Nonempty := by
  rcases ReflTransGen.cases_tail (stPathsFinset_nonempty_iff.mp hP) with h | ⟨u, -, hut⟩
  · exact absurd h.symm N.source_ne_sink
  · exact ⟨⟨(u, N.sink), hut⟩, mem_inArcs_iff.mpr rfl⟩

/-- Whenever `N.paths` is nonempty, every $s$-$t$ cut in `N` has at least one crossing arc. -/
theorem cut_arcs_nonempty {N : FlowNetwork V} (hP : N.paths.Nonempty)
    (C : STCut N.digraph N.source N.sink) : C.arcs.Nonempty :=
  STCut.arcs_nonempty_of_paths_nonempty hP C

end FlowNetwork

/-! ### Bottleneck capacities and lattice-valued flows -/

/-- The bottleneck value `⋀_{e ∈ P} c(e)` of a simple $s$-$t$ path `P` for `s ≠ t`. -/
noncomputable def pathBottleneck {V L : Type*} [Finite V] [SemilatticeInf L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (hst : s ≠ t) (P : STPath D s t) : L :=
  P.arcs.inf' (P.arcs_nonempty hst) c

lemma pathBottleneck_def {V L : Type*} [Finite V] [SemilatticeInf L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (hst : s ≠ t) (P : STPath D s t) :
    pathBottleneck c hst P = P.arcs.inf' (P.arcs_nonempty hst) c := by rfl

@[simp] theorem le_pathBottleneck_iff {V L : Type*} [Finite V] [SemilatticeInf L]
    {D : Digraph V} {c : Arc D → L} {s t : V} {hst : s ≠ t} {P : STPath D s t} {x : L} :
    x ≤ pathBottleneck c hst P ↔ ∀ e ∈ P.arcSet, x ≤ c e := by
  rw [pathBottleneck_def, Finset.le_inf'_iff]; simp

/-- The bottleneck value of `P` is bounded above by the capacity of every arc on `P`. -/
theorem pathBottleneck_le {V L : Type*} [Finite V] [SemilatticeInf L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (hst : s ≠ t) (P : STPath D s t)
    {e : Arc D} (he : e ∈ P.arcSet) : pathBottleneck c hst P ≤ c e :=
  Finset.inf'_le c (P.mem_arcs_iff.mpr he)

/-- The bottleneck capacity `⋁_{e ∈ C} c(e)` of a nonempty $s$-$t$ cut `C`. -/
noncomputable def cutBottleneckCap {V L : Type*} [Finite V] [SemilatticeSup L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (C : STCut D s t) (hC : C.arcs.Nonempty) : L :=
  C.arcs.sup' hC c

lemma cutBottleneckCap_def {V L : Type*} [Finite V] [SemilatticeSup L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (C : STCut D s t) (hC : C.arcs.Nonempty) :
    cutBottleneckCap c C hC = C.arcs.sup' hC c := by rfl

@[simp] theorem cutBottleneckCap_le_iff {V L : Type*} [Finite V] [SemilatticeSup L]
    {D : Digraph V} {c : Arc D → L} {s t : V} {C : STCut D s t} {hC : C.arcs.Nonempty} {x : L} :
    cutBottleneckCap c C hC ≤ x ↔ ∀ e ∈ C.arcSet, c e ≤ x := by
  rw [cutBottleneckCap_def, Finset.sup'_le_iff]; simp

/-- The capacity of any crossing arc of `C` is bounded above by `cutBottleneckCap c C hC`. -/
theorem le_cutBottleneckCap {V L : Type*} [Finite V] [SemilatticeSup L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (C : STCut D s t) (hC : C.arcs.Nonempty)
    {e : Arc D} (he : e ∈ C.arcSet) : c e ≤ cutBottleneckCap c C hC :=
  Finset.le_sup' c (C.mem_arcs_iff.mpr he)

/-- The bottleneck capacity `⋁_{e ∈ C} c(e)` of an $s$-$t$ cut in a join-semilattice with bottom
`⊥` (evaluating to `⊥` when `C` has no crossing arcs). -/
noncomputable def cutBottleneckCapBot {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (C : STCut D s t) : L :=
  C.arcs.sup c

lemma cutBottleneckCapBot_def {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (C : STCut D s t) :
    cutBottleneckCapBot c C = C.arcs.sup c := by rfl

@[simp] theorem cutBottleneckCapBot_le_iff {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
    {D : Digraph V} {c : Arc D → L} {s t : V} {C : STCut D s t} {x : L} :
    cutBottleneckCapBot c C ≤ x ↔ ∀ e ∈ C.arcSet, c e ≤ x := by
  rw [cutBottleneckCapBot_def, Finset.sup_le_iff]; simp

/-- The capacity of any crossing arc of `C` is bounded above by `cutBottleneckCapBot c C`. -/
theorem le_cutBottleneckCapBot {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
    {D : Digraph V} (c : Arc D → L) {s t : V} (C : STCut D s t) {e : Arc D} (he : e ∈ C.arcSet) :
    c e ≤ cutBottleneckCapBot c C :=
  Finset.le_sup (f := c) (C.mem_arcs_iff.mpr he)

/-- When `C.arcs` is nonempty, `cutBottleneckCapBot` agrees with `cutBottleneckCap`. -/
theorem cutBottleneckCapBot_eq_cutBottleneckCap {V L : Type*} [Finite V] [SemilatticeSup L]
    [OrderBot L] {D : Digraph V} (c : Arc D → L) {s t : V} (C : STCut D s t)
    (hC : C.arcs.Nonempty) : cutBottleneckCapBot c C = cutBottleneckCap c C hC := by
  rw [cutBottleneckCapBot_def, cutBottleneckCap_def, Finset.sup'_eq_sup]

/-- An $L$-valued bottleneck flow `ϕ : E → L` on a flow network `N` with capacity `c`, satisfying
`ϕ(e) ≤ c(e)` and join-conservation `⋁_{e ∈ in(v)} ϕ(e) = ⋁_{e ∈ out(v)} ϕ(e)` at every
intermediate vertex `v ∉ {s, t}`. -/
@[ext]
structure LatticeFlow {V L : Type*} [Finite V] [SemilatticeSup L]
    (N : FlowNetwork V) (c : Arc N.digraph → L) where
  /-- Underlying edge assignment `ϕ : E → L`. -/
  toFun : Arc N.digraph → L
  /-- Capacity bound `ϕ(e) ≤ c(e)` on every arc. -/
  le_cap : ∀ e : Arc N.digraph, toFun e ≤ c e
  /-- Join-flow conservation at every vertex `v ∉ {source, sink}`. -/
  conserve :
    ∀ (v : V) (hvs : v ≠ N.source) (hvt : v ≠ N.sink),
      (inArcs N.digraph v).sup' (N.inArcs_nonempty hvs hvt) toFun =
        (outArcs N.digraph v).sup' (N.outArcs_nonempty hvs hvt) toFun

namespace LatticeFlow

variable {V L : Type*} [Finite V] [SemilatticeSup L]
  {N : FlowNetwork V} {c : Arc N.digraph → L}

instance instFunLike : FunLike (LatticeFlow N c) (Arc N.digraph) L where
  coe := LatticeFlow.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : Arc N.digraph → L) (hcap : ∀ e, f e ≤ c e) (hcons) :
    ⇑(LatticeFlow.mk f hcap hcons : LatticeFlow N c) = f := by rfl

@[simp] theorem toFun_eq_coe (ϕ : LatticeFlow N c) : ϕ.toFun = ⇑ϕ := by rfl

/-- The flow value `val(ϕ) = ⋁_{(s, v) ∈ E} ϕ(s, v)` of an $L$-valued bottleneck flow. -/
noncomputable def val (hP : N.paths.Nonempty) (ϕ : LatticeFlow N c) : L :=
  (outArcs N.digraph N.source).sup' (N.outArcs_source_nonempty hP) ϕ

lemma val_def (hP : N.paths.Nonempty) (ϕ : LatticeFlow N c) :
    ϕ.val hP = (outArcs N.digraph N.source).sup' (N.outArcs_source_nonempty hP) ϕ := by rfl

@[simp] theorem val_le_iff {hP : N.paths.Nonempty} {ϕ : LatticeFlow N c} {x : L} :
    ϕ.val hP ≤ x ↔ ∀ e ∈ outArcs N.digraph N.source, ϕ e ≤ x := by
  rw [val_def, Finset.sup'_le_iff]

/-- Every outgoing source arc carries flow at most `ϕ.val hP`. -/
theorem le_val {hP : N.paths.Nonempty} (ϕ : LatticeFlow N c)
    {e : Arc N.digraph} (he : e ∈ outArcs N.digraph N.source) : ϕ e ≤ ϕ.val hP :=
  Finset.le_sup' (⇑ϕ) he

end LatticeFlow

/-- An $L$-valued bottleneck flow `ϕ : E → L` on an arbitrary finite digraph `(D, s, t)` (allowing
dead ends) taking values in a join-semilattice with bottom `⊥`. -/
@[ext]
structure LatticeFlowBot {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
    (D : Digraph V) (s t : V) (c : Arc D → L) where
  /-- Underlying edge assignment `ϕ : E → L`. -/
  toFun : Arc D → L
  /-- Capacity bound `ϕ(e) ≤ c(e)` on every arc. -/
  le_cap : ∀ e : Arc D, toFun e ≤ c e
  /-- Join-flow conservation at every vertex `v ∉ {s, t}` (with empty join `⊥` at dead ends). -/
  conserve :
    ∀ v : V, v ≠ s → v ≠ t → (inArcs D v).sup toFun = (outArcs D v).sup toFun

namespace LatticeFlowBot

variable {V L : Type*} [Finite V] [SemilatticeSup L] [OrderBot L]
  {D : Digraph V} {s t : V} {c : Arc D → L}

instance instFunLike : FunLike (LatticeFlowBot D s t c) (Arc D) L where
  coe := LatticeFlowBot.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : Arc D → L) (hcap : ∀ e, f e ≤ c e) (hcons) :
    ⇑(LatticeFlowBot.mk f hcap hcons : LatticeFlowBot D s t c) = f := by rfl

@[simp] theorem toFun_eq_coe (ϕ : LatticeFlowBot D s t c) : ϕ.toFun = ⇑ϕ := by rfl

/-- The flow value `val(ϕ) = ⋁_{(s, v) ∈ E} ϕ(s, v)` (or `⊥` if `s` has no outgoing arcs). -/
noncomputable def val (ϕ : LatticeFlowBot D s t c) : L :=
  (outArcs D s).sup ϕ

lemma val_def (ϕ : LatticeFlowBot D s t c) : ϕ.val = (outArcs D s).sup ϕ := by rfl

@[simp] theorem val_le_iff {ϕ : LatticeFlowBot D s t c} {x : L} :
    ϕ.val ≤ x ↔ ∀ e ∈ outArcs D s, ϕ e ≤ x := by
  rw [val_def, Finset.sup_le_iff]

/-- Every outgoing source arc carries flow at most `ϕ.val`. -/
theorem le_val (ϕ : LatticeFlowBot D s t c) {e : Arc D} (he : e ∈ outArcs D s) :
    ϕ e ≤ ϕ.val :=
  Finset.le_sup (f := ⇑ϕ) he

end LatticeFlowBot

end Papers.arxiv_2410_00315
end
