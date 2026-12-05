module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "A note on
   semi-transitivity of Mycielski graphs", arXiv:2408.05066, https://arxiv.org/abs/2408.05066.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Semi-Transitive Digraphs, Shortcuts, and Closure Properties

Foundational definitions and structural closure properties for transitive, path-transitive,
shortcut-free, and semi-transitive digraphs and simple graphs on arbitrary (possibly empty or
infinite) vertex types:

1. **Transitive digraphs (`IsTransitiveDigraph`)**: transitivity of `D.Adj`, reduction of
   positive-length reachability `Relation.TransGen D.Adj` to single arcs, acyclicity under
   asymmetry or looplessness, converse invariance, embedding pullback, induced subdigraphs, and
   isomorphism invariance.
2. **Path-transitive and semi-transitive digraphs (`IsPathTransitive`,
   `IsSemiTransitiveDigraph`)**: path-transitivity along simple directed paths (`Fin (k + 1) → V`),
   bidirectional endpoint characterization on acyclic digraphs, hereditary closure under digraph
   embeddings and induced subdigraphs, converse invariance, and isomorphism invariance.
3. **Shortcuts and shortcut-freeness (`IsShortcut`, `IsShortcutFree`)**: finite acyclic
   non-transitive induced subdigraphs spanned by a shortcutted directed path, equivalence of
   path-transitivity and shortcut-freeness on acyclic digraphs, the `4`-vertex lower bound on any
   shortcut, and semi-transitivity of acyclic digraphs whose directed paths have length at most `2`.
4. **Semi-transitive simple graphs (`IsSemiTransitive`)**: simple graphs admitting a semi-transitive
   orientation, pullback along induced simple-graph embeddings (`digraphComap`), hereditary closure
   under induced embeddings and subgraphs, and isomorphism invariance.

## Main declarations

- `IsTransitiveDigraph`, `IsTransitiveDigraph.adj_of_transGen`,
  `IsTransitiveDigraph.isAcyclic_of_isOriented`
- `IsPathTransitive`, `IsSemiTransitiveDigraph`,
  `isPathTransitive_iff_or_reverse_of_isAcyclic`
- `IsShortcut`, `IsShortcutFree`, `isPathTransitive_iff_isShortcutFree_of_isAcyclic`,
  `isSemiTransitiveDigraph_iff_isAcyclic_and_isShortcutFree`, `IsShortcut.three_le_length`,
  `IsShortcut.four_le_card`, `isSemiTransitiveDigraph_of_forall_path_length_le_two`
- `digraphComap`, `IsSemiTransitive`, `IsSemiTransitive.of_embedding`,
  `IsSemiTransitive.induce`, `iso_isSemiTransitive_iff`

## Source correspondence

- `main.tex` (`arXiv:2408.05066`, Section 1.1, lines 170–171):
  - Semi-transitive orientation via acyclicity and directed paths: `IsPathTransitive`,
    `IsSemiTransitiveDigraph`, `isPathTransitive_iff_or_reverse_of_isAcyclic`.
  - Shortcuts, `4`-vertex lower bound, and acyclic shortcut-free equivalence: `IsShortcut`,
    `IsShortcutFree`, `IsShortcut.three_le_length`, `IsShortcut.four_le_card`,
    `isSemiTransitiveDigraph_iff_isAcyclic_and_isShortcutFree`.
  - Semi-transitive simple graph: `IsSemiTransitive`.
-/

public section

namespace Papers.arxiv_2408_05066

open Function Relation

section Transitivity

variable {V W : Type*}

/-- A digraph `D` is transitive if `(u, v)` and `(v, w)` being arcs implies `(u, w)` is an arc. -/
def IsTransitiveDigraph (D : Digraph V) : Prop :=
  ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → D.Adj u w

/-- Definitional unfolding of `IsTransitiveDigraph`. -/
lemma isTransitiveDigraph_def (D : Digraph V) :
    IsTransitiveDigraph D = ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → D.Adj u w := by rfl

/-- Characterization of `IsTransitiveDigraph`. -/
@[grind =] theorem isTransitiveDigraph_iff {D : Digraph V} :
    IsTransitiveDigraph D ↔ ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → D.Adj u w := .rfl

/-- Composition of adjacent arcs in a transitive digraph. -/
theorem IsTransitiveDigraph.adj {D : Digraph V} (h : IsTransitiveDigraph D) {u v w : V}
    (huv : D.Adj u v) (hvw : D.Adj v w) : D.Adj u w :=
  h huv hvw

/-- Every positive-length directed walk in a transitive digraph yields a direct arc. -/
theorem IsTransitiveDigraph.adj_of_transGen {D : Digraph V} (h : IsTransitiveDigraph D)
    {u v : V} (huv : TransGen D.Adj u v) : D.Adj u v := by
  induction huv with
  | single hadj => exact hadj
  | tail _ hadj ih => exact h ih hadj

/-- Every transitive oriented (asymmetric) digraph is acyclic. -/
theorem IsTransitiveDigraph.isAcyclic_of_isOriented {D : Digraph V}
    (ht : IsTransitiveDigraph D) (ho : D.IsOriented) : D.IsAcyclic :=
  fun v hv ↦ ho.isLoopless v (ht.adj_of_transGen hv)

/-- Every transitive loopless digraph is acyclic. -/
theorem IsTransitiveDigraph.isAcyclic_of_isLoopless {D : Digraph V}
    (ht : IsTransitiveDigraph D) (hl : D.IsLoopless) : D.IsAcyclic :=
  fun v hv ↦ hl v (ht.adj_of_transGen hv)

/-- The empty digraph `⊥` is transitive. -/
@[simp] theorem isTransitiveDigraph_bot : IsTransitiveDigraph (⊥ : Digraph V) :=
  fun _ _ _ h ↦ h.elim

/-- The complete digraph `⊤` is transitive. -/
@[simp] theorem isTransitiveDigraph_top : IsTransitiveDigraph (⊤ : Digraph V) :=
  fun _ _ _ _ _ ↦ trivial

/-- Arc reversal preserves and reflects transitivity. -/
@[simp] theorem isTransitiveDigraph_reverse_iff {D : Digraph V} :
    IsTransitiveDigraph D.reverse ↔ IsTransitiveDigraph D :=
  ⟨fun h _ _ _ huv hvw ↦ h hvw huv, fun h _ _ _ huv hvw ↦ h hvw huv⟩

/-- The converse `D.reverse` of a transitive digraph is transitive. -/
theorem IsTransitiveDigraph.reverse {D : Digraph V} (h : IsTransitiveDigraph D) :
    IsTransitiveDigraph D.reverse :=
  isTransitiveDigraph_reverse_iff.mpr h

/-- Transitivity pulls back along digraph embeddings. -/
theorem IsTransitiveDigraph.of_embedding {D₁ : Digraph V} {D₂ : Digraph W}
    (h : IsTransitiveDigraph D₂) (φ : D₁.Embedding D₂) : IsTransitiveDigraph D₁ :=
  fun _ _ _ huv hvw ↦ φ.map_rel_iff.mp (h (φ.map_rel_iff.mpr huv) (φ.map_rel_iff.mpr hvw))

/-- Every induced subdigraph of a transitive digraph is transitive. -/
theorem IsTransitiveDigraph.induce {D : Digraph V} (h : IsTransitiveDigraph D) (S : Set V) :
    IsTransitiveDigraph (D.induce S) :=
  fun _ _ _ huv hvw ↦ Digraph.induce_adj.mpr (h (Digraph.induce_adj.mp huv)
    (Digraph.induce_adj.mp hvw))

/-- Digraph isomorphisms preserve and reflect transitivity. -/
theorem digraphIso_isTransitiveDigraph_iff {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    IsTransitiveDigraph D₁ ↔ IsTransitiveDigraph D₂ :=
  ⟨fun h ↦ h.of_embedding φ.symm.toRelEmbedding, fun h ↦ h.of_embedding φ.toRelEmbedding⟩

end Transitivity

section PathTransitiveAndSemiTransitive

variable {V W : Type*}

/-- A digraph `D` is path-transitive if whenever `(v 0, ..., v k)` (`k ≥ 1`) is a simple
directed path in `D` with shortcutting arc `(v 0, v k)`, every forward pair `(v i, v j)`
(`i < j`) is an arc of `D`. -/
def IsPathTransitive (D : Digraph V) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (v : Fin (k + 1) → V),
    Injective v → (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) →
    D.Adj (v 0) (v (Fin.last k)) →
    ∀ i j : Fin (k + 1), i < j → D.Adj (v i) (v j)

/-- Definitional unfolding of `IsPathTransitive`. -/
lemma isPathTransitive_def (D : Digraph V) :
    IsPathTransitive D =
      ∀ (k : ℕ), 1 ≤ k → ∀ (v : Fin (k + 1) → V),
        Injective v → (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) →
        D.Adj (v 0) (v (Fin.last k)) →
        ∀ i j : Fin (k + 1), i < j → D.Adj (v i) (v j) := by rfl

/-- Characterization of `IsPathTransitive`. -/
@[grind =] theorem isPathTransitive_iff {D : Digraph V} :
    IsPathTransitive D ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (v : Fin (k + 1) → V),
        Injective v → (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) →
        D.Adj (v 0) (v (Fin.last k)) →
        ∀ i j : Fin (k + 1), i < j → D.Adj (v i) (v j) := .rfl

/-- Applying path-transitivity along an explicit simple directed path. -/
theorem IsPathTransitive.adj_of_path {D : Digraph V} (h : IsPathTransitive D)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin (k + 1) → V} (hinj : Injective v)
    (hstep : ∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ))
    (hshort : D.Adj (v 0) (v (Fin.last k))) {i j : Fin (k + 1)} (hij : i < j) :
    D.Adj (v i) (v j) :=
  h k hk v hinj hstep hshort i j hij

private lemma transGen_of_walk {D : Digraph V} {k : ℕ} {v : Fin (k + 1) → V}
    (hstep : ∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) {i j : Fin (k + 1)} (hij : i < j) :
    TransGen D.Adj (v i) (v j) := by
  have aux : ∀ d : ℕ, ∀ a b : Fin (k + 1),
      a.val + d + 1 = b.val → TransGen D.Adj (v a) (v b) := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hlt : a.val < k := by omega
      have ha : (⟨a.val, hlt⟩ : Fin k).castSucc = a := Fin.ext rfl
      have hb : (⟨a.val, hlt⟩ : Fin k).succ = b := Fin.ext hab
      exact .single (by simpa only [ha, hb] using hstep ⟨a.val, hlt⟩)
    | succ d ih =>
      intro a b hab
      have hlt : a.val + d + 1 < k + 1 := by omega
      let c : Fin (k + 1) := ⟨a.val + d + 1, hlt⟩
      have hltc : c.val < k := by dsimp [c]; omega
      have hbc : D.Adj (v c) (v b) := by
        have hc1 : (⟨c.val, hltc⟩ : Fin k).castSucc = c := Fin.ext rfl
        have hb1 : (⟨c.val, hltc⟩ : Fin k).succ = b := Fin.ext (by dsimp [c]; omega)
        simpa only [hc1, hb1] using hstep ⟨c.val, hltc⟩
      exact (ih a c rfl).tail hbc
  exact aux (j.val - i.val - 1) i j (by omega)

/-- Every transitive digraph is path-transitive. -/
theorem IsTransitiveDigraph.isPathTransitive {D : Digraph V} (h : IsTransitiveDigraph D) :
    IsPathTransitive D :=
  fun _ _ _ _ hstep _ _ _ hij ↦ h.adj_of_transGen (transGen_of_walk hstep hij)

/-- The empty digraph `⊥` is path-transitive. -/
@[simp] theorem isPathTransitive_bot : IsPathTransitive (⊥ : Digraph V) :=
  isTransitiveDigraph_bot.isPathTransitive

private lemma fin_rev_castSucc {k : ℕ} (i : Fin k) :
    (Fin.rev i).succ = i.castSucc.rev := by
  ext
  simp [Fin.rev]
  omega

private lemma fin_rev_succ {k : ℕ} (i : Fin k) :
    (Fin.rev i).castSucc = i.succ.rev := by
  ext
  simp [Fin.rev]

/-- Reversing all arcs preserves path-transitivity. -/
theorem IsPathTransitive.reverse {D : Digraph V} (h : IsPathTransitive D) :
    IsPathTransitive D.reverse := by
  intro k hk v hinj hstep hshort i j hij
  let w : Fin (k + 1) → V := fun r ↦ v r.rev
  have hwinj : Injective w := hinj.comp Fin.rev_injective
  have hwstep : ∀ r : Fin k, D.Adj (w r.castSucc) (w r.succ) := by
    intro r
    have hadj := hstep r.rev
    rw [Digraph.reverse_adj, fin_rev_castSucc, fin_rev_succ] at hadj
    exact hadj
  have hwshort : D.Adj (w 0) (w (Fin.last k)) := by
    simpa [w, Fin.rev_zero, Fin.rev_last] using hshort
  have hij' : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have hres := h.adj_of_path hk hwinj hwstep hwshort hij'
  simpa [w] using hres

/-- Arc reversal preserves and reflects path-transitivity. -/
@[simp] theorem isPathTransitive_reverse_iff {D : Digraph V} :
    IsPathTransitive D.reverse ↔ IsPathTransitive D :=
  ⟨fun h ↦ by simpa using h.reverse, IsPathTransitive.reverse⟩

/-- Path-transitivity pulls back along digraph embeddings. -/
theorem IsPathTransitive.of_embedding {D₁ : Digraph V} {D₂ : Digraph W}
    (h : IsPathTransitive D₂) (φ : D₁.Embedding D₂) : IsPathTransitive D₁ := by
  intro k hk v hinj hstep hshort i j hij
  exact φ.map_rel_iff.mp <|
    h k hk (φ ∘ v) (φ.injective.comp hinj)
      (fun r ↦ φ.map_rel_iff.mpr (hstep r)) (φ.map_rel_iff.mpr hshort) i j hij

/-- Induced subdigraphs of a path-transitive digraph are path-transitive. -/
theorem IsPathTransitive.induce {D : Digraph V} (h : IsPathTransitive D) (S : Set V) :
    IsPathTransitive (D.induce S) :=
  h.of_embedding ⟨⟨Subtype.val, Subtype.val_injective⟩, Digraph.induce_adj.symm⟩

/-- Digraph isomorphisms preserve and reflect path-transitivity. -/
theorem digraphIso_isPathTransitive_iff {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    IsPathTransitive D₁ ↔ IsPathTransitive D₂ :=
  ⟨fun h ↦ h.of_embedding φ.symm.toRelEmbedding, fun h ↦ h.of_embedding φ.toRelEmbedding⟩

/-- A digraph `D` is semi-transitive if it is acyclic and path-transitive. -/
def IsSemiTransitiveDigraph (D : Digraph V) : Prop :=
  D.IsAcyclic ∧ IsPathTransitive D

/-- Definitional unfolding of `IsSemiTransitiveDigraph`. -/
lemma isSemiTransitiveDigraph_def (D : Digraph V) :
    IsSemiTransitiveDigraph D = (D.IsAcyclic ∧ IsPathTransitive D) := by rfl

/-- Characterization of `IsSemiTransitiveDigraph`. -/
@[grind =] theorem isSemiTransitiveDigraph_iff {D : Digraph V} :
    IsSemiTransitiveDigraph D ↔ D.IsAcyclic ∧ IsPathTransitive D := .rfl

/-- Construct `IsSemiTransitiveDigraph` from acyclicity and path-transitivity. -/
theorem IsSemiTransitiveDigraph.mk {D : Digraph V} (ha : D.IsAcyclic)
    (hp : IsPathTransitive D) : IsSemiTransitiveDigraph D :=
  ⟨ha, hp⟩

/-- Every semi-transitive digraph is acyclic. -/
theorem IsSemiTransitiveDigraph.isAcyclic {D : Digraph V} (h : IsSemiTransitiveDigraph D) :
    D.IsAcyclic := h.1

/-- Every semi-transitive digraph is path-transitive. -/
theorem IsSemiTransitiveDigraph.isPathTransitive {D : Digraph V}
    (h : IsSemiTransitiveDigraph D) : IsPathTransitive D := h.2

/-- Every semi-transitive digraph is asymmetric (`IsOriented`). -/
theorem IsSemiTransitiveDigraph.isOriented {D : Digraph V} (h : IsSemiTransitiveDigraph D) :
    D.IsOriented :=
  h.1.isOriented

/-- Every semi-transitive digraph is loopless (`IsLoopless`). -/
theorem IsSemiTransitiveDigraph.isLoopless {D : Digraph V} (h : IsSemiTransitiveDigraph D) :
    D.IsLoopless :=
  h.1.isLoopless

/-- Applying path-transitivity of a semi-transitive digraph along a simple directed path. -/
theorem IsSemiTransitiveDigraph.adj_of_path {D : Digraph V} (h : IsSemiTransitiveDigraph D)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin (k + 1) → V} (hinj : Injective v)
    (hstep : ∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ))
    (hshort : D.Adj (v 0) (v (Fin.last k))) {i j : Fin (k + 1)} (hij : i < j) :
    D.Adj (v i) (v j) :=
  h.2.adj_of_path hk hinj hstep hshort hij

/-- Every transitive oriented digraph is semi-transitive. -/
theorem IsTransitiveDigraph.isSemiTransitiveDigraph_of_isOriented {D : Digraph V}
    (ht : IsTransitiveDigraph D) (ho : D.IsOriented) : IsSemiTransitiveDigraph D :=
  ⟨ht.isAcyclic_of_isOriented ho, ht.isPathTransitive⟩

/-- Every transitive loopless digraph is semi-transitive. -/
theorem IsTransitiveDigraph.isSemiTransitiveDigraph_of_isLoopless {D : Digraph V}
    (ht : IsTransitiveDigraph D) (hl : D.IsLoopless) : IsSemiTransitiveDigraph D :=
  ⟨ht.isAcyclic_of_isLoopless hl, ht.isPathTransitive⟩

/-- The empty digraph `⊥` is semi-transitive. -/
@[simp] theorem isSemiTransitiveDigraph_bot : IsSemiTransitiveDigraph (⊥ : Digraph V) :=
  ⟨Digraph.isAcyclic_bot, isPathTransitive_bot⟩

/-- Every digraph on an empty vertex type is semi-transitive. -/
theorem isSemiTransitiveDigraph_of_isEmpty [IsEmpty V] (D : Digraph V) :
    IsSemiTransitiveDigraph D :=
  ⟨Digraph.isAcyclic_of_isEmpty D, fun _ _ v ↦ isEmptyElim (v 0)⟩

/-- Arc reversal preserves and reflects semi-transitivity. -/
@[simp] theorem isSemiTransitiveDigraph_reverse_iff {D : Digraph V} :
    IsSemiTransitiveDigraph D.reverse ↔ IsSemiTransitiveDigraph D := by
  simp only [isSemiTransitiveDigraph_iff, Digraph.isAcyclic_reverse_iff,
    isPathTransitive_reverse_iff]

/-- The converse `D.reverse` of a semi-transitive digraph is semi-transitive. -/
theorem IsSemiTransitiveDigraph.reverse {D : Digraph V} (h : IsSemiTransitiveDigraph D) :
    IsSemiTransitiveDigraph D.reverse :=
  isSemiTransitiveDigraph_reverse_iff.mpr h

/-- Semi-transitivity pulls back along digraph embeddings. -/
theorem IsSemiTransitiveDigraph.of_embedding {D₁ : Digraph V} {D₂ : Digraph W}
    (h : IsSemiTransitiveDigraph D₂) (φ : D₁.Embedding D₂) : IsSemiTransitiveDigraph D₁ :=
  ⟨Digraph.Hom.isAcyclic_of_codomain φ.toRelHom h.1, h.2.of_embedding φ⟩

/-- Every induced subdigraph of a semi-transitive digraph is semi-transitive. -/
theorem IsSemiTransitiveDigraph.induce {D : Digraph V} (h : IsSemiTransitiveDigraph D)
    (S : Set V) : IsSemiTransitiveDigraph (D.induce S) :=
  ⟨h.1.induce S, h.2.induce S⟩

/-- Digraph isomorphisms preserve and reflect semi-transitivity. -/
theorem digraphIso_isSemiTransitiveDigraph_iff {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) : IsSemiTransitiveDigraph D₁ ↔ IsSemiTransitiveDigraph D₂ :=
  ⟨fun h ↦ h.of_embedding φ.symm.toRelEmbedding, fun h ↦ h.of_embedding φ.toRelEmbedding⟩

private lemma injective_of_walk_of_isAcyclic {D : Digraph V} (hacyc : D.IsAcyclic)
    {k : ℕ} {v : Fin (k + 1) → V} (hstep : ∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) :
    Injective v := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hcyc : TransGen D.Adj (v i) (v i) := by
      have ht := transGen_of_walk hstep hlt
      rwa [← hij] at ht
    exact (hacyc (v i) hcyc).elim
  · rfl
  · have hcyc : TransGen D.Adj (v j) (v j) := by
      have ht := transGen_of_walk hstep hgt
      rwa [hij] at ht
    exact (hacyc (v j) hcyc).elim

/-- In an acyclic digraph `D`, path-transitivity is equivalent to requiring for every directed
walk `(v 0, ..., v k)` (`k ≥ 1`) that either there is no arc in either direction between `v 0` and
`v k`, or `(v i, v j)` is an arc for all `0 ≤ i < j ≤ k`. -/
theorem isPathTransitive_iff_or_reverse_of_isAcyclic {D : Digraph V} (hacyc : D.IsAcyclic) :
    IsPathTransitive D ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (v : Fin (k + 1) → V),
        (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) →
        (¬ D.Adj (v 0) (v (Fin.last k)) ∧ ¬ D.Adj (v (Fin.last k)) (v 0)) ∨
          ∀ i j : Fin (k + 1), i < j → D.Adj (v i) (v j) := by
  constructor
  · intro hpt k hk v hstep
    by_cases hfwd : D.Adj (v 0) (v (Fin.last k))
    · exact .inr (hpt k hk v (injective_of_walk_of_isAcyclic hacyc hstep) hstep hfwd)
    · refine .inl ⟨hfwd, fun hrev ↦ ?_⟩
      have h0last : (0 : Fin (k + 1)) < Fin.last k := Fin.lt_def.mpr hk
      exact hacyc (v 0) ((transGen_of_walk hstep h0last).tail hrev)
  · intro h k hk v _ hstep hfwd
    rcases h k hk v hstep with ⟨hno, _⟩ | hfull
    · exact (hno hfwd).elim
    · exact hfull

end PathTransitiveAndSemiTransitive

section Shortcuts

variable {V : Type*}

/-- A finite vertex subset `S` is a shortcut in `D` if `D.induce (S : Set V)` is acyclic and
non-transitive, and `S` is spanned by a directed path `(v 0, ..., v k)` (`k ≥ 1`) with the
shortcutting arc `(v 0, v k)`. -/
def IsShortcut (D : Digraph V) (S : Finset V) : Prop :=
  (D.induce (S : Set V)).IsAcyclic ∧ ¬ IsTransitiveDigraph (D.induce (S : Set V)) ∧
    ∃ (k : ℕ) (_ : 1 ≤ k) (v : Fin (k + 1) → V),
      Injective v ∧ Set.range v = (S : Set V) ∧
        (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) ∧ D.Adj (v 0) (v (Fin.last k))

/-- Definitional unfolding of `IsShortcut`. -/
lemma isShortcut_def (D : Digraph V) (S : Finset V) :
    IsShortcut D S =
      ((D.induce (S : Set V)).IsAcyclic ∧ ¬ IsTransitiveDigraph (D.induce (S : Set V)) ∧
        ∃ (k : ℕ) (_ : 1 ≤ k) (v : Fin (k + 1) → V),
          Injective v ∧ Set.range v = (S : Set V) ∧
            (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) ∧
            D.Adj (v 0) (v (Fin.last k))) := by rfl

/-- Characterization of `IsShortcut`. -/
@[grind =] theorem isShortcut_iff {D : Digraph V} {S : Finset V} :
    IsShortcut D S ↔
      (D.induce (S : Set V)).IsAcyclic ∧ ¬ IsTransitiveDigraph (D.induce (S : Set V)) ∧
        ∃ (k : ℕ) (_ : 1 ≤ k) (v : Fin (k + 1) → V),
          Injective v ∧ Set.range v = (S : Set V) ∧
            (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) ∧
            D.Adj (v 0) (v (Fin.last k)) := .rfl

/-- A digraph `D` is shortcut-free if it contains no shortcut finite vertex subset. -/
def IsShortcutFree (D : Digraph V) : Prop :=
  ∀ S : Finset V, ¬ IsShortcut D S

/-- Definitional unfolding of `IsShortcutFree`. -/
lemma isShortcutFree_def (D : Digraph V) :
    IsShortcutFree D = ∀ S : Finset V, ¬ IsShortcut D S := by rfl

/-- Characterization of `IsShortcutFree`. -/
@[grind =] theorem isShortcutFree_iff {D : Digraph V} :
    IsShortcutFree D ↔ ∀ S : Finset V, ¬ IsShortcut D S := .rfl

private lemma isTransitiveDigraph_of_forall_adj {D : Digraph V} {k : ℕ} {v : Fin (k + 1) → V}
    {S : Finset V} (hacycS : (D.induce (S : Set V)).IsAcyclic)
    (hfull : ∀ i j : Fin (k + 1), i < j → D.Adj (v i) (v j))
    (hS : Set.range v = (S : Set V)) :
    IsTransitiveDigraph (D.induce (S : Set V)) := by
  have hmem : ∀ r : Fin (k + 1), v r ∈ (S : Set V) := fun r ↦ hS ▸ Set.mem_range_self r
  have hacyc_v : ∀ i j : Fin (k + 1), j < i → ¬ D.Adj (v i) (v j) := fun i j hji hij ↦
    hacycS.isOriented (Digraph.induce_adj.mpr (hfull j i hji) :
      (D.induce (S : Set V)).Adj ⟨v j, hmem j⟩ ⟨v i, hmem i⟩)
      (Digraph.induce_adj.mpr hij)
  intro x y z hxy hyz
  obtain ⟨a, ha⟩ : x.1 ∈ Set.range v := hS.symm ▸ x.2
  obtain ⟨b, hb⟩ : y.1 ∈ Set.range v := hS.symm ▸ y.2
  obtain ⟨c, hc⟩ : z.1 ∈ Set.range v := hS.symm ▸ z.2
  have hxyD : D.Adj (v a) (v b) := by simpa [ha, hb] using Digraph.induce_adj.mp hxy
  have hyzD : D.Adj (v b) (v c) := by simpa [hb, hc] using Digraph.induce_adj.mp hyz
  have hab : a < b := by
    rcases lt_trichotomy a b with h | rfl | h
    · exact h
    · exact (hacycS.isLoopless ⟨v a, hmem a⟩ (Digraph.induce_adj.mpr hxyD)).elim
    · exact (hacyc_v a b h hxyD).elim
  have hbc : b < c := by
    rcases lt_trichotomy b c with h | rfl | h
    · exact h
    · exact (hacycS.isLoopless ⟨v b, hmem b⟩ (Digraph.induce_adj.mpr hyzD)).elim
    · exact (hacyc_v b c h hyzD).elim
  exact Digraph.induce_adj.mpr (by simpa [ha, hc] using hfull a c (hab.trans hbc))

/-- An explicit non-transitive shortcutted simple directed path witnesses a shortcut in an acyclic
digraph `D`. -/
theorem exists_isShortcut_of_not_adj {D : Digraph V} (hacyc : D.IsAcyclic)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin (k + 1) → V} (hinj : Injective v)
    (hstep : ∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ))
    (hshort : D.Adj (v 0) (v (Fin.last k)))
    {i j : Fin (k + 1)} (hij : i < j) (hnadj : ¬ D.Adj (v i) (v j)) :
    ∃ S : Finset V, IsShortcut D S := by
  classical
  let S : Finset V := Finset.univ.image v
  have hS : Set.range v = (S : Set V) := by
    ext x
    simp [S]
  refine ⟨S, hacyc.induce (S : Set V), fun htrans ↦ hnadj ?_, k, hk, v, hinj, hS, hstep, hshort⟩
  have hmem : ∀ r : Fin (k + 1), v r ∈ (S : Set V) := fun r ↦ hS ▸ Set.mem_range_self r
  let w : Fin (k + 1) → S := fun r ↦ ⟨v r, hmem r⟩
  have hwstep : ∀ r : Fin k, (D.induce (S : Set V)).Adj (w r.castSucc) (w r.succ) :=
    fun r ↦ Digraph.induce_adj.mpr (hstep r)
  exact Digraph.induce_adj.mp (htrans.adj_of_transGen (transGen_of_walk hwstep hij))

/-- When `D` is acyclic, `D` is path-transitive if and only if `D` is shortcut-free. -/
theorem isPathTransitive_iff_isShortcutFree_of_isAcyclic {D : Digraph V} (hacyc : D.IsAcyclic) :
    IsPathTransitive D ↔ IsShortcutFree D := by
  constructor
  · intro hpt S ⟨hacycS, hntrans, k, hk, v, _, hS, hstep, hshort⟩
    have hinj' : Injective v := injective_of_walk_of_isAcyclic hacyc hstep
    exact hntrans
      (isTransitiveDigraph_of_forall_adj hacycS (hpt k hk v hinj' hstep hshort) hS)
  · intro hsf k hk v hinj hstep hshort i j hij
    by_contra hnadj
    obtain ⟨S, hS⟩ := exists_isShortcut_of_not_adj hacyc hk hinj hstep hshort hij hnadj
    exact hsf S hS

/-- A digraph `D` is semi-transitive if and only if it is acyclic and shortcut-free. -/
theorem isSemiTransitiveDigraph_iff_isAcyclic_and_isShortcutFree {D : Digraph V} :
    IsSemiTransitiveDigraph D ↔ D.IsAcyclic ∧ IsShortcutFree D :=
  ⟨fun ⟨ha, hp⟩ ↦ ⟨ha, (isPathTransitive_iff_isShortcutFree_of_isAcyclic ha).mp hp⟩,
    fun ⟨ha, hs⟩ ↦ ⟨ha, (isPathTransitive_iff_isShortcutFree_of_isAcyclic ha).mpr hs⟩⟩

/-- The empty digraph `⊥` is shortcut-free. -/
@[simp] theorem isShortcutFree_bot : IsShortcutFree (⊥ : Digraph V) :=
  (isPathTransitive_iff_isShortcutFree_of_isAcyclic Digraph.isAcyclic_bot).mp
    isPathTransitive_bot

/-- Every shortcut's spanning directed path has length at least `3`. -/
theorem IsShortcut.three_le_length {D : Digraph V} {S : Finset V} (h : IsShortcut D S) :
    ∃ (k : ℕ) (_ : 3 ≤ k) (v : Fin (k + 1) → V),
      Injective v ∧ Set.range v = (S : Set V) ∧
        (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) ∧ D.Adj (v 0) (v (Fin.last k)) := by
  rcases h with ⟨hacycS, hntrans, k, hk, v, hinj, hS, hstep, hshort⟩
  have h3 : 3 ≤ k := by
    by_contra hlt
    have hk_le : k = 1 ∨ k = 2 := by omega
    apply hntrans
    refine isTransitiveDigraph_of_forall_adj hacycS ?_ hS
    rcases hk_le with rfl | rfl
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hstep 0
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd hij (by decide)
        | exact hstep 0
        | exact hstep 1
        | exact hshort
  exact ⟨k, h3, v, hinj, hS, hstep, hshort⟩

/-- Every shortcut in an arbitrary digraph contains at least `4` vertices. -/
theorem IsShortcut.four_le_card {D : Digraph V} {S : Finset V} (h : IsShortcut D S) :
    4 ≤ S.card := by
  obtain ⟨k, h3, v, hinj, hS, -, -⟩ := h.three_le_length
  have heq : S.card = k + 1 := by
    have hmem : ∀ i : Fin (k + 1), v i ∈ S := fun i ↦ by
      rw [← Finset.mem_coe, ← hS]; exact Set.mem_range_self i
    have hbij : Bijective (fun i : Fin (k + 1) ↦ (⟨v i, hmem i⟩ : S)) :=
      ⟨fun _ _ hab ↦ hinj (congrArg Subtype.val hab),
        fun ⟨y, hy⟩ ↦ by
          have hy' : y ∈ Set.range v := by rw [hS]; exact hy
          obtain ⟨i, rfl⟩ := hy'
          exact ⟨i, rfl⟩⟩
    have hcard := Fintype.card_of_bijective hbij
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    exact hcard.symm
  omega

/-- Every acyclic digraph in which every simple directed path has length at most `2` is
semi-transitive. -/
theorem isSemiTransitiveDigraph_of_forall_path_length_le_two {D : Digraph V}
    (hacyc : D.IsAcyclic)
    (hlen : ∀ (k : ℕ) (v : Fin (k + 1) → V),
      Injective v → (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) → k ≤ 2) :
    IsSemiTransitiveDigraph D := by
  rw [isSemiTransitiveDigraph_iff_isAcyclic_and_isShortcutFree]
  refine ⟨hacyc, fun S hS ↦ ?_⟩
  obtain ⟨k, h3, v, hinj, -, hstep, -⟩ := hS.three_le_length
  exact absurd (hlen k v hinj hstep) (by omega)

end Shortcuts

section PullbackDigraph

variable {V W : Type*}

/-- Pullback of a digraph `D` on `W` along a vertex map `f : V → W`. -/
def digraphComap (D : Digraph W) (f : V → W) : Digraph V where
  Adj u v := D.Adj (f u) (f v)

/-- Definitional unfolding of `digraphComap`. -/
lemma digraphComap_def (D : Digraph W) (f : V → W) :
    digraphComap D f = ⟨fun u v ↦ D.Adj (f u) (f v)⟩ := by rfl

/-- Adjacency in `digraphComap D f` is adjacency in `D` between images under `f`. -/
@[simp, grind =] theorem digraphComap_adj (D : Digraph W) (f : V → W) (u v : V) :
    (digraphComap D f).Adj u v ↔ D.Adj (f u) (f v) := .rfl

/-- Pulling back along an injective map yields a digraph embedding `digraphComap D f ↪ D`. -/
def digraphComapEmbedding (D : Digraph W) {f : V → W} (hf : Injective f) :
    (digraphComap D f).Embedding D where
  toFun := f
  inj' := hf
  map_rel_iff' := .rfl

/-- Evaluation of `digraphComapEmbedding`. -/
@[simp] theorem digraphComapEmbedding_apply (D : Digraph W) {f : V → W} (hf : Injective f)
    (v : V) : digraphComapEmbedding D hf v = f v := by rfl

/-- Pulling back a semi-transitive digraph along an injective map is semi-transitive. -/
theorem IsSemiTransitiveDigraph.comap {D : Digraph W} (hD : IsSemiTransitiveDigraph D)
    {f : V → W} (hf : Injective f) : IsSemiTransitiveDigraph (digraphComap D f) :=
  hD.of_embedding (digraphComapEmbedding D hf)

/-- Pulling back an orientation of `H` along an induced graph embedding `f : G ↪g H` yields an
orientation of `G`. -/
theorem digraphComap_isOrientationOf {G : SimpleGraph V} {H : SimpleGraph W} {D : Digraph W}
    (hD : D.IsOrientationOf H) (f : G ↪g H) : (digraphComap D f).IsOrientationOf G := by
  refine ⟨fun _ _ huv hvu ↦ hD.isOriented huv hvu, ?_⟩
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, digraphComap_adj]
  constructor
  · rintro ⟨hne, huv | hvu⟩
    · exact f.map_adj_iff.mp (hD.adj_of_adj huv)
    · exact (f.map_adj_iff.mp (hD.adj_of_adj hvu)).symm
  · intro huv
    refine ⟨huv.ne, ?_⟩
    exact hD.adj_or_adj_of_adj (f.map_adj_iff.mpr huv)

end PullbackDigraph

section SemiTransitiveSimpleGraph

variable {V W : Type*}

/-- A simple graph `G` is semi-transitive if it admits a semi-transitive digraph orientation. -/
def IsSemiTransitive (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, D.IsOrientationOf G ∧ IsSemiTransitiveDigraph D

/-- Definitional unfolding of `IsSemiTransitive`. -/
lemma isSemiTransitive_def (G : SimpleGraph V) :
    IsSemiTransitive G = ∃ D : Digraph V, D.IsOrientationOf G ∧ IsSemiTransitiveDigraph D := by rfl

/-- Characterization of `IsSemiTransitive`. -/
@[grind =] theorem isSemiTransitive_iff {G : SimpleGraph V} :
    IsSemiTransitive G ↔ ∃ D : Digraph V, D.IsOrientationOf G ∧ IsSemiTransitiveDigraph D := .rfl

/-- The inclusive underlying simple graph of a semi-transitive digraph is semi-transitive. -/
theorem IsSemiTransitiveDigraph.toSimpleGraphInclusive_isSemiTransitive
    {D : Digraph V} (h : IsSemiTransitiveDigraph D) :
    IsSemiTransitive D.toSimpleGraphInclusive :=
  ⟨D, ⟨h.isOriented, rfl⟩, h⟩

/-- Pulling back along an induced simple-graph embedding preserves semi-transitivity. -/
theorem IsSemiTransitive.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsSemiTransitive H) (f : G ↪g H) : IsSemiTransitive G := by
  obtain ⟨D, hDH, hDst⟩ := h
  exact ⟨digraphComap D f, digraphComap_isOrientationOf hDH f, hDst.comap f.injective⟩

/-- Every induced subgraph `G.induce S` of a semi-transitive simple graph is semi-transitive. -/
theorem IsSemiTransitive.induce {G : SimpleGraph V} (h : IsSemiTransitive G) (S : Set V) :
    IsSemiTransitive (G.induce S) :=
  h.of_embedding (SimpleGraph.Embedding.induce S)

/-- Graph isomorphisms preserve and reflect semi-transitivity. -/
theorem iso_isSemiTransitive_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsSemiTransitive G ↔ IsSemiTransitive H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- The empty simple graph `⊥` is semi-transitive. -/
@[simp] theorem isSemiTransitive_bot : IsSemiTransitive (⊥ : SimpleGraph V) :=
  ⟨⊥, Digraph.isOrientationOf_bot_iff.mpr rfl, isSemiTransitiveDigraph_bot⟩

/-- Every simple graph on a subsingleton vertex type is semi-transitive. -/
theorem isSemiTransitive_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    IsSemiTransitive G := by
  have hbot : G = ⊥ := by
    ext u v
    exact ⟨fun h ↦ (h.ne (Subsingleton.elim u v)).elim, False.elim⟩
  subst hbot
  exact isSemiTransitive_bot

end SemiTransitiveSimpleGraph

end Papers.arxiv_2408_05066
