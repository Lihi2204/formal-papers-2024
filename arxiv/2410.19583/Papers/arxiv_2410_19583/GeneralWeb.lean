module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v2, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19583.MainTheorem

/-!
# Edge-Subdivision Invariance and the Main Hindrance Theorem for Arbitrary Digraph Webs

Formalizes Section 2, Footnote 1 (invariance of wasteful partial linkages and hindrances under
single-vertex arc subdivision of loopless digraphs, plus loop-stripping invariance) and deduces
the main web hindrance theorem (`thm: main`) for arbitrary directed graphs allowing self-loops and
antiparallel arcs for Attila Joó, *Hindrance from a wasteful partial linkage*
(`arXiv:2410.19583v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19583.isPath_loopless_iff`, `isXYPath_loopless_iff`,
  `isSeparator_loopless_iff`, `DigraphWeb`, `Web.toDigraphWeb`, `DigraphWeb.loopless`:
  arbitrary-digraph webs and `@[simp]` loop-removal and `Web V` bridges.
- `Papers.arxiv_2410_19583.SubdivVert`, `subdivDigraph`, `subdivDigraph_isOriented_iff`,
  `subdivWeb`, `subdivWeb_exists_wasteful_iff`, `subdivWeb_isHindered_iff`: Section 2, Footnote 1
  edge-subdivision construction and invariance equivalences.
- `Papers.arxiv_2410_19583.DigraphWeb.wasteful_isHindered`,
  `DigraphWeb.isWasteful_of_card_B_lt_card_A`, `DigraphWeb.isHindered_of_card_B_lt_card_A`,
  `exists_nonOriented_loopy_digraphWeb_wasteful_hindered`: main web hindrance theorem for arbitrary
  digraphs and concrete `Fin 5` non-oriented loopy witness.

## Source correspondence

- Section 2, Footnote 1 (`arXiv:2410.19583v2`, lines 169–173) and Section 1 (`thm: main`).

## Formalization Notes

None. Single-vertex arc subdivision is asymmetric (`IsOriented`) iff the input digraph is loopless
(`subdivDigraph_isOriented_iff`); stripping self-loops via `D.loopless` first extends `thm: main`
unconditionally to every `Digraph V`.
-/

public section

namespace Papers.arxiv_2410_19583

open Cardinal Set

universe u

variable {V : Type u}

/-! ### 1. Loop-Removal Invariance for Directed Paths and Separators -/

/-- Removing self-loops from `D` does not change its directed paths, since `Nodup` forbids
consecutive equal vertices. -/
@[simp] theorem isPath_loopless_iff {D : Digraph V} {P : Trail V} :
    IsPath D.loopless P ↔ IsPath D P := by
  refine ⟨fun h ↦ h.mono D.loopless_le, fun h ↦ ?_⟩
  rcases isPath_iff.mp h with ⟨hch, hnd⟩
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  refine isPath_iff.mpr ⟨List.isChain_iff_getElem.mpr fun i hi ↦ ?_, hnd⟩
  rw [Digraph.loopless_adj]
  exact ⟨List.isChain_iff_getElem.mp hch i hi, fun heq ↦ Nat.ne_of_lt (Nat.lt_succ_self i)
    (Fin.mk.inj (@hinj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ heq))⟩

/-- Removing self-loops from `D` preserves and reflects $XY$-paths. -/
@[simp] theorem isXYPath_loopless_iff {D : Digraph V} {X Y : Set V} {P : Trail V} :
    IsXYPath D.loopless X Y P ↔ IsXYPath D X Y P := by
  simp only [isXYPath_iff, isPath_loopless_iff]

/-- Removing self-loops from `D` preserves and reflects $XY$-separators. -/
@[simp] theorem isSeparator_loopless_iff {D : Digraph V} {X Y S : Set V} :
    IsSeparator D.loopless X Y S ↔ IsSeparator D X Y S := by
  simp only [isSeparator_def, isXYPath_loopless_iff]

/-! ### 2. Arbitrary-Digraph Webs (`DigraphWeb`) -/

/-- A web `(D, A, B)` over an arbitrary directed graph `D : Digraph V` (allowing self-loops and
antiparallel arcs), where vertices in `A` have no ingoing arcs and vertices in `B` have no
outgoing arcs. -/
@[ext]
structure DigraphWeb (V : Type u) where
  /-- The underlying directed graph `D`. -/
  D : Digraph V
  /-- The source vertex set `A`. -/
  A : Set V
  /-- The target vertex set `B`. -/
  B : Set V
  /-- Vertices in `A` have no ingoing arcs in `D`. -/
  no_in_A : ∀ ⦃u v : V⦄, v ∈ A → ¬ D.Adj u v
  /-- Vertices in `B` have no outgoing arcs in `D`. -/
  no_out_B : ∀ ⦃u v : V⦄, u ∈ B → ¬ D.Adj u v

/-- Forget the orientation assumption of `W : Web V` to obtain a `DigraphWeb V`. -/
def Web.toDigraphWeb (W : Web V) : DigraphWeb V := ⟨W.D, W.A, W.B, W.no_in_A, W.no_out_B⟩
/-- Definitional unfolding of `Web.toDigraphWeb`. -/
theorem Web.toDigraphWeb_def (W : Web V) :
    W.toDigraphWeb = ⟨W.D, W.A, W.B, W.no_in_A, W.no_out_B⟩ := by rfl
/-- Underlying digraph of `W.toDigraphWeb`. -/
@[simp] theorem Web.toDigraphWeb_D (W : Web V) : W.toDigraphWeb.D = W.D := by rfl
/-- Source vertex set of `W.toDigraphWeb`. -/
@[simp] theorem Web.toDigraphWeb_A (W : Web V) : W.toDigraphWeb.A = W.A := by rfl
/-- Target vertex set of `W.toDigraphWeb`. -/
@[simp] theorem Web.toDigraphWeb_B (W : Web V) : W.toDigraphWeb.B = W.B := by rfl

namespace DigraphWeb

/-- Strip self-loops from the underlying digraph of `W : DigraphWeb V`. -/
def loopless (W : DigraphWeb V) : DigraphWeb V where
  D := W.D.loopless
  A := W.A
  B := W.B
  no_in_A _ _ hv hadj := W.no_in_A hv (W.D.loopless_le hadj)
  no_out_B _ _ hu hadj := W.no_out_B hu (W.D.loopless_le hadj)
/-- Definitional unfolding of `DigraphWeb.loopless`. -/
theorem loopless_def (W : DigraphWeb V) :
    W.loopless = ⟨W.D.loopless, W.A, W.B,
      fun _ _ hv hadj ↦ W.no_in_A hv (W.D.loopless_le hadj),
      fun _ _ hu hadj ↦ W.no_out_B hu (W.D.loopless_le hadj)⟩ := by rfl
/-- Underlying digraph of `W.loopless`. -/
@[simp] theorem loopless_D (W : DigraphWeb V) : W.loopless.D = W.D.loopless := by rfl
/-- Source vertex set of `W.loopless`. -/
@[simp] theorem loopless_A (W : DigraphWeb V) : W.loopless.A = W.A := by rfl
/-- Target vertex set of `W.loopless`. -/
@[simp] theorem loopless_B (W : DigraphWeb V) : W.loopless.B = W.B := by rfl
/-- `W.loopless.D` is always loopless. -/
theorem isLoopless_loopless (W : DigraphWeb V) : W.loopless.D.IsLoopless :=
  W.D.isLoopless_loopless

/-- A hindrance in `W : DigraphWeb V`: a pairwise vertex-disjoint family `ℋ` of $AS$-paths
linking a proper subset of `W.A` onto an $AB$-separator `S`. -/
def IsHindrance (W : DigraphWeb V) (ℋ : Set (Trail V)) : Prop :=
  ∃ S : Set V, IsSeparator W.D W.A W.B S ∧ (∀ P ∈ ℋ, IsXYPath W.D W.A S P) ∧
    AreDisjoint ℋ ∧ inSet ℋ ⊂ W.A ∧ terSet ℋ = S
/-- Definitional unfolding of `DigraphWeb.IsHindrance`. -/
theorem isHindrance_def (W : DigraphWeb V) (ℋ : Set (Trail V)) :
    W.IsHindrance ℋ = (∃ S : Set V, IsSeparator W.D W.A W.B S ∧
      (∀ P ∈ ℋ, IsXYPath W.D W.A S P) ∧ AreDisjoint ℋ ∧ inSet ℋ ⊂ W.A ∧ terSet ℋ = S) := by rfl
/-- Characterization of `DigraphWeb.IsHindrance`. -/
@[grind =] theorem isHindrance_iff {W : DigraphWeb V} {ℋ : Set (Trail V)} :
    W.IsHindrance ℋ ↔ ∃ S : Set V, IsSeparator W.D W.A W.B S ∧
      (∀ P ∈ ℋ, IsXYPath W.D W.A S P) ∧ AreDisjoint ℋ ∧ inSet ℋ ⊂ W.A ∧ terSet ℋ = S := by rfl

/-- An arbitrary-digraph web `W` is hindered if it admits a hindrance `ℋ`. -/
def IsHindered (W : DigraphWeb V) : Prop := ∃ ℋ : Set (Trail V), W.IsHindrance ℋ
/-- Definitional unfolding of `DigraphWeb.IsHindered`. -/
theorem isHindered_def (W : DigraphWeb V) :
    W.IsHindered = ∃ ℋ : Set (Trail V), W.IsHindrance ℋ := by rfl
/-- Characterization of `DigraphWeb.IsHindered`. -/
@[grind =] theorem isHindered_iff {W : DigraphWeb V} :
    W.IsHindered ↔ ∃ ℋ : Set (Trail V), W.IsHindrance ℋ := by rfl

/-- A partial linkage in `W : DigraphWeb V`: a set `P` of pairwise disjoint $AB$-paths. -/
def IsPartialLinkage (W : DigraphWeb V) (P : Set (Trail V)) : Prop :=
  (∀ T ∈ P, IsXYPath W.D W.A W.B T) ∧ AreDisjoint P
/-- Definitional unfolding of `DigraphWeb.IsPartialLinkage`. -/
theorem isPartialLinkage_def (W : DigraphWeb V) (P : Set (Trail V)) :
    W.IsPartialLinkage P = ((∀ T ∈ P, IsXYPath W.D W.A W.B T) ∧ AreDisjoint P) := by rfl
/-- Characterization of `DigraphWeb.IsPartialLinkage`. -/
@[grind =] theorem isPartialLinkage_iff {W : DigraphWeb V} {P : Set (Trail V)} :
    W.IsPartialLinkage P ↔ (∀ T ∈ P, IsXYPath W.D W.A W.B T) ∧ AreDisjoint P := by rfl
/-- The empty family is a partial linkage in every `DigraphWeb V`. -/
@[simp] theorem isPartialLinkage_empty (W : DigraphWeb V) : W.IsPartialLinkage ∅ :=
  ⟨fun _ h ↦ False.elim h, Set.pairwise_empty _⟩

/-- A partial linkage `P` in `W : DigraphWeb V` is wasteful if
`#(↥(W.B \ terSet P)) < #(↥(W.A \ inSet P))`. -/
def IsWasteful (W : DigraphWeb V) (P : Set (Trail V)) : Prop :=
  #(↥(W.B \ terSet P)) < #(↥(W.A \ inSet P))
/-- Definitional unfolding of `DigraphWeb.IsWasteful`. -/
theorem isWasteful_def (W : DigraphWeb V) (P : Set (Trail V)) :
    W.IsWasteful P = (#(↥(W.B \ terSet P)) < #(↥(W.A \ inSet P))) := by rfl
/-- Characterization of `DigraphWeb.IsWasteful`. -/
@[grind =] theorem isWasteful_iff {W : DigraphWeb V} {P : Set (Trail V)} :
    W.IsWasteful P ↔ #(↥(W.B \ terSet P)) < #(↥(W.A \ inSet P)) := by rfl

/-- Stripping self-loops preserves and reflects hindrances. -/
@[simp] theorem loopless_isHindrance_iff (W : DigraphWeb V) (ℋ : Set (Trail V)) :
    W.loopless.IsHindrance ℋ ↔ W.IsHindrance ℋ := by
  simp only [isHindrance_iff, loopless_D, loopless_A, loopless_B,
    isSeparator_loopless_iff, isXYPath_loopless_iff]
/-- Stripping self-loops preserves and reflects being hindered. -/
@[simp] theorem loopless_isHindered_iff (W : DigraphWeb V) :
    W.loopless.IsHindered ↔ W.IsHindered := by
  simp only [isHindered_iff, loopless_isHindrance_iff]
/-- Stripping self-loops preserves and reflects partial linkages. -/
@[simp] theorem loopless_isPartialLinkage_iff (W : DigraphWeb V) (P : Set (Trail V)) :
    W.loopless.IsPartialLinkage P ↔ W.IsPartialLinkage P := by
  simp only [isPartialLinkage_iff, loopless_D, loopless_A, loopless_B, isXYPath_loopless_iff]
/-- Stripping self-loops preserves and reflects wastefulness. -/
@[simp] theorem loopless_isWasteful_iff (W : DigraphWeb V) (P : Set (Trail V)) :
    W.loopless.IsWasteful P ↔ W.IsWasteful P := by
  simp only [isWasteful_iff, loopless_A, loopless_B]

/-- If `#↥W.B < #↥W.A`, then every partial linkage in `W : DigraphWeb V` is wasteful. -/
theorem isWasteful_of_card_B_lt_card_A {W : DigraphWeb V} {P : Set (Trail V)}
    (hBA : #↥W.B < #↥W.A) (hP : W.IsPartialLinkage P) : W.IsWasteful P := by
  rw [isPartialLinkage_iff] at hP
  have hin_sub : inSet P ⊆ W.A := fun _ ⟨T, hT, h⟩ ↦ h ▸ (isXYPath_iff.mp (hP.1 T hT)).2.1
  have hter_sub : terSet P ⊆ W.B := fun _ ⟨T, hT, h⟩ ↦ h ▸ (isXYPath_iff.mp (hP.1 T hT)).2.2.1
  have hdA : Disjoint (W.A \ inSet P) (inSet P) := disjoint_sdiff_self_left
  have hdB : Disjoint (W.B \ terSet P) (terSet P) := disjoint_sdiff_self_left
  have hcardA : #(↥(W.A \ inSet P)) + #↥P = #↥W.A := by
    rw [← hP.2.card_inSet_eq, ← Cardinal.mk_union_of_disjoint hdA,
      Set.sdiff_union_of_subset hin_sub]
  have hcardB : #(↥(W.B \ terSet P)) + #↥P = #↥W.B := by
    rw [← hP.2.card_terSet_eq, ← Cardinal.mk_union_of_disjoint hdB,
      Set.sdiff_union_of_subset hter_sub]
  by_contra hle
  rw [isWasteful_iff, not_lt] at hle
  exact hBA.not_ge (hcardA.symm.trans_le ((add_le_add_left hle (#↥P)).trans_eq hcardB))

end DigraphWeb

/-- `DigraphWeb.IsHindrance` on `W.toDigraphWeb` agrees with `IsHindrance W`. -/
@[simp] theorem toDigraphWeb_isHindrance_iff (W : Web V) (ℋ : Set (Trail V)) :
    W.toDigraphWeb.IsHindrance ℋ ↔ IsHindrance W ℋ := by rfl
/-- `DigraphWeb.IsHindered` on `W.toDigraphWeb` agrees with `IsHindered W`. -/
@[simp] theorem toDigraphWeb_isHindered_iff (W : Web V) :
    W.toDigraphWeb.IsHindered ↔ IsHindered W := by rfl
/-- `DigraphWeb.IsPartialLinkage` on `W.toDigraphWeb` agrees with `IsPartialLinkage W`. -/
@[simp] theorem toDigraphWeb_isPartialLinkage_iff (W : Web V) (P : Set (Trail V)) :
    W.toDigraphWeb.IsPartialLinkage P ↔ IsPartialLinkage W P := by rfl
/-- `DigraphWeb.IsWasteful` on `W.toDigraphWeb` agrees with `IsWasteful W`. -/
@[simp] theorem toDigraphWeb_isWasteful_iff (W : Web V) (P : Set (Trail V)) :
    W.toDigraphWeb.IsWasteful P ↔ IsWasteful W P := by rfl

/-! ### 3. Edge Subdivision (`SubdivVert`, `subdivDigraph`, `subdivWeb`) -/

/-- Vertex type of the edge-subdivided digraph of `D : Digraph V`, consisting of original vertices
`Sum.inl v` and one subdivision vertex `Sum.inr e` per arc `e : {p : V × V // D.Adj p.1 p.2}`. -/
abbrev SubdivVert (D : Digraph V) : Type u := V ⊕ {p : V × V // D.Adj p.1 p.2}

/-- The edge-subdivided digraph of `D : Digraph V`, replacing each directed arc `e = (u, v)` by
the two-arc path `Sum.inl u → Sum.inr e → Sum.inl v`. -/
def subdivDigraph (D : Digraph V) : Digraph (SubdivVert D) where
  Adj x y :=
    (∃ e : {p : V × V // D.Adj p.1 p.2}, x = Sum.inl e.1.1 ∧ y = Sum.inr e) ∨
      (∃ e : {p : V × V // D.Adj p.1 p.2}, x = Sum.inr e ∧ y = Sum.inl e.1.2)
/-- Definitional unfolding of `subdivDigraph`. -/
theorem subdivDigraph_def (D : Digraph V) :
    subdivDigraph D = ⟨fun x y ↦
      (∃ e : {p : V × V // D.Adj p.1 p.2}, x = Sum.inl e.1.1 ∧ y = Sum.inr e) ∨
        (∃ e : {p : V × V // D.Adj p.1 p.2}, x = Sum.inr e ∧ y = Sum.inl e.1.2)⟩ := by rfl
/-- Adjacency characterization in `subdivDigraph D`. -/
theorem subdivDigraph_adj (D : Digraph V) (x y : SubdivVert D) :
    (subdivDigraph D).Adj x y ↔
      (∃ e : {p : V × V // D.Adj p.1 p.2}, x = Sum.inl e.1.1 ∧ y = Sum.inr e) ∨
        (∃ e : {p : V × V // D.Adj p.1 p.2}, x = Sum.inr e ∧ y = Sum.inl e.1.2) := by rfl
/-- Original vertices have no direct arcs between them in `subdivDigraph D`. -/
@[simp] theorem subdivDigraph_adj_inl_inl (D : Digraph V) (u v : V) :
    ¬ (subdivDigraph D).Adj (Sum.inl u) (Sum.inl v) := by
  rw [subdivDigraph_adj]; rintro (⟨_, _, h⟩ | ⟨_, h, _⟩) <;> cases h
/-- Subdivision vertices have no direct arcs between them in `subdivDigraph D`. -/
@[simp] theorem subdivDigraph_adj_inr_inr (D : Digraph V)
    (e₁ e₂ : {p : V × V // D.Adj p.1 p.2}) :
    ¬ (subdivDigraph D).Adj (Sum.inr e₁) (Sum.inr e₂) := by
  rw [subdivDigraph_adj]; rintro (⟨_, h, _⟩ | ⟨_, _, h⟩) <;> cases h
/-- `Sum.inl u` is adjacent to `Sum.inr e` in `subdivDigraph D` iff `u = e.1.1`. -/
@[simp] theorem subdivDigraph_adj_inl_inr (D : Digraph V) (u : V)
    (e : {p : V × V // D.Adj p.1 p.2}) :
    (subdivDigraph D).Adj (Sum.inl u) (Sum.inr e) ↔ u = e.1.1 := by
  rw [subdivDigraph_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Or.inl ⟨e, rfl, rfl⟩⟩
  rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ <;> cases h1
  cases h2; rfl
/-- `Sum.inr e` is adjacent to `Sum.inl v` in `subdivDigraph D` iff `v = e.1.2`. -/
@[simp] theorem subdivDigraph_adj_inr_inl (D : Digraph V)
    (e : {p : V × V // D.Adj p.1 p.2}) (v : V) :
    (subdivDigraph D).Adj (Sum.inr e) (Sum.inl v) ↔ v = e.1.2 := by
  rw [subdivDigraph_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Or.inr ⟨e, rfl, rfl⟩⟩
  rcases h with ⟨_, h1, _⟩ | ⟨_, h1, h2⟩ <;> cases h1
  cases h2; rfl

/-- `subdivDigraph D` is loopless because it is bipartite between `Sum.inl` and `Sum.inr`. -/
theorem subdivDigraph_isLoopless (D : Digraph V) : (subdivDigraph D).IsLoopless := by
  rintro (u | e)
  · exact subdivDigraph_adj_inl_inl D u u
  · exact subdivDigraph_adj_inr_inr D e e

/-- Single-vertex arc subdivision turns every loopless digraph into an oriented digraph. -/
theorem subdivDigraph_isOriented {D : Digraph V} (hloop : D.IsLoopless) :
    (subdivDigraph D).IsOriented := by
  rintro (u | e) (v | f) hxy hyx
  · exact subdivDigraph_adj_inl_inl D u v hxy
  · exact hloop.ne_of_adj f.2 (((subdivDigraph_adj_inl_inr D u f).mp hxy).symm.trans
      ((subdivDigraph_adj_inr_inl D f u).mp hyx))
  · exact hloop.ne_of_adj e.2 (((subdivDigraph_adj_inl_inr D v e).mp hyx).symm.trans
      ((subdivDigraph_adj_inr_inl D e v).mp hxy))
  · exact subdivDigraph_adj_inr_inr D e f hxy

/-- Single-vertex arc subdivision `subdivDigraph D` is oriented if and only if `D` is loopless. -/
@[simp] theorem subdivDigraph_isOriented_iff {D : Digraph V} :
    (subdivDigraph D).IsOriented ↔ D.IsLoopless :=
  ⟨fun hor v hvv ↦ hor ((subdivDigraph_adj_inl_inr D v ⟨(v, v), hvv⟩).mpr rfl)
    ((subdivDigraph_adj_inr_inl D ⟨(v, v), hvv⟩ v).mpr rfl), subdivDigraph_isOriented⟩

/-- The edge-subdivided oriented web associated with a loopless `W : DigraphWeb V`. -/
def subdivWeb (W : DigraphWeb V) (hloop : W.D.IsLoopless) : Web (SubdivVert W.D) where
  D := subdivDigraph W.D
  A := Sum.inl '' W.A
  B := Sum.inl '' W.B
  isOriented := subdivDigraph_isOriented hloop
  no_in_A := by
    rintro (u | e) _ ⟨v, hv, rfl⟩ hadj
    · exact subdivDigraph_adj_inl_inl W.D u v hadj
    · exact W.no_in_A (((subdivDigraph_adj_inr_inl W.D e v).mp hadj) ▸ hv) e.2
  no_out_B := by
    rintro _ (v | e) ⟨u, hu, rfl⟩ hadj
    · exact subdivDigraph_adj_inl_inl W.D u v hadj
    · exact W.no_out_B (((subdivDigraph_adj_inl_inr W.D u e).mp hadj) ▸ hu) e.2
/-- Definitional unfolding of `subdivWeb`. -/
theorem subdivWeb_def (W : DigraphWeb V) (hloop : W.D.IsLoopless) :
    (subdivWeb W hloop).D = subdivDigraph W.D ∧ (subdivWeb W hloop).A = Sum.inl '' W.A ∧
      (subdivWeb W hloop).B = Sum.inl '' W.B := ⟨rfl, rfl, rfl⟩
/-- Underlying digraph of `subdivWeb W hloop`. -/
@[simp] theorem subdivWeb_D (W : DigraphWeb V) (hloop : W.D.IsLoopless) :
    (subdivWeb W hloop).D = subdivDigraph W.D := by rfl
/-- Source vertex set of `subdivWeb W hloop`. -/
@[simp] theorem subdivWeb_A (W : DigraphWeb V) (hloop : W.D.IsLoopless) :
    (subdivWeb W hloop).A = Sum.inl '' W.A := by rfl
/-- Target vertex set of `subdivWeb W hloop`. -/
@[simp] theorem subdivWeb_B (W : DigraphWeb V) (hloop : W.D.IsLoopless) :
    (subdivWeb W hloop).B = Sum.inl '' W.B := by rfl

/-! ### 4. Subdivision and Contraction of Directed Paths -/

private lemma mem_interiorVerts_iff_of_nodup {α : Type*} {T : Trail α} (hnd : T.verts.Nodup)
    {x : α} : x ∈ T.interiorVerts ↔ x ∈ T.vertSet ∧ x ≠ T.inVert ∧ x ≠ T.terVert := by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  refine ⟨fun hx ↦ ?_, fun ⟨hxV, hne_in, hne_ter⟩ ↦ ?_⟩
  · obtain ⟨i, hi0, hilt, hix⟩ := T.mem_interiorVerts_iff.mp hx
    have hi_lt : i < T.verts.length := Nat.lt_of_succ_lt hilt
    refine ⟨T.interiorVerts_subset_verts hx, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have h0 : T.verts[0]'(T.verts_pos_length) = T.verts[i]'hi_lt := by
        rw [← T.inVert_eq_verts_zero, ← heq, hix]
      exact (Nat.ne_of_gt hi0) (Fin.mk.inj (@hinj ⟨0, T.verts_pos_length⟩ ⟨i, hi_lt⟩ h0)).symm
    · have hlast_lt : T.verts.length - 1 < T.verts.length :=
        Nat.sub_lt T.verts_pos_length Nat.one_pos
      have hlast : T.verts[T.verts.length - 1]'hlast_lt = T.verts[i]'hi_lt := by
        rw [← T.terVert_eq_getLast_idx, ← heq, hix]
      have hieq : T.verts.length - 1 = i :=
        Fin.mk.inj (@hinj ⟨T.verts.length - 1, hlast_lt⟩ ⟨i, hi_lt⟩ hlast)
      omega
  · obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxV
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦
      hne_in (by rw [T.inVert_eq_verts_zero, ← hix]; simp [h0])
    refine T.mem_interiorVerts_iff.mpr ⟨i, hi0, ?_, hix⟩
    by_contra hge
    have hieq : i = T.verts.length - 1 := by omega
    exact hne_ter (by rw [T.terVert_eq_getLast_idx, ← hix]; simp [hieq])

private noncomputable def subdivList (D : Digraph V) : List V → List (SubdivVert D)
  | [] => []
  | [x] => [Sum.inl x]
  | x :: y :: rest => by
    classical
    exact if h : D.Adj x y then
      Sum.inl x :: Sum.inr ⟨(x, y), h⟩ :: subdivList D (y :: rest)
    else
      Sum.inl x :: subdivList D (y :: rest)
private lemma subdivList_head? (D : Digraph V) (l : List V) :
    (subdivList D l).head? = l.head?.map Sum.inl := by
  classical
  match l with
  | [] | [_] => simp [subdivList]
  | x :: y :: _ => by_cases h : D.Adj x y <;> simp [subdivList, h]
private lemma subdivList_ne_nil (D : Digraph V) {l : List V} (hl : l ≠ []) :
    subdivList D l ≠ [] := fun h ↦
  hl (by simpa [subdivList_head?] using congrArg List.head? h)
private lemma subdivList_getLast? (D : Digraph V) (l : List V) :
    (subdivList D l).getLast? = l.getLast?.map Sum.inl := by
  classical
  match l with
  | [] | [_] => simp [subdivList]
  | x :: y :: rest =>
    have hne := subdivList_ne_nil D (List.cons_ne_nil y rest)
    have ih := subdivList_getLast? D (y :: rest)
    by_cases h : D.Adj x y <;> simp [subdivList, h, List.getLast?_cons_of_ne_nil hne, ih]
private lemma subdivList_mem_inl_iff (D : Digraph V) (l : List V) (a : V) :
    Sum.inl a ∈ subdivList D l ↔ a ∈ l := by
  classical
  match l with
  | [] | [_] => simp [subdivList]
  | x :: y :: rest =>
    by_cases h : D.Adj x y <;> simp [subdivList, h, subdivList_mem_inl_iff D (y :: rest) a]
private lemma subdivList_mem_inr_imp (D : Digraph V) {l : List V}
    {e : {p : V × V // D.Adj p.1 p.2}} (he : Sum.inr e ∈ subdivList D l) :
    e.1.1 ∈ l ∧ e.1.2 ∈ l := by
  classical
  match l with
  | [] | [_] => simp [subdivList] at he
  | x :: y :: rest =>
    by_cases h : D.Adj x y <;> simp only [subdivList, h, ↓reduceDIte, List.mem_cons,
      Sum.inr.injEq, reduceCtorEq, false_or] at he
    · rcases he with rfl | h3
      · exact ⟨by simp, by simp⟩
      · exact (subdivList_mem_inr_imp D h3).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · exact (subdivList_mem_inr_imp D he).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
private lemma subdivList_chain_nodup (D : Digraph V) {l : List V}
    (hch : l.IsChain D.Adj) (hnodup : l.Nodup) :
    (subdivList D l).IsChain (subdivDigraph D).Adj ∧ (subdivList D l).Nodup := by
  classical
  match l with
  | [] | [_] => simp [subdivList]
  | x :: y :: rest =>
    have hadj : D.Adj x y := (List.isChain_cons_cons.mp hch).1
    have ih := subdivList_chain_nodup D (List.isChain_cons_cons.mp hch).2 hnodup.of_cons
    have hx_not : x ∉ y :: rest := (List.nodup_cons.mp hnodup).1
    have hmid_not : Sum.inr ⟨(x, y), hadj⟩ ∉ subdivList D (y :: rest) := fun hmem ↦
      hx_not (subdivList_mem_inr_imp D hmem).1
    simp only [subdivList, hadj, ↓reduceDIte]
    refine ⟨List.isChain_cons_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · cases hsub : subdivList D (y :: rest) with
      | nil => exact (subdivList_ne_nil D (List.cons_ne_nil _ _) hsub).elim
      | cons z zs =>
        have hz : z = Sum.inl y := by simpa [hsub] using subdivList_head? D (y :: rest)
        subst hz; exact List.isChain_cons_cons.mpr ⟨by simp, by simpa [hsub] using ih.1⟩
    · simp only [List.nodup_cons, List.mem_cons, reduceCtorEq, false_or, subdivList_mem_inl_iff]
      exact ⟨by simpa using hx_not, hmid_not, ih.2⟩
private noncomputable def subdivTrail (D : Digraph V) (P : Trail V) : Trail (SubdivVert D) :=
  Trail.ofList (subdivList D P.verts) (subdivList_ne_nil D P.verts_ne_nil)
private lemma subdivTrail_inVert (D : Digraph V) (P : Trail V) :
    (subdivTrail D P).inVert = Sum.inl P.inVert := Option.some.inj <| by
  rw [(subdivTrail D P).inVert_eq_head,
    ← List.head?_eq_some_head (subdivTrail D P).verts_ne_nil, subdivTrail, Trail.verts_ofList,
    subdivList_head?, P.inVert_eq_head, List.head?_eq_some_head P.verts_ne_nil, Option.map_some]
private lemma subdivTrail_terVert (D : Digraph V) (P : Trail V) :
    (subdivTrail D P).terVert = Sum.inl P.terVert := Option.some.inj <| by
  rw [Trail.terVert_def, ← List.getLast?_eq_some_getLast (subdivTrail D P).verts_ne_nil,
    subdivTrail, Trail.verts_ofList, subdivList_getLast?, Trail.terVert_def,
    List.getLast?_eq_some_getLast P.verts_ne_nil, Option.map_some]
private lemma subdivTrail_mem_vertSet_inl (D : Digraph V) (P : Trail V) (a : V) :
    Sum.inl a ∈ (subdivTrail D P).vertSet ↔ a ∈ P.vertSet := by
  simp [Trail.mem_vertSet_iff, subdivTrail, subdivList_mem_inl_iff]
private lemma subdivTrail_mem_vertSet_inr (D : Digraph V) (P : Trail V)
    {e : {p : V × V // D.Adj p.1 p.2}} (he : Sum.inr e ∈ (subdivTrail D P).vertSet) :
    e.1.1 ∈ P.vertSet ∧ e.1.2 ∈ P.vertSet :=
  subdivList_mem_inr_imp D (by rwa [Trail.mem_vertSet_iff, subdivTrail, Trail.verts_ofList] at he)
private lemma subdivTrail_isXYPath {D : Digraph V} {X Y : Set V} {P : Trail V}
    (hP : IsXYPath D X Y P) :
    IsXYPath (subdivDigraph D) (Sum.inl '' X) (Sum.inl '' Y) (subdivTrail D P) := by
  rcases isXYPath_iff.mp hP with ⟨hp, hinX, hterY, hint⟩
  rcases isPath_iff.mp hp with ⟨hch, hnd⟩
  have hcn := subdivList_chain_nodup D hch hnd
  have hnd' : (subdivTrail D P).verts.Nodup := by simpa [subdivTrail] using hcn.2
  refine isXYPath_iff.mpr ⟨isPath_iff.mpr ⟨by simpa [subdivTrail] using hcn.1, hnd'⟩,
    subdivTrail_inVert D P ▸ ⟨P.inVert, hinX, rfl⟩,
    subdivTrail_terVert D P ▸ ⟨P.terVert, hterY, rfl⟩, ?_⟩
  rintro (a | e) hx hXY
  · rw [mem_interiorVerts_iff_of_nodup hnd', subdivTrail_mem_vertSet_inl, subdivTrail_inVert,
      subdivTrail_terVert, ne_eq, Sum.inl.injEq, ne_eq, Sum.inl.injEq] at hx
    have ha_int : a ∈ P.interiorVerts := (mem_interiorVerts_iff_of_nodup hnd).mpr hx
    rcases hXY with ⟨x, hxX, hxeq⟩ | ⟨y, hyY, hyeq⟩
    · cases hxeq; exact hint a ha_int (Or.inl hxX)
    · cases hyeq; exact hint a ha_int (Or.inr hyY)
  · rcases hXY with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
private lemma subdivTrail_areDisjoint (D : Digraph V) {𝒯 : Set (Trail V)}
    (hdisj : AreDisjoint 𝒯) : AreDisjoint (subdivTrail D '' 𝒯) := by
  rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ hne
  have hd := hdisj hQ₁ hQ₂ fun h ↦ hne (congrArg (subdivTrail D) h)
  rw [Set.disjoint_left]
  rintro (a | e) ha₁ ha₂
  · exact Set.disjoint_left.mp hd ((subdivTrail_mem_vertSet_inl D Q₁ a).mp ha₁)
      ((subdivTrail_mem_vertSet_inl D Q₂ a).mp ha₂)
  · exact Set.disjoint_left.mp hd (subdivTrail_mem_vertSet_inr D Q₁ ha₁).1
      (subdivTrail_mem_vertSet_inr D Q₂ ha₂).1
private lemma inSet_image_subdivTrail (D : Digraph V) (𝒯 : Set (Trail V)) :
    inSet (subdivTrail D '' 𝒯) = Sum.inl '' inSet 𝒯 := by
  simp only [inSet_def, Set.image_image, subdivTrail_inVert]
private lemma terSet_image_subdivTrail (D : Digraph V) (𝒯 : Set (Trail V)) :
    terSet (subdivTrail D '' 𝒯) = Sum.inl '' terSet 𝒯 := by
  simp only [terSet_def, Set.image_image, subdivTrail_terVert]
private def targetOrigVert {D : Digraph V} : SubdivVert D → V
  | Sum.inl v => v
  | Sum.inr e => e.1.1
private def contractSubdivList {D : Digraph V} : List (SubdivVert D) → List V
  | [] => []
  | Sum.inl v :: rest => v :: contractSubdivList rest
  | Sum.inr _ :: rest => contractSubdivList rest
private lemma contractSubdivList_mem {D : Digraph V} {l : List (SubdivVert D)} {v : V} :
    v ∈ contractSubdivList l ↔ Sum.inl v ∈ l := by
  induction l with
  | nil => simp [contractSubdivList]
  | cons x _ ih => cases x <;> simp [contractSubdivList, ih]
private lemma contractSubdivList_nodup {D : Digraph V} {l : List (SubdivVert D)} (hl : l.Nodup) :
    (contractSubdivList l).Nodup := by
  induction l with
  | nil => simp [contractSubdivList]
  | cons x _ ih =>
    cases x with
    | inl _ =>
      simp only [contractSubdivList, List.nodup_cons, contractSubdivList_mem]
      exact ⟨(List.nodup_cons.mp hl).1, ih hl.of_cons⟩
    | inr _ => exact ih hl.of_cons
private lemma contractSubdivList_getLast? {D : Digraph V} :
    ∀ {l : List (SubdivVert D)} {b : V},
      l.getLast? = some (Sum.inl b) → (contractSubdivList l).getLast? = some b
  | [], _, h | [Sum.inr _], _, h => by simp at h
  | [Sum.inl _], _, h => by simpa [contractSubdivList] using h
  | x :: y :: rest, _, h => by
    have ih := contractSubdivList_getLast? (l := y :: rest) (by simpa using h)
    have hne : contractSubdivList (y :: rest) ≠ [] := fun h0 ↦ by simp [h0] at ih
    cases x <;> simp [contractSubdivList, List.getLast?_cons_of_ne_nil hne, ih]
private lemma contractSubdivList_chain {D : Digraph V} :
    ∀ (u : V) (rest : List (SubdivVert D)),
      (Sum.inl u :: rest).IsChain (subdivDigraph D).Adj →
      (∀ e, (Sum.inl u :: rest).getLast (List.cons_ne_nil _ _) ≠ Sum.inr e) →
      (u :: contractSubdivList rest).IsChain D.Adj
  | u, [], _, _ => List.isChain_singleton u
  | u, Sum.inl v :: _, hch, _ =>
    (subdivDigraph_adj_inl_inl D u v (List.isChain_cons_cons.mp hch).1).elim
  | _, [Sum.inr e], _, hlast => (hlast e rfl).elim
  | _, Sum.inr e₁ :: Sum.inr e₂ :: _, hch, _ =>
    (subdivDigraph_adj_inr_inr D e₁ e₂
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1).elim
  | u, Sum.inr e :: Sum.inl w :: rest, hch, hlast => by
    have hu : u = e.1.1 :=
      (subdivDigraph_adj_inl_inr D u e).mp (List.isChain_cons_cons.mp hch).1
    have hw : w = e.1.2 := (subdivDigraph_adj_inr_inl D e w).mp
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    refine List.isChain_cons_cons.mpr ⟨hu ▸ hw ▸ e.2,
      contractSubdivList_chain w rest
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2 fun f hf ↦ hlast f ?_⟩
    simpa using hf
private def contractSubdivTrail {D : Digraph V} (Q : Trail (SubdivVert D)) : Trail V :=
  match contractSubdivList Q.verts with
  | [] => Trail.trivial (targetOrigVert Q.head)
  | v :: vs => ⟨v, vs⟩
private lemma contractSubdivTrail_props {D : Digraph V} {Q : Trail (SubdivVert D)}
    (hpath : IsPath (subdivDigraph D) Q) {a b : V}
    (hin : Q.inVert = Sum.inl a) (hter : Q.terVert = Sum.inl b) :
    IsPath D (contractSubdivTrail Q) ∧ (contractSubdivTrail Q).inVert = a ∧
      (contractSubdivTrail Q).terVert = b ∧
      (∀ v : V, v ∈ (contractSubdivTrail Q).vertSet ↔ Sum.inl v ∈ Q.vertSet) ∧
      (∀ v : V, v ∈ (contractSubdivTrail Q).interiorVerts → Sum.inl v ∈ Q.interiorVerts) := by
  rcases isPath_iff.mp hpath with ⟨hch, hnd⟩
  have hQv : Q.verts = Sum.inl a :: Q.tail := by rw [Q.verts_def, ← Q.inVert_def, hin]
  have hv_eq : (contractSubdivTrail Q).verts = a :: contractSubdivList Q.tail := by
    unfold contractSubdivTrail; rw [hQv]; rfl
  have hv_eq' : (contractSubdivTrail Q).verts = contractSubdivList Q.verts := by
    rw [hv_eq, hQv]; rfl
  have hlast_ne : ∀ e, (Sum.inl a :: Q.tail).getLast (List.cons_ne_nil _ _) ≠ Sum.inr e := by
    intro e he
    have hb : (Sum.inl a :: Q.tail).getLast (List.cons_ne_nil _ _) = Sum.inl b := by
      simpa [hQv, Trail.terVert_def] using hter
    cases hb.symm.trans he
  have hnd_c : (contractSubdivTrail Q).verts.Nodup := hv_eq' ▸ contractSubdivList_nodup hnd
  have hin_c : (contractSubdivTrail Q).inVert = a := by rw [Trail.inVert_eq_head]; simp [hv_eq]
  have hter_c : (contractSubdivTrail Q).terVert = b := Option.some.inj <| by
    rw [Trail.terVert_def, ← List.getLast?_eq_some_getLast (contractSubdivTrail Q).verts_ne_nil,
      hv_eq']
    exact contractSubdivList_getLast?
      (by rw [List.getLast?_eq_some_getLast Q.verts_ne_nil, ← Q.terVert_def, hter])
  have hmem_c : ∀ v : V, v ∈ (contractSubdivTrail Q).vertSet ↔ Sum.inl v ∈ Q.vertSet := fun v ↦ by
    rw [Trail.mem_vertSet_iff, hv_eq', contractSubdivList_mem, Trail.mem_vertSet_iff]
  refine ⟨isPath_iff.mpr ⟨hv_eq ▸ contractSubdivList_chain a Q.tail (hQv ▸ hch) hlast_ne, hnd_c⟩,
    hin_c, hter_c, hmem_c, fun v hv ↦ ?_⟩
  rw [mem_interiorVerts_iff_of_nodup hnd_c, hmem_c, hin_c, hter_c] at hv
  exact (mem_interiorVerts_iff_of_nodup hnd).mpr
    ⟨hv.1, hin ▸ Sum.inl_injective.ne hv.2.1, hter ▸ Sum.inl_injective.ne hv.2.2⟩
private lemma contractSubdivTrail_isXYPath {D : Digraph V} {X Y : Set V}
    {Q : Trail (SubdivVert D)}
    (hQ : IsXYPath (subdivDigraph D) (Sum.inl '' X) (Sum.inl '' Y) Q) :
    IsXYPath D X Y (contractSubdivTrail Q) ∧
      Sum.inl (contractSubdivTrail Q).inVert = Q.inVert ∧
      Sum.inl (contractSubdivTrail Q).terVert = Q.terVert ∧
      (∀ v : V, v ∈ (contractSubdivTrail Q).vertSet ↔ Sum.inl v ∈ Q.vertSet) := by
  rcases isXYPath_iff.mp hQ with ⟨hp, ⟨a, haX, hin_eq⟩, ⟨b, hbY, hter_eq⟩, hint⟩
  obtain ⟨hp_c, hin_c, hter_c, hmem_c, hint_c⟩ :=
    contractSubdivTrail_props hp hin_eq.symm hter_eq.symm
  refine ⟨isXYPath_iff.mpr ⟨hp_c, hin_c ▸ haX, hter_c ▸ hbY, fun v hv hXY ↦ ?_⟩,
    hin_c.symm ▸ hin_eq, hter_c.symm ▸ hter_eq, hmem_c⟩
  rcases hXY with hvX | hvY
  · exact hint (Sum.inl v) (hint_c v hv) (Or.inl ⟨v, hvX, rfl⟩)
  · exact hint (Sum.inl v) (hint_c v hv) (Or.inr ⟨v, hvY, rfl⟩)
private lemma image_inl_inSet_eq {D : Digraph V} {𝒯 : Set (Trail (SubdivVert D))}
    (f : Trail (SubdivVert D) → Trail V) (hf : ∀ Q ∈ 𝒯, Sum.inl (f Q).inVert = Q.inVert) :
    Sum.inl '' inSet (f '' 𝒯) = inSet 𝒯 := by
  rw [inSet_def, inSet_def, Set.image_image, Set.image_image]; exact Set.image_congr hf
private lemma image_inl_terSet_eq {D : Digraph V} {𝒯 : Set (Trail (SubdivVert D))}
    (f : Trail (SubdivVert D) → Trail V) (hf : ∀ Q ∈ 𝒯, Sum.inl (f Q).terVert = Q.terVert) :
    Sum.inl '' terSet (f '' 𝒯) = terSet 𝒯 := by
  rw [terSet_def, terSet_def, Set.image_image, Set.image_image]; exact Set.image_congr hf
private lemma card_sdiff_image_inl (D : Digraph V) (X Y : Set V) :
    #(↥((Sum.inl '' X : Set (SubdivVert D)) \ (Sum.inl '' Y))) = #(↥(X \ Y)) := by
  rw [← Set.image_sdiff Sum.inl_injective, Cardinal.mk_image_eq Sum.inl_injective]

/-! ### 5. Section 2 Footnote 1: Subdivision Invariance Equivalences -/

/-- **Subdivision Invariance of Wasteful Partial Linkages**:
for any loopless web `W : DigraphWeb V`, `W` admits a wasteful partial linkage if and only if its
single-vertex edge subdivision `subdivWeb W hloop` admits a wasteful partial linkage. -/
theorem subdivWeb_exists_wasteful_iff (W : DigraphWeb V) (hloop : W.D.IsLoopless) :
    (∃ P : Set (Trail V), W.IsPartialLinkage P ∧ W.IsWasteful P) ↔
      (∃ P' : Set (Trail (SubdivVert W.D)),
        IsPartialLinkage (subdivWeb W hloop) P' ∧ IsWasteful (subdivWeb W hloop) P') := by
  constructor
  · rintro ⟨P, hP, hwaste⟩
    rw [DigraphWeb.isPartialLinkage_iff] at hP; rw [DigraphWeb.isWasteful_iff] at hwaste
    refine ⟨subdivTrail W.D '' P, ⟨?_, subdivTrail_areDisjoint W.D hP.2⟩, ?_⟩
    · rintro _ ⟨Q, hQ, rfl⟩; simpa using subdivTrail_isXYPath (hP.1 Q hQ)
    · rwa [isWasteful_def, subdivWeb_A, subdivWeb_B, inSet_image_subdivTrail,
        terSet_image_subdivTrail, card_sdiff_image_inl, card_sdiff_image_inl]
  · rintro ⟨P', hP', hwaste'⟩
    have hprops : ∀ Q ∈ P', IsXYPath W.D W.A W.B (contractSubdivTrail Q) ∧
        Sum.inl (contractSubdivTrail Q).inVert = Q.inVert ∧
        Sum.inl (contractSubdivTrail Q).terVert = Q.terVert ∧
        (∀ v : V, v ∈ (contractSubdivTrail Q).vertSet ↔ Sum.inl v ∈ Q.vertSet) :=
      fun Q hQ ↦ contractSubdivTrail_isXYPath (by simpa using hP'.1 Q hQ)
    refine ⟨contractSubdivTrail '' P', DigraphWeb.isPartialLinkage_iff.mpr ⟨?_, ?_⟩,
      DigraphWeb.isWasteful_iff.mpr ?_⟩
    · rintro _ ⟨Q, hQ, rfl⟩; exact (hprops Q hQ).1
    · rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ hne
      rw [Set.disjoint_left]; intro v hv₁ hv₂
      exact Set.disjoint_left.mp (hP'.2 hQ₁ hQ₂ fun h ↦ hne (congrArg contractSubdivTrail h))
        (((hprops Q₁ hQ₁).2.2.2 v).mp hv₁) (((hprops Q₂ hQ₂).2.2.2 v).mp hv₂)
    · have hin_eq := image_inl_inSet_eq contractSubdivTrail fun Q hQ ↦ (hprops Q hQ).2.1
      have hter_eq := image_inl_terSet_eq contractSubdivTrail fun Q hQ ↦ (hprops Q hQ).2.2.1
      rwa [isWasteful_def, subdivWeb_A, subdivWeb_B, ← hin_eq, ← hter_eq,
        card_sdiff_image_inl, card_sdiff_image_inl] at hwaste'

private def truncSubdivTrail {D : Digraph V} (Q : Trail (SubdivVert D)) : Trail (SubdivVert D) :=
  match Q.terVert with
  | Sum.inl _ => Q
  | Sum.inr _ => Q.prefixUpTo (Q.verts.length - 2)
private lemma truncSubdivTrail_props {D : Digraph V} {Q : Trail (SubdivVert D)}
    (hp : IsPath (subdivDigraph D) Q) {a : V} (hin : Q.inVert = Sum.inl a) :
    IsPath (subdivDigraph D) (truncSubdivTrail Q) ∧ (truncSubdivTrail Q).inVert = Sum.inl a ∧
      (truncSubdivTrail Q).terVert = Sum.inl (targetOrigVert Q.terVert) ∧
      (truncSubdivTrail Q).vertSet ⊆ Q.vertSet ∧
      (∀ x ∈ (truncSubdivTrail Q).interiorVerts, x ∈ Q.interiorVerts) := by
  unfold truncSubdivTrail
  cases hter : Q.terVert with
  | inl v => exact ⟨hp, hin, hter, Subset.rfl, fun _ hx ↦ hx⟩
  | inr e =>
    have hlen2 : 2 ≤ Q.verts.length := by
      have hpos := Q.verts_pos_length; by_contra hlt
      have heq := Q.inVert_eq_terVert_of_isTrivial (by rw [Trail.isTrivial_def]; omega)
      rw [hin, hter] at heq; cases heq
    let k : ℕ := Q.verts.length - 2
    have hadj : (subdivDigraph D).Adj Q.verts[k] Q.verts[k + 1] :=
      List.isChain_iff_getElem.mp (isPath_iff.mp hp).1 k (by omega)
    have hlast_eq : Q.verts[k + 1] = Sum.inr e := Option.some.inj (by
      rw [← List.getElem?_eq_getElem (by omega), show k + 1 = Q.verts.length - 1 by omega,
        List.getElem?_eq_getElem (by omega), ← Q.terVert_eq_getLast_idx, hter])
    rw [hlast_eq] at hadj
    have hprev_eq : Q.verts[k] = Sum.inl e.1.1 := by
      rcases hprev : Q.verts[k] with u | f
      · rw [hprev, subdivDigraph_adj_inl_inr] at hadj; exact congrArg Sum.inl hadj
      · rw [hprev] at hadj; exact (subdivDigraph_adj_inr_inr D f e hadj).elim
    refine ⟨hp.prefixUpTo k, (Q.inVert_prefixUpTo k).trans hin,
      (Q.terVert_prefixUpTo (by omega)).trans hprev_eq,
      Q.vertSet_prefixUpTo_subset k, fun x hx ↦ ?_⟩
    obtain ⟨i, hi0, hilt, hix⟩ := (Q.prefixUpTo k).mem_interiorVerts_iff.mp hx
    rw [Trail.verts_prefixUpTo, List.length_take, Nat.min_eq_left (by omega)] at hilt
    have hget : (Q.prefixUpTo k).verts[i] = Q.verts[i]'(by omega) := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    exact Q.mem_interiorVerts_iff.mpr ⟨i, hi0, by omega, hget ▸ hix⟩

/-- **Subdivision Invariance of Hindrances**:
for any loopless web `W : DigraphWeb V`, `W` is hindered if and only if its single-vertex edge
subdivision `subdivWeb W hloop` is hindered. -/
theorem subdivWeb_isHindered_iff (W : DigraphWeb V) (hloop : W.D.IsLoopless) :
    W.IsHindered ↔ IsHindered (subdivWeb W hloop) := by
  rw [DigraphWeb.isHindered_iff]
  constructor
  · rintro ⟨ℋ, hℋ_hind⟩
    rcases DigraphWeb.isHindrance_iff.mp hℋ_hind with ⟨S, hsep, hℋ, hdisj, hin, hter⟩
    refine ⟨subdivTrail W.D '' ℋ, Sum.inl '' S, ?_, ?_, subdivTrail_areDisjoint W.D hdisj, ?_,
      by rw [terSet_image_subdivTrail, hter]⟩
    · intro Q hQ
      obtain ⟨hQ_c, _, _, hmem_c⟩ := contractSubdivTrail_isXYPath (by simpa using hQ)
      obtain ⟨v, hvP, hvS⟩ := hsep (contractSubdivTrail Q) hQ_c
      exact ⟨Sum.inl v, (hmem_c v).mp hvP, ⟨v, hvS, rfl⟩⟩
    · rintro _ ⟨P, hP, rfl⟩; simpa using subdivTrail_isXYPath (hℋ P hP)
    · rw [subdivWeb_A, inSet_image_subdivTrail]
      refine ⟨Set.image_mono hin.subset, fun hsub ↦ ?_⟩
      obtain ⟨a, haA, han⟩ := Set.exists_of_ssubset hin
      rcases hsub ⟨a, haA, rfl⟩ with ⟨a', ha', heq⟩
      exact han (Sum.inl_injective heq ▸ ha')
  · rintro ⟨ℋ', S', hsep', hℋ', hdisj', hin', hter'⟩
    let pull : Trail (SubdivVert W.D) → Trail V :=
      fun Q ↦ contractSubdivTrail (truncSubdivTrail Q)
    have hpull : ∀ Q ∈ ℋ', IsPath W.D (pull Q) ∧ (pull Q).inVert ∈ W.A ∧
        Sum.inl (pull Q).inVert = Q.inVert ∧ (pull Q).terVert = targetOrigVert Q.terVert ∧
        (∀ v : V, v ∈ (pull Q).vertSet → Sum.inl v ∈ Q.vertSet) ∧
        (∀ v : V, v ∈ (pull Q).interiorVerts → Sum.inl v ∈ Q.interiorVerts) := by
      intro Q hQ
      have hQ' : IsXYPath (subdivDigraph W.D) (Sum.inl '' W.A) S' Q := by simpa using hℋ' Q hQ
      rcases isXYPath_iff.mp hQ' with ⟨hp, ⟨a, haA, hin_eq⟩, _, _⟩
      obtain ⟨hp_t, hin_t, hter_t, hsub_t, hint_t⟩ := truncSubdivTrail_props hp hin_eq.symm
      obtain ⟨hp_c, hin_c, hter_c, hmem_c, hint_c⟩ :=
        contractSubdivTrail_props hp_t hin_t hter_t
      exact ⟨hp_c, hin_c ▸ haA, hin_c.symm ▸ hin_eq, hter_c,
        fun v hv ↦ hsub_t ((hmem_c v).mp hv), fun v hv ↦ hint_t _ (hint_c v hv)⟩
    have hdisj : AreDisjoint (pull '' ℋ') := by
      rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ hne
      rw [Set.disjoint_left]; intro v hv₁ hv₂
      exact Set.disjoint_left.mp (hdisj' hQ₁ hQ₂ fun h ↦ hne (congrArg pull h))
        ((hpull Q₁ hQ₁).2.2.2.2.1 v hv₁) ((hpull Q₂ hQ₂).2.2.2.2.1 v hv₂)
    refine ⟨pull '' ℋ',
      DigraphWeb.isHindrance_iff.mpr ⟨terSet (pull '' ℋ'), ?_, ?_, hdisj, ?_, rfl⟩⟩
    · intro R hR
      obtain ⟨z, hzR, hzS'⟩ := hsep' (subdivTrail W.D R) (by simpa using subdivTrail_isXYPath hR)
      rw [← hter'] at hzS'; rcases hzS' with ⟨Q, hQ, rfl⟩
      have hmemS : targetOrigVert Q.terVert ∈ terSet (pull '' ℋ') :=
        ⟨pull Q, ⟨Q, hQ, rfl⟩, (hpull Q hQ).2.2.2.1⟩
      rcases hterQ : Q.terVert with v | e
      · rw [hterQ] at hzR hmemS; exact ⟨v, (subdivTrail_mem_vertSet_inl W.D R v).mp hzR, hmemS⟩
      · rw [hterQ] at hzR hmemS; exact ⟨e.1.1, (subdivTrail_mem_vertSet_inr W.D R hzR).1, hmemS⟩
    · rintro _ ⟨Q, hQ, rfl⟩
      obtain ⟨hp_p, hin_p, _, _, hmem_p, hint_p⟩ := hpull Q hQ
      refine isXYPath_iff.mpr ⟨hp_p, hin_p, ⟨pull Q, ⟨Q, hQ, rfl⟩, rfl⟩, fun x hx hAS ↦ ?_⟩
      have hx_props := (mem_interiorVerts_iff_of_nodup (isPath_iff.mp hp_p).2).mp hx
      rcases hAS with hxA | ⟨_, ⟨Q₂, hQ₂, rfl⟩, hter₂⟩
      · have hQ' : IsXYPath (subdivDigraph W.D) (Sum.inl '' W.A) S' Q := by simpa using hℋ' Q hQ
        exact (isXYPath_iff.mp hQ').2.2.2 (Sum.inl x) (hint_p x hx) (Or.inl ⟨x, hxA, rfl⟩)
      · have hxQ : Sum.inl x ∈ Q.vertSet := hmem_p x hx_props.1
        have hxQ₂ : Sum.inl x ∈ Q₂.vertSet :=
          (hpull Q₂ hQ₂).2.2.2.2.1 x (hter₂ ▸ (pull Q₂).terVert_mem_vertSet)
        have hQQ₂ : Q = Q₂ := Classical.byContradiction fun hne ↦
          Set.disjoint_left.mp (hdisj' hQ hQ₂ hne) hxQ hxQ₂
        subst hQQ₂; exact hx_props.2.2 hter₂.symm
    · have hin_eq := image_inl_inSet_eq pull fun Q hQ ↦ (hpull Q hQ).2.2.1
      rw [subdivWeb_A, ← hin_eq] at hin'
      refine ⟨fun a ha ↦ ?_, fun hsub ↦ hin'.not_subset (Set.image_mono hsub)⟩
      rcases hin'.subset ⟨a, ha, rfl⟩ with ⟨a', ha', heq⟩
      exact Sum.inl_injective heq ▸ ha'

/-! ### 6. General-Digraph Main Hindrance Theorem and Non-Oriented Loopy Witness -/

/-- **General-Digraph Main Theorem**:
if a web `W : DigraphWeb V` over an arbitrary directed graph (allowing self-loops and antiparallel
arcs) admits a wasteful partial linkage `P`, then `W` is hindered. -/
theorem DigraphWeb.wasteful_isHindered {W : DigraphWeb V} {P : Set (Trail V)}
    (hP : W.IsPartialLinkage P) (hwaste : W.IsWasteful P) : W.IsHindered := by
  rw [← W.loopless_isHindered_iff, subdivWeb_isHindered_iff W.loopless W.isLoopless_loopless]
  obtain ⟨P', hP', hwaste'⟩ :=
    (subdivWeb_exists_wasteful_iff W.loopless W.isLoopless_loopless).mp
      ⟨P, (W.loopless_isPartialLinkage_iff P).mpr hP, (W.loopless_isWasteful_iff P).mpr hwaste⟩
  exact wasteful_isHindered_oriented hP' hwaste'

/-- Any `W : DigraphWeb V` with `#↥W.B < #↥W.A` is hindered. -/
theorem DigraphWeb.isHindered_of_card_B_lt_card_A {W : DigraphWeb V}
    (hBA : #↥W.B < #↥W.A) : W.IsHindered :=
  W.wasteful_isHindered W.isPartialLinkage_empty
    (W.isWasteful_of_card_B_lt_card_A hBA W.isPartialLinkage_empty)

private def witnessLoopyDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 2) ∨ (u = 3 ∧ v = 3) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)
private def witnessLoopyWeb : DigraphWeb (Fin 5) where
  D := witnessLoopyDigraph
  A := {0, 1}
  B := {4}
  no_in_A := by rintro u v (rfl | rfl) hadj <;> simp [witnessLoopyDigraph] at hadj
  no_out_B := by rintro u v rfl hadj; simp [witnessLoopyDigraph] at hadj

/-- Concrete non-vacuity witness on `Fin 5` of an arbitrary-digraph web `W : DigraphWeb (Fin 5)`
containing both self-loops and antiparallel arcs (`¬ W.D.IsOriented`) together with a nonempty
wasteful partial linkage `P`, concluded hindered via `DigraphWeb.wasteful_isHindered`. -/
theorem exists_nonOriented_loopy_digraphWeb_wasteful_hindered :
    ∃ (W : DigraphWeb (Fin 5)) (P : Set (Trail (Fin 5))),
      (∃ v : Fin 5, W.D.Adj v v) ∧
      (∃ u v : Fin 5, u ≠ v ∧ W.D.Adj u v ∧ W.D.Adj v u) ∧
      ¬ W.D.IsOriented ∧ P.Nonempty ∧ W.IsPartialLinkage P ∧ W.IsWasteful P ∧ W.IsHindered := by
  let P₀ : Trail (Fin 5) := ⟨0, [2, 4]⟩
  let P : Set (Trail (Fin 5)) := {P₀}
  have hpath : IsXYPath witnessLoopyWeb.D witnessLoopyWeb.A witnessLoopyWeb.B P₀ := by
    refine isXYPath_iff.mpr ⟨isPath_iff.mpr ⟨?_, by decide⟩, ?_, ?_, ?_⟩
    · simp [P₀, Trail.verts_def, witnessLoopyWeb, witnessLoopyDigraph]
    · simp [P₀, Trail.inVert_def, witnessLoopyWeb]
    · simp [P₀, Trail.terVert_def, Trail.verts_def, witnessLoopyWeb]
    · intro x hx; simp [P₀, Trail.interiorVerts_def, witnessLoopyWeb] at hx ⊢; omega
  have hlink : witnessLoopyWeb.IsPartialLinkage P :=
    DigraphWeb.isPartialLinkage_iff.mpr ⟨by rintro _ rfl; exact hpath, Set.pairwise_singleton _ _⟩
  have hwaste : witnessLoopyWeb.IsWasteful P := by
    have hBempty : witnessLoopyWeb.B \ terSet P = ∅ := by
      ext x; refine ⟨fun ⟨hxB, hxT⟩ ↦ ?_, fun hx ↦ False.elim hx⟩
      have hx4 : x = 4 := by simpa [witnessLoopyWeb] using hxB
      exact hxT ⟨P₀, rfl, by simp [P₀, hx4, Trail.terVert_def, Trail.verts_def]⟩
    have hAne : (witnessLoopyWeb.A \ inSet P).Nonempty :=
      ⟨1, by simp [P, P₀, witnessLoopyWeb, Trail.inVert_def]⟩
    rw [DigraphWeb.isWasteful_iff, hBempty, show #(↥(∅ : Set (Fin 5))) = 0 by simp]
    exact pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hAne.to_subtype)
  exact ⟨witnessLoopyWeb, P, ⟨2, by simp [witnessLoopyWeb, witnessLoopyDigraph]⟩,
    ⟨2, 3, by decide, by simp [witnessLoopyWeb, witnessLoopyDigraph],
      by simp [witnessLoopyWeb, witnessLoopyDigraph]⟩,
    fun hor ↦ hor (u := 2) (v := 3) (by simp [witnessLoopyWeb, witnessLoopyDigraph])
      (by simp [witnessLoopyWeb, witnessLoopyDigraph]),
    Set.singleton_nonempty P₀, hlink, hwaste, witnessLoopyWeb.wasteful_isHindered hlink hwaste⟩

end Papers.arxiv_2410_19583
