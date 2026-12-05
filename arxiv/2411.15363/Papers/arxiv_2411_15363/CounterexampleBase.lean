module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert P. Streit, Vijay K. Garg, "The
   Polymatroid Representation of a Greedoid, and Associated Galois Connections",
   arXiv:2411.15363, https://arxiv.org/abs/2411.15363. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15363.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith

/-!
# Base Graph and Polymatroid Construction for Appendix B (arXiv:2411.15363)

This module provides the 9-vertex, 12-edge graph `(V, E)`, graphic matroid rank `graphRank`,
12-letter alphabet `CexLetter`, truncated graphic polymatroid `cexF'`, structural cycle and
triangle rank lemmas, and the integral polymatroid greedoid existence lemma used in Appendix B
(`app:local-augmentation`) of Streit–Garg (`arXiv:2411.15363`) under standard Lean axioms.

## Main declarations

- `CexEdge`, `CexEdge.u`, `CexEdge.v`, `cexAdj`, `cexReach`, `cexSetoid`: the 9-vertex, 12-edge
  graph of Figure 7.
- `graphRank`, `graphRank_insert_of_cexReach`, `graphRank_insert_of_not_cexReach`,
  `graphRank_isPolymatroidFn`: graphic matroid rank function.
- `CexLetter`, `setA`, `setB`, `setC`, `setY`, `cexEdges`, `cexF'`, `cexF'_isPolymatroidFn`,
  `cexF'_le_six`: the 12-letter alphabet and truncated polymatroid rank function `f'`.
- `graphRank_eq_card_of_subset_cycleEdges`, `cexF'_eq_card_of_disjoint_Y`,
  `other_A_edges_mem_of_cexReach`, `graphRank_union_triangle_ge_add_two`,
  `graphRank_union_triangle_ge_add_one`, `graphRank_pathB_union_triangle`,
  `graphRank_pathC_union_triangle`: cycle and triangle rank lemmas.
- `integral_polymatroid_greedoid`: every `ℕ`-valued polymatroid function represents a greedoid.
-/

public section

namespace Papers.arxiv_2411_15363

open PaperLib.Greedoid PaperLib.Greedoid.LanguageGreedoid

/-! ### 1. The 9-Vertex, 12-Edge Graph and Graphic Matroid Rank -/

/-- The 12 edges of the graph `(V, E)` in Figure 7 (vertices `Fin 9`: `0 = A`, `1 = B`, `2 = C`,
`3 = D₁`, `4 = D₂`, `5 = E₁`, `6 = E₂`, `7 = F₁`, `8 = F₂`). -/
inductive CexEdge : Type
  | p | q | r | a1 | a2 | a3 | b1 | b2 | b3 | c1 | c2 | c3
  deriving DecidableEq

instance instFintypeCexEdge : Fintype CexEdge where
  elems := {.p, .q, .r, .a1, .a2, .a3, .b1, .b2, .b3, .c1, .c2, .c3}
  complete x := by cases x <;> decide

/-- First endpoint of an edge in `Fin 9`. -/
@[expose] def CexEdge.u : CexEdge → Fin 9
  | .p => 1 | .q => 0 | .r => 2
  | .a3 => 1 | .a2 => 3 | .a1 => 4
  | .c3 => 2 | .c2 => 5 | .c1 => 6
  | .b1 => 1 | .b2 => 7 | .b3 => 8

/-- Second endpoint of an edge in `Fin 9`. -/
@[expose] def CexEdge.v : CexEdge → Fin 9
  | .p => 2 | .q => 1 | .r => 0
  | .a3 => 3 | .a2 => 4 | .a1 => 2
  | .c3 => 5 | .c2 => 6 | .c1 => 0
  | .b1 => 7 | .b2 => 8 | .b3 => 0

/-- Undirected adjacency induced by an edge subset `S ⊆ E` on `Fin 9`. -/
def cexAdj (S : Finset CexEdge) (x y : Fin 9) : Prop :=
  ∃ e ∈ S, (e.u = x ∧ e.v = y) ∨ (e.u = y ∧ e.v = x)

/-- Reachability (connectedness) in the subgraph `(Fin 9, S)`. -/
def cexReach (S : Finset CexEdge) (x y : Fin 9) : Prop :=
  Relation.ReflTransGen (cexAdj S) x y

private theorem cexAdj_symm {S : Finset CexEdge} {x y : Fin 9} (h : cexAdj S x y) :
    cexAdj S y x := by
  obtain ⟨e, he, hxy | hyx⟩ := h
  · exact ⟨e, he, Or.inr hxy⟩
  · exact ⟨e, he, Or.inl hyx⟩

private theorem cexReach_refl (S : Finset CexEdge) (x : Fin 9) : cexReach S x x :=
  Relation.ReflTransGen.refl

private theorem cexReach_symm {S : Finset CexEdge} {x y : Fin 9} (h : cexReach S x y) :
    cexReach S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (cexAdj_symm hstep) ih

private theorem cexReach_trans {S : Finset CexEdge} {x y z : Fin 9}
    (h1 : cexReach S x y) (h2 : cexReach S y z) : cexReach S x z :=
  Relation.ReflTransGen.trans h1 h2

private theorem cexReach_mono {S T : Finset CexEdge} (hST : S ⊆ T) {x y : Fin 9}
    (h : cexReach S x y) : cexReach T x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e, he, hxy⟩ := hstep
    exact Relation.ReflTransGen.tail ih ⟨e, hST he, hxy⟩

private theorem cexReach_preserve {S : Finset CexEdge} {P : Fin 9 → Prop}
    (hP : ∀ e ∈ S, P e.u ↔ P e.v) {x y : Fin 9} (h : cexReach S x y) : P x ↔ P y := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih =>
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
    · exact ih.trans (hP e he)
    · exact ih.trans (hP e he).symm

/-- Connected-component setoid of `(Fin 9, S)`. -/
def cexSetoid (S : Finset CexEdge) : Setoid (Fin 9) where
  r := cexReach S
  iseqv := ⟨cexReach_refl S, fun h ↦ cexReach_symm h, fun h1 h2 ↦ cexReach_trans h1 h2⟩

private noncomputable def cexQuotCard (S : Finset CexEdge) : ℕ :=
  @Fintype.card (Quotient (cexSetoid S)) (@Quotient.fintype _ _ (cexSetoid S) (Classical.decRel _))

/-- Graphic matroid rank `f(S) = |V| - #components(V, S)` of an edge subset `S ⊆ E`. -/
noncomputable def graphRank (S : Finset CexEdge) : ℕ :=
  9 - cexQuotCard S

private theorem cexReach_insert_iff (S : Finset CexEdge) (e : CexEdge) (x y : Fin 9) :
    cexReach (insert e S) x y ↔
      cexReach S x y ∨
        (cexReach S x e.u ∧ cexReach S e.v y) ∨
        (cexReach S x e.v ∧ cexReach S e.u y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (cexReach_refl S x)
    | @tail b c _ hbc ih =>
      obtain ⟨e', he', h1 | h2⟩ := hbc
      · rcases Finset.mem_insert.mp he' with rfl | heS
        · rcases h1 with ⟨rfl, rfl⟩
          rcases ih with hxb | ⟨hxu, _⟩ | ⟨hxv, _⟩
          · exact Or.inr (Or.inl ⟨hxb, cexReach_refl S _⟩)
          · exact Or.inr (Or.inl ⟨hxu, cexReach_refl S _⟩)
          · exact Or.inl hxv
        · have hSbc : cexReach S b c := Relation.ReflTransGen.single ⟨e', heS, Or.inl h1⟩
          rcases ih with hxb | ⟨hxu, hvb⟩ | ⟨hxv, hub⟩
          · exact Or.inl (cexReach_trans hxb hSbc)
          · exact Or.inr (Or.inl ⟨hxu, cexReach_trans hvb hSbc⟩)
          · exact Or.inr (Or.inr ⟨hxv, cexReach_trans hub hSbc⟩)
      · rcases Finset.mem_insert.mp he' with rfl | heS
        · rcases h2 with ⟨rfl, rfl⟩
          rcases ih with hxb | ⟨hxu, _⟩ | ⟨hxv, _⟩
          · exact Or.inr (Or.inr ⟨hxb, cexReach_refl S _⟩)
          · exact Or.inl hxu
          · exact Or.inr (Or.inr ⟨hxv, cexReach_refl S _⟩)
        · have hSbc : cexReach S b c := Relation.ReflTransGen.single ⟨e', heS, Or.inr h2⟩
          rcases ih with hxb | ⟨hxu, hvb⟩ | ⟨hxv, hub⟩
          · exact Or.inl (cexReach_trans hxb hSbc)
          · exact Or.inr (Or.inl ⟨hxu, cexReach_trans hvb hSbc⟩)
          · exact Or.inr (Or.inr ⟨hxv, cexReach_trans hub hSbc⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact cexReach_mono (Finset.subset_insert e S) h
    · exact cexReach_trans (cexReach_mono (Finset.subset_insert e S) h1)
        (cexReach_trans (Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e S,
          Or.inl ⟨rfl, rfl⟩⟩) (cexReach_mono (Finset.subset_insert e S) h2))
    · exact cexReach_trans (cexReach_mono (Finset.subset_insert e S) h1)
        (cexReach_trans (Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e S,
          Or.inr ⟨rfl, rfl⟩⟩) (cexReach_mono (Finset.subset_insert e S) h2))

private theorem cexQuotCard_le_nine (S : Finset CexEdge) : cexQuotCard S ≤ 9 := by
  let _ : Fintype (Quotient (cexSetoid S)) :=
    @Quotient.fintype _ _ (cexSetoid S) (Classical.decRel _)
  have h := Fintype.card_le_of_surjective (Quotient.mk (cexSetoid S)) Quotient.exists_rep
  simpa [cexQuotCard] using h

private theorem cexQuotCard_pos (S : Finset CexEdge) : 0 < cexQuotCard S := by
  let _ : Fintype (Quotient (cexSetoid S)) :=
    @Quotient.fintype _ _ (cexSetoid S) (Classical.decRel _)
  have : Nonempty (Quotient (cexSetoid S)) := ⟨Quotient.mk (cexSetoid S) 0⟩
  exact Fintype.card_pos

/-- Adding an edge whose endpoints are already connected does not change `graphRank`. -/
theorem graphRank_insert_of_cexReach {S : Finset CexEdge} {e : CexEdge}
    (hconn : cexReach S e.u e.v) : graphRank (insert e S) = graphRank S := by
  let q1 := Quotient (cexSetoid S)
  let q2 := Quotient (cexSetoid (insert e S))
  let _ : Fintype q1 := @Quotient.fintype _ _ (cexSetoid S) (Classical.decRel _)
  let _ : Fintype q2 := @Quotient.fintype _ _ (cexSetoid (insert e S)) (Classical.decRel _)
  let π : q1 → q2 := Quotient.lift (Quotient.mk (cexSetoid (insert e S)))
    (fun _ _ h ↦ Quotient.sound (cexReach_mono (Finset.subset_insert e S) h))
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk (cexSetoid S) x, rfl⟩
  have hπ_inj : Function.Injective π := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    have hxy : cexReach (insert e S) x y := Quotient.exact hab
    apply Quotient.sound
    rcases (cexReach_insert_iff S e x y).mp hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact cexReach_trans h1 (cexReach_trans hconn h2)
    · exact cexReach_trans h1 (cexReach_trans (cexReach_symm hconn) h2)
  have hcard : Fintype.card q2 = Fintype.card q1 :=
    (Fintype.card_of_bijective ⟨hπ_inj, hπ_surj⟩).symm
  simp only [graphRank, cexQuotCard]
  exact congrArg (9 - ·) hcard

/-- Adding an edge whose endpoints are disconnected increases `graphRank` by `1`. -/
theorem graphRank_insert_of_not_cexReach {S : Finset CexEdge} {e : CexEdge}
    (hconn : ¬ cexReach S e.u e.v) : graphRank (insert e S) = graphRank S + 1 := by
  classical
  let q1 := Quotient (cexSetoid S)
  let q2 := Quotient (cexSetoid (insert e S))
  let _ : Fintype q1 := @Quotient.fintype _ _ (cexSetoid S) (Classical.decRel _)
  let _ : Fintype q2 := @Quotient.fintype _ _ (cexSetoid (insert e S)) (Classical.decRel _)
  let π : q1 → q2 := Quotient.lift (Quotient.mk (cexSetoid (insert e S)))
    (fun _ _ h ↦ Quotient.sound (cexReach_mono (Finset.subset_insert e S) h))
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk (cexSetoid S) x, rfl⟩
  let cu : q1 := Quotient.mk (cexSetoid S) e.u
  let cv : q1 := Quotient.mk (cexSetoid S) e.v
  have hne : cu ≠ cv := fun heq ↦ hconn (Quotient.exact heq)
  have hπ_eq : π cu = π cv :=
    Quotient.sound (Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e S,
      Or.inl ⟨rfl, rfl⟩⟩)
  let U : Finset q1 := Finset.univ.erase cv
  have hbij : Set.InjOn π (U : Set q1) := by
    intro a ha b hb hab
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    have ha' : Quotient.mk (cexSetoid S) x ≠ cv := (Finset.mem_erase.mp ha).1
    have hb' : Quotient.mk (cexSetoid S) y ≠ cv := (Finset.mem_erase.mp hb).1
    have hxy : cexReach (insert e S) x y := Quotient.exact hab
    rcases (cexReach_insert_iff S e x y).mp hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Quotient.sound h
    · exact (hb' (Quotient.sound (cexReach_symm h2))).elim
    · exact (ha' (Quotient.sound h1)).elim
  have himg : U.image π = Finset.univ := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    obtain ⟨a, rfl⟩ := hπ_surj d
    by_cases ha : a = cv
    · subst ha
      exact ⟨cu, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hπ_eq⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, rfl⟩
  have hcard2 : Fintype.card q2 = Fintype.card q1 - 1 := by
    have h1 : (U.image π).card = U.card := Finset.card_image_of_injOn hbij
    rw [himg, Finset.card_univ] at h1
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ cv), Finset.card_univ]
  have hle : Fintype.card q1 ≤ 9 := cexQuotCard_le_nine S
  have hpos : 0 < Fintype.card q2 := cexQuotCard_pos (insert e S)
  simp only [graphRank, cexQuotCard]
  change 9 - Fintype.card q2 = 9 - Fintype.card q1 + 1
  omega

theorem graphRank_empty : graphRank ∅ = 0 := by
  let _ : Fintype (Quotient (cexSetoid ∅)) :=
    @Quotient.fintype _ _ (cexSetoid ∅) (Classical.decRel _)
  have hbij : Function.Bijective (Quotient.mk (cexSetoid ∅)) := by
    refine ⟨fun x y hxy ↦ ?_, Quotient.exists_rep⟩
    have hr : cexReach ∅ x y := Quotient.exact hxy
    cases hr with
    | refl => rfl
    | tail _ hstep =>
      obtain ⟨e, he, _⟩ := hstep
      exact (Finset.notMem_empty e he).elim
  have hcard : Fintype.card (Quotient (cexSetoid ∅)) = 9 := by
    rw [← Fintype.card_of_bijective hbij]; simp
  simp only [graphRank, cexQuotCard]
  change 9 - Fintype.card (Quotient (cexSetoid ∅)) = 0
  rw [hcard]

private theorem graphRank_mono : Monotone graphRank := by
  have hmr : ∀ S e, graphRank S ≤ graphRank (insert e S) := fun S e ↦ by
    by_cases hc : cexReach S e.u e.v
    · rw [graphRank_insert_of_cexReach hc]
    · rw [graphRank_insert_of_not_cexReach hc]; omega
  intro S T hST
  have h : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset hST).symm
  rw [h]
  induction (T \ S) using Finset.induction_on with
  | empty => simp
  | insert a U _ ih =>
    rw [Finset.union_insert]
    exact ih.trans (hmr _ a)

/-- The graphic matroid rank function on `(V, E)` is a real-valued polymatroid function. -/
theorem graphRank_isPolymatroidFn :
    IsPolymatroidFn (fun S : Finset CexEdge ↦ (graphRank S : ℝ)) := by
  rw [isPolymatroidFn_iff]
  refine ⟨by simp [graphRank_empty], fun S T hST ↦ Nat.cast_le.mpr (graphRank_mono hST), ?_⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST e _
  simp only [marginalReturn_def]
  by_cases hT : cexReach T e.u e.v <;> by_cases hS : cexReach S e.u e.v
  · rw [graphRank_insert_of_cexReach hT, graphRank_insert_of_cexReach hS]; linarith
  · rw [graphRank_insert_of_cexReach hT, graphRank_insert_of_not_cexReach hS]
    push_cast; linarith
  · exact (hT (cexReach_mono hST hS)).elim
  · rw [graphRank_insert_of_not_cexReach hT, graphRank_insert_of_not_cexReach hS]
    push_cast; linarith

private theorem isPolymatroidFn_min_const {E : Type*} [DecidableEq E] {g : Finset E → ℝ}
    (hg : IsPolymatroidFn g) {k : ℝ} (hk : 0 ≤ k) :
    IsPolymatroidFn (fun X ↦ min (g X) k) := by
  rw [isPolymatroidFn_iff]
  refine ⟨by simp [hg.map_empty, hk], fun S T hST ↦ min_le_min_right k (hg.monotone hST), ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro S T
  have hsub := (TauCeti.isSubmodular_def g).mp hg.submodular S T
  have h1 : g (S ∩ T) ≤ g S := hg.monotone Finset.inter_subset_left
  have h2 : g (S ∩ T) ≤ g T := hg.monotone Finset.inter_subset_right
  have h3 : g S ≤ g (S ∪ T) := hg.monotone Finset.subset_union_left
  have h4 : g T ≤ g (S ∪ T) := hg.monotone Finset.subset_union_right
  simp only [min_def]
  split_ifs <;> linarith

private theorem isPolymatroidFn_comp_biUnion {E F : Type*} [DecidableEq E] [DecidableEq F]
    {g : Finset F → ℝ} (hg : IsPolymatroidFn g) (φ : E → Finset F) :
    IsPolymatroidFn (fun X : Finset E ↦ g (X.biUnion φ)) := by
  rw [isPolymatroidFn_iff]
  refine ⟨by simp [hg.map_empty],
    fun S T hST ↦ hg.monotone (Finset.biUnion_subset_biUnion_of_subset_left φ hST), ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro S T
  have hunion : (S ∪ T).biUnion φ = S.biUnion φ ∪ T.biUnion φ := Finset.union_biUnion
  have hinter : (S ∩ T).biUnion φ ⊆ S.biUnion φ ∩ T.biUnion φ := by
    intro e he
    obtain ⟨x, hx, hex⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨x, (Finset.mem_inter.mp hx).1, hex⟩,
       Finset.mem_biUnion.mpr ⟨x, (Finset.mem_inter.mp hx).2, hex⟩⟩
  have h1 : g ((S ∩ T).biUnion φ) ≤ g (S.biUnion φ ∩ T.biUnion φ) := hg.monotone hinter
  have h2 := (TauCeti.isSubmodular_def g).mp hg.submodular (S.biUnion φ) (T.biUnion φ)
  rw [hunion]
  linarith

/-! ### 2. Alphabet, Edge Mapping, and Truncated Polymatroid `cexF'` -/

/-- The 12-letter alphabet `Σ = A ∪ B ∪ C ∪ Y` of Appendix B. -/
inductive CexLetter : Type
  | a1 | a2 | a3 | b1 | b2 | b3 | c1 | c2 | c3 | y1 | y2 | y3
  deriving DecidableEq

instance instFintypeCexLetter : Fintype CexLetter where
  elems := {.a1, .a2, .a3, .b1, .b2, .b3, .c1, .c2, .c3, .y1, .y2, .y3}
  complete x := by cases x <;> decide

/-- The subset `A = {a₁, a₂, a₃}`. -/
@[expose] def setA : Finset CexLetter := {.a1, .a2, .a3}
/-- The subset `B = {b₁, b₂, b₃}`. -/
@[expose] def setB : Finset CexLetter := {.b1, .b2, .b3}
/-- The subset `C = {c₁, c₂, c₃}`. -/
@[expose] def setC : Finset CexLetter := {.c1, .c2, .c3}
/-- The subset `Y = {y₁, y₂, y₃}`. -/
@[expose] def setY : Finset CexLetter := {.y1, .y2, .y3}

theorem setA_def : setA = {.a1, .a2, .a3} := by rfl
theorem setB_def : setB = {.b1, .b2, .b3} := by rfl
theorem setC_def : setC = {.c1, .c2, .c3} := by rfl
theorem setY_def : setY = {.y1, .y2, .y3} := by rfl

/-- The edge subset associated with each letter in `Σ`. -/
@[expose] def cexEdges : CexLetter → Finset CexEdge
  | .a1 => {.a1} | .a2 => {.a2} | .a3 => {.a3}
  | .b1 => {.b1} | .b2 => {.b2} | .b3 => {.b3}
  | .c1 => {.c1} | .c2 => {.c2} | .c3 => {.c3}
  | .y1 => {.p, .q, .r} | .y2 => {.p, .q, .r} | .y3 => {.p, .q, .r}

/-- The truncated graphic polymatroid `f'(X) = min(f(⋃_{x ∈ X} x), 6)`. -/
noncomputable def cexF' (X : Finset CexLetter) : ℝ :=
  ((min (graphRank (X.biUnion cexEdges)) 6 : ℕ) : ℝ)

theorem cexF'_def (X : Finset CexLetter) :
    cexF' X = ((min (graphRank (X.biUnion cexEdges)) 6 : ℕ) : ℝ) := by
  rfl

theorem cexF'_eq_min (X : Finset CexLetter) :
    cexF' X = min (graphRank (X.biUnion cexEdges) : ℝ) 6 := by
  simp only [cexF', Nat.cast_min, Nat.cast_ofNat]

theorem cexF'_isPolymatroidFn : IsPolymatroidFn cexF' := by
  have h1 := isPolymatroidFn_comp_biUnion graphRank_isPolymatroidFn cexEdges
  have h2 := isPolymatroidFn_min_const h1 (k := 6) (by norm_num)
  have heq : cexF' = fun X ↦ min (graphRank (X.biUnion cexEdges) : ℝ) 6 := by
    ext X; exact cexF'_eq_min X
  rwa [heq]

theorem cexF'_le_six (X : Finset CexLetter) : cexF' X ≤ 6 := by
  rw [cexF'_eq_min]; exact min_le_right _ _

/-! ### 3. Structural Lemmas on the 9-Cycle and Triangle -/

/-- The 9 edges forming the outer 9-cycle `A ∪ B ∪ C`. -/
@[expose] def cycleEdges : Finset CexEdge :=
  {.b3, .b2, .b1, .a3, .a2, .a1, .c3, .c2, .c1}

/-- The 3 edges along the `A`-path between vertices `1` and `2`. -/
@[expose] def pathEdgeA : Finset CexEdge := {.a1, .a2, .a3}

/-- The 3 edges along the `B`-path between vertices `0` and `1`. -/
@[expose] def pathEdgeB : Finset CexEdge := {.b1, .b2, .b3}

/-- The 3 edges along the `C`-path between vertices `2` and `0`. -/
@[expose] def pathEdgeC : Finset CexEdge := {.c1, .c2, .c3}

private def cycIdx : Fin 9 → Fin 9
  | 0 => 0 | 8 => 1 | 7 => 2 | 1 => 3 | 3 => 4 | 4 => 5 | 2 => 6 | 5 => 7 | 6 => 8

private def edgeCycPos : CexEdge → Fin 9
  | .b3 => 0 | .b2 => 1 | .b1 => 2
  | .a3 => 3 | .a2 => 4 | .a1 => 5
  | .c3 => 6 | .c2 => 7 | .c1 => 8
  | .p => 0 | .q => 0 | .r => 0

private theorem cycIdx_edge_endpoints (e : CexEdge) (he : e ∈ cycleEdges) :
    (cycIdx e.u = edgeCycPos e ∧ cycIdx e.v = edgeCycPos e + 1) ∨
    (cycIdx e.v = edgeCycPos e ∧ cycIdx e.u = edgeCycPos e + 1) := by
  revert he; cases e <;> decide

private theorem edgeCycPos_injOn {e₁ e₂ : CexEdge} (h1 : e₁ ∈ cycleEdges) (h2 : e₂ ∈ cycleEdges)
    (heq : edgeCycPos e₁ = edgeCycPos e₂) : e₁ = e₂ := by
  revert h1 h2 heq; cases e₁ <;> cases e₂ <;> decide

private theorem fin9_arc_step : ∀ k k₀ a : Fin 9, a ≠ k → a ≠ k₀ →
    ((a - (k₀ + 1)).val ≤ (k - (k₀ + 1)).val ↔
     (a + 1 - (k₀ + 1)).val ≤ (k - (k₀ + 1)).val) := by
  decide

private theorem fin9_arc_jump : ∀ k k₀ : Fin 9, k ≠ k₀ →
    ¬ ((k - (k₀ + 1)).val ≤ (k - (k₀ + 1)).val ↔
       (k + 1 - (k₀ + 1)).val ≤ (k - (k₀ + 1)).val) := by
  decide

private theorem not_cexReach_cycle_cut {S : Finset CexEdge} (hS : S ⊆ cycleEdges)
    {e₁ e₂ : CexEdge} (h1 : e₁ ∈ cycleEdges) (h2 : e₂ ∈ cycleEdges)
    (h1S : e₁ ∉ S) (h2S : e₂ ∉ S) (hne : e₁ ≠ e₂) :
    ¬ cexReach S e₁.u e₁.v := by
  let k₀ : Fin 9 := edgeCycPos e₂
  let k : Fin 9 := edgeCycPos e₁
  have hk : k ≠ k₀ := fun h ↦ hne (edgeCycPos_injOn h1 h2 h)
  let P : Fin 9 → Prop := fun v ↦ (cycIdx v - (k₀ + 1)).val ≤ (k - (k₀ + 1)).val
  have hP : ∀ e ∈ S, P e.u ↔ P e.v := by
    intro e he
    have heC : e ∈ cycleEdges := hS he
    have hne1 : edgeCycPos e ≠ k := fun h ↦ h1S (edgeCycPos_injOn heC h1 h ▸ he)
    have hne2 : edgeCycPos e ≠ k₀ := fun h ↦ h2S (edgeCycPos_injOn heC h2 h ▸ he)
    rcases cycIdx_edge_endpoints e heC with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · simp only [P, hu, hv]; exact fin9_arc_step k k₀ (edgeCycPos e) hne1 hne2
    · simp only [P, hu, hv]; exact (fin9_arc_step k k₀ (edgeCycPos e) hne1 hne2).symm
  intro hreach
  have hiff := cexReach_preserve hP hreach
  have hdiff := fin9_arc_jump k k₀ hk
  rcases cycIdx_edge_endpoints e₁ h1 with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · simp only [P, hu, hv] at hiff; exact hdiff hiff
  · simp only [P, hu, hv] at hiff; exact hdiff hiff.symm

/-- Any set of at most 8 edges from the 9-cycle `A ∪ B ∪ C` is acyclic (`graphRank S = S.card`). -/
theorem graphRank_eq_card_of_subset_cycleEdges {S : Finset CexEdge}
    (hS : S ⊆ cycleEdges) (hcard : S.card ≤ 8) : graphRank S = S.card := by
  induction S using Finset.induction_on with
  | empty => simpa using graphRank_empty
  | @insert e T he ih =>
    have hTsub : T ⊆ cycleEdges := (Finset.subset_insert e T).trans hS
    have heC : e ∈ cycleEdges := hS (Finset.mem_insert_self e T)
    have hTcard : T.card ≤ 7 := by rw [Finset.card_insert_of_notMem he] at hcard; omega
    have hss : insert e T ⊂ cycleEdges := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hS, fun hEq ↦ ?_⟩
      have h9 : cycleEdges.card = 9 := by decide
      rw [hEq, h9] at hcard; omega
    obtain ⟨e₂, he₂C, he₂not⟩ := Finset.exists_of_ssubset hss
    have he₂T : e₂ ∉ T := fun h ↦ he₂not (Finset.mem_insert_of_mem h)
    have hne : e ≠ e₂ := fun h ↦ he₂not (h ▸ Finset.mem_insert_self e T)
    have hnr := not_cexReach_cycle_cut hTsub heC he₂C he he₂T hne
    rw [graphRank_insert_of_not_cexReach hnr, ih hTsub (by omega), Finset.card_insert_of_notMem he]

theorem letter_edge_subset_cycleEdges {X : Finset CexLetter} (hY : Disjoint X setY) :
    X.biUnion cexEdges ⊆ cycleEdges := by
  intro e he
  obtain ⟨x, hx, hex⟩ := Finset.mem_biUnion.mp he
  have hxY : x ∉ setY := Finset.disjoint_left.mp hY hx
  revert hxY hex; cases x <;> cases e <;> decide

theorem card_biUnion_eq_card_of_disjoint_Y {X : Finset CexLetter} (hY : Disjoint X setY) :
    (X.biUnion cexEdges).card = X.card := by
  have h : ∀ x ∈ X, ∃ e : CexEdge, cexEdges x = {e} := fun x hx ↦ by
    have hxY : x ∉ setY := Finset.disjoint_left.mp hY hx
    revert hxY; cases x <;> decide
  have hinj : ∀ x₁ ∈ X, ∀ x₂ ∈ X, cexEdges x₁ = cexEdges x₂ → x₁ = x₂ :=
    fun x₁ h1 x₂ h2 heq ↦ by
      have h1Y : x₁ ∉ setY := Finset.disjoint_left.mp hY h1
      have h2Y : x₂ ∉ setY := Finset.disjoint_left.mp hY h2
      revert h1Y h2Y heq; cases x₁ <;> cases x₂ <;> decide
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hTY : Disjoint T setY := Finset.disjoint_of_subset_left (Finset.subset_insert x T) hY
    obtain ⟨e, he⟩ := h x (Finset.mem_insert_self x T)
    have henot : e ∉ T.biUnion cexEdges := by
      intro hm
      obtain ⟨z, hz, hez⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨ez, hez'⟩ := h z (Finset.mem_insert_of_mem hz)
      rw [hez', Finset.mem_singleton] at hez
      subst hez
      have hxz := hinj x (Finset.mem_insert_self x T) z (Finset.mem_insert_of_mem hz)
        (by rw [he, hez'])
      exact hx (hxz ▸ hz)
    rw [Finset.biUnion_insert, he, Finset.singleton_union, Finset.card_insert_of_notMem henot,
      Finset.card_insert_of_notMem hx, ih hTY
        (fun y hy ↦ h y (Finset.mem_insert_of_mem hy))
        (fun y₁ h1 y₂ h2 ↦
          hinj y₁ (Finset.mem_insert_of_mem h1) y₂ (Finset.mem_insert_of_mem h2))]

/-- If a letter set `X` is disjoint from `Y` and has cardinality `≤ 6`, then `cexF' X = X.card`. -/
theorem cexF'_eq_card_of_disjoint_Y {X : Finset CexLetter}
    (hY : Disjoint X setY) (hcard : X.card ≤ 6) : cexF' X = (X.card : ℝ) := by
  have hsub := letter_edge_subset_cycleEdges hY
  have hc := card_biUnion_eq_card_of_disjoint_Y hY
  rw [cexF', graphRank_eq_card_of_subset_cycleEdges hsub (by omega), hc, Nat.min_eq_left hcard]

/-- Degree-2 path lemma for `A`: connecting the endpoints of a missing `A`-edge requires the other
two `A`-edges. -/
theorem other_A_edges_mem_of_cexReach {S : Finset CexEdge} {a : CexLetter}
    (haA : a ∈ setA) (haS : ∀ e ∈ cexEdges a, e ∉ S)
    (hreach : ∀ e ∈ cexEdges a, cexReach S e.u e.v) :
    ∀ b ∈ setA, b ≠ a → ∀ e ∈ cexEdges b, e ∈ S := by
  intro b hbA hba e he
  by_contra heS
  have h34 : ∀ (P : Fin 9 → Prop),
      (∀ e' ∈ S, P e'.u ↔ P e'.v) → (∃ e₀ ∈ cexEdges a, P e₀.u ∧ ¬ P e₀.v) → False := by
    rintro P hP ⟨e₀, he₀, hu, hv⟩
    exact hv ((cexReach_preserve hP (hreach e₀ he₀)).mp hu)
  cases a <;> simp [setA] at haA
  · have ha1 : CexEdge.a1 ∉ S := haS .a1 (by decide)
    cases b <;> simp [setA] at hbA hba
    · simp only [cexEdges, Finset.mem_singleton] at he; subst he
      refine h34 (· = 4) (fun e' he' ↦ ?_) ⟨.a1, by decide, rfl, by decide⟩
      have h1 : e' ≠ .a1 := fun h ↦ ha1 (h ▸ he')
      have h2 : e' ≠ .a2 := fun h ↦ heS (h ▸ he')
      revert h1 h2; cases e' <;> decide
    · simp only [cexEdges, Finset.mem_singleton] at he; subst he
      refine h34 (fun v ↦ v = 3 ∨ v = 4) (fun e' he' ↦ ?_)
        ⟨.a1, by decide, Or.inr rfl, by decide⟩
      have h1 : e' ≠ .a1 := fun h ↦ ha1 (h ▸ he')
      have h3 : e' ≠ .a3 := fun h ↦ heS (h ▸ he')
      revert h1 h3; cases e' <;> decide
  · have ha2 : CexEdge.a2 ∉ S := haS .a2 (by decide)
    cases b <;> simp [setA] at hbA hba
    · simp only [cexEdges, Finset.mem_singleton] at he; subst he
      have hP : ∀ e' ∈ S, (e'.u = 4 ↔ e'.v = 4) := fun e' he' ↦ by
        have h1 : e' ≠ .a1 := fun h ↦ heS (h ▸ he')
        have h2 : e' ≠ .a2 := fun h ↦ ha2 (h ▸ he')
        revert h1 h2; cases e' <;> decide
      have hiff := cexReach_preserve (P := fun v ↦ v = 4) hP (hreach .a2 (by decide))
      exact absurd (hiff.mpr rfl) (by decide)
    · simp only [cexEdges, Finset.mem_singleton] at he; subst he
      refine h34 (· = 3) (fun e' he' ↦ ?_) ⟨.a2, by decide, rfl, by decide⟩
      have h2 : e' ≠ .a2 := fun h ↦ ha2 (h ▸ he')
      have h3 : e' ≠ .a3 := fun h ↦ heS (h ▸ he')
      revert h2 h3; cases e' <;> decide
  · have ha3 : CexEdge.a3 ∉ S := haS .a3 (by decide)
    cases b <;> simp [setA] at hbA hba
    · simp only [cexEdges, Finset.mem_singleton] at he; subst he
      have hP : ∀ e' ∈ S, ((e'.u = 3 ∨ e'.u = 4) ↔ (e'.v = 3 ∨ e'.v = 4)) := fun e' he' ↦ by
        have h1 : e' ≠ .a1 := fun h ↦ heS (h ▸ he')
        have h3 : e' ≠ .a3 := fun h ↦ ha3 (h ▸ he')
        revert h1 h3; cases e' <;> decide
      have hiff := cexReach_preserve (P := fun v ↦ v = 3 ∨ v = 4) hP (hreach .a3 (by decide))
      have h3 : ((3 : Fin 9) = 3 ∨ (3 : Fin 9) = 4) := Or.inl rfl
      have h1 := hiff.mpr h3
      revert h1; decide
    · simp only [cexEdges, Finset.mem_singleton] at he; subst he
      have hP : ∀ e' ∈ S, (e'.u = 3 ↔ e'.v = 3) := fun e' he' ↦ by
        have h2 : e' ≠ .a2 := fun h ↦ heS (h ▸ he')
        have h3 : e' ≠ .a3 := fun h ↦ ha3 (h ▸ he')
        revert h2 h3; cases e' <;> decide
      have hiff := cexReach_preserve (P := fun v ↦ v = 3) hP (hreach .a3 (by decide))
      exact absurd (hiff.mpr rfl) (by decide)

private theorem seg_cut_cycle {S : Finset CexEdge} (hS : S ⊆ cycleEdges)
    {e₁ e₂ : CexEdge} (h1 : e₁ ∈ cycleEdges) (h2 : e₂ ∈ cycleEdges)
    (h1S : e₁ ∉ S) (h2S : e₂ ∉ S) {u v : Fin 9}
    (hsep : ¬ (((cycIdx u - (edgeCycPos e₂ + 1)).val ≤
                  (edgeCycPos e₁ - (edgeCycPos e₂ + 1)).val) ↔
               ((cycIdx v - (edgeCycPos e₂ + 1)).val ≤
                  (edgeCycPos e₁ - (edgeCycPos e₂ + 1)).val))) :
    ¬ cexReach S u v := by
  let k₀ : Fin 9 := edgeCycPos e₂
  let k : Fin 9 := edgeCycPos e₁
  let P : Fin 9 → Prop := fun w ↦ (cycIdx w - (k₀ + 1)).val ≤ (k - (k₀ + 1)).val
  have hP : ∀ e ∈ S, P e.u ↔ P e.v := by
    intro e he
    have heC : e ∈ cycleEdges := hS he
    have hne1 : edgeCycPos e ≠ k := fun h ↦ h1S (edgeCycPos_injOn heC h1 h ▸ he)
    have hne2 : edgeCycPos e ≠ k₀ := fun h ↦ h2S (edgeCycPos_injOn heC h2 h ▸ he)
    rcases cycIdx_edge_endpoints e heC with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · simp only [P, hu, hv]; exact fin9_arc_step k k₀ (edgeCycPos e) hne1 hne2
    · simp only [P, hu, hv]; exact (fin9_arc_step k k₀ (edgeCycPos e) hne1 hne2).symm
  intro hreach
  exact hsep (cexReach_preserve hP hreach)

/-- Missing one edge from each of `A`, `B`, `C` disconnects all three triangle vertices `{0,1,2}`,
so adding `{p, q, r}` increases `graphRank` by at least `2`. -/
theorem graphRank_union_triangle_ge_add_two {S : Finset CexEdge} (hS : S ⊆ cycleEdges)
    {eA eB eC : CexEdge} (hA : eA ∈ pathEdgeA) (hB : eB ∈ pathEdgeB) (hC : eC ∈ pathEdgeC)
    (hAS : eA ∉ S) (hBS : eB ∉ S) (hCS : eC ∉ S) :
    graphRank S + 2 ≤ graphRank (S ∪ {.p, .q, .r}) := by
  have hAC : eA ∈ cycleEdges := by revert hA; cases eA <;> decide
  have hBC : eB ∈ cycleEdges := by revert hB; cases eB <;> decide
  have hCC : eC ∈ cycleEdges := by revert hC; cases eC <;> decide
  have hnr_p : ¬ cexReach S CexEdge.p.u CexEdge.p.v := by
    refine seg_cut_cycle hS hAC hBC hAS hBS ?_
    revert hA hB; cases eA <;> cases eB <;> decide
  have hnr_q : ¬ cexReach (insert .p S) CexEdge.q.u CexEdge.q.v := by
    let kB := edgeCycPos eB
    let kC := edgeCycPos eC
    let P : Fin 9 → Prop := fun w ↦ (cycIdx w - (kC + 1)).val ≤ (kB - (kC + 1)).val
    have hP_p : P CexEdge.p.u ↔ P CexEdge.p.v := by
      dsimp only [P, kB, kC]; revert hB hC; cases eB <;> cases eC <;> decide
    have hP_S : ∀ e ∈ S, P e.u ↔ P e.v := by
      intro e he
      have heC : e ∈ cycleEdges := hS he
      have hneB : edgeCycPos e ≠ kB := fun h ↦ hBS (edgeCycPos_injOn heC hBC h ▸ he)
      have hneC : edgeCycPos e ≠ kC := fun h ↦ hCS (edgeCycPos_injOn heC hCC h ▸ he)
      rcases cycIdx_edge_endpoints e heC with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · simp only [P, hu, hv]; exact fin9_arc_step kB kC (edgeCycPos e) hneB hneC
      · simp only [P, hu, hv]; exact (fin9_arc_step kB kC (edgeCycPos e) hneB hneC).symm
    have hP : ∀ e ∈ insert .p S, P e.u ↔ P e.v := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | heS
      · exact hP_p
      · exact hP_S e heS
    have hsep : ¬ (P CexEdge.q.u ↔ P CexEdge.q.v) := by
      dsimp only [P, kB, kC]; revert hB hC; cases eB <;> cases eC <;> decide
    intro hreach
    exact hsep (cexReach_preserve hP hreach)
  have hsub : insert .q (insert .p S) ⊆ S ∪ {.p, .q, .r} := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at he ⊢
    tauto
  calc graphRank S + 2
      = graphRank (insert .p S) + 1 := by rw [graphRank_insert_of_not_cexReach hnr_p]
    _ = graphRank (insert .q (insert .p S)) := by rw [graphRank_insert_of_not_cexReach hnr_q]
    _ ≤ graphRank (S ∪ {.p, .q, .r}) := graphRank_mono hsub

/-- Missing edges from at least two of `A`, `B`, `C` leaves `{0,1,2}` disconnected, so adding
`{p, q, r}` strictly increases `graphRank`. -/
theorem graphRank_union_triangle_ge_add_one {S : Finset CexEdge} (hS : S ⊆ cycleEdges)
    (hmiss : (∃ eA ∈ pathEdgeA, eA ∉ S) ∧ (∃ eB ∈ pathEdgeB, eB ∉ S) ∨
             (∃ eA ∈ pathEdgeA, eA ∉ S) ∧ (∃ eC ∈ pathEdgeC, eC ∉ S) ∨
             (∃ eB ∈ pathEdgeB, eB ∉ S) ∧ (∃ eC ∈ pathEdgeC, eC ∉ S)) :
    graphRank S + 1 ≤ graphRank (S ∪ {.p, .q, .r}) := by
  rcases hmiss with ⟨⟨eA, hA, hAS⟩, ⟨eB, hB, hBS⟩⟩ |
      ⟨⟨eA, hA, hAS⟩, ⟨eC, hC, hCS⟩⟩ | ⟨⟨eB, hB, hBS⟩, ⟨eC, hC, hCS⟩⟩
  · have hAC : eA ∈ cycleEdges := by revert hA; cases eA <;> decide
    have hBC : eB ∈ cycleEdges := by revert hB; cases eB <;> decide
    have hnr : ¬ cexReach S CexEdge.p.u CexEdge.p.v :=
      seg_cut_cycle hS hAC hBC hAS hBS (by revert hA hB; cases eA <;> cases eB <;> decide)
    have hsub : insert .p S ⊆ S ∪ {.p, .q, .r} := by intro e he; simp at he ⊢; tauto
    calc graphRank S + 1 = graphRank (insert .p S) :=
          (graphRank_insert_of_not_cexReach hnr).symm
      _ ≤ graphRank (S ∪ {.p, .q, .r}) := graphRank_mono hsub
  · have hAC : eA ∈ cycleEdges := by revert hA; cases eA <;> decide
    have hCC : eC ∈ cycleEdges := by revert hC; cases eC <;> decide
    have hnr : ¬ cexReach S CexEdge.p.u CexEdge.p.v :=
      seg_cut_cycle hS hAC hCC hAS hCS (by revert hA hC; cases eA <;> cases eC <;> decide)
    have hsub : insert .p S ⊆ S ∪ {.p, .q, .r} := by intro e he; simp at he ⊢; tauto
    calc graphRank S + 1 = graphRank (insert .p S) :=
          (graphRank_insert_of_not_cexReach hnr).symm
      _ ≤ graphRank (S ∪ {.p, .q, .r}) := graphRank_mono hsub
  · have hBC : eB ∈ cycleEdges := by revert hB; cases eB <;> decide
    have hCC : eC ∈ cycleEdges := by revert hC; cases eC <;> decide
    have hnr : ¬ cexReach S CexEdge.q.u CexEdge.q.v :=
      seg_cut_cycle hS hBC hCC hBS hCS (by revert hB hC; cases eB <;> cases eC <;> decide)
    have hsub : insert .q S ⊆ S ∪ {.p, .q, .r} := by intro e he; simp at he ⊢; tauto
    calc graphRank S + 1 = graphRank (insert .q S) :=
          (graphRank_insert_of_not_cexReach hnr).symm
      _ ≤ graphRank (S ∪ {.p, .q, .r}) := graphRank_mono hsub

theorem graphRank_pathB_union_triangle :
    graphRank (pathEdgeB ∪ {.p, .q, .r}) = 4 := by
  have heq : pathEdgeB ∪ {.p, .q, .r} = insert .r (insert .q (insert .p pathEdgeB)) := by decide
  rw [heq]
  have hB3 : graphRank pathEdgeB = 3 :=
    graphRank_eq_card_of_subset_cycleEdges (by decide) (by decide)
  have hnr_p : ¬ cexReach pathEdgeB CexEdge.p.u CexEdge.p.v := by
    refine seg_cut_cycle (by decide) (e₁ := .a1) (e₂ := .c1) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hq : cexReach (insert .p pathEdgeB) CexEdge.q.u CexEdge.q.v := by
    have h08 : cexAdj (insert .p pathEdgeB) 0 8 := ⟨.b3, by decide, Or.inr ⟨rfl, rfl⟩⟩
    have h87 : cexAdj (insert .p pathEdgeB) 8 7 := ⟨.b2, by decide, Or.inr ⟨rfl, rfl⟩⟩
    have h71 : cexAdj (insert .p pathEdgeB) 7 1 := ⟨.b1, by decide, Or.inr ⟨rfl, rfl⟩⟩
    exact Relation.ReflTransGen.head h08 (Relation.ReflTransGen.head h87
      (Relation.ReflTransGen.single h71))
  have hr : cexReach (insert .q (insert .p pathEdgeB)) CexEdge.r.u CexEdge.r.v := by
    have h21 : cexAdj (insert .q (insert .p pathEdgeB)) 2 1 := ⟨.p, by decide, Or.inr ⟨rfl, rfl⟩⟩
    have h10 : cexAdj (insert .q (insert .p pathEdgeB)) 1 0 := ⟨.q, by decide, Or.inr ⟨rfl, rfl⟩⟩
    exact Relation.ReflTransGen.head h21 (Relation.ReflTransGen.single h10)
  rw [graphRank_insert_of_cexReach hr, graphRank_insert_of_cexReach hq,
    graphRank_insert_of_not_cexReach hnr_p, hB3]

theorem graphRank_pathC_union_triangle :
    graphRank (pathEdgeC ∪ {.p, .q, .r}) = 4 := by
  have heq : pathEdgeC ∪ {.p, .q, .r} = insert .q (insert .r (insert .p pathEdgeC)) := by decide
  rw [heq]
  have hC3 : graphRank pathEdgeC = 3 :=
    graphRank_eq_card_of_subset_cycleEdges (by decide) (by decide)
  have hnr_p : ¬ cexReach pathEdgeC CexEdge.p.u CexEdge.p.v := by
    refine seg_cut_cycle (by decide) (e₁ := .a1) (e₂ := .b1) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hr : cexReach (insert .p pathEdgeC) CexEdge.r.u CexEdge.r.v := by
    have h25 : cexAdj (insert .p pathEdgeC) 2 5 := ⟨.c3, by decide, Or.inl ⟨rfl, rfl⟩⟩
    have h56 : cexAdj (insert .p pathEdgeC) 5 6 := ⟨.c2, by decide, Or.inl ⟨rfl, rfl⟩⟩
    have h60 : cexAdj (insert .p pathEdgeC) 6 0 := ⟨.c1, by decide, Or.inl ⟨rfl, rfl⟩⟩
    exact Relation.ReflTransGen.head h25 (Relation.ReflTransGen.head h56
      (Relation.ReflTransGen.single h60))
  have hq : cexReach (insert .r (insert .p pathEdgeC)) CexEdge.q.u CexEdge.q.v := by
    have h02 : cexAdj (insert .r (insert .p pathEdgeC)) 0 2 := ⟨.r, by decide, Or.inr ⟨rfl, rfl⟩⟩
    have h21 : cexAdj (insert .r (insert .p pathEdgeC)) 2 1 := ⟨.p, by decide, Or.inr ⟨rfl, rfl⟩⟩
    exact Relation.ReflTransGen.head h02 (Relation.ReflTransGen.single h21)
  rw [graphRank_insert_of_cexReach hq, graphRank_insert_of_cexReach hr,
    graphRank_insert_of_not_cexReach hnr_p, hC3]

/-! ### 4. Integral Polymatroid Greedoids -/

/-- Every `ℕ`-valued polymatroid function represents a language greedoid. -/
theorem integral_polymatroid_greedoid {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsPolymatroidFn f) (hint : ∀ X, ∃ n : ℕ, f X = (n : ℝ)) :
    ∃ G : LanguageGreedoid α, IsPolymatroidRep G f := by
  let W : Set (List α) :=
    {w | w.Nodup ∧ ∀ i : Fin w.length, f ((w.take (i.1 + 1)).toFinset) = (i.1 + 1 : ℝ)}
  have hval : ∀ w ∈ W, f w.toFinset = (w.length : ℝ) := by
    intro w hw
    cases hlen : w.length with
    | zero =>
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero hlen
      subst hw0; simpa using hf.map_empty
    | succ k =>
      have hk := hw.2 ⟨k, by omega⟩
      have htake : w.take (k + 1) = w := List.take_of_length_le (by omega)
      simpa [htake, hlen] using hk
  refine ⟨{
    words := W
    nodup := fun _ hw ↦ hw.1
    nonempty := ⟨[], List.nodup_nil, fun i ↦ (Nat.not_lt_zero _ i.2).elim⟩
    prefix_closed := fun u v huv ↦ by
      refine ⟨(List.nodup_append.mp huv.1).1, fun ⟨i, hi⟩ ↦ ?_⟩
      have htake : (u ++ v).take (i + 1) = u.take (i + 1) :=
        List.take_append_of_le_length (by omega)
      simpa [htake] using huv.2 ⟨i, by simp; omega⟩
    exchange := fun u v hu hv hlt ↦ by
      let T : ℕ → Finset α := fun k ↦ v.toFinset ∪ (u.take k).toFinset
      have hT0 : f (T 0) = (v.length : ℝ) := by simp [T, hval v hv]
      have hTend : (v.length : ℝ) < f (T u.length) := by
        have hle : f u.toFinset ≤ f (T u.length) := by
          apply hf.monotone
          simp [T]
        have hltR : (v.length : ℝ) < (u.length : ℝ) := by exact_mod_cast hlt
        linarith [hval u hu]
      have hex : ∃ k < u.length,
          f (T k) = (v.length : ℝ) ∧ (v.length : ℝ) < f (T (k + 1)) := by
        by_contra hall
        push Not at hall
        have hle : ∀ k ≤ u.length, f (T k) = (v.length : ℝ) := by
          intro k
          induction k with
          | zero => intro _; exact hT0
          | succ k ih =>
            intro hk
            have hk' := ih (by omega)
            have h1 : f (T k) ≤ f (T (k + 1)) := hf.monotone (by
              apply Finset.union_subset_union_right
              intro x hx
              rw [List.mem_toFinset] at hx ⊢
              exact List.IsPrefix.subset (List.take_prefix_take_left (l := u) (by omega)) hx)
            have h2 := hall k (by omega) hk'
            linarith
        linarith [hle u.length le_rfl]
      obtain ⟨k, hk, hfk, hfk1⟩ := hex
      let x : α := u[k]
      have hx_mem : x ∈ u := List.getElem_mem hk
      have htake_succ : u.take (k + 1) = u.take k ++ [x] :=
        List.take_succ_eq_append_getElem hk
      have hT_succ : T (k + 1) = insert x (T k) := by
        ext z; simp [T, htake_succ, or_comm]
      have hmr_ge : 1 ≤ marginalReturn f x (T k) := by
        obtain ⟨n1, hn1⟩ := hint (T k)
        obtain ⟨n2, hn2⟩ := hint (T (k + 1))
        rw [marginalReturn_def, ← hT_succ, hn1, hn2]
        have hlt_n : n1 < n2 := by
          have : (n1 : ℝ) < (n2 : ℝ) := by linarith
          exact_mod_cast this
        have : (n1 : ℝ) + 1 ≤ (n2 : ℝ) := by exact_mod_cast hlt_n
        linarith
      have hmr_le : marginalReturn f x (T k) ≤ 1 := by
        have hsub : (u.take k).toFinset ⊆ T k := Finset.subset_union_right
        have hsubm := hf.marginalReturn_le_of_subset hsub x
        have hu_k : f ((u.take k).toFinset) = (k : ℝ) := by
          cases k with
          | zero => simpa using hf.map_empty
          | succ m => simpa using hu.2 ⟨m, by omega⟩
        have hu_k1 : f (insert x (u.take k).toFinset) = (k : ℝ) + 1 := by
          have hsupp : (u.take (k + 1)).toFinset = insert x (u.take k).toFinset := by
            ext z; simp [htake_succ, or_comm]
          simpa [hsupp] using hu.2 ⟨k, hk⟩
        simp only [marginalReturn_def, hu_k, hu_k1] at hsubm ⊢
        linarith
      have hmr_eq : marginalReturn f x (T k) = 1 := by linarith
      have hmr_v_ge : 1 ≤ marginalReturn f x v.toFinset := by
        have hsubm := hf.marginalReturn_le_of_subset (S := v.toFinset) (T := T k)
          Finset.subset_union_left x
        linarith
      have hmr_v_le : marginalReturn f x v.toFinset ≤ 1 := by
        have hmono := hf.monotone (Finset.insert_subset_insert x
          (Finset.subset_union_left (s₁ := v.toFinset) (s₂ := (u.take k).toFinset)))
        rw [marginalReturn_def] at hmr_eq ⊢
        rw [hval v hv]
        linarith
      have hmr_v : marginalReturn f x v.toFinset = 1 := by linarith
      have hx_not_v : x ∉ v := by
        intro hxv
        have hins : insert x v.toFinset = v.toFinset :=
          Finset.insert_eq_of_mem (List.mem_toFinset.mpr hxv)
        rw [marginalReturn_def, hins, sub_self] at hmr_v
        linarith
      refine ⟨x, hx_mem, List.nodup_append.mpr ⟨hv.1, List.nodup_singleton x,
        fun a ha b hb ↦ by
          simp only [List.mem_singleton] at hb; subst hb
          exact fun heq ↦ hx_not_v (heq ▸ ha)⟩, ?_⟩
      intro ⟨i, hi⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt_i : i < v.length
      · have htake : (v ++ [x]).take (i + 1) = v.take (i + 1) :=
          List.take_append_of_le_length (by omega)
        simpa [htake] using hv.2 ⟨i, hlt_i⟩
      · have hi_eq : i = v.length := by omega
        subst hi_eq
        have htake : (v ++ [x]).take (v.length + 1) = v ++ [x] :=
          List.take_of_length_le (by simp)
        have hsupp : (v ++ [x]).toFinset = insert x v.toFinset := by ext z; simp
        rw [htake, hsupp]
        rw [marginalReturn_def, hval v hv] at hmr_v
        linarith
  }, (isPolymatroidRep_def _ _).mpr ⟨hf, fun _ ↦ Iff.rfl⟩⟩

end Papers.arxiv_2411_15363
