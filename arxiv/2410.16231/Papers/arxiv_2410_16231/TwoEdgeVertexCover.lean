module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Radvand, Alireza Talebpour, Homa
   Khosravian, "A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
   Placement for Intercity Trips", arXiv:2410.16231 (v3), https://arxiv.org/abs/2410.16231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.VertexCover

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Two-Edge-Restricted Vertex Cover and Padding Reduction

Defines the structural predicate `HasTwoDistinctEdges` requiring at least two distinct edges in a
finite simple graph, formalizes the restricted decision language `twoEdgeVertexCoverLanguage` on
`SimpleGraph.FinGraph × ℕ`, constructs the polynomial-time padding reduction `padTwoDisjointEdges`
adjoining two disjoint isolated edges `{n, n + 1}` and `{n + 2, n + 3}` while increasing the
budget by `2`, and proves that `twoEdgeVertexCoverLanguage` is $\mathrm{NP}$-complete under
`Computability.encodeIndependentSet`, under standard Lean axioms.

## Main declarations

- **Two-edge graph predicate & language**: `HasTwoDistinctEdges`, `hasTwoDistinctEdges_def`,
  `hasTwoDistinctEdges_iff`, `hasTwoDistinctEdges_iff_two_le_card_edgeFinset`,
  `twoEdgeVertexCoverLanguage`, `twoEdgeVertexCoverLanguage_def`,
  `mem_twoEdgeVertexCoverLanguage_iff`.
- **Disjoint-edge padding reduction**: `padTwoDisjointEdges`, `padTwoDisjointEdges_numVertices`,
  `padTwoDisjointEdges_budget`, `padTwoDisjointEdges_adj_iff`,
  `padTwoDisjointEdges_has_two_edges`, `padTwoDisjointEdges_mem_vertexCoverLanguage_iff`,
  `padTwoDisjointEdges_mem_twoEdgeVertexCoverLanguage_iff`,
  `computableInPolyTime_padTwoDisjointEdges`.
- **Complexity classification & witnesses**:
  `polyTimeManyOneReducible_vertexCover_twoEdgeVertexCover`, `twoEdgeVertexCoverLanguage_inNP`,
  `twoEdgeVertexCoverLanguage_isNPHard`, `twoEdgeVertexCoverLanguage_isNPComplete`,
  `exists_mem_and_not_mem_twoEdgeVertexCoverLanguage`.

## Source correspondence

- Supports the sharp $|E| \ge 2$ boundary analysis of Section 4 (`Complexity Analysis`, Theorem 1,
  `main.tex` lines 148–189) in `Papers/arxiv_2410_16231/Complexity.lean`.
-/

public section

namespace Papers.arxiv_2410_16231

open Computability

/-! ### Section 1: Polynomial-Time Combinator Helpers and Encoding Lemmas -/

section PolyComb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end PolyComb

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-! ### Section 2: Two-Edge Graph Predicate and Language -/

/-- Structural predicate asserting that a finite simple graph `G : SimpleGraph.FinGraph` contains
at least two distinct edges. -/
def HasTwoDistinctEdges (G : SimpleGraph.FinGraph) : Prop :=
  ∃ e₁ e₂ : Sym2 (Fin G.1), e₁ ≠ e₂ ∧ e₁ ∈ G.2.edgeSet ∧ e₂ ∈ G.2.edgeSet

/-- Definitional unfolding of `HasTwoDistinctEdges`. -/
lemma hasTwoDistinctEdges_def :
    HasTwoDistinctEdges =
      fun G : SimpleGraph.FinGraph ↦
        ∃ e₁ e₂ : Sym2 (Fin G.1), e₁ ≠ e₂ ∧ e₁ ∈ G.2.edgeSet ∧ e₂ ∈ G.2.edgeSet := by
  rfl

/-- Characterization of `HasTwoDistinctEdges`. -/
@[simp]
lemma hasTwoDistinctEdges_iff {G : SimpleGraph.FinGraph} :
    HasTwoDistinctEdges G ↔
      ∃ e₁ e₂ : Sym2 (Fin G.1), e₁ ≠ e₂ ∧ e₁ ∈ G.2.edgeSet ∧ e₂ ∈ G.2.edgeSet :=
  Iff.rfl

/-- Equivalence between `HasTwoDistinctEdges G` and `2 ≤ G.2.edgeFinset.card`. -/
theorem hasTwoDistinctEdges_iff_two_le_card_edgeFinset (G : SimpleGraph.FinGraph)
    [DecidableRel G.2.Adj] :
    HasTwoDistinctEdges G ↔ 2 ≤ G.2.edgeFinset.card := by
  rw [hasTwoDistinctEdges_iff]
  constructor
  · rintro ⟨e₁, e₂, hne, he₁, he₂⟩
    have h1 : 1 < G.2.edgeFinset.card :=
      Finset.one_lt_card.mpr
        ⟨e₁, SimpleGraph.mem_edgeFinset.mpr he₁,
         e₂, SimpleGraph.mem_edgeFinset.mpr he₂, hne⟩
    omega
  · intro hcard
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < G.2.edgeFinset.card)
    exact ⟨e₁, e₂, hne, SimpleGraph.mem_edgeFinset.mp he₁, SimpleGraph.mem_edgeFinset.mp he₂⟩

/-- Vertex Cover decision language restricted to finite simple graphs possessing at least two
distinct edges. -/
def twoEdgeVertexCoverLanguage : Set (SimpleGraph.FinGraph × ℕ) :=
  {I | I ∈ vertexCoverLanguage ∧ HasTwoDistinctEdges I.1}

/-- Definitional unfolding of `twoEdgeVertexCoverLanguage`. -/
lemma twoEdgeVertexCoverLanguage_def :
    twoEdgeVertexCoverLanguage =
      {I : SimpleGraph.FinGraph × ℕ | I ∈ vertexCoverLanguage ∧ HasTwoDistinctEdges I.1} := by
  rfl

/-- Membership characterization for `twoEdgeVertexCoverLanguage`. -/
@[simp]
lemma mem_twoEdgeVertexCoverLanguage_iff {I : SimpleGraph.FinGraph × ℕ} :
    I ∈ twoEdgeVertexCoverLanguage ↔ I ∈ vertexCoverLanguage ∧ HasTwoDistinctEdges I.1 :=
  Iff.rfl

/-! ### Section 3: Disjoint-Edge Padding Reduction -/

/-- Padding transformation adjoining four new vertices `n, n + 1, n + 2, n + 3` and two disjoint
isolated edges `{n, n + 1}` and `{n + 2, n + 3}` to `I.1`, while incrementing the budget by `2`.
-/
noncomputable def padTwoDisjointEdges (I : SimpleGraph.FinGraph × ℕ) :
    SimpleGraph.FinGraph × ℕ :=
  let n := I.1.1
  let G := I.1.2
  let adj (u v : Fin (n + 4)) : Prop :=
    (∃ (hu : u.1 < n) (hv : v.1 < n), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
    (u.1 = n ∧ v.1 = n + 1) ∨ (u.1 = n + 1 ∧ v.1 = n) ∨
    (u.1 = n + 2 ∧ v.1 = n + 3) ∨ (u.1 = n + 3 ∧ v.1 = n + 2)
  (⟨n + 4, {
    Adj := adj
    symm := ⟨fun _ _ h ↦ by
      rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨hv, hu, hadj.symm⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hv, hu⟩))
      · exact Or.inr (Or.inl ⟨hv, hu⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, hu⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hu⟩)))⟩
    loopless := ⟨fun _ h ↦ by
      rcases h with ⟨hu, _, hadj⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact G.loopless.irrefl _ hadj
      · omega
      · omega
      · omega
      · omega⟩ }⟩, I.2 + 2)

/-- The vertex count of `padTwoDisjointEdges I` equals `I.1.1 + 4`. -/
@[simp]
theorem padTwoDisjointEdges_numVertices (I : SimpleGraph.FinGraph × ℕ) :
    (padTwoDisjointEdges I).1.1 = I.1.1 + 4 := by
  rfl

/-- The budget of `padTwoDisjointEdges I` equals `I.2 + 2`. -/
@[simp]
theorem padTwoDisjointEdges_budget (I : SimpleGraph.FinGraph × ℕ) :
    (padTwoDisjointEdges I).2 = I.2 + 2 := by
  rfl

/-- Adjacency characterization for `(padTwoDisjointEdges I).1.2`. -/
theorem padTwoDisjointEdges_adj_iff (I : SimpleGraph.FinGraph × ℕ)
    (u v : Fin (padTwoDisjointEdges I).1.1) :
    (padTwoDisjointEdges I).1.2.Adj u v ↔
      (∃ (hu : u.1 < I.1.1) (hv : v.1 < I.1.1), I.1.2.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
      (u.1 = I.1.1 ∧ v.1 = I.1.1 + 1) ∨ (u.1 = I.1.1 + 1 ∧ v.1 = I.1.1) ∨
      (u.1 = I.1.1 + 2 ∧ v.1 = I.1.1 + 3) ∨ (u.1 = I.1.1 + 3 ∧ v.1 = I.1.1 + 2) := by
  rfl

/-- Every padded instance `(padTwoDisjointEdges I).1` contains at least two distinct edges. -/
theorem padTwoDisjointEdges_has_two_edges (I : SimpleGraph.FinGraph × ℕ) :
    HasTwoDistinctEdges (padTwoDisjointEdges I).1 := by
  let n := I.1.1
  let v0 : Fin (n + 4) := ⟨n, by omega⟩
  let v1 : Fin (n + 4) := ⟨n + 1, by omega⟩
  let v2 : Fin (n + 4) := ⟨n + 2, by omega⟩
  let v3 : Fin (n + 4) := ⟨n + 3, by omega⟩
  refine ⟨s(v0, v1), s(v2, v3), ?_, ?_, ?_⟩
  · intro heq
    have hv0_mem : v0 ∈ s(v2, v3) := heq ▸ Sym2.mem_mk_left v0 v1
    rw [Sym2.mem_iff] at hv0_mem
    rcases hv0_mem with h | h <;>
      exact absurd (congrArg Fin.val h) (by dsimp [v0, v2, v3]; omega)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- Exact Vertex Cover equivalence under `padTwoDisjointEdges`. -/
theorem padTwoDisjointEdges_mem_vertexCoverLanguage_iff (I : SimpleGraph.FinGraph × ℕ) :
    padTwoDisjointEdges I ∈ vertexCoverLanguage ↔ I ∈ vertexCoverLanguage := by
  rcases I with ⟨⟨n, G⟩, C⟩
  rw [mem_vertexCoverLanguage_iff, mem_vertexCoverLanguage_iff]
  dsimp only [padTwoDisjointEdges]
  let emb : Fin n ↪ Fin (n + 4) :=
    ⟨fun v ↦ ⟨v.1, by omega⟩, fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  constructor
  · rintro ⟨S', hvc', hcard'⟩
    let S : Finset (Fin n) := Finset.univ.filter fun v ↦ emb v ∈ S'
    have hvc : G.IsVertexCover (S : Set (Fin n)) := by
      intro u v hadj
      have hadj' : ((padTwoDisjointEdges (⟨n, G⟩, C)).1.2).Adj (emb u) (emb v) :=
        Or.inl ⟨u.2, v.2, hadj⟩
      rcases hvc' hadj' with hu' | hv'
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩))
    have hpad1 : (⟨n, by omega⟩ : Fin (n + 4)) ∈ S' ∨
        (⟨n + 1, by omega⟩ : Fin (n + 4)) ∈ S' :=
      hvc' (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hpad2 : (⟨n + 2, by omega⟩ : Fin (n + 4)) ∈ S' ∨
        (⟨n + 3, by omega⟩ : Fin (n + 4)) ∈ S' :=
      hvc' (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    let a : Fin (n + 4) :=
      if (⟨n, by omega⟩ : Fin (n + 4)) ∈ S' then ⟨n, by omega⟩ else ⟨n + 1, by omega⟩
    let b : Fin (n + 4) :=
      if (⟨n + 2, by omega⟩ : Fin (n + 4)) ∈ S' then ⟨n + 2, by omega⟩ else ⟨n + 3, by omega⟩
    have ha_mem : a ∈ S' := by
      dsimp [a]; split_ifs with h <;> [exact h; exact hpad1.resolve_left h]
    have hb_mem : b ∈ S' := by
      dsimp [b]; split_ifs with h <;> [exact h; exact hpad2.resolve_left h]
    have ha_lt : n ≤ a.1 ∧ a.1 ≤ n + 1 := by
      dsimp [a]; split_ifs <;> simp
    have hb_lt : n + 2 ≤ b.1 ∧ b.1 ≤ n + 3 := by
      dsimp [b]; split_ifs <;> simp
    have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
    have ha_not : a ∉ S.map emb := by
      intro h; rcases Finset.mem_map.mp h with ⟨v, _, hv⟩
      have hval : v.1 = a.1 := congrArg Fin.val hv
      have hvlt := v.2
      omega
    have hb_not : b ∉ S.map emb := by
      intro h; rcases Finset.mem_map.mp h with ⟨v, _, hv⟩
      have hval : v.1 = b.1 := congrArg Fin.val hv
      have hvlt := v.2
      omega
    have hsub : insert a (insert b (S.map emb)) ⊆ S' := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha_mem
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hb_mem
        · rcases Finset.mem_map.mp hx with ⟨v, hv, rfl⟩
          exact (Finset.mem_filter.mp hv).2
    have hcard_ins : (insert a (insert b (S.map emb))).card = S.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, ha_not]),
        Finset.card_insert_of_notMem hb_not, Finset.card_map]
    have hle := (Finset.card_le_card hsub).trans hcard'
    rw [hcard_ins] at hle
    exact ⟨S, hvc, by omega⟩
  · rintro ⟨S, hvc, hcard⟩
    let v0 : Fin (n + 4) := ⟨n, by omega⟩
    let v2 : Fin (n + 4) := ⟨n + 2, by omega⟩
    let S' : Finset (Fin (n + 4)) := insert v0 (insert v2 (S.map emb))
    refine ⟨S', ?_, ?_⟩
    · intro x y hxy
      rcases hxy with ⟨hx, hy, hadj⟩ | ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hx, _⟩ | ⟨_, hy⟩
      · rcases hvc hadj with hxm | hym
        · left
          refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
          exact Finset.mem_map.mpr ⟨⟨x.1, hx⟩, Finset.mem_coe.mp hxm, Fin.ext rfl⟩
        · right
          refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
          exact Finset.mem_map.mpr ⟨⟨y.1, hy⟩, Finset.mem_coe.mp hym, Fin.ext rfl⟩
      · left
        rw [show x = v0 from Fin.ext hx]
        exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      · right
        rw [show y = v0 from Fin.ext hy]
        exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      · left
        rw [show x = v2 from Fin.ext hx]
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · right
        rw [show y = v2 from Fin.ext hy]
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · have hle1 : S'.card ≤ (insert v2 (S.map emb)).card + 1 := Finset.card_insert_le _ _
      have hle2 : (insert v2 (S.map emb)).card ≤ (S.map emb).card + 1 := Finset.card_insert_le _ _
      rw [Finset.card_map] at hle2
      omega

/-- Exact two-edge Vertex Cover equivalence under `padTwoDisjointEdges`. -/
theorem padTwoDisjointEdges_mem_twoEdgeVertexCoverLanguage_iff
    (I : SimpleGraph.FinGraph × ℕ) :
    padTwoDisjointEdges I ∈ twoEdgeVertexCoverLanguage ↔ I ∈ vertexCoverLanguage := by
  rw [mem_twoEdgeVertexCoverLanguage_iff, padTwoDisjointEdges_mem_vertexCoverLanguage_iff]
  exact and_iff_left (padTwoDisjointEdges_has_two_edges I)

/-- `padTwoDisjointEdges` is computable in polynomial time under `encodeIndependentSet`. -/
theorem computableInPolyTime_padTwoDisjointEdges :
    ComputableInPolyTime encodeIndependentSet encodeIndependentSet padTwoDisjointEdges := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn : ComputableInPolyTime encodeIndependentSet unaryUnit (fun I ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hm : ComputableInPolyTime encodeIndependentSet unaryUnit (fun I ↦ I.1.1 + 4) :=
    padd hn (pconst 4)
  have hm1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ p.1.1.1 + 4) :=
    pfst.comp hm
  have hI2 : ComputableInPolyTime enc2 encodeIndependentSet
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1) := hI2.comp hn
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    (hI2.comp computableInPolyTime_graph_independentSet).comp hbits0
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hadjBool :=
    (((plt hu2 hn2).and (plt hv2 hn2)).and
      (pgetD hbits2 (padd (pmul hu2 hn2) hv2))).or
    ((((peq hu2 hn2).and (peq hv2 (padd hn2 (pconst 1)))).or
      ((peq hu2 (padd hn2 (pconst 1))).and (peq hv2 hn2))).or
     (((peq hu2 (padd hn2 (pconst 2))).and (peq hv2 (padd hn2 (pconst 3)))).or
      ((peq hu2 (padd hn2 (pconst 3))).and (peq hv2 (padd hn2 (pconst 2))))))
  have hGraph : ComputableInPolyTime encodeIndependentSet SimpleGraph.encodeFinGraph
      (fun I ↦ (padTwoDisjointEdges I).1) := by
    refine (hm.build_flatMap_bool (hm1.build_bool_list hadjBool)).of_encode_eq fun I ↦ ?_
    rw [SimpleGraph.encodeFinGraph_def]
    dsimp only [padTwoDisjointEdges]
    refine flatMap_finRange_eq_range (I.1.1 + 4) _ _ fun u ↦ ?_
    refine map_finRange_eq_range (I.1.1 + 4) _ _ fun v ↦ ?_
    classical
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (⟨hu, hv, hadj⟩ | h12 | h21 | h34 | h43)
      · left
        refine ⟨⟨hu, hv⟩, ?_⟩
        have hent := encodeFinGraph_getD_entry I.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩
        change (SimpleGraph.encodeFinGraph I.1).getD _ false = _ at hent
        rw [hent]
        let _ := Classical.decRel I.1.2.Adj
        exact decide_eq_true hadj
      · exact Or.inr (Or.inl (Or.inl h12))
      · exact Or.inr (Or.inl (Or.inr h21))
      · exact Or.inr (Or.inr (Or.inl h34))
      · exact Or.inr (Or.inr (Or.inr h43))
    · rintro (⟨⟨hu, hv⟩, hbit⟩ | hrest)
      · left
        have hent := encodeFinGraph_getD_entry I.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩
        change (SimpleGraph.encodeFinGraph I.1).getD _ false = _ at hent
        rw [hent] at hbit
        let _ := Classical.decRel I.1.2.Adj
        exact ⟨hu, hv, of_decide_eq_true hbit⟩
      · rcases hrest with (h12 | h21) | (h34 | h43)
        · exact Or.inr (Or.inl h12)
        · exact Or.inr (Or.inr (Or.inl h21))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h34)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h43)))
  have hBudget : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I ↦ (padTwoDisjointEdges I).2) :=
    (padd computableInPolyTime_target_independentSet (pconst 2)).of_eq fun _ ↦ rfl
  have hId : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      encodeIndependentSet id :=
    (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode
      fun p ↦ encodeIndependentSet_def p
  exact ((hGraph.prodMk hBudget).comp hId).of_eq fun _ ↦ rfl

/-! ### Section 4: NP-Completeness of `twoEdgeVertexCoverLanguage` -/

private lemma hasTwoDistinctEdges_iff_ordered (G : SimpleGraph.FinGraph) :
    HasTwoDistinctEdges G ↔
      ∃ u₁ v₁ u₂ v₂ : Fin G.1,
        u₁.1 < v₁.1 ∧ u₂.1 < v₂.1 ∧ G.2.Adj u₁ v₁ ∧ G.2.Adj u₂ v₂ ∧
        (u₁.1 ≠ u₂.1 ∨ v₁.1 ≠ v₂.1) := by
  have hord : ∀ e : Sym2 (Fin G.1), e ∈ G.2.edgeSet →
      ∃ u v : Fin G.1, u.1 < v.1 ∧ G.2.Adj u v ∧ e = s(u, v) := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      have hne : x.1 ≠ y.1 := fun h ↦ G.2.ne_of_adj he (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x, y, hlt, he, rfl⟩
      · exact ⟨y, x, hgt, he.symm, Sym2.eq_swap⟩
  rw [hasTwoDistinctEdges_iff]
  constructor
  · rintro ⟨e₁, e₂, hne, he₁, he₂⟩
    obtain ⟨u₁, v₁, h1, ha1, rfl⟩ := hord e₁ he₁
    obtain ⟨u₂, v₂, h2, ha2, rfl⟩ := hord e₂ he₂
    refine ⟨u₁, v₁, u₂, v₂, h1, h2, ha1, ha2, ?_⟩
    by_contra hboth
    push Not at hboth
    exact hne (by rw [Fin.ext hboth.1, Fin.ext hboth.2])
  · rintro ⟨u₁, v₁, u₂, v₂, h1, h2, ha1, ha2, hne⟩
    refine ⟨s(u₁, v₁), s(u₂, v₂), ?_, ha1, ha2⟩
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rcases hne with hne1 | hne2
      · exact hne1 (congrArg Fin.val hu)
      · exact hne2 (congrArg Fin.val hv)
    · have hA : u₁.1 = v₂.1 := congrArg Fin.val hu
      have hB : v₁.1 = u₂.1 := congrArg Fin.val hv
      omega

/-- Polynomial-time many-one reduction from `vertexCoverLanguage` to
`twoEdgeVertexCoverLanguage`. -/
theorem polyTimeManyOneReducible_vertexCover_twoEdgeVertexCover :
    PolyTimeManyOneReducible encodeIndependentSet encodeIndependentSet
      vertexCoverLanguage twoEdgeVertexCoverLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨padTwoDisjointEdges, computableInPolyTime_padTwoDisjointEdges,
      fun I ↦ (padTwoDisjointEdges_mem_twoEdgeVertexCoverLanguage_iff I).symm⟩

/-- `twoEdgeVertexCoverLanguage` belongs to `InNP encodeIndependentSet`. -/
theorem twoEdgeVertexCoverLanguage_inNP :
    InNP encodeIndependentSet twoEdgeVertexCoverLanguage := by
  let enc0 := encodeIndependentSet
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let enc4 := encodeProdList enc3 unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun I ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1.1) := pfst.comp hn0
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun p ↦ p.1.1.1.1) := pfst.comp hn1
  have hn3 : ComputableInPolyTime enc3 unaryUnit (fun p ↦ p.1.1.1.1.1) := pfst.comp hn2
  have hI4 : ComputableInPolyTime enc4 encodeIndependentSet
      (fun q : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hn4 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.1.1.1.1) := hI4.comp hn0
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits4 : ComputableInPolyTime enc4 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1.1) :=
    (hI4.comp computableInPolyTime_graph_independentSet).comp hbits0
  have hu₁ : ComputableInPolyTime enc4 unaryUnit
      (fun q : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hv₁ : ComputableInPolyTime enc4 unaryUnit
      (fun q : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hu₂ : ComputableInPolyTime enc4 unaryUnit
      (fun q : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hv₂ : ComputableInPolyTime enc4 unaryUnit
      (fun q : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hcond :=
    (((plt hu₁ hv₁).and (plt hu₂ hv₂)).and
      ((pgetD hbits4 (padd (pmul hu₁ hn4) hv₁)).and
       (pgetD hbits4 (padd (pmul hu₂ hn4) hv₂)))).and
    ((peq hu₁ hu₂).not.or (peq hv₁ hv₂).not)
  have hdec : ComputableInPolyTime enc0 encodeBool _ :=
    hn0.exists_lt (hn1.exists_lt (hn2.exists_lt (hn3.exists_lt hcond)))
  have hInP_two : InP encodeIndependentSet
      {I : SimpleGraph.FinGraph × ℕ | HasTwoDistinctEdges I.1} := by
    have hP := InP.of_bool_computableInPolyTime _ hdec
    convert hP using 1
    ext I
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hasTwoDistinctEdges_iff_ordered]
    classical
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨u₁, v₁, u₂, v₂, h1, h2, ha1, ha2, hne⟩
      refine ⟨u₁.1, u₁.2, v₁.1, v₁.2, u₂.1, u₂.2, v₂.1, v₂.2, ⟨⟨h1, h2⟩, ?_, ?_⟩, hne⟩
      · have hent := encodeFinGraph_getD_entry I.1 u₁ v₁
        change (SimpleGraph.encodeFinGraph I.1).getD _ false = _ at hent
        rw [hent]; let _ := Classical.decRel I.1.2.Adj; exact decide_eq_true ha1
      · have hent := encodeFinGraph_getD_entry I.1 u₂ v₂
        change (SimpleGraph.encodeFinGraph I.1).getD _ false = _ at hent
        rw [hent]; let _ := Classical.decRel I.1.2.Adj; exact decide_eq_true ha2
    · rintro ⟨u₁, hu₁, v₁, hv₁, u₂, hu₂, v₂, hv₂, ⟨⟨h1, h2⟩, hb1, hb2⟩, hne⟩
      refine ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩, ⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩, h1, h2, ?_, ?_, hne⟩
      · have hent := encodeFinGraph_getD_entry I.1 ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩
        change (SimpleGraph.encodeFinGraph I.1).getD _ false = _ at hent
        rw [hent] at hb1; let _ := Classical.decRel I.1.2.Adj; exact of_decide_eq_true hb1
      · have hent := encodeFinGraph_getD_entry I.1 ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩
        change (SimpleGraph.encodeFinGraph I.1).getD _ false = _ at hent
        rw [hent] at hb2; let _ := Classical.decRel I.1.2.Adj; exact of_decide_eq_true hb2
  have hinter : twoEdgeVertexCoverLanguage =
      vertexCoverLanguage ∩ {I : SimpleGraph.FinGraph × ℕ | HasTwoDistinctEdges I.1} := by
    ext I
    simp [mem_twoEdgeVertexCoverLanguage_iff]
  rw [hinter]
  exact vertexCoverLanguage_inNP.inter_inP hInP_two

/-- `twoEdgeVertexCoverLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeIndependentSet`. -/
theorem twoEdgeVertexCoverLanguage_isNPHard :
    IsNPHard encodeIndependentSet twoEdgeVertexCoverLanguage :=
  vertexCoverLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_vertexCover_twoEdgeVertexCover

/-- `twoEdgeVertexCoverLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeIndependentSet`. -/
theorem twoEdgeVertexCoverLanguage_isNPComplete :
    IsNPComplete encodeIndependentSet twoEdgeVertexCoverLanguage :=
  vertexCoverLanguage_isNPComplete.of_manyOneReducible twoEdgeVertexCoverLanguage_inNP
    polyTimeManyOneReducible_vertexCover_twoEdgeVertexCover

/-- Non-vacuity: `twoEdgeVertexCoverLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_twoEdgeVertexCoverLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph × ℕ,
      I₁ ∈ twoEdgeVertexCoverLanguage ∧ I₂ ∉ twoEdgeVertexCoverLanguage :=
  ⟨padTwoDisjointEdges yesWitnessVertexCover,
    padTwoDisjointEdges noWitnessVertexCover,
    (padTwoDisjointEdges_mem_twoEdgeVertexCoverLanguage_iff yesWitnessVertexCover).mpr
      (yesWitnessVertexCover_def ▸ yesWitnessVertexCover_mem),
    fun h ↦ noWitnessVertexCover_not_mem
      (noWitnessVertexCover_def ▸
        (padTwoDisjointEdges_mem_twoEdgeVertexCoverLanguage_iff noWitnessVertexCover).mp h)⟩

end Papers.arxiv_2410_16231
