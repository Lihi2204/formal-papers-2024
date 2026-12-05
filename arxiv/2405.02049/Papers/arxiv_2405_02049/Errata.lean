/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Hylasová, Tomáš Kaiser, "Hypertree
   shrinking avoiding low degree vertices", arXiv:2405.02049v2,
   https://arxiv.org/abs/2405.02049v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02049.Tools

/-!
# Formal Source Discrepancy Counterexamples

Compiling formal disproofs showing that each edge-case omission repaired in
`Papers.«arxiv-2405.02049».Tools` and `Papers.«arxiv-2405.02049».Shrinking` renders the raw,
unrepaired statements of `hypertrees.tex` false in Lean.

## Main declarations

- `Hypergraph.erratum_hypertreeMatroid_no_spanning_hypertree`: on both the edgeless hypergraph
  `trivialOn Set.univ : Hypergraph (Fin 2)` and the nonempty-edge simple hypergraph
  `({0, 1, 2}, {{0, 1}}) : Hypergraph (Fin 3)` (neither admitting a spanning hypertree),
  `H.hypertreeMatroid hV` has a base that does not form a spanning hypertree, and no matroid on
  `E(H)` has bases equal to the spanning hypertrees of `H`, refuting the unqualified background
  claim at `hypertrees.tex:104–109` without `∃ H₀, H₀.IsSpanningHypertree H`.
- `Hypergraph.erratum_hylasovaKaiser_order_one`: the `1`-vertex sparse hypertree `trivialOn {0}`
  has rank `0 ≤ 3`, yet its unique shrinking tree has `T.degree 0 = 0 < 1`, refuting
  `\label{t:moje}` (`\label{eq:main}`) without `2 ≤ H.order`.
- `Hypergraph.erratum_hall_orientation_empty_edge`: the `1`-vertex hypergraph `({0}, {∅})` has no
  size-`1` loops and satisfies Hall's bound for `f = 0`, yet admits no orientation, refuting
  `\label{L_orientace}` without `H.HasNonemptyEdges`.
- `Hypergraph.erratum_degree_div_orientation_empty_edge`: the same hypergraph `({0}, {∅})` has
  rank `0 ≤ 3` and no size-`1` loops, yet admits no orientation, refuting `\label{pomocna_veta}`
  without `H.HasNonemptyEdges`.
- `Graph.erratum_suzuki_empty_graph`: the empty graph `(⊥ : Graph α β)` satisfies both `ℕ` and `ℤ`
  forms of the `0 ≤ r ≤ n - 2` component-count deletion condition, yet has no rainbow spanning tree,
  refuting `\label{HST}` (`\label{eq:rainbow}`) without `V(G).Nonempty`.

## Source correspondence

- See `README.md#formalization-notes` for full 4-point documentation corresponding to
  `hypertrees.tex` lines `104–109` (hypertree matroid bases), lines `146–154` (`\label{t:moje}`),
  lines `211–225` (`\label{L_orientace}`), lines `292–299` (`\label{pomocna_veta}`), and
  lines `270–281` (`\label{HST}`).
-/

public section

namespace Papers.arxiv_2405_02049

namespace Hypergraph

open _root_.Hypergraph

private def emptyEdgeFinOne : Hypergraph (Fin 1) where
  vertexSet := {0}
  edgeSet := {∅}
  subset_vertexSet_of_mem_edgeSet' e he := by
    rw [Set.mem_singleton_iff.mp he]
    exact Set.empty_subset _

private lemma emptyEdgeFinOne_finite : V(emptyEdgeFinOne).Finite := Set.toFinite _

private lemma emptyEdgeFinOne_no_singleton_loops :
    ∀ e ∈ E(emptyEdgeFinOne), e.ncard ≠ 1 := by
  intro e he
  rw [show E(emptyEdgeFinOne) = {∅} from rfl, Set.mem_singleton_iff] at he
  subst he
  simp

private lemma emptyEdgeFinOne_isBounded_three : emptyEdgeFinOne.IsBounded 3 := by
  intro e he
  rw [show E(emptyEdgeFinOne) = {∅} from rfl, Set.mem_singleton_iff] at he
  subst he
  exact ⟨Set.finite_empty, by simp⟩

private lemma emptyEdgeFinOne_isEmpty_orientation : IsEmpty emptyEdgeFinOne.Orientation :=
  isEmpty_orientation_of_empty_mem (Set.mem_singleton ∅)

/-- **Erratum 1 counterexample (`\label{t:moje}` / `\label{eq:main}`, `hypertrees.tex:146–154`)**:
without `2 ≤ H.order`, the `1`-vertex edgeless sparse hypertree `trivialOn {0}` on `Fin 1` satisfies
`H.IsBounded 3` and `H.maxRank ≤ 3`, yet every tree `T : Graph (Fin 1) (Sym2 (Fin 1))` to which
`H` shrinks has `T.degree 0 = 0 < 1 = max 1 ⌊H.degree 0 / 3⌋`. -/
theorem erratum_hylasovaKaiser_order_one :
    let H : Hypergraph (Fin 1) := trivialOn {0}
    H.IsSparseHypertree ∧ H.IsBounded 3 ∧ H.maxRank ≤ 3 ∧ H.order = 1 ∧
      ¬ ∃ T : _root_.Graph (Fin 1) (Sym2 (Fin 1)), T.IsTree ∧ H.ShrinksTo T ∧
        ∀ v ∈ V(H),
          max (1 : ℤ) (Int.floor ((H.degree v : ℝ) / (3 : ℝ))) ≤ (T.degree v : ℤ) := by
  intro H
  have hH : H.IsSparseHypertree := by
    refine ⟨fun X hXV hXne ↦ ?_, by simp [H]⟩
    have hX0 : X = {0} := Set.Subset.antisymm hXV (Set.singleton_subset_iff.mpr (by
      obtain ⟨x, hx⟩ := hXne
      simpa [Subsingleton.elim x 0] using hx))
    have hsz : (H.induce X).size = 0 := by
      have : E(H.induce X) = ∅ := by ext e; simp [H]
      rw [size_def, this, Set.ncard_empty]
    rw [hsz, hX0, Set.ncard_singleton]
  have hb3 : H.IsBounded 3 := trivialOn_isBounded {0} 3
  have hmax3 : H.maxRank ≤ 3 :=
    (H.maxRank_le_iff_forall_ncard_le hH.finite_vertexSet).mpr fun _ he ↦ hb3.ncard_le he
  have hord1 : H.order = 1 := by simp [H]
  refine ⟨hH, hb3, hmax3, hord1, ?_⟩
  rintro ⟨T, hT, -, hbd⟩
  have h0_mem : (0 : Fin 1) ∈ V(H) := by simp [H]
  have h1z : (1 : ℤ) ≤ (T.degree 0 : ℤ) := (le_max_left _ _).trans (hbd 0 h0_mem)
  have _ : T.Loopless := hT.loopless
  have hinc0 : T.incidenceSet 0 = ∅ := by
    ext e
    simp only [_root_.Graph.mem_incidenceSet, Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, hy⟩
    have hy0 : y = 0 := Subsingleton.elim y 0
    subst hy0
    exact T.not_isLoopAt e 0 hy
  have hTdeg : T.degree 0 = 0 := by
    rw [_root_.Graph.degree_eq_incidenceCount, _root_.Graph.incidenceCount_def, hinc0,
      Set.ncard_empty]
  rw [hTdeg] at h1z
  omega

/-- **Erratum 2a counterexample (`\label{L_orientace}`, `hypertrees.tex:211–225`)**: without
`H.HasNonemptyEdges`, `H = ({0}, {∅})` has finite vertex set, no size-`1` loops, and no repeated
hyperedges, and satisfies Hall's condition `∑ᶠ v ∈ F, f v ≤ H.incEdgeCount F` for the
nonnegative function `f = 0`, yet admits no orientation. -/
theorem erratum_hall_orientation_empty_edge :
    let H : Hypergraph (Fin 1) :=
      { vertexSet := {0}
        edgeSet := {∅}
        subset_vertexSet_of_mem_edgeSet' := fun _ he ↦
          (Set.mem_singleton_iff.mp he).symm ▸ Set.empty_subset _ }
    let f : Fin 1 → ℤ := fun _ ↦ 0
    V(H).Finite ∧ (∀ e ∈ E(H), e.ncard ≠ 1) ∧ (∀ v ∈ V(H), 0 ≤ f v) ∧
      (∀ F ⊆ V(H), (∑ᶠ v ∈ F, f v) ≤ (H.incEdgeCount F : ℤ)) ∧
      ¬ ∃ o : H.Orientation, ∀ v ∈ V(H), f v ≤ (o.indegree v : ℤ) := by
  intro H f
  have hH : H = emptyEdgeFinOne := rfl
  rw [hH]
  refine ⟨emptyEdgeFinOne_finite, emptyEdgeFinOne_no_singleton_loops, fun _ _ ↦ le_rfl,
    fun F _ ↦ ?_, fun ⟨o, _⟩ ↦ emptyEdgeFinOne_isEmpty_orientation.false o⟩
  simp [f]

/-- **Erratum 2b counterexample (`\label{pomocna_veta}`, `hypertrees.tex:292–299`)**: without
`H.HasNonemptyEdges`, `H = ({0}, {∅})` has finite vertex set, no size-`1` loops, `H.IsBounded 3`,
and `H.maxRank ≤ 3`, yet admits no orientation satisfying the in-degree bound. -/
theorem erratum_degree_div_orientation_empty_edge :
    let H : Hypergraph (Fin 1) :=
      { vertexSet := {0}
        edgeSet := {∅}
        subset_vertexSet_of_mem_edgeSet' := fun _ he ↦
          (Set.mem_singleton_iff.mp he).symm ▸ Set.empty_subset _ }
    V(H).Finite ∧ (∀ e ∈ E(H), e.ncard ≠ 1) ∧ H.IsBounded 3 ∧ H.maxRank ≤ 3 ∧
      ¬ ∃ o : H.Orientation, ∀ v ∈ V(H),
        Int.floor ((H.degree v : ℝ) / (3 : ℝ)) ≤ (o.indegree v : ℤ) := by
  intro H
  have hH : H = emptyEdgeFinOne := rfl
  rw [hH]
  have hmax3 : emptyEdgeFinOne.maxRank ≤ 3 :=
    (emptyEdgeFinOne.maxRank_le_iff_forall_ncard_le emptyEdgeFinOne_finite).mpr
      fun _ he ↦ emptyEdgeFinOne_isBounded_three.ncard_le he
  exact ⟨emptyEdgeFinOne_finite, emptyEdgeFinOne_no_singleton_loops,
    emptyEdgeFinOne_isBounded_three, hmax3,
    fun ⟨o, _⟩ ↦ emptyEdgeFinOne_isEmpty_orientation.false o⟩

/-- **Erratum 4 counterexample (`hypertrees.tex:104–109`)**: without
`∃ H₀ : Hypergraph V, H₀.IsSpanningHypertree H`, neither
`H₁ = trivialOn Set.univ : Hypergraph (Fin 2)` nor the nonempty-edge simple hypergraph
`H₂ = ({0, 1, 2}, {{0, 1}}) : Hypergraph (Fin 3)` admits any spanning hypertree, yet
`H₁.hypertreeMatroid` has base `∅` and `H₂.hypertreeMatroid` has base `{{0, 1}}`, and no matroid
on `E(H₁)` or `E(H₂)` has bases equal to the spanning hypertrees. -/
theorem erratum_hypertreeMatroid_no_spanning_hypertree :
    let H₁ : Hypergraph (Fin 2) := trivialOn Set.univ
    let e01 : Set (Fin 3) := {0, 1}
    let H₂ : Hypergraph (Fin 3) :=
      { vertexSet := Set.univ
        edgeSet := {e01}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    have hV₁ : V(H₁).Finite := Set.finite_univ
    have hV₂ : V(H₂).Finite := Set.finite_univ
    (hypertreeMatroid H₁ hV₁).IsBase ∅ ∧
      ¬ (H₁.spanningSub ∅).IsSpanningHypertree H₁ ∧
      (¬ ∃ M : Matroid (Set (Fin 2)), M.E = E(H₁) ∧ ∀ B : Set (Set (Fin 2)),
        M.IsBase B ↔ B ⊆ E(H₁) ∧ (H₁.spanningSub B).IsSpanningHypertree H₁) ∧
      (∀ e ∈ E(H₂), e.ncard ≠ 1) ∧ H₂.HasNonemptyEdges ∧ E(H₂).Nonempty ∧
      (hypertreeMatroid H₂ hV₂).IsBase {e01} ∧
      ¬ (H₂.spanningSub {e01}).IsSpanningHypertree H₂ ∧
      (¬ ∃ M : Matroid (Set (Fin 3)), M.E = E(H₂) ∧ ∀ B : Set (Set (Fin 3)),
        M.IsBase B ↔ B ⊆ E(H₂) ∧ (H₂.spanningSub B).IsSpanningHypertree H₂) := by
  classical
  intro H₁ e01 H₂ hV₁ hV₂
  have hB₁ : (hypertreeMatroid H₁ hV₁).IsBase ∅ := by
    rw [Matroid.isBase_iff_maximal_indep, maximal_iff]
    refine ⟨(hypertreeMatroid H₁ hV₁).empty_indep, fun J hJ _ ↦ ?_⟩
    have hJE := ((hypertreeMatroid_indep_iff hV₁).mp hJ).1
    exact (Set.subset_empty_iff.mp hJE).symm
  have hnot_sp₁ : ∀ B : Set (Set (Fin 2)), ¬ (H₁.spanningSub B).IsSpanningHypertree H₁ := by
    intro B hsp
    have hsz := hsp.2.2.size_add_one_eq_order
    have hE0 : E(H₁.spanningSub B) = ∅ := by simp [H₁]
    have hV2 : V(H₁.spanningSub B) = Set.univ := by simp [H₁]
    rw [size_def, hE0, Set.ncard_empty, order_def, hV2, Set.ncard_univ, Nat.card_fin] at hsz
    omega
  have hnoM₁ : ¬ ∃ M : Matroid (Set (Fin 2)), M.E = E(H₁) ∧ ∀ B : Set (Set (Fin 2)),
      M.IsBase B ↔ B ⊆ E(H₁) ∧ (H₁.spanningSub B).IsSpanningHypertree H₁ := by
    rintro ⟨M, -, hM⟩
    obtain ⟨B, hB⟩ := M.exists_isBase
    exact hnot_sp₁ B ((hM B).mp hB).2
  have hloop₂ : ∀ e ∈ E(H₂), e.ncard ≠ 1 := by
    intro e he
    rw [show E(H₂) = {e01} from rfl, Set.mem_singleton_iff] at he
    subst he
    rw [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
    omega
  have hne₂ : H₂.HasNonemptyEdges := fun e he ↦ by
    rw [show E(H₂) = {e01} from rfl, Set.mem_singleton_iff] at he
    subst he
    exact ⟨0, by simp [e01]⟩
  have hB₂ : (hypertreeMatroid H₂ hV₂).IsBase {e01} := by
    rw [Matroid.isBase_iff_maximal_indep, maximal_iff]
    refine ⟨?_, fun J hJ hsub ↦ ?_⟩
    · rw [hypertreeMatroid_indep_iff]
      refine ⟨fun _ h ↦ h, fun e he ↦ hne₂ e he, fun X hXV hXne ↦ ?_⟩
      have hX_pos : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr hXne
      by_cases he01_sub : e01 ⊆ X
      · have hX_ge2 : 2 ≤ X.ncard := by
          rw [← Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
          exact Set.ncard_le_ncard he01_sub (Set.toFinite X)
        have hsubE : E((H₂.spanningSub {e01}).induce X) ⊆ {e01} := by
          intro e he
          exact (mem_induce_edgeSet_iff.mp he).1.1
        have hle : ((H₂.spanningSub {e01}).induce X).size ≤ 1 := by
          rw [size_def, ← Set.ncard_singleton e01]
          exact Set.ncard_le_ncard hsubE (Set.finite_singleton e01)
        omega
      · have hE0 : E((H₂.spanningSub {e01}).induce X) = ∅ := by
          ext e
          simp only [mem_induce_edgeSet_iff, spanningSub_edgeSet, Set.mem_inter_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨he, -⟩ hsubX
          rw [Set.mem_singleton_iff.mp he] at hsubX
          exact he01_sub hsubX
        rw [size_def, hE0, Set.ncard_empty]
        omega
    · have hJE := ((hypertreeMatroid_indep_iff hV₂).mp hJ).1
      exact Set.Subset.antisymm hsub hJE
  have hnot_sp₂ : ∀ B : Set (Set (Fin 3)), ¬ (H₂.spanningSub B).IsSpanningHypertree H₂ := by
    intro B hsp
    have hsz := hsp.2.2.size_add_one_eq_order
    have hE_le : E(H₂.spanningSub B) ⊆ {e01} := by
      intro e he
      exact (spanningSub_edgeSet H₂ B ▸ he).2
    have hsz_le : (H₂.spanningSub B).size ≤ 1 := by
      rw [size_def, ← Set.ncard_singleton e01]
      exact Set.ncard_le_ncard hE_le (Set.finite_singleton e01)
    have hV3 : V(H₂.spanningSub B) = Set.univ := by simp [H₂]
    rw [order_def, hV3, Set.ncard_univ, Nat.card_fin] at hsz
    omega
  have hnoM₂ : ¬ ∃ M : Matroid (Set (Fin 3)), M.E = E(H₂) ∧ ∀ B : Set (Set (Fin 3)),
      M.IsBase B ↔ B ⊆ E(H₂) ∧ (H₂.spanningSub B).IsSpanningHypertree H₂ := by
    rintro ⟨M, -, hM⟩
    obtain ⟨B, hB⟩ := M.exists_isBase
    exact hnot_sp₂ B ((hM B).mp hB).2
  exact ⟨hB₁, hnot_sp₁ ∅, hnoM₁, hloop₂, hne₂, ⟨e01, rfl⟩, hB₂, hnot_sp₂ {e01}, hnoM₂⟩

end Hypergraph

namespace Graph

open _root_.Graph

/-- **Erratum 3 counterexample (`\label{HST}` / `\label{eq:rainbow}`, `hypertrees.tex:270–281`)**:
without `V(G).Nonempty`, the empty graph `⊥ : Graph α β` (order `n = 0`) satisfies both the
natural-number `r ≤ n - 2` and integer `(r : ℤ) ≤ (n : ℤ) - 2` versions of Suzuki's deletion
condition for every color subset, yet admits no rainbow spanning tree. -/
theorem erratum_suzuki_empty_graph {α β ι : Type*} (c : β → ι) :
    let G : Graph α β := ⊥
    V(G).ncard = 0 ∧
      (∀ r : ℕ, r ≤ V(G).ncard - 2 → ∀ K : Finset ι, K.card = r →
        (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ r + 1) ∧
      (∀ r : ℕ, (r : ℤ) ≤ (V(G).ncard : ℤ) - 2 → ∀ K : Finset ι, K.card = r →
        (G.deleteEdges (c ⁻¹' (K : Set ι))).componentCount ≤ r + 1) ∧
      ¬ ∃ T : Graph α β, T.IsRainbowSpanningTree G c := by
  intro G
  obtain ⟨_, _, hnoT⟩ := Graph.not_exists_isRainbowSpanningTree_bot (α := α) c
  refine ⟨by simp [G], fun r _ K _ ↦ ?_, fun r hr ↦ ?_, hnoT⟩
  · have hdel : G.deleteEdges (c ⁻¹' (K : Set ι)) = ⊥ :=
      Graph.ext (by simp [G]) fun _ _ _ ↦ by simp [G]
    rw [hdel, Graph.componentCount_bot]
    exact Nat.zero_le _
  · have hn0 : V(G).ncard = 0 := by simp [G]
    rw [hn0] at hr
    omega

end Graph

end Papers.arxiv_2405_02049
