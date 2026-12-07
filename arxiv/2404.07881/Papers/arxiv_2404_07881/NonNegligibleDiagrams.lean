module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.CombinatorialProperties
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Characterization of Non-Negligible Fourier Diagrams

Formalizes Lemma `lem:connected-nonnegligible` (`results-statement.tex:160-187`) and
Lemma `lem:scalar-nonnegligible` (`app-scalars.tex:94-123`) of Jones and Pesenti,
*"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`).
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Generic BFS Encoding on a Connected Component -/

section ComponentBFS

section BasicGraph
variable {V : Type*}

/-- The simple graph of non-loop edges present in `E`. -/
@[expose] def simpleGraphOfEdges (E : Multiset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem simpleGraphOfEdges_adj_eq (E : Multiset (Sym2 V)) (u v : V) :
    (simpleGraphOfEdges E).Adj u v = (u ≠ v ∧ s(u, v) ∈ E) := rfl

/-- The simple graph of multiplicity-1 non-loop edges in `E`. -/
@[expose] def multOneGraphOfEdges [DecidableEq V] (E : Multiset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ E.count s(u, v) = 1
  symm := ⟨fun _ _ ⟨hne, hcnt⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem multOneGraphOfEdges_le [DecidableEq V] (E : Multiset (Sym2 V)) :
    multOneGraphOfEdges E ≤ simpleGraphOfEdges E := by
  intro u v ⟨hne, hcnt⟩
  exact ⟨hne, Multiset.count_pos.mp (by omega)⟩

/-- Shortest-walk distance in a simple graph between reachable vertices. -/
def graphDist {G : SimpleGraph V} (r v : V) (h : G.Reachable r v) : ℕ :=
  @Nat.find _ (Classical.decPred _) (show ∃ k : ℕ, ∃ p : G.Walk r v, p.length = k from
    let ⟨p⟩ := h; ⟨p.length, p, rfl⟩)

theorem graphDist_spec {G : SimpleGraph V} (r v : V) (h : G.Reachable r v) :
    ∃ p : G.Walk r v, p.length = graphDist r v h := by
  classical
  exact @Nat.find_spec _ (Classical.decPred _) (show ∃ k : ℕ, ∃ p : G.Walk r v, p.length = k from
    let ⟨p⟩ := h; ⟨p.length, p, rfl⟩)

theorem graphDist_le_length {G : SimpleGraph V} {r v : V} (h : G.Reachable r v)
    (p : G.Walk r v) : graphDist r v h ≤ p.length := by
  classical
  exact @Nat.find_min' _ (Classical.decPred _) (show ∃ k : ℕ, ∃ q : G.Walk r v, q.length = k from
    let ⟨q⟩ := h; ⟨q.length, q, rfl⟩) _ ⟨p, rfl⟩

theorem graphDist_eq_zero_iff {G : SimpleGraph V} {r v : V} (h : G.Reachable r v) :
    graphDist r v h = 0 ↔ r = v := by
  constructor
  · intro h0
    obtain ⟨p, hp⟩ := graphDist_spec r v h
    rw [h0] at hp
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    have hle := graphDist_le_length h SimpleGraph.Walk.nil
    rw [SimpleGraph.Walk.length_nil] at hle
    omega

/-- A shortest walk in `G` is automatically a simple path. -/
theorem isPath_of_shortest_walk {G : SimpleGraph V} {r v : V} (h : G.Reachable r v)
    (p : G.Walk r v) (hp : p.length = graphDist r v h) : p.IsPath := by
  classical
  rw [← SimpleGraph.Walk.bypass_eq_self_iff_isPath, ← SimpleGraph.Walk.length_le_bypass_length_iff]
  have hge := graphDist_le_length h p.bypass
  omega

/-- Edges whose endpoints all belong to `S`. -/
@[expose] def edgesIn (S : Finset V) (M : Multiset (Sym2 V)) : Multiset (Sym2 V) :=
  @Multiset.filter _ (fun e ↦ ∀ x ∈ e, x ∈ S) (Classical.decPred _) M

theorem edgesIn_eq (S : Finset V) (M : Multiset (Sym2 V)) :
    edgesIn S M = @Multiset.filter _ (fun e ↦ ∀ x ∈ e, x ∈ S) (Classical.decPred _) M := rfl

theorem mem_edgesIn_iff {S : Finset V} {M : Multiset (Sym2 V)} {e : Sym2 V} :
    e ∈ edgesIn S M ↔ e ∈ M ∧ ∀ x ∈ e, x ∈ S := by
  exact @Multiset.mem_filter _ (fun e ↦ ∀ x ∈ e, x ∈ S) (Classical.decPred _) _ _

theorem edgesIn_add (S : Finset V) (M₁ M₂ : Multiset (Sym2 V)) :
    edgesIn S (M₁ + M₂) = edgesIn S M₁ + edgesIn S M₂ := by
  exact @Multiset.filter_add _ (fun e ↦ ∀ x ∈ e, x ∈ S) (Classical.decPred _) M₁ M₂

theorem count_edgesIn_of_mem [DecidableEq V] {S : Finset V} {M : Multiset (Sym2 V)} {e : Sym2 V}
    (hS : ∀ x ∈ e, x ∈ S) : (edgesIn S M).count e = M.count e := by
  classical
  unfold edgesIn
  rw [Multiset.count_filter_of_pos hS]

/-- Component closure: if `S` is a connected component of `G`, any edge of `E` touching `S` has
all endpoints in `S`. -/
theorem all_mem_of_mem_component {E : Multiset (Sym2 V)} {S : Finset V}
    (hclosed : ∀ u v, u ∈ S → (simpleGraphOfEdges E).Adj u v → v ∈ S)
    {e : Sym2 V} (he : e ∈ E) {u : V} (huS : u ∈ S) (hue : u ∈ e) :
    ∀ x ∈ e, x ∈ S := by
  induction e using Sym2.ind with
  | _ a b =>
    intro x hx
    rcases Sym2.mem_iff.mp hue with rfl | rfl <;> rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact huS
    · by_cases hne : u = x
      · exact hne ▸ huS
      · exact hclosed u x huS ⟨hne, he⟩
    · by_cases hne : u = x
      · exact hne ▸ huS
      · exact hclosed u x huS ⟨hne, by rwa [Sym2.eq_swap]⟩
    · exact huS

/-- Bijection between the edge set of `G.induce S` and the non-diagonal elements of
`(edgesIn S E).toFinset`. -/
private theorem induced_edgeSet_card_eq [DecidableEq V] {E : Multiset (Sym2 V)}
    {S : Finset V} :
    Nat.card ((simpleGraphOfEdges E).induce (S : Set V)).edgeSet =
      ((edgesIn S E).toFinset.filter fun e ↦ ¬ e.IsDiag).card := by
  classical
  let G := simpleGraphOfEdges E
  let GS := G.induce (S : Set V)
  let F := (edgesIn S E).toFinset.filter fun e ↦ ¬ e.IsDiag
  let toF (x : GS.edgeSet) : { e // e ∈ F } :=
    ⟨x.1.map Subtype.val, by
      rcases x with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        have hne : a.1 ≠ b.1 := he.1
        have hmem : s(a.1, b.1) ∈ E := he.2
        simp only [F, Finset.mem_filter, Multiset.mem_toFinset, mem_edgesIn_iff,
          Sym2.map_mk, Sym2.mk_isDiag_iff]
        refine ⟨⟨hmem, fun y hy ↦ ?_⟩, hne⟩
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact a.2
        · exact b.2⟩
  have hbij : Function.Bijective toF := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      have hval : e₁.map Subtype.val = e₂.map Subtype.val := congrArg Subtype.val hEq
      apply Subtype.ext
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hval ⊢
          rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [F, Finset.mem_filter, Multiset.mem_toFinset, mem_edgesIn_iff,
          Sym2.mk_isDiag_iff] at he
        have ha : a ∈ S := he.1.2 a (Sym2.mem_mk_left a b)
        have hb : b ∈ S := he.1.2 b (Sym2.mem_mk_right a b)
        refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩, ?_⟩
        · rw [SimpleGraph.mem_edgeSet]; exact ⟨he.2, he.1.1⟩
        · apply Subtype.ext; simp only [toF, Sym2.map_mk]
  have hcard : Nat.card GS.edgeSet = Nat.card { e // e ∈ F } :=
    Nat.card_congr (Equiv.ofBijective toF hbij)
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem walk_end_mem_of_closed {G : SimpleGraph V} {S : Finset V}
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S) {a b : V} (q : G.Walk a b) (ha : a ∈ S) :
    b ∈ S := by
  induction q with
  | nil => exact ha
  | @cons x y z hadj _ ih => exact ih (hclosed x y ha hadj)

/-- Lift a walk in `G` starting in a closed component `S` to a walk in `G.induce S`, preserving
`support` and `edges` under `Subtype.val`. -/
private def liftWalkToInduce {G : SimpleGraph V} {S : Finset V}
    (hclosed : ∀ u v, u ∈ S → G.Adj u v → v ∈ S)
    {a b : V} (q : G.Walk a b) (ha : a ∈ S) :
    { p : (G.induce (S : Set V)).Walk ⟨a, ha⟩ ⟨b, walk_end_mem_of_closed hclosed q ha⟩ //
      p.support.map Subtype.val = q.support ∧
      p.edges.map (Sym2.map Subtype.val) = q.edges } := by
  induction q with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
  | @cons x y z hadj q' ih =>
    have hy : y ∈ S := hclosed x y ha hadj
    obtain ⟨p', hsup, hedg⟩ := ih hy
    refine ⟨SimpleGraph.Walk.cons (show (G.induce (S : Set V)).Adj ⟨x, ha⟩ ⟨y, hy⟩ from hadj)
      p', ?_, ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, List.map_cons, hsup]
    · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, Sym2.map_mk, hedg]

theorem multOneWalk_edges_count_eq_one [DecidableEq V] {E : Multiset (Sym2 V)} {a b : V}
    (p : (multOneGraphOfEdges E).Walk a b) :
    ∀ e ∈ p.edges, E.count e = 1 := by
  induction p with
  | nil => intro _ he; simp at he
  | @cons x y z hadj q ih =>
    intro e he
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact hadj.2
    · exact ih e hmem

end BasicGraph

variable {V : Type*} [DecidableEq V]

/-- Core BFS encoding inequality and equality characterization on a single connected component `S`
with root `r ∈ S`. -/
private theorem component_bfs_encoding {E₁ E₂ : Multiset (Sym2 V)}
    {S : Finset V} {r : V} (hrS : r ∈ S)
    (hreach : ∀ v ∈ S, (simpleGraphOfEdges (E₁ + E₂)).Reachable r v)
    (hclosed : ∀ u v, u ∈ S → (simpleGraphOfEdges (E₁ + E₂)).Adj u v → v ∈ S)
    {I : Finset V} (hr_case : r ∉ I ∨ S ⊆ I)
    (hI_sub : ∀ v ∈ S, v ∈ I → ∀ e ∈ E₁ + E₂, v ∈ e → e.IsDiag ∨ 2 ≤ (E₁ + E₂).count e)
    (hI_compl : ∀ v ∈ S.erase r, v ∉ I →
      ∃ e ∈ E₁ + E₂, v ∈ e ∧ ¬ e.IsDiag ∧ (E₁ + E₂).count e = 1) :
    let E := E₁ + E₂
    let G := simpleGraphOfEdges E
    let M1 := multOneGraphOfEdges E
    let wS := (edgesIn S E₁).card + 2 * (edgesIn S E₂).card
    (S.card - 1) + ((S.erase r) ∩ I).card ≤ wS ∧
    (((S.card - 1) + ((S.erase r) ∩ I).card = wS) ↔
      (∀ e ∈ edgesIn S E, E.count e ≤ 2) ∧
      (G.induce (S : Set V)).IsAcyclic ∧
      (r ∉ I → ∀ u v, u ∈ S → v ∈ S → M1.Adj u v → M1.Reachable r u) ∧
      (edgesIn S E₂ = 0 ∧ ∀ e ∈ edgesIn S E, ¬ e.IsDiag)) := by
  classical
  intro E G M1 wS
  let dist (v : V) : ℕ := if hv : v ∈ S then graphDist r v (hreach v hv) else 0
  have hdist_eq : ∀ v (hv : v ∈ S), dist v = graphDist r v (hreach v hv) := fun v hv ↦ by
    simp [dist, hv]
  have hparent_ex : ∀ v ∈ S.erase r, ∃ u ∈ S, G.Adj u v ∧ dist u + 1 = dist v := by
    intro v hv
    have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    obtain ⟨p, hp_len⟩ := graphDist_spec r v (hreach v hvS)
    cases hrev : p.reverse with
    | nil => exact False.elim (hvr rfl)
    | @cons _ u _ hadj q =>
      have huS : u ∈ S := hclosed v u hvS hadj
      have hq_len : q.length + 1 = p.length := by
        have := congrArg SimpleGraph.Walk.length hrev
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
        exact this.symm
      have hdu_le : dist u ≤ q.length := by
        rw [hdist_eq u huS]
        have := graphDist_le_length (hreach u huS) q.reverse
        simpa [SimpleGraph.Walk.length_reverse] using this
      have hdv_le : dist v ≤ dist u + 1 := by
        rw [hdist_eq v hvS, hdist_eq u huS]
        obtain ⟨pu, hpu⟩ := graphDist_spec r u (hreach u huS)
        have := graphDist_le_length (hreach v hvS) (pu.concat hadj.symm)
        simp only [SimpleGraph.Walk.length_concat, hpu] at this
        exact this
      have hdv_eq : dist v = p.length := by rw [hdist_eq v hvS, hp_len]
      exact ⟨u, huS, hadj.symm, by omega⟩
  let parent (v : V) : V :=
    if hv : v ∈ S.erase r then Classical.choose (hparent_ex v hv) else r
  have hparent_mem : ∀ v ∈ S.erase r, parent v ∈ S := fun v hv ↦ by
    simp only [parent, dite_eq_left, hv]; exact (Classical.choose_spec (hparent_ex v hv)).1
  have hparent_adj : ∀ v ∈ S.erase r, G.Adj (parent v) v := fun v hv ↦ by
    simp only [parent, dite_eq_left, hv]; exact (Classical.choose_spec (hparent_ex v hv)).2.1
  have hparent_dist : ∀ v ∈ S.erase r, dist (parent v) + 1 = dist v := fun v hv ↦ by
    simp only [parent, dite_eq_left, hv]; exact (Classical.choose_spec (hparent_ex v hv)).2.2
  let parentEdge (v : V) : Sym2 V := s(parent v, v)
  have hpe_inj : Set.InjOn parentEdge (S.erase r : Set V) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    rw [Finset.mem_coe] at hv₁ hv₂
    have h1 := hparent_dist v₁ hv₁
    have h2 := hparent_dist v₂ hv₂
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h12, h21⟩
    · rfl
    · rw [h12] at h1; rw [← h21] at h2; omega
  let T : Finset (Sym2 V) := (S.erase r).image parentEdge
  have hT_sub : T ⊆ (edgesIn S E).toFinset := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    have hadj := hparent_adj v hv
    have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
    have huS : parent v ∈ S := hparent_mem v hv
    rw [Multiset.mem_toFinset, mem_edgesIn_iff]
    refine ⟨hadj.2, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact huS
    · exact hvS
  have hT_nodiag : ∀ e ∈ T, ¬ e.IsDiag := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.mk_isDiag_iff]
    exact (hparent_adj v hv).1
  have hT_card : T.card = S.card - 1 := by
    rw [Finset.card_image_of_injOn hpe_inj, Finset.card_erase_of_mem hrS]
  let w (v : V) : ℕ := if v ∈ I then 2 else 1
  have hw_sum : ∑ v ∈ S.erase r, w v = (S.card - 1) + ((S.erase r) ∩ I).card := by
    have h1 : ∀ v ∈ S.erase r, w v = 1 + (if v ∈ I then 1 else 0) := fun v _ ↦ by
      dsimp only [w]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hrS]
    congr 1
    rw [← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter]
  have hw_le_cnt : ∀ v ∈ S.erase r, w v ≤ (edgesIn S E).count (parentEdge v) := by
    intro v hv
    have hadj := hparent_adj v hv
    have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
    have huS : parent v ∈ S := hparent_mem v hv
    have hallS : ∀ x ∈ parentEdge v, x ∈ S := fun x hx ↦ by
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact huS
      · exact hvS
    rw [count_edgesIn_of_mem hallS]
    dsimp only [w]
    split_ifs with hvI
    · rcases hI_sub v hvS hvI (parentEdge v) hadj.2 (Sym2.mem_mk_right _ _) with hd | hcnt
      · exact False.elim (hadj.1 (Sym2.mk_isDiag_iff.mp hd))
      · exact hcnt
    · exact Multiset.count_pos.mpr hadj.2
  have hsum_pe : ∑ v ∈ S.erase r, (edgesIn S E).count (parentEdge v) =
      ∑ e ∈ T, (edgesIn S E).count e := by
    rw [Finset.sum_image (fun x hx y hy hxy ↦ hpe_inj hx hy hxy)]
  have hsum_T_le : ∑ e ∈ T, (edgesIn S E).count e ≤ (edgesIn S E).card := by
    calc ∑ e ∈ T, (edgesIn S E).count e
      _ ≤ ∑ e ∈ (edgesIn S E).toFinset, (edgesIn S E).count e :=
          Finset.sum_le_sum_of_subset hT_sub
      _ = (edgesIn S E).card := Multiset.toFinset_sum_count_eq (edgesIn S E)
  have hwS_eq : wS = (edgesIn S E).card + (edgesIn S E₂).card := by
    have hfilt : edgesIn S E = edgesIn S E₁ + edgesIn S E₂ := edgesIn_add S E₁ E₂
    dsimp only [wS]; rw [hfilt, Multiset.card_add]; omega
  have hmain_le : (S.card - 1) + ((S.erase r) ∩ I).card ≤ wS := by
    calc (S.card - 1) + ((S.erase r) ∩ I).card
      _ = ∑ v ∈ S.erase r, w v := hw_sum.symm
      _ ≤ ∑ v ∈ S.erase r, (edgesIn S E).count (parentEdge v) := Finset.sum_le_sum hw_le_cnt
      _ = ∑ e ∈ T, (edgesIn S E).count e := hsum_pe
      _ ≤ (edgesIn S E).card := hsum_T_le
      _ ≤ (edgesIn S E).card + (edgesIn S E₂).card := Nat.le_add_right _ _
      _ = wS := hwS_eq.symm
  have hind_conn : (G.induce (S : Set V)).Connected := by
    have : Nonempty (S : Set V) := ⟨⟨r, hrS⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
    have hlift : ∀ x (hx : x ∈ S), (G.induce (S : Set V)).Reachable ⟨r, hrS⟩ ⟨x, hx⟩ := by
      intro x hx
      obtain ⟨p⟩ := hreach x hx
      obtain ⟨p', _, _⟩ := liftWalkToInduce hclosed p hrS
      exact ⟨p'⟩
    exact (hlift u hu).symm.trans (hlift v hv)
  refine ⟨hmain_le, ?_⟩
  constructor
  · intro heq
    have hE2_zero : edgesIn S E₂ = 0 := by
      have hcard0 : (edgesIn S E₂).card = 0 := by
        have h1 : (S.card - 1) + ((S.erase r) ∩ I).card ≤ (edgesIn S E).card := by
          calc (S.card - 1) + ((S.erase r) ∩ I).card
            _ = ∑ v ∈ S.erase r, w v := hw_sum.symm
            _ ≤ ∑ v ∈ S.erase r, (edgesIn S E).count (parentEdge v) :=
                Finset.sum_le_sum hw_le_cnt
            _ = ∑ e ∈ T, (edgesIn S E).count e := hsum_pe
            _ ≤ (edgesIn S E).card := hsum_T_le
        omega
      exact Multiset.card_eq_zero.mp hcard0
    have hsum_T_eq : ∑ e ∈ T, (edgesIn S E).count e =
        ∑ e ∈ (edgesIn S E).toFinset, (edgesIn S E).count e := by
      have h1 : ∑ v ∈ S.erase r, w v ≤ ∑ e ∈ T, (edgesIn S E).count e := by
        rw [← hsum_pe]; exact Finset.sum_le_sum hw_le_cnt
      rw [Multiset.toFinset_sum_count_eq]
      omega
    have hT_eq : T = (edgesIn S E).toFinset := by
      refine Finset.eq_of_subset_of_card_le hT_sub ?_
      by_contra hlt
      push Not at hlt
      have hne : ((edgesIn S E).toFinset \ T).Nonempty := Finset.sdiff_nonempty.mpr (by
        intro hsub; exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt))
      obtain ⟨e₀, he₀⟩ := hne
      have he₀_in : e₀ ∈ (edgesIn S E).toFinset := (Finset.mem_sdiff.mp he₀).1
      have he₀_pos : 0 < (edgesIn S E).count e₀ :=
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp he₀_in)
      have hsplit : ∑ e ∈ (edgesIn S E).toFinset, (edgesIn S E).count e =
          (∑ e ∈ T, (edgesIn S E).count e) +
          ∑ e ∈ (edgesIn S E).toFinset \ T, (edgesIn S E).count e := by
        have h := Finset.union_sdiff_of_subset hT_sub
        conv_lhs => rw [← h]
        exact Finset.sum_union Finset.disjoint_sdiff
      have hpos_sdiff : 0 < ∑ e ∈ (edgesIn S E).toFinset \ T, (edgesIn S E).count e :=
        lt_of_lt_of_le he₀_pos
          (Finset.single_le_sum (f := fun e ↦ (edgesIn S E).count e)
            (fun _ _ ↦ Nat.zero_le _) he₀)
      omega
    have hnodiag : ∀ e ∈ edgesIn S E, ¬ e.IsDiag := fun e he ↦
      hT_nodiag e (hT_eq ▸ Multiset.mem_toFinset.mpr he)
    have hw_eq_cnt : ∀ v ∈ S.erase r, w v = (edgesIn S E).count (parentEdge v) := by
      have hsum_eq : ∑ v ∈ S.erase r, w v =
          ∑ v ∈ S.erase r, (edgesIn S E).count (parentEdge v) := by
        rw [hw_sum, hsum_pe, hsum_T_eq, Multiset.toFinset_sum_count_eq]
        have hE2c : (edgesIn S E₂).card = 0 := by simp [hE2_zero]
        omega
      intro v hv
      by_contra hne
      have hlt : w v < (edgesIn S E).count (parentEdge v) :=
        lt_of_le_of_ne (hw_le_cnt v hv) hne
      have hstrict : ∑ x ∈ S.erase r, w x <
          ∑ x ∈ S.erase r, (edgesIn S E).count (parentEdge x) :=
        Finset.sum_lt_sum hw_le_cnt ⟨v, hv, hlt⟩
      omega
    have hmult2 : ∀ e ∈ edgesIn S E, E.count e ≤ 2 := by
      intro e he
      have heT : e ∈ T := hT_eq ▸ Multiset.mem_toFinset.mpr he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp heT
      have hEq := hw_eq_cnt v hv
      have hallS : ∀ x ∈ parentEdge v, x ∈ S := (mem_edgesIn_iff.mp he).2
      rw [count_edgesIn_of_mem hallS] at hEq
      dsimp only [w] at hEq
      split_ifs at hEq <;> omega
    have hacyc : (G.induce (S : Set V)).IsAcyclic := by
      have htree : (G.induce (S : Set V)).IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hind_conn, ?_⟩
        rw [induced_edgeSet_card_eq, Nat.card_eq_fintype_card]
        have hcardS : Fintype.card (S : Set V) = S.card := by simp
        rw [hcardS]
        have hfilt_eq : ((edgesIn S E).toFinset.filter fun e ↦ ¬ e.IsDiag) = T := by
          rw [← hT_eq]
          exact Finset.filter_true_of_mem fun e he ↦ hT_nodiag e he
        rw [hfilt_eq, hT_card]
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hrS⟩
        omega
      exact htree.isAcyclic
    have hmult1_reach : r ∉ I → ∀ u v, u ∈ S → v ∈ S → M1.Adj u v → M1.Reachable r u := by
      intro _ u v huS _ hadj1
      have hreach_notI : ∀ d : ℕ, ∀ x ∈ S, dist x = d → x ∉ I → M1.Reachable r x := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro x hxS hdx hxI
          by_cases hxr : x = r
          · subst hxr; exact SimpleGraph.Reachable.refl x
          · have hxe : x ∈ S.erase r := Finset.mem_erase.mpr ⟨hxr, hxS⟩
            have hcnt_pe : E.count (parentEdge x) = 1 := by
              have hEq := hw_eq_cnt x hxe
              have hallS : ∀ y ∈ parentEdge x, y ∈ S := fun y hy ↦ by
                rcases Sym2.mem_iff.mp hy with rfl | rfl
                · exact hparent_mem x hxe
                · exact hxS
              rw [count_edgesIn_of_mem hallS] at hEq
              dsimp only [w] at hEq
              rw [ite_eq_right (fun hc ↦ False.elim (hxI hc))] at hEq
              exact hEq.symm
            have hadj_pe : M1.Adj (parent x) x := ⟨(hparent_adj x hxe).1, hcnt_pe⟩
            have hp_notI : parent x ∉ I := by
              intro hpI
              rcases hI_sub (parent x) (hparent_mem x hxe) hpI (parentEdge x)
                  (hparent_adj x hxe).2 (Sym2.mem_mk_left _ _) with hd | hc
              · exact (hparent_adj x hxe).1 (Sym2.mk_isDiag_iff.mp hd)
              · change 2 ≤ E.count (parentEdge x) at hc; omega
            have hdp : dist (parent x) < d := by have := hparent_dist x hxe; omega
            exact (ih (dist (parent x)) hdp (parent x) (hparent_mem x hxe) rfl hp_notI).trans
              hadj_pe.reachable
      have hu_notI : u ∉ I := by
        intro huI
        have hcnt1 : E.count s(u, v) = 1 := hadj1.2
        have hpos : 0 < E.count s(u, v) := by omega
        rcases hI_sub u huS huI s(u, v) (Multiset.count_pos.mp hpos)
            (Sym2.mem_mk_left u v) with hd | hc
        · exact hadj1.1 (Sym2.mk_isDiag_iff.mp hd)
        · change 2 ≤ E.count s(u, v) at hc; omega
      exact hreach_notI (dist u) u huS rfl hu_notI
    exact ⟨hmult2, hacyc, hmult1_reach, hE2_zero, hnodiag⟩
  · rintro ⟨hmult2, hacyc, hmult1, hE2_zero, hnodiag⟩
    have htree : (G.induce (S : Set V)).IsTree := ⟨hind_conn, hacyc⟩
    have hedge_card : (edgesIn S E).toFinset.card = S.card - 1 := by
      have hcard_eq := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
      rw [induced_edgeSet_card_eq, Nat.card_eq_fintype_card] at hcard_eq
      have hcardS : Fintype.card (S : Set V) = S.card := by simp
      rw [hcardS] at hcard_eq
      have hfilt_eq : ((edgesIn S E).toFinset.filter fun e ↦ ¬ e.IsDiag) =
          (edgesIn S E).toFinset :=
        Finset.filter_true_of_mem fun e he ↦ hnodiag e (Multiset.mem_toFinset.mp he)
      rw [hfilt_eq] at hcard_eq
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hrS⟩
      omega
    have hT_eq : T = (edgesIn S E).toFinset :=
      Finset.eq_of_subset_of_card_le hT_sub (by rw [hT_card, hedge_card])
    have hw_eq_cnt : ∀ v ∈ S.erase r, w v = (edgesIn S E).count (parentEdge v) := by
      intro v hv
      have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
      have huS : parent v ∈ S := hparent_mem v hv
      have hallS : ∀ x ∈ parentEdge v, x ∈ S := fun x hx ↦ by
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact huS
        · exact hvS
      have hpe_mem : parentEdge v ∈ edgesIn S E :=
        mem_edgesIn_iff.mpr ⟨(hparent_adj v hv).2, hallS⟩
      have hle2 : (edgesIn S E).count (parentEdge v) ≤ 2 := by
        rw [count_edgesIn_of_mem hallS]; exact hmult2 _ hpe_mem
      have hge := hw_le_cnt v hv
      dsimp only [w] at hge ⊢
      split_ifs with hvI
      · split_ifs at hge; omega
      · have hr_notI : r ∉ I := by
          rcases hr_case with hrn | hsub
          · exact hrn
          · exact False.elim (hvI (hsub hvS))
        obtain ⟨e, heE, hve, hnd, hcnt1⟩ := hI_compl v hv hvI
        have hM1_adj : ∃ z, M1.Adj v z := by
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact ⟨b, hab, hcnt1⟩
            · exact ⟨a, hab.symm, by rwa [Sym2.eq_swap]⟩
        obtain ⟨z, hadj_vz⟩ := hM1_adj
        have hzS : z ∈ S := hclosed v z hvS (multOneGraphOfEdges_le E hadj_vz)
        have hM1_reach : M1.Reachable r v := hmult1 hr_notI v z hvS hzS hadj_vz
        let p₁M1 : M1.Walk r v := hM1_reach.some.toPath.1
        have hp₁M1_path : p₁M1.IsPath := hM1_reach.some.toPath.2
        let p₁G : G.Walk r v := p₁M1.map (SimpleGraph.Hom.ofLE (multOneGraphOfEdges_le E))
        have hp₁G_sup : p₁G.support = p₁M1.support := by
          simp [p₁G, SimpleGraph.Walk.support_map]
        have hp₁G_edg : p₁G.edges = p₁M1.edges := by
          simp [p₁G]
        obtain ⟨p₁, hp₁_sup, hp₁_edg⟩ := liftWalkToInduce hclosed p₁G hrS
        have hp₁_path : p₁.IsPath := SimpleGraph.Walk.IsPath.mk' (by
          have hnd_sup : (p₁.support.map Subtype.val).Nodup := by
            rw [hp₁_sup, hp₁G_sup]; exact hp₁M1_path.support_nodup
          exact hnd_sup.of_map _)
        obtain ⟨q, hq_len⟩ := graphDist_spec r (parent v) (hreach (parent v) huS)
        let p₂G : G.Walk r v := q.concat (hparent_adj v hv)
        have hp₂G_len : p₂G.length = graphDist r v (hreach v hvS) := by
          have h1 := hparent_dist v hv
          rw [hdist_eq (parent v) huS, hdist_eq v hvS] at h1
          simp only [p₂G, SimpleGraph.Walk.length_concat, hq_len, h1]
        have hp₂G_path : p₂G.IsPath := isPath_of_shortest_walk (hreach v hvS) p₂G hp₂G_len
        obtain ⟨p₂, hp₂_sup, hp₂_edg⟩ := liftWalkToInduce hclosed p₂G hrS
        have hp₂_path : p₂.IsPath := SimpleGraph.Walk.IsPath.mk' (by
          have hnd_sup : (p₂.support.map Subtype.val).Nodup := by
            rw [hp₂_sup]; exact hp₂G_path.support_nodup
          exact hnd_sup.of_map _)
        have hpath_eq : (⟨p₁, hp₁_path⟩ : (G.induce (S : Set V)).Path ⟨r, hrS⟩ ⟨v, hvS⟩) =
            ⟨p₂, hp₂_path⟩ := (hacyc.subsingleton_path ⟨r, hrS⟩ ⟨v, hvS⟩).elim _ _
        have hwalk_eq : p₁ = p₂ := congrArg Subtype.val hpath_eq
        have hedg_eq : p₁G.edges = p₂G.edges := by
          rw [← hp₁_edg, ← hp₂_edg, hwalk_eq]
        have hpe_in_p₂ : parentEdge v ∈ p₂G.edges := by
          simp [p₂G, parentEdge, SimpleGraph.Walk.edges_concat]
        have hpe_in_p₁ : parentEdge v ∈ p₁M1.edges := by
          rw [← hp₁G_edg, hedg_eq]; exact hpe_in_p₂
        have hcnt_pe : E.count (parentEdge v) = 1 := multOneWalk_edges_count_eq_one p₁M1 _ hpe_in_p₁
        rw [count_edgesIn_of_mem hallS, hcnt_pe]
    rw [hwS_eq, hE2_zero, Multiset.card_zero, add_zero, ← Multiset.toFinset_sum_count_eq, ← hT_eq,
      ← hsum_pe, ← hw_sum]
    exact Finset.sum_congr rfl hw_eq_cnt

/-! ### Section 2: Connected-Component Partition Helpers -/

variable [Fintype V]

/-- The connected component of `v` in `simpleGraphOfEdges E`. -/
@[expose] def compOf (E : Multiset (Sym2 V)) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u ↦ (simpleGraphOfEdges E).Reachable v u)

omit [DecidableEq V] in
theorem compOf_eq (E : Multiset (Sym2 V)) (v : V) :
    compOf E v = @Finset.filter _ (fun u ↦ (simpleGraphOfEdges E).Reachable v u)
      (Classical.decPred _) Finset.univ := rfl

/-- The finite set of connected components of `simpleGraphOfEdges E`. -/
@[expose] def componentsFinset (E : Multiset (Sym2 V)) : Finset (Finset V) := by
  classical
  exact Finset.univ.image (compOf E)

theorem componentsFinset_eq (E : Multiset (Sym2 V)) :
    componentsFinset E = Finset.univ.image (compOf E) := rfl

omit [DecidableEq V] in
theorem mem_compOf_iff {E : Multiset (Sym2 V)} {v u : V} :
    u ∈ compOf E v ↔ (simpleGraphOfEdges E).Reachable v u := by
  classical
  simp [compOf]

omit [DecidableEq V] in
theorem mem_compOf_self (E : Multiset (Sym2 V)) (v : V) : v ∈ compOf E v :=
  mem_compOf_iff.mpr (SimpleGraph.Reachable.refl v)

omit [DecidableEq V] in
theorem compOf_eq_of_mem {E : Multiset (Sym2 V)} {v u : V} (h : u ∈ compOf E v) :
    compOf E u = compOf E v := by
  have hr : (simpleGraphOfEdges E).Reachable v u := mem_compOf_iff.mp h
  ext x
  simp only [mem_compOf_iff]
  exact ⟨fun hux ↦ hr.trans hux, fun hvx ↦ hr.symm.trans hvx⟩

theorem compOf_closed {E : Multiset (Sym2 V)} {S : Finset V}
    (hS : S ∈ componentsFinset E) :
    ∀ u v, u ∈ S → (simpleGraphOfEdges E).Adj u v → v ∈ S := by
  classical
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
  intro u v hu hadj
  exact mem_compOf_iff.mpr ((mem_compOf_iff.mp hu).trans hadj.reachable)

private theorem compOf_reachable {E : Multiset (Sym2 V)} {S : Finset V}
    (hS : S ∈ componentsFinset E) {r : V} (hrS : r ∈ S) :
    ∀ v ∈ S, (simpleGraphOfEdges E).Reachable r v := by
  classical
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
  intro v hv
  exact (mem_compOf_iff.mp hrS).symm.trans (mem_compOf_iff.mp hv)

private theorem compOf_nonempty {E : Multiset (Sym2 V)} {S : Finset V}
    (hS : S ∈ componentsFinset E) : S.Nonempty := by
  classical
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
  exact ⟨w, mem_compOf_self E w⟩

private theorem componentsFinset_pairwiseDisjoint (E : Multiset (Sym2 V)) :
    (componentsFinset E : Set (Finset V)).PairwiseDisjoint id := by
  classical
  intro S₁ hS₁ S₂ hS₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hS₁
  obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hS₂
  have h1 : compOf E x = compOf E w₁ := compOf_eq_of_mem hx₁
  have h2 : compOf E x = compOf E w₂ := compOf_eq_of_mem hx₂
  exact hne (h1.symm.trans h2)

private theorem sum_components_card (E : Multiset (Sym2 V)) :
    ∑ S ∈ componentsFinset E, S.card = Fintype.card V := by
  classical
  change ∑ S ∈ componentsFinset E, (id S).card = Fintype.card V
  rw [← Finset.card_biUnion (fun S₁ hS₁ S₂ hS₂ hne ↦
    componentsFinset_pairwiseDisjoint E hS₁ hS₂ hne)]
  have hunion : (componentsFinset E).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨compOf E x, Finset.mem_image_of_mem _ (Finset.mem_univ x), mem_compOf_self E x⟩
  rw [hunion, Finset.card_univ]

private theorem sum_components_inter_card (E : Multiset (Sym2 V)) (I : Finset V) :
    ∑ S ∈ componentsFinset E, (S ∩ I).card = I.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (componentsFinset E : Set (Finset V)) (fun S ↦ S ∩ I) := by
    intro S₁ hS₁ S₂ hS₂ hne
    exact (componentsFinset_pairwiseDisjoint E hS₁ hS₂ hne).mono Finset.inter_subset_left
      Finset.inter_subset_left
  rw [← Finset.card_biUnion hdisj]
  have hunion : (componentsFinset E).biUnion (fun S ↦ S ∩ I) = I := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, _, hxI⟩; exact hxI
    · intro hxI
      exact ⟨compOf E x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
        mem_compOf_self E x, hxI⟩
  rw [hunion]

private theorem sum_components_edgesIn_card {E M : Multiset (Sym2 V)} (hsub : M ≤ E) :
    ∑ S ∈ componentsFinset E, (edgesIn S M).card = M.card := by
  classical
  have hmem_unique : ∀ e ∈ M, ∃! S ∈ componentsFinset E, ∀ x ∈ e, x ∈ S := by
    intro e heM
    have heE : e ∈ E := Multiset.mem_of_le hsub heM
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨compOf E a, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), ?_⟩, ?_⟩
      · exact all_mem_of_mem_component
          (compOf_closed (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
          heE (mem_compOf_self E a) (Sym2.mem_mk_left a b)
      · rintro S ⟨hS, hall⟩
        have haS : a ∈ S := hall a (Sym2.mem_mk_left a b)
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
        exact (compOf_eq_of_mem haS).symm
  have hcard_eq : ∀ S ∈ componentsFinset E,
      (edgesIn S M).card = ∑ e ∈ M.toFinset, if (∀ x ∈ e, x ∈ S) then M.count e else 0 := by
    intro S _
    rw [← Multiset.toFinset_sum_count_eq (edgesIn S M)]
    have hsub_tf : (edgesIn S M).toFinset ⊆ M.toFinset := by
      intro e he
      rw [Multiset.mem_toFinset] at he ⊢
      exact (mem_edgesIn_iff.mp he).1
    rw [Finset.sum_subset hsub_tf]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      split_ifs with hall
      · exact count_edgesIn_of_mem hall
      · rw [Multiset.count_eq_zero]
        intro hmem; exact hall (mem_edgesIn_iff.mp hmem).2
    · intro e _ henot
      rw [Multiset.count_eq_zero]
      exact fun hmem ↦ henot (Multiset.mem_toFinset.mpr hmem)
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_comm]
  rw [← Multiset.toFinset_sum_count_eq M]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨S₀, ⟨hS₀, hall₀⟩, huniq⟩ := hmem_unique e (Multiset.mem_toFinset.mp he)
  rw [Finset.sum_eq_single S₀]
  · split_ifs; rfl
  · intro S hS hne
    have hna : ¬ (∀ x ∈ e, x ∈ S) := fun hall ↦ hne (huniq S ⟨hS, hall⟩)
    split_ifs; rfl
  · intro hnot; exact absurd hS₀ hnot

private theorem isAcyclic_iff_components_isAcyclic (E : Multiset (Sym2 V)) :
    (simpleGraphOfEdges E).IsAcyclic ↔
      ∀ S ∈ componentsFinset E, ((simpleGraphOfEdges E).induce (S : Set V)).IsAcyclic := by
  classical
  let G := simpleGraphOfEdges E
  constructor
  · intro hacyc S _ ⟨v, hvS⟩ p hp
    let f : G.induce (S : Set V) ↪g G := SimpleGraph.Embedding.induce (S : Set V)
    let pG : G.Walk v v := p.map f.toHom
    have hpG_cyc : pG.IsCycle := hp.map f.injective
    exact hacyc pG hpG_cyc
  · intro hall v p hp
    let S := compOf E v
    have hS : S ∈ componentsFinset E := Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have hvS : v ∈ S := mem_compOf_self E v
    obtain ⟨pS, hpS_sup, hpS_edg⟩ := liftWalkToInduce (compOf_closed hS) p hvS
    have hpS_trail : pS.IsTrail := ⟨by
      have hnd : (pS.edges.map (Sym2.map Subtype.val)).Nodup := by
        rw [hpS_edg]; exact hp.edges_nodup
      exact hnd.of_map _⟩
    have hpS_ne : pS ≠ SimpleGraph.Walk.nil := by
      intro hnil
      have hlen := congrArg List.length hpS_edg
      simp only [hnil, SimpleGraph.Walk.edges_nil, List.map_nil, List.length_nil] at hlen
      have h3 := hp.three_le_length
      have hle := SimpleGraph.Walk.length_edges p
      omega
    have hpS_sup_nd : pS.support.tail.Nodup := by
      have htail : pS.support.tail.map Subtype.val = p.support.tail := by
        have := congrArg List.tail hpS_sup
        simpa [List.map_tail] using this
      have hnd : (pS.support.tail.map Subtype.val).Nodup := by
        rw [htail]; exact hp.support_nodup
      exact hnd.of_map _
    exact hall S hS pS ⟨⟨hpS_trail, hpS_ne⟩, hpS_sup_nd⟩

end ComponentBFS

/-! ### Section 3: Connected Non-Negligible Vector Diagrams (`lem:connected-nonnegligible`) -/

namespace VectorDiagram

/-- Subgraph of multiplicity-1 non-loop edges of a vector diagram. -/
@[expose] def multOneGraph (α : VectorDiagram) : SimpleGraph (Fin (α.numNonRoot + 1)) :=
  multOneGraphOfEdges α.allEdges

/-- The four structural conditions (i)–(iv) of `lem:connected-nonnegligible` for a connected
vector diagram. -/
@[expose] def IsOrderOneConditions (α : VectorDiagram) : Prop :=
  (∀ e ∈ α.allEdges, α.allEdges.count e ≤ 2) ∧
  α.underlyingGraph.IsAcyclic ∧
  (∀ u v, α.multOneGraph.Adj u v → α.multOneGraph.Reachable 0 u) ∧
  (α.edges2 = 0 ∧ ∀ e ∈ α.allEdges, ¬ e.IsDiag)

theorem coeffThetaHalf_const_one : CoeffThetaHalf (fun _ ↦ (1 : ℝ)) 0 :=
  ⟨1, 1, zero_lt_one, le_rfl, fun _ _ ↦ by simp⟩

theorem connected_combExponent_le_zero {α : VectorDiagram} (hconn : α.IsConnected) :
    α.combExponent ≤ 0 := by
  have hrS : (0 : Fin (α.numNonRoot + 1)) ∈ (Finset.univ : Finset (Fin (α.numNonRoot + 1))) :=
    Finset.mem_univ 0
  have h0_notI : (0 : Fin (α.numNonRoot + 1)) ∉ α.isolatedSet := by
    simp [isolatedSet_eq]
  have hI_sub : ∀ v ∈ (Finset.univ : Finset (Fin (α.numNonRoot + 1))), v ∈ α.isolatedSet →
      ∀ e ∈ α.edges1 + α.edges2, v ∈ e → e.IsDiag ∨ 2 ≤ (α.edges1 + α.edges2).count e := by
    intro v _ hvI
    exact (Finset.mem_filter.mp hvI).2.2
  have hI_compl : ∀ v ∈ (Finset.univ : Finset (Fin (α.numNonRoot + 1))).erase 0,
      v ∉ α.isolatedSet →
      ∃ e ∈ α.edges1 + α.edges2, v ∈ e ∧ ¬ e.IsDiag ∧ (α.edges1 + α.edges2).count e = 1 := by
    intro v hv hvI
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hvI
    push Not at hvI
    obtain ⟨e, he, hve, hnd, hlt2⟩ := hvI hv0
    have he' : e ∈ α.edges1 + α.edges2 := he
    have hpos : 0 < (α.edges1 + α.edges2).count e := Multiset.count_pos.mpr he'
    have hlt2' : (α.edges1 + α.edges2).count e < 2 := hlt2
    exact ⟨e, he', hve, hnd, by omega⟩
  have hbfs := (component_bfs_encoding (E₁ := α.edges1) (E₂ := α.edges2) hrS
    (fun v _ ↦ hconn.preconnected 0 v) (fun _ _ _ _ ↦ Finset.mem_univ _)
    (Or.inl h0_notI) hI_sub hI_compl).1
  have hcard_univ : (Finset.univ : Finset (Fin (α.numNonRoot + 1))).card - 1 = α.numNonRoot := by
    simp
  have hinter : ((Finset.univ : Finset (Fin (α.numNonRoot + 1))).erase 0) ∩ α.isolatedSet =
      α.isolatedSet := by
    ext v; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨(Finset.mem_filter.mp hv).2.1, hv⟩⟩
  have hedg1 : edgesIn Finset.univ α.edges1 = α.edges1 := by
    simp [edgesIn, Finset.mem_univ]
  have hedg2 : edgesIn Finset.univ α.edges2 = α.edges2 := by
    simp [edgesIn, Finset.mem_univ]
  rw [hcard_univ, hinter, hedg1, hedg2] at hbfs
  dsimp only [combExponent_eq, edgeWeight_eq]
  omega

theorem connected_combExponent_eq_zero_iff {α : VectorDiagram} (hconn : α.IsConnected) :
    α.combExponent = 0 ↔ α.IsOrderOneConditions := by
  have hrS : (0 : Fin (α.numNonRoot + 1)) ∈ (Finset.univ : Finset (Fin (α.numNonRoot + 1))) :=
    Finset.mem_univ 0
  have h0_notI : (0 : Fin (α.numNonRoot + 1)) ∉ α.isolatedSet := by
    simp [isolatedSet_eq]
  have hI_sub : ∀ v ∈ (Finset.univ : Finset (Fin (α.numNonRoot + 1))), v ∈ α.isolatedSet →
      ∀ e ∈ α.edges1 + α.edges2, v ∈ e → e.IsDiag ∨ 2 ≤ (α.edges1 + α.edges2).count e := by
    intro v _ hvI
    exact (Finset.mem_filter.mp hvI).2.2
  have hI_compl : ∀ v ∈ (Finset.univ : Finset (Fin (α.numNonRoot + 1))).erase 0,
      v ∉ α.isolatedSet →
      ∃ e ∈ α.edges1 + α.edges2, v ∈ e ∧ ¬ e.IsDiag ∧ (α.edges1 + α.edges2).count e = 1 := by
    intro v hv hvI
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hvI
    push Not at hvI
    obtain ⟨e, he, hve, hnd, hlt2⟩ := hvI hv0
    have he' : e ∈ α.edges1 + α.edges2 := he
    have hpos : 0 < (α.edges1 + α.edges2).count e := Multiset.count_pos.mpr he'
    have hlt2' : (α.edges1 + α.edges2).count e < 2 := hlt2
    exact ⟨e, he', hve, hnd, by omega⟩
  have hiff := (component_bfs_encoding (E₁ := α.edges1) (E₂ := α.edges2) hrS
    (fun v _ ↦ hconn.preconnected 0 v) (fun _ _ _ _ ↦ Finset.mem_univ _)
    (Or.inl h0_notI) hI_sub hI_compl).2
  have hcard_univ : (Finset.univ : Finset (Fin (α.numNonRoot + 1))).card - 1 = α.numNonRoot := by
    simp
  have hinter : ((Finset.univ : Finset (Fin (α.numNonRoot + 1))).erase 0) ∩ α.isolatedSet =
      α.isolatedSet := by
    ext v; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨(Finset.mem_filter.mp hv).2.1, hv⟩⟩
  have hedg1 : edgesIn Finset.univ α.edges1 = α.edges1 := by simp [edgesIn, Finset.mem_univ]
  have hedg2 : edgesIn Finset.univ α.edges2 = α.edges2 := by simp [edgesIn, Finset.mem_univ]
  have hedgE : edgesIn Finset.univ (α.edges1 + α.edges2) = α.allEdges := by
    simp [edgesIn, allEdges_eq, Finset.mem_univ]
  let U : Set (Fin (α.numNonRoot + 1)) := (Finset.univ : Finset (Fin (α.numNonRoot + 1)))
  have hacyc_iff : (α.underlyingGraph.induce U).IsAcyclic ↔ α.underlyingGraph.IsAcyclic := by
    let iso : α.underlyingGraph.induce U ≃g α.underlyingGraph :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    constructor
    · intro h v p hp
      exact h (p.map iso.symm.toHom) (hp.map iso.symm.injective)
    · intro h v p hp
      exact h (p.map iso.toHom) (hp.map iso.injective)
  have heq_iff : α.combExponent = 0 ↔
      ((Finset.univ : Finset (Fin (α.numNonRoot + 1))).card - 1) +
        (((Finset.univ : Finset (Fin (α.numNonRoot + 1))).erase 0) ∩ α.isolatedSet).card =
      (edgesIn Finset.univ α.edges1).card + 2 * (edgesIn Finset.univ α.edges2).card := by
    rw [hcard_univ, hinter, hedg1, hedg2]
    dsimp only [combExponent_eq, edgeWeight_eq]; omega
  rw [heq_iff, hiff]
  simp only [hedgE, hedg2, Finset.mem_univ, true_imp_iff, h0_notI, not_false_eq_true]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, hacyc_iff.mp h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, hacyc_iff.mpr h2, h3, h4⟩⟩

/-- **Lemma `lem:connected-nonnegligible`** (`results-statement.tex:160-187`):
every connected vector diagram is either combinatorially negligible or combinatorially order 1,
and it is combinatorially order 1 if and only if conditions (i)–(iv) hold simultaneously. -/
theorem connected_nonnegligible {α : VectorDiagram} (hconn : α.IsConnected) :
    (IsCombNegTerm (fun _ ↦ 1) α ∨ IsCombOrderOneTerm (fun _ ↦ 1) α) ∧
    (IsCombOrderOneTerm (fun _ ↦ 1) α ↔ α.IsOrderOneConditions) := by
  have hle := connected_combExponent_le_zero hconn
  have hiff := connected_combExponent_eq_zero_iff hconn
  have hord_iff : IsCombOrderOneTerm (fun _ ↦ 1) α ↔ α.combExponent = 0 := by
    constructor
    · rintro ⟨m, ⟨C₁, C₂, hC₁, _, hbd⟩, hexp⟩
      have hm0 : m = 0 := by
        by_contra hne
        have hpos : 0 < m := Nat.pos_of_ne_zero hne
        have hge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ((m : ℝ) / 2) ≤ C₂ := by
          intro n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have h1 := (hbd n hn).2
          rw [abs_one] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn_pos.le ((m : ℝ) / 2))
          rw [mul_one, ← mul_assoc, mul_comm ((n : ℝ) ^ ((m : ℝ) / 2)) C₂, mul_assoc,
            ← Real.rpow_add hn_pos] at hmul
          have hzero : (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 := by ring
          rw [hzero, Real.rpow_zero, mul_one] at hmul
          exact hmul
        obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C₂ ^ 2))
        have hN1 : 1 ≤ N := by
          have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
          exact_mod_cast this.le
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        have hpow_ge : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((m : ℝ) / 2) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
          linarith
        have hle_C₂ : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ C₂ := hpow_ge.trans (hge N hN1)
        have hsq : (N : ℝ) ≤ C₂ ^ 2 := by
          have h1 : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ C₂ ^ 2 :=
            pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hle_C₂ 2
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le] at h1
          norm_num at h1
          exact h1
        have : C₂ ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
        linarith
      subst hm0; exact hexp
    · intro h0
      exact ⟨0, coeffThetaHalf_const_one, h0⟩
  refine ⟨?_, hord_iff.trans hiff⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · left; exact ⟨0, coeffDecayHalf_const 1, by omega⟩
  · right; exact hord_iff.mpr heq

end VectorDiagram

/-! ### Section 4: Non-Negligible Scalar Diagrams (`lem:scalar-nonnegligible`) -/

namespace ScalarDiagram

/-- Subgraph of multiplicity-1 non-loop edges of a scalar diagram. -/
@[expose] def multOneGraph (α : ScalarDiagram) : SimpleGraph (Fin α.numVerts) :=
  multOneGraphOfEdges α.allEdges

/-- The number of connected components $c$ of a scalar diagram. -/
@[expose] def numComponents (α : ScalarDiagram) : ℕ :=
  (componentsFinset α.allEdges).card

theorem numComponents_eq (α : ScalarDiagram) :
    α.numComponents = (componentsFinset α.allEdges).card := rfl

/-- The number $c_I$ of connected components consisting solely of vertices in $I(\alpha)$. -/
@[expose] def numIsolatedComponents (α : ScalarDiagram) : ℕ := by
  classical
  exact ((componentsFinset α.allEdges).filter fun S ↦ S ⊆ α.isolatedSet).card

theorem numIsolatedComponents_eq (α : ScalarDiagram) :
    α.numIsolatedComponents =
      ((componentsFinset α.allEdges).filter fun S ↦ S ⊆ α.isolatedSet).card := rfl

/-- The four structural conditions (i)–(iv) of `lem:scalar-nonnegligible`. -/
@[expose] def IsOrderOneConditions (α : ScalarDiagram) : Prop :=
  (∀ e ∈ α.allEdges, α.allEdges.count e ≤ 2) ∧
  α.underlyingGraph.IsAcyclic ∧
  (∀ u v x y, α.underlyingGraph.Reachable u x →
    α.multOneGraph.Adj u v → α.multOneGraph.Adj x y → α.multOneGraph.Reachable u x) ∧
  (α.edges2 = 0 ∧ ∀ e ∈ α.allEdges, ¬ e.IsDiag)

theorem coeffThetaHalf_pow_neg_half (m : ℕ) :
    CoeffThetaHalf (fun n ↦ (n : ℝ) ^ (-(m : ℝ) / 2)) m := by
  refine ⟨1, 1, zero_lt_one, le_rfl, fun n hn ↦ ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ (n : ℝ) ^ (-(m : ℝ) / 2) := Real.rpow_nonneg hpos.le _
  simp [abs_of_nonneg hnn]

theorem coeffDecayHalf_pow_neg_half (m : ℕ) :
    CoeffDecayHalf (fun n ↦ (n : ℝ) ^ (-(m : ℝ) / 2)) m := by
  refine ⟨1, zero_le_one, fun n hn ↦ ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ (n : ℝ) ^ (-(m : ℝ) / 2) := Real.rpow_nonneg hpos.le _
  simp [abs_of_nonneg hnn]

theorem combExponent_le_components (α : ScalarDiagram) :
    α.combExponent ≤ (α.numComponents + α.numIsolatedComponents : ℤ) := by
  classical
  let E := α.allEdges
  let C := componentsFinset E
  have hcomp_bound : ∀ S ∈ C,
      ((S.card : ℤ) + ((S ∩ α.isolatedSet).card : ℤ) -
        ((edgesIn S α.edges1).card + 2 * (edgesIn S α.edges2).card : ℤ)) ≤
      (if S ⊆ α.isolatedSet then 2 else 1) := by
    intro S hS
    have hI_sub : ∀ v ∈ S, v ∈ α.isolatedSet →
        ∀ e ∈ α.edges1 + α.edges2, v ∈ e → e.IsDiag ∨ 2 ≤ (α.edges1 + α.edges2).count e := by
      intro v _ hvI; exact (Finset.mem_filter.mp hvI).2
    have hI_compl_all : ∀ v ∈ S, v ∉ α.isolatedSet →
        ∃ e ∈ α.edges1 + α.edges2, v ∈ e ∧ ¬ e.IsDiag ∧ (α.edges1 + α.edges2).count e = 1 := by
      intro v _ hvI
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hvI
      push Not at hvI
      obtain ⟨e, he, hve, hnd, hlt2⟩ := hvI
      have hpos : 0 < α.allEdges.count e := Multiset.count_pos.mpr he
      change 0 < (α.edges1 + α.edges2).count e at hpos
      change (α.edges1 + α.edges2).count e < 2 at hlt2
      exact ⟨e, he, hve, hnd, by omega⟩
    split_ifs with hsub
    · obtain ⟨r, hrS⟩ := compOf_nonempty hS
      have hbfs := (component_bfs_encoding (E₁ := α.edges1) (E₂ := α.edges2) hrS
        (compOf_reachable hS hrS) (compOf_closed hS) (Or.inr hsub) hI_sub
        (fun v hv ↦ hI_compl_all v (Finset.mem_erase.mp hv).2)).1
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hrS⟩
      have hinter_eq : (S.erase r) ∩ α.isolatedSet = S.erase r :=
        Finset.inter_eq_left.mpr (Finset.Subset.trans (Finset.erase_subset r S) hsub)
      have hinter_full : S ∩ α.isolatedSet = S := Finset.inter_eq_left.mpr hsub
      rw [hinter_eq, Finset.card_erase_of_mem hrS] at hbfs
      rw [hinter_full]
      omega
    · have hex : ∃ r ∈ S, r ∉ α.isolatedSet := by
        by_contra hall; push Not at hall; exact hsub hall
      obtain ⟨r, hrS, hr_notI⟩ := hex
      have hbfs := (component_bfs_encoding (E₁ := α.edges1) (E₂ := α.edges2) hrS
        (compOf_reachable hS hrS) (compOf_closed hS) (Or.inl hr_notI) hI_sub
        (fun v hv ↦ hI_compl_all v (Finset.mem_erase.mp hv).2)).1
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hrS⟩
      have hinter_eq : (S.erase r) ∩ α.isolatedSet = S ∩ α.isolatedSet := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hxS⟩, hxI⟩ ↦ ⟨hxS, hxI⟩,
          fun ⟨hxS, hxI⟩ ↦ ⟨⟨fun hxr ↦ hr_notI (hxr ▸ hxI), hxS⟩, hxI⟩⟩
      rw [hinter_eq] at hbfs
      omega
  have hsum := Finset.sum_le_sum hcomp_bound
  have hsum_V : ∑ S ∈ C, (S.card : ℤ) = (α.numVerts : ℤ) := by
    exact_mod_cast (by simpa [Fintype.card_fin] using sum_components_card E)
  have hsum_I : ∑ S ∈ C, ((S ∩ α.isolatedSet).card : ℤ) = (α.isolatedSet.card : ℤ) := by
    exact_mod_cast sum_components_inter_card E α.isolatedSet
  have hsum_E1 : ∑ S ∈ C, ((edgesIn S α.edges1).card : ℤ) = (α.edges1.card : ℤ) := by
    exact_mod_cast sum_components_edgesIn_card (Multiset.le_add_right α.edges1 α.edges2)
  have hsum_E2 : ∑ S ∈ C, ((edgesIn S α.edges2).card : ℤ) = (α.edges2.card : ℤ) := by
    exact_mod_cast sum_components_edgesIn_card (Multiset.le_add_left α.edges2 α.edges1)
  have hsum_rhs : ∑ S ∈ C, (if S ⊆ α.isolatedSet then (2 : ℤ) else 1) =
      (α.numComponents + α.numIsolatedComponents : ℤ) := by
    have hsplit : ∀ S ∈ C, (if S ⊆ α.isolatedSet then (2 : ℤ) else 1) =
        1 + (if S ⊆ α.isolatedSet then (1 : ℤ) else 0) := fun S _ ↦ by split_ifs <;> rfl
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.sum_filter]
    simp [numComponents, numIsolatedComponents, C, E]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsum_V, hsum_I, hsum_E1, hsum_E2, hsum_rhs] at hsum
  dsimp only [combExponent_eq, edgeWeight_eq]
  omega

theorem combExponent_eq_components_iff (α : ScalarDiagram) :
    α.combExponent = (α.numComponents + α.numIsolatedComponents : ℤ) ↔
      α.IsOrderOneConditions := by
  classical
  let E := α.allEdges
  let C := componentsFinset E
  have hI_sub : ∀ S ∈ C, ∀ v ∈ S, v ∈ α.isolatedSet →
      ∀ e ∈ α.edges1 + α.edges2, v ∈ e → e.IsDiag ∨ 2 ≤ (α.edges1 + α.edges2).count e := by
    intro _ _ v _ hvI; exact (Finset.mem_filter.mp hvI).2
  have hI_compl_all : ∀ v : Fin α.numVerts, v ∉ α.isolatedSet →
      ∃ e ∈ α.edges1 + α.edges2, v ∈ e ∧ ¬ e.IsDiag ∧ (α.edges1 + α.edges2).count e = 1 := by
    intro v hvI
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hvI
    push Not at hvI
    obtain ⟨e, he, hve, hnd, hlt2⟩ := hvI
    have hpos : 0 < α.allEdges.count e := Multiset.count_pos.mpr he
    change 0 < (α.edges1 + α.edges2).count e at hpos
    change (α.edges1 + α.edges2).count e < 2 at hlt2
    exact ⟨e, he, hve, hnd, by omega⟩
  let f (S : Finset (Fin α.numVerts)) : ℤ :=
    (S.card : ℤ) + ((S ∩ α.isolatedSet).card : ℤ) -
      ((edgesIn S α.edges1).card + 2 * (edgesIn S α.edges2).card : ℤ)
  let g (S : Finset (Fin α.numVerts)) : ℤ := if S ⊆ α.isolatedSet then 2 else 1
  have hcomp_prop : ∀ S ∈ C, f S ≤ g S ∧ (f S = g S ↔
      (∀ e ∈ edgesIn S E, E.count e ≤ 2) ∧
      (α.underlyingGraph.induce (S : Set _)).IsAcyclic ∧
      (∀ u v x y, u ∈ S → v ∈ S → x ∈ S → y ∈ S →
        α.multOneGraph.Adj u v → α.multOneGraph.Adj x y → α.multOneGraph.Reachable u x) ∧
      (edgesIn S α.edges2 = 0 ∧ ∀ e ∈ edgesIn S E, ¬ e.IsDiag)) := by
    intro S hS
    by_cases hsub : S ⊆ α.isolatedSet
    · obtain ⟨r, hrS⟩ := compOf_nonempty hS
      have hbfs := component_bfs_encoding (E₁ := α.edges1) (E₂ := α.edges2) hrS
        (compOf_reachable hS hrS) (compOf_closed hS) (Or.inr hsub) (hI_sub S hS)
        (fun v _ ↦ hI_compl_all v)
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hrS⟩
      have hinter_eq : (S.erase r) ∩ α.isolatedSet = S.erase r :=
        Finset.inter_eq_left.mpr (Finset.Subset.trans (Finset.erase_subset r S) hsub)
      have hinter_full : S ∩ α.isolatedSet = S := Finset.inter_eq_left.mpr hsub
      rw [hinter_eq, Finset.card_erase_of_mem hrS] at hbfs
      have hg_eq : g S = 2 := by dsimp only [g]; simp only [hsub, ↓reduceIte]
      have hfg_le : f S ≤ g S := by
        dsimp only [f]; rw [hg_eq, hinter_full]; omega
      have hfg_eq : f S = g S ↔
          (S.card - 1) + (S.card - 1) =
            (edgesIn S α.edges1).card + 2 * (edgesIn S α.edges2).card := by
        dsimp only [f]; rw [hg_eq, hinter_full]; omega
      refine ⟨hfg_le, hfg_eq.trans (hbfs.2.trans ?_)⟩
      have hnoM1 : ∀ u v, u ∈ S → v ∈ S → ¬ α.multOneGraph.Adj u v := by
        intro u v huS _ hadj
        have huI : u ∈ α.isolatedSet := hsub huS
        have hcnt1 : (α.edges1 + α.edges2).count s(u, v) = 1 := hadj.2
        have hpos : 0 < (α.edges1 + α.edges2).count s(u, v) := by omega
        rcases hI_sub S hS u huS huI s(u, v) (Multiset.count_pos.mp hpos)
            (Sym2.mem_mk_left u v) with hd | hc
        · exact hadj.1 (Sym2.mk_isDiag_iff.mp hd)
        · omega
      have hrI : r ∈ α.isolatedSet := hsub hrS
      exact ⟨fun ⟨h1, h2, _, h4⟩ ↦
        ⟨h1, h2, fun u v _ _ huS hvS _ _ huv _ ↦ False.elim (hnoM1 u v huS hvS huv), h4⟩,
        fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, fun hrn ↦ False.elim (hrn hrI), h4⟩⟩
    · have hex : ∃ r ∈ S, r ∉ α.isolatedSet := by
        by_contra hall; push Not at hall; exact hsub hall
      obtain ⟨r, hrS, hr_notI⟩ := hex
      have hbfs := component_bfs_encoding (E₁ := α.edges1) (E₂ := α.edges2) hrS
        (compOf_reachable hS hrS) (compOf_closed hS) (Or.inl hr_notI) (hI_sub S hS)
        (fun v _ ↦ hI_compl_all v)
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hrS⟩
      have hinter_eq : (S.erase r) ∩ α.isolatedSet = S ∩ α.isolatedSet := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hxS⟩, hxI⟩ ↦ ⟨hxS, hxI⟩,
          fun ⟨hxS, hxI⟩ ↦ ⟨⟨fun hxr ↦ hr_notI (hxr ▸ hxI), hxS⟩, hxI⟩⟩
      rw [hinter_eq] at hbfs
      have hg_eq : g S = 1 := by dsimp only [g]; simp only [hsub, ↓reduceIte]
      have hfg_le : f S ≤ g S := by
        dsimp only [f]; rw [hg_eq]; omega
      have hfg_eq : f S = g S ↔
          (S.card - 1) + (S ∩ α.isolatedSet).card =
            (edgesIn S α.edges1).card + 2 * (edgesIn S α.edges2).card := by
        dsimp only [f]; rw [hg_eq]; omega
      refine ⟨hfg_le, hfg_eq.trans (hbfs.2.trans ?_)⟩
      have hr_adj : ∃ w ∈ S, α.multOneGraph.Adj r w := by
        obtain ⟨e, heE, hre, hnd, hcnt1⟩ := hI_compl_all r hr_notI
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
          rcases Sym2.mem_iff.mp hre with rfl | rfl
          · have hadj : α.multOneGraph.Adj r b := ⟨hab, hcnt1⟩
            exact ⟨b, compOf_closed hS r b hrS (multOneGraphOfEdges_le E hadj), hadj⟩
          · have hadj : α.multOneGraph.Adj r a := ⟨hab.symm, by rwa [Sym2.eq_swap]⟩
            exact ⟨a, compOf_closed hS r a hrS (multOneGraphOfEdges_le E hadj), hadj⟩
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, ?_, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, ?_, h4⟩⟩
      · intro u v x y huS hvS hxS hyS huv hxy
        exact (h3 hr_notI u v huS hvS huv).symm.trans (h3 hr_notI x y hxS hyS hxy)
      · intro _ u v huS hvS huv
        obtain ⟨w, hwS, hrw⟩ := hr_adj
        exact h3 r w u v hrS hwS huS hvS hrw huv
  have hsum_f : ∑ S ∈ C, f S = α.combExponent := by
    have hsum_V : ∑ S ∈ C, (S.card : ℤ) = (α.numVerts : ℤ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using sum_components_card E)
    have hsum_I : ∑ S ∈ C, ((S ∩ α.isolatedSet).card : ℤ) = (α.isolatedSet.card : ℤ) := by
      exact_mod_cast sum_components_inter_card E α.isolatedSet
    have hsum_E1 : ∑ S ∈ C, ((edgesIn S α.edges1).card : ℤ) = (α.edges1.card : ℤ) := by
      exact_mod_cast sum_components_edgesIn_card (Multiset.le_add_right α.edges1 α.edges2)
    have hsum_E2 : ∑ S ∈ C, ((edgesIn S α.edges2).card : ℤ) = (α.edges2.card : ℤ) := by
      exact_mod_cast sum_components_edgesIn_card (Multiset.le_add_left α.edges2 α.edges1)
    dsimp only [f]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_V, hsum_I, hsum_E1, hsum_E2]
    dsimp only [combExponent_eq, edgeWeight_eq]; omega
  have hsum_g : ∑ S ∈ C, g S = (α.numComponents + α.numIsolatedComponents : ℤ) := by
    have hsplit : ∀ S ∈ C, g S = 1 + (if S ⊆ α.isolatedSet then (1 : ℤ) else 0) :=
      fun S _ ↦ by dsimp only [g]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.sum_filter]
    simp [numComponents, numIsolatedComponents, C, E]
  have hall_eq_iff : α.combExponent = (α.numComponents + α.numIsolatedComponents : ℤ) ↔
      ∀ S ∈ C, f S = g S := by
    rw [← hsum_f, ← hsum_g]
    constructor
    · intro hsum_eq S hS
      by_contra hne
      have hlt : f S < g S := lt_of_le_of_ne (hcomp_prop S hS).1 hne
      have hstrict := Finset.sum_lt_sum (fun T hT ↦ (hcomp_prop T hT).1) ⟨S, hS, hlt⟩
      omega
    · intro hall; exact Finset.sum_congr rfl hall
  rw [hall_eq_iff]
  have hedge_in_comp : ∀ e ∈ E, ∃ S ∈ C, e ∈ edgesIn S E := by
    intro e heE
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨compOf E a, Finset.mem_image_of_mem _ (Finset.mem_univ a),
        mem_edgesIn_iff.mpr ⟨heE, all_mem_of_mem_component
          (compOf_closed (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
          heE (mem_compOf_self E a) (Sym2.mem_mk_left a b)⟩⟩
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e heE
      obtain ⟨S, hS, heS⟩ := hedge_in_comp e heE
      exact ((hcomp_prop S hS).2.mp (hall S hS)).1 e heS
    · rw [show α.underlyingGraph = simpleGraphOfEdges E from rfl,
        isAcyclic_iff_components_isAcyclic]
      intro S hS; exact ((hcomp_prop S hS).2.mp (hall S hS)).2.1
    · intro u v x y hux huv hxy
      let S := compOf E u
      have hS : S ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ u)
      have huS : u ∈ S := mem_compOf_self E u
      have hxS : x ∈ S := mem_compOf_iff.mpr hux
      have hvS : v ∈ S := compOf_closed hS u v huS (multOneGraphOfEdges_le E huv)
      have hyS : y ∈ S := compOf_closed hS x y hxS (multOneGraphOfEdges_le E hxy)
      exact ((hcomp_prop S hS).2.mp (hall S hS)).2.2.1 u v x y huS hvS hxS hyS huv hxy
    · rw [← Multiset.card_eq_zero,
        ← sum_components_edgesIn_card (Multiset.le_add_left α.edges2 α.edges1)]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [((hcomp_prop S hS).2.mp (hall S hS)).2.2.2.1, Multiset.card_zero]
    · intro e heE
      obtain ⟨S, hS, heS⟩ := hedge_in_comp e heE
      exact ((hcomp_prop S hS).2.mp (hall S hS)).2.2.2.2 e heS
  · rintro ⟨h1, h2, h3, h4, h5⟩ S hS
    rw [(hcomp_prop S hS).2]
    refine ⟨fun e heS ↦ h1 e (mem_edgesIn_iff.mp heS).1, ?_, ?_, ?_, ?_⟩
    · exact (isAcyclic_iff_components_isAcyclic E).mp h2 S hS
    · intro u v x y huS _ hxS _ huv hxy
      exact h3 u v x y (compOf_reachable hS huS x hxS) huv hxy
    · rw [h4]; simp [edgesIn]
    · intro e heS; exact h5 e (mem_edgesIn_iff.mp heS).1

/-- **Lemma `lem:scalar-nonnegligible`** (`app-scalars.tex:94-123`):
for any scalar diagram $\alpha$ with $c$ connected components, $c_I$ of which consist solely of
vertices in $I(\alpha)$, $n^{-(c+c_I)/2} Z_\alpha$ is either combinatorially negligible or
combinatorially order 1, and it is combinatorially order 1 iff conditions (i)–(iv) hold. -/
theorem scalar_nonnegligible (α : ScalarDiagram) :
    let m := α.numComponents + α.numIsolatedComponents
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(m : ℝ) / 2)
    (IsCombNegScalarTerm a α ∨ IsCombOrderOneScalarTerm a α) ∧
    (IsCombOrderOneScalarTerm a α ↔ α.IsOrderOneConditions) := by
  intro m a
  have hle := combExponent_le_components α
  have hiff := combExponent_eq_components_iff α
  have hord_iff : IsCombOrderOneScalarTerm a α ↔ α.combExponent = (m : ℤ) := by
    constructor
    · rintro ⟨m', ⟨C₁, C₂, hC₁, _, hbd⟩, hexp⟩
      have hm_eq : m' = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((1 / C₁) ^ 2))
          have hN1 : 1 ≤ N := by
            have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
            exact_mod_cast this.le
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
          have h1 := (hbd N hN1).1
          have hnn : 0 ≤ (N : ℝ) ^ (-(m : ℝ) / 2) := Real.rpow_nonneg hNpos.le _
          rw [abs_of_nonneg hnn] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le ((m : ℝ) / 2))
          rw [← mul_assoc, mul_comm ((N : ℝ) ^ ((m : ℝ) / 2)) C₁, mul_assoc,
            ← Real.rpow_add hNpos, ← Real.rpow_add hNpos] at hmul
          have hz : (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 := by ring
          have hd : (m : ℝ) / 2 + -(m' : ℝ) / 2 = ((m - m' : ℕ) : ℝ) / 2 := by
            rw [Nat.cast_sub hlt.le]; ring
          rw [hz, Real.rpow_zero, hd] at hmul
          have hpow : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (((m - m' : ℕ) : ℝ) / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_
            have : (1 : ℝ) ≤ ((m - m' : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
            linarith
          have hC1_le : C₁ * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 1 :=
            (mul_le_mul_of_nonneg_left hpow hC₁.le).trans hmul
          have hsqrt : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 1 / C₁ := by
            rw [le_div_iff₀ hC₁]; linarith
          have hsq : (N : ℝ) ≤ (1 / C₁) ^ 2 := by
            have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hsqrt 2
            have hlhs : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (N : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
            rwa [hlhs] at h2
          have : (1 / C₁) ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
          linarith
        · obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C₂ ^ 2))
          have hN1 : 1 ≤ N := by
            have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
            exact_mod_cast this.le
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
          have h2 := (hbd N hN1).2
          have hnn : 0 ≤ (N : ℝ) ^ (-(m : ℝ) / 2) := Real.rpow_nonneg hNpos.le _
          rw [abs_of_nonneg hnn] at h2
          have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hNpos.le ((m' : ℝ) / 2))
          rw [← mul_assoc, mul_comm ((N : ℝ) ^ ((m' : ℝ) / 2)) C₂, mul_assoc,
            ← Real.rpow_add hNpos, ← Real.rpow_add hNpos] at hmul
          have hz : (m' : ℝ) / 2 + -(m' : ℝ) / 2 = 0 := by ring
          have hd : (m' : ℝ) / 2 + -(m : ℝ) / 2 = ((m' - m : ℕ) : ℝ) / 2 := by
            rw [Nat.cast_sub hgt.le]; ring
          rw [hz, Real.rpow_zero, mul_one, hd] at hmul
          have hpow : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (((m' - m : ℕ) : ℝ) / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_
            have : (1 : ℝ) ≤ ((m' - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hgt
            linarith
          have hsqrt : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ C₂ := hpow.trans hmul
          have hsq : (N : ℝ) ≤ C₂ ^ 2 := by
            have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hsqrt 2
            have hlhs : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (N : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
            rwa [hlhs] at h3
          have : C₂ ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
          linarith
      subst hm_eq; exact hexp
    · intro hm; exact ⟨m, coeffThetaHalf_pow_neg_half m, hm⟩
  refine ⟨?_, hord_iff.trans hiff⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · left; exact ⟨m, coeffDecayHalf_pow_neg_half m, by omega⟩
  · right; exact hord_iff.mpr heq

end ScalarDiagram

end Papers.arxiv_2404_07881

