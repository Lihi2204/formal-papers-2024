module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.SplitDecompositionTree

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-!
# Complete Split Decompositions and Parity Graphs

This module proves the existence of complete (prime) split-decomposition trees for finite graphs,
completes Corollary 2 of Section 3, proves the Cicerone–Di Stefano
(1999) split-decomposition characterization of finite connected parity graphs into cliques and
bipartite graphs, and deduces Corollary 3 that every finite parity graph
is word-representable, following Section 3 of Tithi Dwary and K. V. Krishna,
*Word-Representability of Graphs with respect to Split Recomposition* (`arXiv:2401.01954v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01954.exists_complete_splitDecompTree`: every finite simple graph admits a
  complete (prime) split-decomposition tree.
- `Papers.arxiv_2401_01954.not_isWordRepresentable_iff_exists_prime_component`: existential
  form of Corollary 2.
- `Papers.arxiv_2401_01954.IsParityGraph.of_embedding`: parity graphs are hereditary under
  induced subgraphs.
- `Papers.arxiv_2401_01954.IsParityGraph.isBipartite_of_triangleFree`: every triangle-free
  finite parity graph is bipartite.
- `Papers.arxiv_2401_01954.IsParityGraph.exists_split_of_triangle`: every connected finite
  parity graph on at least four vertices containing a triangle admits a split.
- `Papers.arxiv_2401_01954.IsParityGraph.hasCliqueOrBipartiteSplitDecomp`: Cicerone–Di Stefano
  (1999) split decomposition of finite connected parity graphs into cliques and bipartite graphs.
- `Papers.arxiv_2401_01954.IsParityGraph.isWordRepresentable_of_connected`,
  `IsParityGraph.isWordRepresentable`: Corollary 3, proving that every finite parity graph is
  word-representable.

## Source correspondence

- Section 3 (`paper.tex`, lines 146–164): Corollary 2 and Corollary 3, together with the cited
  Cicerone–Di Stefano (1999) characterization of parity graphs via split decomposition.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section CompleteSplitDecomposition

universe u

private lemma card_splitCompLeft_lt {V : Type u} [Finite V] {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hsplit : IsSplit G V₁ V₂) :
    Nat.card (V₁ ⊕ Unit) < Nat.card V := by
  have : Finite V₁ := Subtype.finite
  have : Finite V₂ := Subtype.finite
  have heq : Nat.card (V₁ ⊕ V₂) = Nat.card V :=
    Nat.card_congr (splitRecomp_splitComp_iso hsplit).toEquiv
  rw [← heq, Nat.card_sum, Nat.card_sum]
  have hunit : Nat.card Unit = 1 := Nat.card_unique
  obtain ⟨a, ha, b, hb, hab⟩ := hsplit.nontrivial_right
  have hlt : 1 < Nat.card V₂ := by
    cases nonempty_fintype V₂
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩
  omega

private lemma card_splitCompRight_lt {V : Type u} [Finite V] {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hsplit : IsSplit G V₁ V₂) :
    Nat.card (V₂ ⊕ Unit) < Nat.card V :=
  card_splitCompLeft_lt hsplit.symm

private lemma exists_complete_splitDecompTree_aux :
    ∀ (n : ℕ) {V : Type u} [Finite V] (G : SimpleGraph V),
      Nat.card V = n → ∃ T : SplitDecompTree G, T.IsCompleteDecomp := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard
    by_cases hprime : IsPrimeGraph G
    · exact ⟨.leaf G, hprime⟩
    · have hex : ∃ V₁ V₂ : Set V, IsSplit G V₁ V₂ := by
        by_contra h
        push Not at h
        exact hprime h
      obtain ⟨V₁, V₂, hsplit⟩ := hex
      have : Finite V₁ := Subtype.finite
      have : Finite V₂ := Subtype.finite
      have hL : Nat.card (V₁ ⊕ Unit) < n := hcard ▸ card_splitCompLeft_lt hsplit
      have hR : Nat.card (V₂ ⊕ Unit) < n := hcard ▸ card_splitCompRight_lt hsplit
      obtain ⟨TL, hTL⟩ := ih _ hL (splitCompLeft G V₁ V₂) rfl
      obtain ⟨TR, hTR⟩ := ih _ hR (splitCompRight G V₁ V₂) rfl
      exact ⟨.node V₁ V₂ hsplit TL TR, hTL, hTR⟩

/-- Every finite simple graph admits a complete (prime) split-decomposition tree. -/
theorem exists_complete_splitDecompTree {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ T : SplitDecompTree G, T.IsCompleteDecomp :=
  exists_complete_splitDecompTree_aux (Nat.card V) G rfl

/-- Existential form of Corollary 2: every finite connected perfect
graph $G$ admits a complete split-decomposition tree whose prime components witness
non-word-representability of $G$. -/
theorem not_isWordRepresentable_iff_exists_prime_component {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hperf : G.IsPerfect) :
    ∃ T : SplitDecompTree G, T.IsCompleteDecomp ∧
      (¬ IsWordRepresentable G ↔ T.HasNonWordRepresentablePerfectLeaf) := by
  obtain ⟨T, hT⟩ := exists_complete_splitDecompTree G
  exact ⟨T, hT, T.not_isWordRepresentable_iff_prime hconn hperf⟩

end CompleteSplitDecomposition

section ParityGraphs

universe u

/-- Parity graphs are hereditary under induced subgraphs (graph embeddings). -/
theorem IsParityGraph.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsParityGraph H) : IsParityGraph G := by
  intro u v p q hp hq hp_ch hq_ch
  have hp' : (p.map f.toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact hp.support_nodup.map f.injective
  have hq' : (q.map f.toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact hq.support_nodup.map f.injective
  have hp'_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ (p.map f.toHom).length →
      ¬ H.Adj ((p.map f.toHom).getVert i) ((p.map f.toHom).getVert j) := by
    intro i j hij hj
    rw [Walk.length_map] at hj
    simp only [Walk.getVert_map, Embedding.coe_toHom, f.map_rel_iff]
    exact hp_ch i j hij hj
  have hq'_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ (q.map f.toHom).length →
      ¬ H.Adj ((q.map f.toHom).getVert i) ((q.map f.toHom).getVert j) := by
    intro i j hij hj
    rw [Walk.length_map] at hj
    simp only [Walk.getVert_map, Embedding.coe_toHom, f.map_rel_iff]
    exact hq_ch i j hij hj
  have h := hH (p.map f.toHom) (q.map f.toHom) hp' hq' hp'_ch hq'_ch
  simpa only [Walk.length_map] using h

private lemma walk_split_at {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), i ≤ p.length →
      ∃ (x : V) (p₁ : G.Walk u x) (p₂ : G.Walk x v),
        x = p.getVert i ∧ p₁.length = i ∧ p₂.length = p.length - i ∧
        ∀ k ≤ p₂.length, p₂.getVert k = p.getVert (i + k)
  | u, _, .nil, 0, _ => ⟨u, .nil, .nil, rfl, rfl, rfl, fun k hk ↦ by cases k <;> simp_all⟩
  | _, _, .nil, _ + 1, hi => by simp at hi
  | u, _, .cons hadj p, 0, _ =>
    ⟨u, .nil, .cons hadj p, rfl, rfl, by simp, fun k _ ↦ by simp⟩
  | u, _, .cons hadj p, i + 1, hi => by
    simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hi
    obtain ⟨x, p₁, p₂, hx, hlen₁, hlen₂, hget⟩ := walk_split_at p i hi
    refine ⟨x, .cons hadj p₁, p₂, ?_, ?_, ?_, ?_⟩
    · rw [hx, Walk.getVert_cons_succ]
    · simp [hlen₁]
    · simp [hlen₂]
    · intro k hk
      rw [hget k hk]
      have hidx : i + 1 + k = (i + k) + 1 := by omega
      rw [hidx, Walk.getVert_cons_succ]

/-- Every triangle-free parity graph is bipartite. -/
theorem IsParityGraph.isBipartite_of_triangleFree {V : Type*} {G : SimpleGraph V}
    (hpar : IsParityGraph G) (htf : ∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) :
    G.IsBipartite := by
  by_contra hnb
  obtain ⟨v₀, c, hc, hodd, hgirth⟩ := SimpleGraph.exists_oddGirth_eq_length hnb
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hlen3
  | @cons _ v₁ _ h01 c₁ =>
    cases c₁ with
    | nil => simp at hlen3
    | @cons _ v₂ _ h12 r =>
      have hr_len : r.length + 2 = (Walk.cons h01 (Walk.cons h12 r)).length := by simp
      have hr_pos : 1 ≤ r.length := by omega
      have hsup : (Walk.cons h01 (Walk.cons h12 r)).support.tail = v₁ :: r.support := rfl
      have hr_nodup : r.support.Nodup := (List.nodup_cons.mp (hsup ▸ hc.support_nodup)).2
      have hr_path : r.IsPath := by rw [Walk.isPath_def]; exact hr_nodup
      have hv2_ne_v0 : v₂ ≠ v₀ := by
        intro heq
        subst heq
        cases r with
        | nil => simp at hr_pos
        | cons h r' =>
          have hnd := hr_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.end_mem_support r')
      let q : G.Walk v₂ v₀ := .cons h12.symm (.cons h01.symm .nil)
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def]
        simp [q, h12.ne.symm, h01.ne.symm, hv2_ne_v0]
      have hq_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ q.length →
          ¬ G.Adj (q.getVert i) (q.getVert j) := by
        intro i j hij hj hadj
        have hi0 : i = 0 := by simp [q] at hj; omega
        have hj2 : j = 2 := by simp [q] at hj; omega
        subst hi0; subst hj2
        simp only [q, Walk.getVert_zero, Walk.getVert_cons_succ] at hadj
        exact htf v₀ v₁ v₂ ⟨h01, h12, hadj.symm⟩
      have hr_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ r.length →
          ¬ G.Adj (r.getVert i) (r.getVert j) := by
        intro i j hij hj hchord
        obtain ⟨a, r₁, r_rest, ha, hlen₁, hlen_rest, hget_rest⟩ := walk_split_at r i (by omega)
        have hji : j - i ≤ r_rest.length := by omega
        obtain ⟨b, r₂, r₃, hb, hlen₂, hlen₃, _⟩ := walk_split_at r_rest (j - i) hji
        have hb_eq : b = r.getVert j := by
          rw [hb, hget_rest (j - i) hji, Nat.add_sub_of_le (by omega)]
        have hchord' : G.Adj a b := ha.symm ▸ hb_eq.symm ▸ hchord
        let w₁ : G.Walk a a := .cons hchord' r₂.reverse
        let w₂ : G.Walk v₀ v₀ := .cons h01 (.cons h12 (r₁.append (.cons hchord' r₃)))
        have hw₁_len : w₁.length = 1 + (j - i) := by simp [w₁, hlen₂]; omega
        have hw₂_len : w₂.length = r.length + 3 - (j - i) := by
          simp only [w₂, Walk.length_cons, Walk.length_append, hlen₁, hlen₃, hlen_rest]
          omega
        have hw₁_lt : w₁.length < G.oddGirth := by rw [hgirth, ← hr_len]; omega
        have hw₂_lt : w₂.length < G.oddGirth := by rw [hgirth, ← hr_len]; omega
        rcases Nat.even_or_odd w₁.length with heven | hodd₁
        · have hodd₂ : Odd w₂.length := by
            rw [← hr_len] at hodd
            obtain ⟨m, hm⟩ := hodd
            obtain ⟨k, hk⟩ := heven
            refine ⟨m + 1 - k, ?_⟩
            omega
          exact not_lt_of_ge (w₂.oddGirth_le_length_of_odd hodd₂) hw₂_lt
        · exact not_lt_of_ge (w₁.oddGirth_le_length_of_odd hodd₁) hw₁_lt
      have heq_par := hpar r q hr_path hq_path hr_ch hq_ch
      have hr_odd : Odd r.length := by
        rw [← hr_len] at hodd
        obtain ⟨m, hm⟩ := hodd
        exact ⟨m - 1, by omega⟩
      have hr_mod : r.length % 2 = 1 := Nat.odd_iff.mp hr_odd
      have hq_mod : q.length % 2 = 0 := by simp [q]
      omega

private lemma walk_exists_adj_edge {V : Type*} {G : SimpleGraph V} {P : V → Prop} :
    ∀ {u v : V} (_ : G.Walk u v), P u → ¬ P v →
      ∃ a b : V, G.Reachable u a ∧ G.Adj a b ∧ P a ∧ ¬ P b
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, @Walk.cons _ _ _ w _ hadj p, hu, hv => by
    by_cases hw : P w
    · obtain ⟨a, b, hreach, hab, ha, hb⟩ := walk_exists_adj_edge p hw hv
      exact ⟨a, b, hadj.reachable.trans hreach, hab, ha, hb⟩
    · exact ⟨u, w, Reachable.refl _, hadj, hu, hw⟩

private lemma exists_boundary_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (_ : G.Walk u v) (hu : u ∉ S), v ∈ S →
      ∃ (d : (Sᶜ : Set V)) (s : S),
        (G.induce (Sᶜ : Set V)).Reachable ⟨u, hu⟩ d ∧ G.Adj d.1 s.1
  | _, _, .nil, hu, hv => absurd hv hu
  | u, _, @Walk.cons _ _ _ w _ hadj p, hu, hv => by
    by_cases hw : w ∈ S
    · exact ⟨⟨u, hu⟩, ⟨w, hw⟩, Reachable.refl _, hadj⟩
    · obtain ⟨d, s, hreach, hadj'⟩ := exists_boundary_of_walk p hw hv
      have hedge : (G.induce (Sᶜ : Set V)).Adj ⟨u, hu⟩ ⟨w, hw⟩ := hadj
      exact ⟨d, s, hedge.reachable.trans hreach, hadj'⟩

private lemma walk_concat_isPath {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (hadj : G.Adj v w) (hw : w ∉ p.support) :
    (p.concat hadj).IsPath := by
  rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
  exact ⟨hp.support_nodup, List.nodup_singleton w, fun x hx y hy heq ↦ by
    rw [List.mem_singleton.mp hy] at heq
    exact hw (heq ▸ hx)⟩

private lemma walk_getVert_concat_le {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hadj : G.Adj v w) {i : ℕ} (hi : i ≤ p.length) :
    (p.concat hadj).getVert i = p.getVert i := by
  rw [Walk.concat_eq_append, Walk.getVert_append]
  split_ifs with hlt
  · rfl
  · have heq : i = p.length := by omega
    subst heq
    simp [Walk.getVert_length]

private lemma walk_getVert_concat_last {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hadj : G.Adj v w) :
    (p.concat hadj).getVert (p.length + 1) = w := by
  have h : p.length + 1 = (p.concat hadj).length := by simp
  rw [h, Walk.getVert_length]

private lemma finite_connectedComponent {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk (fun c ↦ c.exists_rep)

/-- Every connected finite parity graph on at least four vertices containing a triangle admits a
split. -/
theorem IsParityGraph.exists_split_of_triangle {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hpar : IsParityGraph G) (hcard : 4 ≤ Nat.card V)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) :
    ∃ V₁ V₂ : Set V, IsSplit G V₁ V₂ := by
  classical
  cases nonempty_fintype V
  let HasThreeCoComps : Finset V → Prop :=
    fun T ↦ 3 ≤ Nat.card ((G.induce (T : Set V))ᶜ).ConnectedComponent
  have hnonempty_fam : (Finset.univ.filter HasThreeCoComps).Nonempty := by
    obtain ⟨a, b, c, hab, hbc, hac⟩ := htri
    let S₀ : Finset V := {a, b, c}
    refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    let H₀ := (G.induce (S₀ : Set V))ᶜ
    have : Finite H₀.ConnectedComponent := finite_connectedComponent H₀
    have hbot : ∀ x y : S₀, ¬ H₀.Adj x y := by
      intro x y hadj
      have hne : x.1 ≠ y.1 := fun h ↦ hadj.1 (Subtype.ext h)
      have hx : x.1 = a ∨ x.1 = b ∨ x.1 = c := by
        have hx' : x.1 ∈ S₀ := x.2
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx'
        exact hx'
      have hy : y.1 = a ∨ y.1 = b ∨ y.1 = c := by
        have hy' : y.1 ∈ S₀ := y.2
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hy'
        exact hy'
      have hGadj : G.Adj x.1 y.1 := by
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          rw [hx, hy] at hne ⊢
        · exact absurd rfl hne
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hne
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hne
      exact hadj.2 hGadj
    have hinj : Function.Injective H₀.connectedComponentMk := by
      intro x y hxy
      obtain ⟨p⟩ := ConnectedComponent.exact hxy
      cases p with
      | nil => rfl
      | cons h _ => exact absurd h (hbot _ _)
    have hcard_S₀ : 3 ≤ Nat.card S₀ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc.ne]
      · simp [hab.ne, hac.ne]
    exact hcard_S₀.trans (Nat.card_le_card_of_injective _ hinj)
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image _ Finset.card hnonempty_fam
  let H := (G.induce (S : Set V))ᶜ
  have : Finite H.ConnectedComponent := finite_connectedComponent H
  have : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hS3 : 3 ≤ Fintype.card H.ConnectedComponent := by
    have h := (Finset.mem_filter.mp hS_mem).2
    simpa only [HasThreeCoComps, Nat.card_eq_fintype_card] using h
  have hH_adj : ∀ x y : S, H.connectedComponentMk x ≠ H.connectedComponentMk y → G.Adj x.1 y.1 := by
    intro x y hne
    by_contra hnadj
    have hxy : x ≠ y := fun h ↦ hne (congrArg H.connectedComponentMk h)
    have hadjH : H.Adj x y := ⟨hxy, hnadj⟩
    exact hne (ConnectedComponent.sound hadjH.reachable)
  have hthree_comps : ∀ c₁ c₂ : H.ConnectedComponent,
      ∃ c₃ : H.ConnectedComponent, c₃ ≠ c₁ ∧ c₃ ≠ c₂ := by
    intro c₁ c₂
    have hcard_er : 1 ≤ ((Finset.univ.erase c₁).erase c₂).card := by
      have h1 : (Finset.univ.erase c₁).card = Fintype.card H.ConnectedComponent - 1 :=
        Finset.card_erase_of_mem (Finset.mem_univ c₁)
      have h2 : (Finset.univ.erase c₁).card - 1 ≤ ((Finset.univ.erase c₁).erase c₂).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase c₁).erase c₂).card)
    simp only [Finset.mem_erase] at hc₃
    exact ⟨c₃, hc₃.2.1, hc₃.1⟩
  have htwo_other_comps : ∀ c₀ : H.ConnectedComponent,
      ∃ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₀ ∧ c₂ ≠ c₀ ∧ c₁ ≠ c₂ := by
    intro c₀
    obtain ⟨c₁, hc₁, _⟩ := hthree_comps c₀ c₀
    obtain ⟨c₂, hc₂0, hc₂1⟩ := hthree_comps c₀ c₁
    exact ⟨c₁, c₂, hc₁, hc₂0, hc₂1.symm⟩
  -- Step 2: Case S = Finset.univ
  by_cases hSuniv : S = Finset.univ
  · let comp : V → H.ConnectedComponent :=
      fun v ↦ H.connectedComponentMk ⟨v, hSuniv ▸ Finset.mem_univ v⟩
    have hcomp_surj : Function.Surjective comp := by
      intro c
      obtain ⟨x, rfl⟩ := c.exists_rep
      exact ⟨x.1, rfl⟩
    have hcomp_adj : ∀ u v : V, comp u ≠ comp v → G.Adj u v := fun u v hne ↦
      hH_adj ⟨u, hSuniv ▸ Finset.mem_univ u⟩ ⟨v, hSuniv ▸ Finset.mem_univ v⟩ hne
    by_cases h4 : 4 ≤ Fintype.card H.ConnectedComponent
    · obtain ⟨c₁⟩ : Nonempty H.ConnectedComponent :=
        Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card H.ConnectedComponent)
      obtain ⟨c₂, c₃, hc₂1, hc₃1, hc₂3⟩ := htwo_other_comps c₁
      have hcard_rem : 1 ≤ (((Finset.univ.erase c₁).erase c₂).erase c₃).card := by
        have h1 : (Finset.univ.erase c₁).card = Fintype.card H.ConnectedComponent - 1 :=
          Finset.card_erase_of_mem (Finset.mem_univ c₁)
        have h2 : (Finset.univ.erase c₁).card - 1 ≤ ((Finset.univ.erase c₁).erase c₂).card :=
          Finset.pred_card_le_card_erase
        have h3 : ((Finset.univ.erase c₁).erase c₂).card - 1 ≤
            (((Finset.univ.erase c₁).erase c₂).erase c₃).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨c₄, hc₄⟩ := Finset.card_pos.mp
        (by omega : 0 < (((Finset.univ.erase c₁).erase c₂).erase c₃).card)
      simp only [Finset.mem_erase] at hc₄
      let V₁ : Set V := {v : V | comp v = c₁ ∨ comp v = c₂}
      let V₂ : Set V := V₁ᶜ
      obtain ⟨a₁, ha₁⟩ := hcomp_surj c₁
      obtain ⟨a₂, ha₂⟩ := hcomp_surj c₂
      obtain ⟨b₁, hb₁⟩ := hcomp_surj c₃
      obtain ⟨b₂, hb₂⟩ := hcomp_surj c₄
      refine ⟨V₁, V₂, Set.union_compl_self V₁, disjoint_compl_right, ?_, ?_, ?_⟩
      · exact ⟨a₁, Or.inl ha₁, a₂, Or.inr ha₂,
          fun h ↦ hc₂1 (ha₂.symm.trans ((congrArg comp h.symm).trans ha₁))⟩
      · refine ⟨b₁, ?_, b₂, ?_,
          fun h ↦ hc₄.1 (hb₂.symm.trans ((congrArg comp h.symm).trans hb₁))⟩
        · simp [V₂, V₁, hb₁, hc₃1, hc₂3.symm]
        · simp [V₂, V₁, hb₂, hc₄.2.2.1, hc₄.2.1]
      · intro x hx y hy
        apply hcomp_adj
        intro heq
        have hy1 : y ∈ V₁ := not_not.mp hy.1
        exact hx.1 (show comp x = c₁ ∨ comp x = c₂ from heq.symm ▸ hy1)
    · have hcard3 : Fintype.card H.ConnectedComponent = 3 := by omega
      have hcardV : 4 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨a, b, hab, hcomp_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt comp
        (by omega : Fintype.card H.ConnectedComponent < Fintype.card V)
      let c₀ := comp a
      let V₁ : Set V := {v : V | comp v = c₀}
      let V₂ : Set V := V₁ᶜ
      obtain ⟨c₁, c₂, hc₁0, hc₂0, hc₁2⟩ := htwo_other_comps c₀
      obtain ⟨b₁, hb₁⟩ := hcomp_surj c₁
      obtain ⟨b₂, hb₂⟩ := hcomp_surj c₂
      refine ⟨V₁, V₂, Set.union_compl_self V₁, disjoint_compl_right, ?_, ?_, ?_⟩
      · exact ⟨a, rfl, b, hcomp_eq.symm, hab⟩
      · refine ⟨b₁, ?_, b₂, ?_,
          fun h ↦ hc₁2 (hb₁.symm.trans ((congrArg comp h).trans hb₂))⟩
        · simp [V₂, V₁, hb₁, hc₁0]
        · simp [V₂, V₁, hb₂, hc₂0]
      · intro x hx y hy
        have hx' : comp x ≠ c₀ := hx.1
        have hy' : comp y = c₀ := by simpa [V₂, V₁] using hy.1
        exact hcomp_adj x y (hy' ▸ hx')
  -- Step 3: S ≠ Finset.univ
  · -- Step 3a: no d ∉ S is complete to two distinct co-components of H
    have h3a : ∀ d : V, d ∉ S → ∀ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₂ →
        (∀ x : S, H.connectedComponentMk x = c₁ → G.Adj d x.1) →
        (∀ x : S, H.connectedComponentMk x = c₂ → G.Adj d x.1) → False := by
      intro d hd c₁ c₂ hc₁2 hfull₁ hfull₂
      let S' : Finset V := insert d S
      let H' := (G.induce (S' : Set V))ᶜ
      have : Finite H'.ConnectedComponent := finite_connectedComponent H'
      have : Fintype H'.ConnectedComponent := Fintype.ofFinite H'.ConnectedComponent
      have hreach_stay : ∀ (c : H.ConnectedComponent),
          (∀ x : S, H.connectedComponentMk x = c → G.Adj d x.1) →
          ∀ (u v : S') (w : H'.Walk u v),
            (∃ hu : u.1 ∈ S, H.connectedComponentMk ⟨u.1, hu⟩ = c) →
            ∃ hv : v.1 ∈ S, H.connectedComponentMk ⟨v.1, hv⟩ = c := by
        intro c hfull u v w
        induction w with
        | nil => exact id
        | @cons u w' v hadj _ ih =>
          intro ⟨hu, huc⟩
          have hw_ne_d : w'.1 ≠ d := by
            intro hwd
            have hadjG : G.Adj d u.1 := hfull ⟨u.1, hu⟩ huc
            have hnotG : ¬ G.Adj u.1 w'.1 := hadj.2
            exact hnotG (hwd ▸ hadjG.symm)
          have hwS : w'.1 ∈ S := by
            have := Finset.mem_coe.mp w'.2
            simp only [S', Finset.mem_insert] at this
            exact this.resolve_left hw_ne_d
          have hadjH : H.Adj ⟨u.1, hu⟩ ⟨w'.1, hwS⟩ :=
            ⟨fun h ↦ hadj.1 (Subtype.ext (congrArg (Subtype.val : S → V) h)), hadj.2⟩
          exact ih ⟨hwS, (ConnectedComponent.sound hadjH.reachable).symm.trans huc⟩
      obtain ⟨x₁, hx₁⟩ := c₁.exists_rep
      obtain ⟨x₂, hx₂⟩ := c₂.exists_rep
      let y₁ : S' := ⟨x₁.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem x₁.2)⟩
      let y₂ : S' := ⟨x₂.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem x₂.2)⟩
      let yd : S' := ⟨d, Finset.mem_coe.mpr (Finset.mem_insert_self d S)⟩
      have hy₁_d : H'.connectedComponentMk y₁ ≠ H'.connectedComponentMk yd := by
        intro heq
        obtain ⟨w⟩ := ConnectedComponent.exact heq
        obtain ⟨hdS, _⟩ := hreach_stay c₁ hfull₁ y₁ yd w ⟨x₁.2, hx₁⟩
        exact hd hdS
      have hy₂_d : H'.connectedComponentMk y₂ ≠ H'.connectedComponentMk yd := by
        intro heq
        obtain ⟨w⟩ := ConnectedComponent.exact heq
        obtain ⟨hdS, _⟩ := hreach_stay c₂ hfull₂ y₂ yd w ⟨x₂.2, hx₂⟩
        exact hd hdS
      have hy₁_y₂ : H'.connectedComponentMk y₁ ≠ H'.connectedComponentMk y₂ := by
        intro heq
        obtain ⟨w⟩ := ConnectedComponent.exact heq
        obtain ⟨_, hc_eq⟩ := hreach_stay c₁ hfull₁ y₁ y₂ w ⟨x₁.2, hx₁⟩
        exact hc₁2 (hc_eq.symm.trans hx₂)
      have hS'3 : HasThreeCoComps S' := by
        let T : Finset H'.ConnectedComponent :=
          {H'.connectedComponentMk y₁, H'.connectedComponentMk y₂, H'.connectedComponentMk yd}
        have hTcard : T.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hy₂_d]
          · simp [hy₁_y₂, hy₁_d]
        change 3 ≤ Nat.card H'.ConnectedComponent
        rw [Nat.card_eq_fintype_card]
        exact hTcard ▸ Finset.card_le_univ T
      have hle := hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'3⟩)
      have hcardS' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hd
      omega
    -- Step 3b: mixed on c implies no simultaneous neighbor & non-neighbor outside c
    have h3b : ∀ d : V, d ∉ S → ∀ c : H.ConnectedComponent,
        (∃ x₁ : S, H.connectedComponentMk x₁ = c ∧ G.Adj d x₁.1) →
        (∃ x₂ : S, H.connectedComponentMk x₂ = c ∧ ¬ G.Adj d x₂.1) →
        ∀ y z : S, H.connectedComponentMk y ≠ c → H.connectedComponentMk z ≠ c →
          G.Adj d y.1 → ¬ G.Adj d z.1 → False := by
      intro d hd c ⟨x₁, hx₁, hadj₁⟩ ⟨x₂, hx₂, hnadj₂⟩ y z hyc hzc hdy hdz
      obtain ⟨w⟩ := ConnectedComponent.exact (hx₁.trans hx₂.symm)
      obtain ⟨u, v, hreach_u, huvH, hdu, hdv⟩ :=
        walk_exists_adj_edge (P := fun x : S ↦ G.Adj d x.1) w hadj₁ hnadj₂
      have hu_c : H.connectedComponentMk u = c :=
        (ConnectedComponent.sound hreach_u).symm.trans hx₁
      have hv_c : H.connectedComponentMk v = c :=
        (ConnectedComponent.sound huvH.reachable).symm.trans hu_c
      have hyv : G.Adj y.1 v.1 := hH_adj y v (hv_c.symm ▸ hyc)
      have huz : G.Adj u.1 z.1 := hH_adj u z (hu_c.symm ▸ hzc.symm)
      have hzv : G.Adj z.1 v.1 := hH_adj z v (hv_c.symm ▸ hzc)
      have huv_notG : ¬ G.Adj u.1 v.1 := huvH.2
      have huv_ne : u.1 ≠ v.1 := fun h ↦ huvH.1 (Subtype.ext h)
      let p : G.Walk d v.1 := .cons hdy (.cons hyv .nil)
      let q : G.Walk d v.1 := .cons hdu (.cons huz (.cons hzv .nil))
      have hp_path : p.IsPath := by
        rw [Walk.isPath_def]
        simp [p, hdy.ne, hyv.ne, show d ≠ v.1 from fun h ↦ hd (h ▸ v.2)]
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def]
        simp [q, hdu.ne, huz.ne, hzv.ne, huv_ne,
          show d ≠ z.1 from fun h ↦ hd (h ▸ z.2),
          show d ≠ v.1 from fun h ↦ hd (h ▸ v.2)]
      have hp_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ p.length →
          ¬ G.Adj (p.getVert i) (p.getVert j) := by
        intro i j hij hj
        have hi0 : i = 0 := by simp [p] at hj; omega
        have hj2 : j = 2 := by simp [p] at hj; omega
        subst hi0; subst hj2
        simpa [p] using hdv
      have hq_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ q.length →
          ¬ G.Adj (q.getVert i) (q.getVert j) := by
        intro i j hij hj
        have hcases : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
          simp [q] at hj; omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [q] using hdz
        · simpa [q] using hdv
        · simpa [q] using huv_notG
      have hlen_eq := hpar p q hp_path hq_path hp_ch hq_ch
      simp [p, q] at hlen_eq
    -- Step 3c: all S-neighbors of any d ∉ S lie in a single co-component
    have h3c : ∀ d : V, d ∉ S → ∀ x₁ x₂ : S, G.Adj d x₁.1 → G.Adj d x₂.1 →
        H.connectedComponentMk x₁ = H.connectedComponentMk x₂ := by
      intro d hd x₁ x₂ hx₁ hx₂
      by_contra hne
      let c₁ := H.connectedComponentMk x₁
      let c₂ := H.connectedComponentMk x₂
      by_cases hfull₁ : ∀ x : S, H.connectedComponentMk x = c₁ → G.Adj d x.1
      · have hnotfull₂ : ¬ ∀ x : S, H.connectedComponentMk x = c₂ → G.Adj d x.1 :=
          fun hfull₂ ↦ h3a d hd c₁ c₂ hne hfull₁ hfull₂
        push Not at hnotfull₂
        obtain ⟨w₂, hw₂_c, hw₂_nadj⟩ := hnotfull₂
        obtain ⟨c₃, hc₃1, hc₃2⟩ := hthree_comps c₁ c₂
        have hnotfull₃ : ¬ ∀ x : S, H.connectedComponentMk x = c₃ → G.Adj d x.1 :=
          fun hfull₃ ↦ h3a d hd c₁ c₃ hc₃1.symm hfull₁ hfull₃
        push Not at hnotfull₃
        obtain ⟨z, hz_c, hz_nadj⟩ := hnotfull₃
        exact h3b d hd c₂ ⟨x₂, rfl, hx₂⟩ ⟨w₂, hw₂_c, hw₂_nadj⟩ x₁ z hne (hz_c ▸ hc₃2) hx₁ hz_nadj
      · push Not at hfull₁
        obtain ⟨w₁, hw₁_c, hw₁_nadj⟩ := hfull₁
        by_cases hfull₂ : ∀ x : S, H.connectedComponentMk x = c₂ → G.Adj d x.1
        · obtain ⟨c₃, hc₃1, hc₃2⟩ := hthree_comps c₁ c₂
          have hnotfull₃ : ¬ ∀ x : S, H.connectedComponentMk x = c₃ → G.Adj d x.1 :=
            fun hfull₃ ↦ h3a d hd c₂ c₃ hc₃2.symm hfull₂ hfull₃
          push Not at hnotfull₃
          obtain ⟨z, hz_c, hz_nadj⟩ := hnotfull₃
          exact h3b d hd c₁ ⟨x₁, rfl, hx₁⟩ ⟨w₁, hw₁_c, hw₁_nadj⟩ x₂ z
            (Ne.symm hne) (hz_c ▸ hc₃1) hx₂ hz_nadj
        · push Not at hfull₂
          obtain ⟨z, hz_c, hz_nadj⟩ := hfull₂
          exact h3b d hd c₁ ⟨x₁, rfl, hx₁⟩ ⟨w₁, hw₁_c, hw₁_nadj⟩ x₂ z
            (Ne.symm hne) (hz_c ▸ Ne.symm hne) hx₂ hz_nadj
    -- Step 4: For each connected component of G[Sᶜ], all edges to S hit a single co-component
    let S_compl : Set V := (S : Set V)ᶜ
    let G_out := G.induce S_compl
    have h4_unique : ∀ (d₁ d₂ : S_compl), G_out.Reachable d₁ d₂ →
        ∀ x₁ x₂ : S, G.Adj d₁.1 x₁.1 → G.Adj d₂.1 x₂.1 →
          H.connectedComponentMk x₁ = H.connectedComponentMk x₂ := by
      by_contra hbad
      push Not at hbad
      let P : ℕ → Prop := fun k ↦
        ∃ (d₁ d₂ : S_compl) (w : G_out.Walk d₁ d₂) (x₁ x₂ : S),
          w.length = k ∧ G.Adj d₁.1 x₁.1 ∧ G.Adj d₂.1 x₂.1 ∧
          H.connectedComponentMk x₁ ≠ H.connectedComponentMk x₂
      have hexP : ∃ k, P k := by
        obtain ⟨d₁, d₂, ⟨w⟩, x₁, x₂, h1, h2, hne⟩ := hbad
        exact ⟨w.length, d₁, d₂, w, x₁, x₂, rfl, h1, h2, hne⟩
      let k := Nat.find hexP
      obtain ⟨d₁, d₂, w₀, x₁, x₂, hw₀_len, hd₁x₁, hd₂x₂, hc₁₂⟩ := Nat.find_spec hexP
      have hmin : ∀ m < k, ¬ P m := fun m hm ↦ Nat.find_min hexP hm
      let w := w₀.bypass
      have hw_path : w.IsPath := w₀.bypass_isPath
      have hw_len : w.length = k := by
        have hle : w.length ≤ k := w₀.length_bypass_le_length.trans_eq hw₀_len
        have hge : k ≤ w.length := Nat.find_min' hexP ⟨d₁, d₂, w, x₁, x₂, rfl, hd₁x₁, hd₂x₂, hc₁₂⟩
        omega
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have heq_d : d₁ = d₂ := Walk.eq_of_length_eq_zero (hw_len.trans hk0)
        exact hc₁₂ (h3c d₁.1 d₁.2 x₁ x₂ hd₁x₁ (heq_d ▸ hd₂x₂))
      have hw_chordless : ∀ i j : ℕ, i + 2 ≤ j → j ≤ k →
          ¬ G.Adj (w.getVert i).1 (w.getVert j).1 := by
        intro i j hij hj hadj
        obtain ⟨a, w₁, w_rest, ha, hlen₁, hlen_rest, hget_rest⟩ := walk_split_at w i (by omega)
        have hji : j - i ≤ w_rest.length := by omega
        obtain ⟨b, _, w₃, hb, _, hlen₃, _⟩ := walk_split_at w_rest (j - i) hji
        have hb_eq : b = w.getVert j := by
          rw [hb, hget_rest (j - i) hji, Nat.add_sub_of_le (by omega)]
        have hadj_out : G_out.Adj a b := ha.symm ▸ hb_eq.symm ▸ hadj
        let w_short : G_out.Walk d₁ d₂ := w₁.append (.cons hadj_out w₃)
        have hshort_len : w_short.length < k := by
          simp only [w_short, Walk.length_append, Walk.length_cons, hlen₁, hlen₃, hlen_rest, hw_len]
          omega
        exact hmin w_short.length hshort_len ⟨d₁, d₂, w_short, x₁, x₂, rfl, hd₁x₁, hd₂x₂, hc₁₂⟩
      have hw_intern : ∀ t : ℕ, 0 < t → t < k → ∀ s : S, ¬ G.Adj (w.getVert t).1 s.1 := by
        intro t ht0 htk s hadj
        obtain ⟨a, w₁, w₂, ha, hlen₁, hlen₂, _⟩ := walk_split_at w t (by omega)
        have hadj' : G.Adj a.1 s.1 := ha.symm ▸ hadj
        by_cases hcs : H.connectedComponentMk s = H.connectedComponentMk x₁
        · exact hmin w₂.length (by rw [hlen₂, hw_len]; omega)
            ⟨a, d₂, w₂, s, x₂, rfl, hadj', hd₂x₂, hcs.symm ▸ hc₁₂⟩
        · exact hmin w₁.length (by rw [hlen₁]; omega)
            ⟨d₁, a, w₁, x₁, s, rfl, hd₁x₁, hadj', Ne.symm hcs⟩
      have hd₁_not_x₂ : ¬ G.Adj d₁.1 x₂.1 :=
        fun h ↦ hc₁₂ (h3c d₁.1 d₁.2 x₁ x₂ hd₁x₁ h)
      obtain ⟨c₃, hc₃1, hc₃2⟩ :=
        hthree_comps (H.connectedComponentMk x₁) (H.connectedComponentMk x₂)
      obtain ⟨z, hz_c⟩ := c₃.exists_rep
      have hz_c' : H.connectedComponentMk z = c₃ := hz_c
      have hd₁_not_z : ¬ G.Adj d₁.1 z.1 :=
        fun h ↦ hc₃1 (hz_c'.symm.trans (h3c d₁.1 d₁.2 x₁ z hd₁x₁ h).symm)
      have hd₂_not_z : ¬ G.Adj d₂.1 z.1 :=
        fun h ↦ hc₃2 (hz_c'.symm.trans (h3c d₂.1 d₂.2 x₂ z hd₂x₂ h).symm)
      have hx₁x₂ : G.Adj x₁.1 x₂.1 := hH_adj x₁ x₂ hc₁₂
      have hx₁z : G.Adj x₁.1 z.1 := hH_adj x₁ z (hz_c'.symm ▸ hc₃1.symm)
      have hx₂z : G.Adj x₂.1 z.1 := hH_adj x₂ z (hz_c'.symm ▸ hc₃2.symm)
      let f : G_out ↪g G := Embedding.induce _
      have hf : ∀ x : S_compl, f.toHom x = x.1 := fun _ ↦ rfl
      let wG : G.Walk d₁.1 d₂.1 := (w.map f.toHom).copy (hf d₁) (hf d₂)
      have hwG_len : wG.length = k := by
        dsimp only [wG]
        rw [Walk.length_copy, Walk.length_map, hw_len]
      have hwG_getVert : ∀ i : ℕ, wG.getVert i = (w.getVert i).1 := fun i ↦ by
        dsimp only [wG]
        rw [Walk.getVert_copy, Walk.getVert_map]
        exact hf (w.getVert i)
      have hwG_path : wG.IsPath := by
        rw [Walk.isPath_def]
        dsimp only [wG]
        rw [Walk.support_copy, Walk.support_map]
        exact hw_path.support_nodup.map f.injective
      have hwG_notS : ∀ s : S, s.1 ∉ wG.support := by
        intro s hs
        dsimp only [wG] at hs
        rw [Walk.support_copy, Walk.support_map, List.mem_map] at hs
        obtain ⟨u, _, hu⟩ := hs
        exact u.2 (((hf u).symm.trans hu).symm ▸ s.2)
      -- First pair of chordless paths: between d₁.1 and x₂.1
      let p₁ : G.Walk d₁.1 x₂.1 := .cons hd₁x₁ (.cons hx₁x₂ .nil)
      let q₁ : G.Walk d₁.1 x₂.1 := wG.concat hd₂x₂
      have hp₁_path : p₁.IsPath := by
        rw [Walk.isPath_def]
        simp [p₁, hd₁x₁.ne, hx₁x₂.ne, show d₁.1 ≠ x₂.1 from fun h ↦ d₁.2 (h ▸ x₂.2)]
      have hp₁_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ p₁.length →
          ¬ G.Adj (p₁.getVert i) (p₁.getVert j) := by
        intro i j hij hj
        have hi0 : i = 0 := by simp [p₁] at hj; omega
        have hj2 : j = 2 := by simp [p₁] at hj; omega
        subst hi0; subst hj2
        simpa [p₁] using hd₁_not_x₂
      have hq₁_path : q₁.IsPath := walk_concat_isPath hwG_path hd₂x₂ (hwG_notS x₂)
      have hq₁_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ q₁.length →
          ¬ G.Adj (q₁.getVert i) (q₁.getVert j) := by
        intro i j hij hj
        have hq₁_len : q₁.length = k + 1 := by simp [q₁, hwG_len]
        rcases lt_or_eq_of_le (show j ≤ k + 1 by omega) with hlt | rfl
        · have hj' : j ≤ wG.length := by omega
          have hi' : i ≤ wG.length := by omega
          rw [walk_getVert_concat_le wG hd₂x₂ hi', walk_getVert_concat_le wG hd₂x₂ hj',
            hwG_getVert, hwG_getVert]
          exact hw_chordless i j hij (by omega)
        · have hi' : i ≤ wG.length := by omega
          rw [walk_getVert_concat_le wG hd₂x₂ hi', ← hwG_len, walk_getVert_concat_last wG hd₂x₂]
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · rw [Walk.getVert_zero]; exact hd₁_not_x₂
          · rw [hwG_getVert]; exact hw_intern i hi_pos (by omega) x₂
      have hpar₁ := hpar p₁ q₁ hp₁_path hq₁_path hp₁_ch hq₁_ch
      -- Second pair of chordless paths: between d₁.1 and z.1
      let p₂ : G.Walk d₁.1 z.1 := .cons hd₁x₁ (.cons hx₁z .nil)
      let q₂ : G.Walk d₁.1 z.1 := q₁.concat hx₂z
      have hp₂_path : p₂.IsPath := by
        rw [Walk.isPath_def]
        simp [p₂, hd₁x₁.ne, hx₁z.ne, show d₁.1 ≠ z.1 from fun h ↦ d₁.2 (h ▸ z.2)]
      have hp₂_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ p₂.length →
          ¬ G.Adj (p₂.getVert i) (p₂.getVert j) := by
        intro i j hij hj
        have hi0 : i = 0 := by simp [p₂] at hj; omega
        have hj2 : j = 2 := by simp [p₂] at hj; omega
        subst hi0; subst hj2
        simpa [p₂] using hd₁_not_z
      have hz_not_q₁ : z.1 ∉ q₁.support := by
        simp only [q₁, Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hwG_notS z, hx₂z.ne.symm⟩
      have hq₂_path : q₂.IsPath := walk_concat_isPath hq₁_path hx₂z hz_not_q₁
      have hq₂_ch : ∀ i j : ℕ, i + 2 ≤ j → j ≤ q₂.length →
          ¬ G.Adj (q₂.getVert i) (q₂.getVert j) := by
        intro i j hij hj
        have hq₁_len : q₁.length = k + 1 := by simp [q₁, hwG_len]
        have hq₂_len : q₂.length = k + 2 := by simp [q₂, hq₁_len]
        rcases lt_or_eq_of_le (show j ≤ k + 2 by omega) with hlt | rfl
        · have hj' : j ≤ q₁.length := by omega
          have hi' : i ≤ q₁.length := by omega
          rw [walk_getVert_concat_le q₁ hx₂z hi', walk_getVert_concat_le q₁ hx₂z hj']
          exact hq₁_ch i j hij hj'
        · have hi' : i ≤ q₁.length := by omega
          have hi_wG : i ≤ wG.length := by omega
          rw [walk_getVert_concat_le q₁ hx₂z hi',
            show k + 2 = q₁.length + 1 by omega, walk_getVert_concat_last q₁ hx₂z,
            walk_getVert_concat_le wG hd₂x₂ hi_wG]
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · rw [Walk.getVert_zero]; exact hd₁_not_z
          · rcases lt_or_eq_of_le (show i ≤ k by omega) with hi_lt | rfl
            · rw [hwG_getVert]; exact hw_intern i hi_pos hi_lt z
            · rw [← hwG_len, Walk.getVert_length]
              exact hd₂_not_z
      have hpar₂ := hpar p₂ q₂ hp₂_path hq₂_path hp₂_ch hq₂_ch
      have hlen_p₁ : p₁.length = 2 := rfl
      have hlen_p₂ : p₂.length = 2 := rfl
      have hlen_q₁ : q₁.length = k + 1 := by simp [q₁, hwG_len]
      have hlen_q₂ : q₂.length = k + 2 := by simp [q₂, hlen_q₁]
      omega
    -- Step 4b: Assign unique cOf(D) to every component D of G_out
    have h4_exists : ∀ D : G_out.ConnectedComponent,
        ∃ c : H.ConnectedComponent,
          ∀ d : S_compl, G_out.connectedComponentMk d = D →
            ∀ x : S, G.Adj d.1 x.1 → H.connectedComponentMk x = c := by
      intro D
      obtain ⟨d₀, rfl⟩ := D.exists_rep
      obtain ⟨c_any⟩ : Nonempty H.ConnectedComponent :=
        Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card H.ConnectedComponent)
      obtain ⟨s_any, _⟩ := c_any.exists_rep
      obtain ⟨w⟩ := hconn d₀.1 s_any.1
      obtain ⟨d_b, s_b, hreach_b, hadj_b⟩ := exists_boundary_of_walk w d₀.2 s_any.2
      refine ⟨H.connectedComponentMk s_b, fun d hd x hdx ↦ ?_⟩
      have hreach_d : G_out.Reachable d d_b :=
        (ConnectedComponent.exact hd).trans hreach_b
      exact h4_unique d d_b hreach_d x s_b hdx hadj_b
    choose cOf hcOf using h4_exists
    -- Step 5: Build the split
    have hex_out : ∃ d₀ : V, d₀ ∉ S := by
      by_contra hall
      push Not at hall
      exact hSuniv (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨d₀, hd₀⟩ := hex_out
    let c₀ : H.ConnectedComponent := cOf (G_out.connectedComponentMk ⟨d₀, hd₀⟩)
    let V₁ : Set V :=
      {v : V | (∃ hv : v ∈ S, H.connectedComponentMk ⟨v, hv⟩ = c₀) ∨
        (∃ hv : v ∉ S, cOf (G_out.connectedComponentMk ⟨v, hv⟩) = c₀)}
    let V₂ : Set V := V₁ᶜ
    refine ⟨V₁, V₂, Set.union_compl_self V₁, disjoint_compl_right, ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := c₀.exists_rep
      refine ⟨a.1, Or.inl ⟨a.2, ha⟩, d₀, Or.inr ⟨hd₀, rfl⟩, fun h ↦ hd₀ (h ▸ a.2)⟩
    · obtain ⟨c₁, c₂, hc₁0, hc₂0, hc₁2⟩ := htwo_other_comps c₀
      obtain ⟨b₁, hb₁⟩ := c₁.exists_rep
      obtain ⟨b₂, hb₂⟩ := c₂.exists_rep
      refine ⟨b₁.1, ?_, b₂.1, ?_, fun h ↦ hc₁2 (hb₁.symm.trans (by
        have hsub : b₁ = b₂ := Subtype.ext h
        rw [hsub, hb₂]))⟩
      · rintro (⟨hv, hcv⟩ | ⟨hv, _⟩)
        · exact hc₁0 (hb₁.symm.trans hcv)
        · exact hv b₁.2
      · rintro (⟨hv, hcv⟩ | ⟨hv, _⟩)
        · exact hc₂0 (hb₂.symm.trans hcv)
        · exact hv b₂.2
    · intro x hx y hy
      obtain ⟨hxV₁, u, huV₁, hux⟩ := hx
      obtain ⟨hyV₂, v, hvV₂, hvy⟩ := hy
      have hyV₁ : y ∈ V₁ := by simpa [V₂] using hyV₂
      have hxS : x ∈ S := by
        by_contra hxnot
        rcases huV₁ with ⟨huS, huc⟩ | ⟨hunot, huc⟩
        · have hc_eq : H.connectedComponentMk ⟨u, huS⟩ =
              cOf (G_out.connectedComponentMk ⟨x, hxnot⟩) :=
            hcOf _ ⟨x, hxnot⟩ rfl ⟨u, huS⟩ hux.symm
          exact hxV₁ (Or.inr ⟨hxnot, hc_eq.symm.trans huc⟩)
        · have hedge : G_out.Adj ⟨u, hunot⟩ ⟨x, hxnot⟩ := hux
          have hcomp_eq : G_out.connectedComponentMk ⟨x, hxnot⟩ =
              G_out.connectedComponentMk ⟨u, hunot⟩ :=
            (ConnectedComponent.sound hedge.reachable).symm
          exact hxV₁ (Or.inr ⟨hxnot, hcomp_eq ▸ huc⟩)
      have hyS : y ∈ S := by
        by_contra hynot
        have hyc : cOf (G_out.connectedComponentMk ⟨y, hynot⟩) = c₀ := by
          rcases hyV₁ with ⟨hyS', _⟩ | ⟨_, hyc⟩
          · exact absurd hyS' hynot
          · exact hyc
        by_cases hvS : v ∈ S
        · have hvc : H.connectedComponentMk ⟨v, hvS⟩ = c₀ :=
            (hcOf _ ⟨y, hynot⟩ rfl ⟨v, hvS⟩ hvy.symm).trans hyc
          exact hvV₂ (Or.inl ⟨hvS, hvc⟩)
        · have hedge : G_out.Adj ⟨v, hvS⟩ ⟨y, hynot⟩ := hvy
          have hcomp_eq : G_out.connectedComponentMk ⟨v, hvS⟩ =
              G_out.connectedComponentMk ⟨y, hynot⟩ :=
            ConnectedComponent.sound hedge.reachable
          exact hvV₂ (Or.inr ⟨hvS, hcomp_eq ▸ hyc⟩)
      have hxc : H.connectedComponentMk ⟨x, hxS⟩ ≠ c₀ :=
        fun h ↦ hxV₁ (Or.inl ⟨hxS, h⟩)
      have hyc : H.connectedComponentMk ⟨y, hyS⟩ = c₀ := by
        rcases hyV₁ with ⟨_, h⟩ | ⟨hnot, _⟩
        · exact h
        · exact absurd hyS hnot
      exact hH_adj ⟨x, hxS⟩ ⟨y, hyS⟩ (hyc.symm ▸ hxc)

private lemma hasCliqueOrBipartiteSplitDecomp_aux :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.Connected → IsParityGraph G → HasCliqueOrBipartiteSplitDecomp G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hconn hpar
    by_cases htop : G = ⊤
    · exact ⟨.leaf G, Or.inl htop⟩
    · by_cases hbip : G.IsBipartite
      · exact ⟨.leaf G, Or.inr hbip⟩
      · have htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
          by_contra htf
          push Not at htf
          exact hbip (hpar.isBipartite_of_triangleFree fun a b c ⟨hab, hbc, hac⟩ ↦
            htf a b c hab hbc hac)
        have hcard4 : 4 ≤ Nat.card V := by
          classical
          cases nonempty_fintype V
          rw [Nat.card_eq_fintype_card]
          by_contra hlt
          obtain ⟨a, b, c, hab, hbc, hac⟩ := htri
          let T : Finset V := {a, b, c}
          have hTcard : T.card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hbc.ne]
            · simp [hab.ne, hac.ne]
          have hTuniv : T = Finset.univ :=
            Finset.eq_univ_of_card T (by have := Finset.card_le_univ T; omega)
          apply htop
          ext u v
          simp only [top_adj]
          refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
          have hu : u = a ∨ u = b ∨ u = c := by
            have := hTuniv ▸ Finset.mem_univ u
            simpa [T] using this
          have hv : v = a ∨ v = b ∨ v = c := by
            have := hTuniv ▸ Finset.mem_univ v
            simpa [T] using this
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact hab
          · exact hac
          · exact hab.symm
          · exact absurd rfl huv
          · exact hbc
          · exact hac.symm
          · exact hbc.symm
          · exact absurd rfl huv
        obtain ⟨V₁, V₂, hsplit⟩ := hpar.exists_split_of_triangle hconn hcard4 htri
        have : Finite V₁ := Subtype.finite
        have : Finite V₂ := Subtype.finite
        obtain ⟨b₀, hb₀⟩ := hsplit.openNeighbors_left_nonempty hconn
        obtain ⟨a₀, ha₀⟩ := hsplit.openNeighbors_right_nonempty hconn
        have hparL : IsParityGraph (splitCompLeft G V₁ V₂) :=
          hpar.of_embedding ((splitCompLeft_iso_induce hsplit hb₀).toEmbedding.trans
            (Embedding.induce _))
        have hparR : IsParityGraph (splitCompRight G V₁ V₂) :=
          hpar.of_embedding ((splitCompRight_iso_induce hsplit ha₀).toEmbedding.trans
            (Embedding.induce _))
        have hL : Nat.card (V₁ ⊕ Unit) < n := hcard ▸ card_splitCompLeft_lt hsplit
        have hR : Nat.card (V₂ ⊕ Unit) < n := hcard ▸ card_splitCompRight_lt hsplit
        obtain ⟨TL, hTL⟩ := ih _ hL rfl (hsplit.connected_splitCompLeft hconn) hparL
        obtain ⟨TR, hTR⟩ := ih _ hR rfl (hsplit.connected_splitCompRight hconn) hparR
        exact ⟨.node V₁ V₂ hsplit TL TR, hTL, hTR⟩

/-- **Cicerone–Di Stefano (1999)**: every finite connected parity graph admits a split
decomposition whose components are cliques and bipartite graphs. -/
theorem IsParityGraph.hasCliqueOrBipartiteSplitDecomp {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hpar : IsParityGraph G) :
    HasCliqueOrBipartiteSplitDecomp G :=
  hasCliqueOrBipartiteSplitDecomp_aux (Nat.card V) rfl hconn hpar

/-- **Corollary 3 (`\label{parity_graphs}`, connected case)**: every finite connected parity graph
is word-representable. -/
theorem IsParityGraph.isWordRepresentable_of_connected {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hpar : IsParityGraph G) :
    IsWordRepresentable G :=
  isWordRepresentable_of_hasCliqueOrBipartiteSplitDecomp hconn
    (hpar.hasCliqueOrBipartiteSplitDecomp hconn)

private lemma isWordRepresentable_of_cut {V : Type*} [Finite V] {G : SimpleGraph V}
    {C : Set V} (hcut : ∀ u v : V, u ∈ C → v ∉ C → ¬ G.Adj u v)
    (hC : IsWordRepresentable (G.induce C))
    (hCc : IsWordRepresentable (G.induce (Cᶜ : Set V))) :
    IsWordRepresentable G := by
  classical
  have : Finite C := Subtype.finite
  have : Finite (Cᶜ : Set V) := Subtype.finite
  obtain ⟨k₁, hk₁⟩ := hC.exists_isKWordRepresentable
  obtain ⟨k₂, hk₂⟩ := hCc.exists_isKWordRepresentable
  let t : ℕ := max 2 (max k₁ k₂)
  obtain ⟨_, u₁, hu₁_unif, hu₁_mem, hu₁_alt⟩ := hk₁.of_le (show k₁ ≤ t by omega)
  obtain ⟨_, u₂, hu₂_unif, hu₂_mem, hu₂_alt⟩ := hk₂.of_le (show k₂ ≤ t by omega)
  let w : List V := u₁.map Subtype.val ++ u₂.map Subtype.val
  have hnot_alt_cross : ∀ a b : V, a ∈ C → b ∉ C → ¬ Alternates w a b := by
    intro a b ha hb
    let l : List V := subword (u₁.map Subtype.val) {a, b}
    have hl_all : ∀ x ∈ l, x = a := by
      intro x hx
      obtain ⟨hx1, hxab⟩ := mem_subword_iff.mp hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx1
      rcases hxab with hxa | hxb
      · exact hxa
      · exact absurd (hxb ▸ y.2) hb
    have hl_count : l.count a = t := by
      rw [count_subword_of_mem _ (by simp)]
      have hcm : (u₁.map Subtype.val).count a = @List.count C instBEqOfDecidableEq ⟨a, ha⟩ u₁ := by
        rw [List.count_eq_countP, @List.count_eq_countP _ instBEqOfDecidableEq, List.countP_map]
        congr 1
        ext ⟨x, hx⟩
        simp
      rw [hcm]
      exact isKUniform_iff.mp hu₁_unif ⟨a, ha⟩
    have hl_len : 2 ≤ l.length := by
      have hle : l.count a ≤ l.length := List.count_le_length
      omega
    cases hl : l with
    | nil => simp [hl] at hl_len
    | cons x xs =>
      cases xs with
      | nil => simp [hl] at hl_len
      | cons y ys =>
        have hxa : x = a := hl_all x (by simp [hl])
        have hya : y = a := hl_all y (by simp [hl])
        rw [hxa, hya] at hl
        apply not_alternates_of_infix_pair (x := a)
        refine ⟨[], ys ++ subword (u₂.map Subtype.val) {a, b}, ?_⟩
        change a :: a :: (ys ++ subword (u₂.map Subtype.val) {a, b}) = subword w {a, b}
        rw [← List.cons_append, ← List.cons_append, ← hl]
        exact (subword_append (u₁.map Subtype.val) (u₂.map Subtype.val) {a, b}).symm
  refine ⟨w, fun v ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases hv : v ∈ C
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨v, hv⟩, hu₁_mem ⟨v, hv⟩, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨v, hv⟩, hu₂_mem ⟨v, hv⟩, rfl⟩)
  · by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
    · have hsub2 : subword (u₂.map Subtype.val) {a, b} = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro x hx
        obtain ⟨hx2, hxab⟩ := mem_subword_iff.mp hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx2
        rcases hxab with rfl | rfl
        · exact y.2 ha
        · exact y.2 hb
      have hsub : subword w {a, b} = subword (u₁.map Subtype.val) {a, b} := by
        change subword (u₁.map Subtype.val ++ u₂.map Subtype.val) {a, b} = _
        rw [subword_append, hsub2, List.append_nil]
      rw [alternates_iff_of_subword_eq hsub]
      have halt_eq : Alternates (u₁.map Subtype.val) a b ↔
          Alternates u₁ ⟨a, ha⟩ ⟨b, hb⟩ :=
        alternates_map_iff Subtype.val_injective (w := u₁) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
      rw [halt_eq]
      have hne : (⟨a, ha⟩ : C) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
      exact hu₁_alt ⟨a, ha⟩ ⟨b, hb⟩ hne
    · exact ⟨fun h ↦ absurd h (hcut a b ha hb), fun h ↦ absurd h (hnot_alt_cross a b ha hb)⟩
    · rw [adj_comm, alternates_comm]
      exact ⟨fun h ↦ absurd h (hcut b a hb ha), fun h ↦ absurd h (hnot_alt_cross b a hb ha)⟩
    · have hsub1 : subword (u₁.map Subtype.val) {a, b} = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro x hx
        obtain ⟨hx1, hxab⟩ := mem_subword_iff.mp hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx1
        rcases hxab with rfl | rfl
        · exact ha y.2
        · exact hb y.2
      have hsub : subword w {a, b} = subword (u₂.map Subtype.val) {a, b} := by
        change subword (u₁.map Subtype.val ++ u₂.map Subtype.val) {a, b} = _
        rw [subword_append, hsub1, List.nil_append]
      rw [alternates_iff_of_subword_eq hsub]
      have halt_eq : Alternates (u₂.map Subtype.val) a b ↔
          Alternates u₂ ⟨a, ha⟩ ⟨b, hb⟩ :=
        alternates_map_iff Subtype.val_injective (w := u₂) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
      rw [halt_eq]
      have hne : (⟨a, ha⟩ : (Cᶜ : Set V)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
      exact hu₂_alt ⟨a, ha⟩ ⟨b, hb⟩ hne

private lemma isWordRepresentable_aux :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → IsParityGraph G → IsWordRepresentable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hpar
    by_cases hempty : IsEmpty V
    · exact ⟨[], fun v ↦ isEmptyElim v, fun a ↦ isEmptyElim a⟩
    · rw [not_isEmpty_iff] at hempty
      have : Nonempty V := hempty
      by_cases hconn : G.Connected
      · exact hpar.isWordRepresentable_of_connected hconn
      · obtain ⟨v₀⟩ := hempty
        let C : Set V := {v : V | G.Reachable v₀ v}
        have hv₀ : v₀ ∈ C := Reachable.refl v₀
        have hex_out : ∃ v₁ : V, v₁ ∉ C := by
          by_contra hall
          push Not at hall
          apply hconn
          refine Connected.mk fun u v ↦ (hall u).symm.trans (hall v)
        obtain ⟨v₁, hv₁⟩ := hex_out
        have hcut : ∀ u v : V, u ∈ C → v ∉ C → ¬ G.Adj u v :=
          fun u v hu hv hadj ↦ hv (hu.trans hadj.reachable)
        have : Finite C := Subtype.finite
        have : Finite (Cᶜ : Set V) := Subtype.finite
        have hltC : Nat.card C < n := by
          classical
          cases nonempty_fintype V
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have hss : Finset.univ.filter (· ∈ C) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
            have : v₁ ∈ Finset.univ.filter (· ∈ C) := h.symm ▸ Finset.mem_univ v₁
            exact hv₁ (Finset.mem_filter.mp this).2
          have hcardC : Fintype.card C = (Finset.univ.filter (· ∈ C)).card :=
            Fintype.card_subtype (· ∈ C)
          rw [hcardC]
          exact Finset.card_lt_card hss
        have hltCc : Nat.card (Cᶜ : Set V) < n := by
          classical
          cases nonempty_fintype V
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have hss : Finset.univ.filter (· ∉ C) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
            have : v₀ ∈ Finset.univ.filter (· ∉ C) := h.symm ▸ Finset.mem_univ v₀
            exact (Finset.mem_filter.mp this).2 hv₀
          have hcardCc : Fintype.card (Cᶜ : Set V) = (Finset.univ.filter (· ∉ C)).card :=
            Fintype.card_subtype (· ∉ C)
          rw [hcardCc]
          exact Finset.card_lt_card hss
        have hrepC : IsWordRepresentable (G.induce C) :=
          ih _ hltC rfl (hpar.of_embedding (Embedding.induce C))
        have hrepCc : IsWordRepresentable (G.induce (Cᶜ : Set V)) :=
          ih _ hltCc rfl (hpar.of_embedding (Embedding.induce (Cᶜ : Set V)))
        exact isWordRepresentable_of_cut hcut hrepC hrepCc

/-- **Corollary 3**: every finite parity graph (not necessarily
connected) is word-representable. -/
theorem IsParityGraph.isWordRepresentable {V : Type u} [Finite V] {G : SimpleGraph V}
    (hpar : IsParityGraph G) : IsWordRepresentable G :=
  isWordRepresentable_aux (Nat.card V) rfl hpar

end ParityGraphs

end Papers.arxiv_2401_01954
