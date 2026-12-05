module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atílio Gomes Luiz, Francisco Anderson Silva
   Vieira, "Independent [k]-Roman Domination on Graphs", arXiv:2406.11688 (v1),
   https://arxiv.org/abs/2406.11688v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Construction of Generalized Blanuša Snarks

Formalization of the snark predicate and the recursive block construction of the two infinite
families $\mathfrak{B}^1 = \{B_1^1, B_2^1, \dots\}$ and $\mathfrak{B}^2 = \{B_1^2, B_2^2, \dots\}$
of generalized Blanuša snarks from the opening of Section 4 of Atílio G.
Luiz and Francisco Anderson Silva Vieira, *Independent `[k]`-Roman Domination on Graphs*
(`arXiv:2406.11688v1`), under standard Lean axioms.

## Main declarations

- **Snark predicate**: `IsSnark`, `isSnark_iff`, `Iso.isSnark_iff`, `not_isSnark_top_fin_four`.
- **Construction blocks and link graph**: `blanusaA`, `blanusaB`, `blanusaC`, `blanusaD`,
  `blanusaX`, `blanusaY`, `blanusaW`, `blanusaZ`, `blanusaBlock01Edges`, `blanusaBlock01`,
  `blanusaBlock02Edges`, `blanusaBlock02`, `blanusaBlock0`, `blanusaBlockLEdges`, `blanusaBlockL`,
  `blanusaLinkGraph`.
- **Generalized Blanuša snarks**: `BlanusaVert`, `card_blanusaVert`, `blanusaSnark`,
  `blanusaPrevEmb`, `blanusaLinkEmb`, `blanusaRecEquiv`, `blanusaOutEdges`, `blanusaInEdges`,
  `blanusaSnark_eq_sup_of_three_le`, `isRegularOfDegree_blanusaSnark`, `maxDegree_blanusaSnark`,
  `connected_blanusaSnark`.

## Source correspondence

- `main.tex`, Section 4:
  - Line 503: `IsSnark`.
  - Lines 508–591, Figure 5: `blanusaBlock01`, `blanusaBlock02`,
    `blanusaBlock0`, `blanusaBlockL`.
  - Lines 594–869, Figures 6–8: `BlanusaVert`, `blanusaLinkGraph`, `blanusaSnark`,
    `blanusaOutEdges`, `blanusaInEdges`, `blanusaSnark_eq_sup_of_three_le`,
    `isRegularOfDegree_blanusaSnark`, `connected_blanusaSnark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11688

open SimpleGraph

/-! ### 1. Snarks -/

section Snark

variable {V W : Type*}

/-- A locally finite simple graph `G` is a **snark** if `G` is connected, `3`-regular, bridgeless,
and its line graph is not properly `3`-colorable (no proper `3`-edge-coloring exists). -/
def IsSnark (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧
    ¬ G.lineGraph.Colorable 3

lemma isSnark_def (G : SimpleGraph V) [G.LocallyFinite] :
    IsSnark G = (G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧
      ¬ G.lineGraph.Colorable 3) := rfl

@[grind =] lemma isSnark_iff {G : SimpleGraph V} [G.LocallyFinite] :
    IsSnark G ↔ G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧
      ¬ G.lineGraph.Colorable 3 := Iff.rfl

lemma IsSnark.connected {G : SimpleGraph V} [G.LocallyFinite] (h : IsSnark G) : G.Connected := h.1
lemma IsSnark.isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite] (h : IsSnark G) :
    G.IsRegularOfDegree 3 := h.2.1
lemma IsSnark.not_isBridge {G : SimpleGraph V} [G.LocallyFinite] (h : IsSnark G) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ¬ G.IsBridge e := h.2.2.1 e he
lemma IsSnark.not_colorable_lineGraph {G : SimpleGraph V} [G.LocallyFinite] (h : IsSnark G) :
    ¬ G.lineGraph.Colorable 3 := h.2.2.2

private lemma isBridge_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V} :
    H.IsBridge s(e u, e v) ↔ G.IsBridge s(u, v) := by
  simp only [isBridge_iff_forall_walk_mem_edges]
  refine ⟨fun h p ↦ ?_, fun h q ↦ ?_⟩
  · have hmem := h (p.map e.toHom)
    rw [Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e', he', hEq⟩ := hmem
    have htarget : Sym2.map e s(u, v) = s(e u, e v) := rfl
    exact Sym2.map.injective e.injective (hEq.trans htarget.symm) ▸ he'
  · let q' : G.Walk u v := (q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    have hmem := h q'
    rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e', he', hEq⟩ := hmem
    have htarget : Sym2.map e.symm s(e u, e v) = s(u, v) := by simp
    exact Sym2.map.injective e.symm.injective (hEq.trans htarget.symm) ▸ he'

private lemma degree_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (v : V) :
    G.degree v = H.degree (e v) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.mapNeighborSet v)

/-- Graph isomorphisms preserve and reflect the snark property. -/
theorem Iso.isSnark_iff {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) : IsSnark G ↔ IsSnark H := by
  refine and_congr e.connected_iff (and_congr ?_ (and_congr ?_ ?_))
  · refine ⟨fun h w ↦ ?_, fun h v ↦ (degree_eq_of_iso e v).trans (h (e v))⟩
    have hdeg := (degree_eq_of_iso e (e.symm w)).symm.trans (h (e.symm w))
    rwa [e.apply_symm_apply] at hdeg
  · refine ⟨fun h edge hedge ↦ ?_, fun h edge hedge ↦ ?_⟩
    · refine Sym2.ind (fun x y hxy ↦ ?_) edge hedge
      have hadj : G.Adj (e.symm x) (e.symm y) := e.symm.map_adj_iff.mpr (H.mem_edgeSet.mp hxy)
      intro hb
      have hb' : H.IsBridge s(e (e.symm x), e (e.symm y)) := by simpa using hb
      exact h _ (G.mem_edgeSet.mpr hadj) ((isBridge_map_iff e).mp hb')
    · refine Sym2.ind (fun u v huv ↦ ?_) edge hedge
      intro hb
      exact h s(e u, e v) (H.mem_edgeSet.mpr (e.map_adj_iff.mpr (G.mem_edgeSet.mp huv)))
        ((isBridge_map_iff e).mpr hb)
  · exact not_congr ⟨fun ⟨c⟩ ↦ ⟨c.comp e.lineGraph.symm.toHom⟩,
      fun ⟨c⟩ ↦ ⟨c.comp e.lineGraph.toHom⟩⟩

private def k4EdgeColorPair (u v : Fin 4) : Fin 3 :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 0
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 1
  else 2

private lemma k4EdgeColorPair_symm (u v : Fin 4) :
    k4EdgeColorPair u v = k4EdgeColorPair v u := by
  revert u v; decide

private lemma k4EdgeColorPair_ne : ∀ a : Fin 4, ∀ b c d : Fin 4,
    a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) →
      (a = c ∨ a = d ∨ b = c ∨ b = d) → k4EdgeColorPair a b ≠ k4EdgeColorPair c d := by
  intro a; fin_cases a <;> decide

/-- The complete graph $K_4$ is connected, `3`-regular, and bridgeless, yet not a snark because its
line graph admits a proper `3`-coloring by opposite-edge matchings. -/
theorem not_isSnark_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (∀ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet, ¬ (⊤ : SimpleGraph (Fin 4)).IsBridge e) ∧
      ¬ IsSnark (⊤ : SimpleGraph (Fin 4)) := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected :=
    Connected.mk fun u v ↦ by
      by_cases h : u = v
      · exact h ▸ Reachable.refl u
      · exact Adj.reachable h
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by fin_cases v <;> decide
  have hex_third : ∀ u v : Fin 4, ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by decide
  have hbr : ∀ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet, ¬ (⊤ : SimpleGraph (Fin 4)).IsBridge e := by
    intro e he
    refine Sym2.ind (fun u v _ hb ↦ ?_) e he
    rw [isBridge_iff, reachable_deleteEdges_iff_exists_walk] at hb
    obtain ⟨w, hw1, hw2⟩ := hex_third u v
    refine hb ⟨Walk.cons hw1.symm (Walk.cons hw2 Walk.nil), ?_⟩
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, Sym2.eq_iff]
    exact ⟨⟨fun h ↦ hw2 h.2.symm, fun h ↦ hw1 h.1.symm⟩,
      ⟨fun h ↦ hw1 h.1.symm, fun h ↦ hw2 h.2.symm⟩⟩
  have hcol : (⊤ : SimpleGraph (Fin 4)).lineGraph.Colorable 3 := by
    let colEdge : Sym2 (Fin 4) → Fin 3 := Sym2.lift ⟨k4EdgeColorPair, k4EdgeColorPair_symm⟩
    refine ⟨Coloring.mk (fun e ↦ colEdge e.1) ?_⟩
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hadj
    rw [lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, w, hw1, hw2⟩ := hadj
    revert he₁ he₂ hne hw1 hw2
    refine Sym2.ind (fun a b ↦ Sym2.ind (fun c d ↦ ?_) e₂) e₁
    intro hab hcd hne' hw1 hw2
    have hne_pair : s(a, b) ≠ s(c, d) := fun h ↦ hne' (Subtype.ext h)
    have hshare : a = c ∨ a = d ∨ b = c ∨ b = d := by
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with rfl | rfl
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
    exact k4EdgeColorPair_ne a b c d (by simpa using hab) (by simpa using hcd) hne_pair hshare
  exact ⟨hconn, hreg, hbr, fun hs ↦ hs.not_colorable_lineGraph hcol⟩

end Snark

/-! ### 2. Construction Blocks $B_0^1$, $B_0^2$, $L$, and Link Graph $LG_i$ -/

section Blocks

/-- Border vertex $a$ (`0 : Fin 10`) in construction blocks $B_0^1$ and $B_0^2$. -/
abbrev blanusaA : Fin 10 := 0

lemma blanusaA_def : blanusaA = 0 := rfl

/-- Border vertex $b$ (`2 : Fin 10`) in construction blocks $B_0^1$ and $B_0^2$. -/
abbrev blanusaB : Fin 10 := 2

lemma blanusaB_def : blanusaB = 2 := rfl

/-- Border vertex $c$ (`8 : Fin 10`) in construction blocks $B_0^1$ and $B_0^2$. -/
abbrev blanusaC : Fin 10 := 8

lemma blanusaC_def : blanusaC = 8 := rfl

/-- Border vertex $d$ (`9 : Fin 10`) in construction blocks $B_0^1$ and $B_0^2$. -/
abbrev blanusaD : Fin 10 := 9

lemma blanusaD_def : blanusaD = 9 := rfl

/-- Border vertex $x_j$ (`0 : Fin 8`) in construction block $L_j$. -/
abbrev blanusaX : Fin 8 := 0

lemma blanusaX_def : blanusaX = 0 := rfl

/-- Border vertex $y_j$ (`2 : Fin 8`) in construction block $L_j$. -/
abbrev blanusaY : Fin 8 := 2

lemma blanusaY_def : blanusaY = 2 := rfl

/-- Border vertex $w_j$ (`5 : Fin 8`) in construction block $L_j$. -/
abbrev blanusaW : Fin 8 := 5

lemma blanusaW_def : blanusaW = 5 := rfl

/-- Border vertex $z_j$ (`7 : Fin 8`) in construction block $L_j$. -/
abbrev blanusaZ : Fin 8 := 7

lemma blanusaZ_def : blanusaZ = 7 := rfl

/-- The `13` internal edges of construction block $B_0^1$ on `Fin 10`: cycle
`a(0) - 1 - b(2) - 4 - 7 - 6 - 5 - 3 - a(0)`, chords `3 - 4` and `1 - 6`, and path
`7 - d(9) - c(8) - 5`. -/
def blanusaBlock01Edges : Finset (Sym2 (Fin 10)) :=
  {s(0, 1), s(1, 2), s(2, 4), s(4, 7), s(7, 6), s(6, 5), s(5, 3), s(3, 0),
   s(3, 4), s(1, 6), s(7, 9), s(9, 8), s(8, 5)}

/-- Construction block $B_0^1$ on `Fin 10` for the first generalized Blanuša family. -/
def blanusaBlock01 : SimpleGraph (Fin 10) where
  Adj u v := s(u, v) ∈ blanusaBlock01Edges
  symm := ⟨fun u v h ↦ by have hswap : s(v, u) = s(u, v) := Sym2.eq_swap; rwa [hswap]⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelBlanusaBlock01 : DecidableRel blanusaBlock01.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ blanusaBlock01Edges))

lemma blanusaBlock01_adj (u v : Fin 10) :
    blanusaBlock01.Adj u v ↔ s(u, v) ∈ blanusaBlock01Edges := Iff.rfl

/-- The `13` internal edges of construction block $B_0^2$ on `Fin 10`: cycle
`a(0) - 1 - b(2) - 4 - d(9) - 5 - c(8) - 3 - a(0)`, path `3 - m(6) - 4`, path `m(6) - n(7) - 5`,
and chord `1 - n(7)`. -/
def blanusaBlock02Edges : Finset (Sym2 (Fin 10)) :=
  {s(0, 1), s(1, 2), s(2, 4), s(4, 9), s(9, 5), s(5, 8), s(8, 3), s(3, 0),
   s(3, 6), s(6, 4), s(6, 7), s(7, 5), s(1, 7)}

/-- Construction block $B_0^2$ on `Fin 10` for the second generalized Blanuša family. -/
def blanusaBlock02 : SimpleGraph (Fin 10) where
  Adj u v := s(u, v) ∈ blanusaBlock02Edges
  symm := ⟨fun u v h ↦ by have hswap : s(v, u) = s(u, v) := Sym2.eq_swap; rwa [hswap]⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelBlanusaBlock02 : DecidableRel blanusaBlock02.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ blanusaBlock02Edges))

lemma blanusaBlock02_adj (u v : Fin 10) :
    blanusaBlock02.Adj u v ↔ s(u, v) ∈ blanusaBlock02Edges := Iff.rfl

/-- Family-indexed initial block $B_0^t$ on `Fin 10`: $B_0^1$ when `t = 1`, $B_0^2$ when `t = 2`,
and `⊥` otherwise. -/
def blanusaBlock0 (t : ℕ) : SimpleGraph (Fin 10) :=
  if t = 1 then blanusaBlock01 else if t = 2 then blanusaBlock02 else ⊥

lemma blanusaBlock0_def (t : ℕ) :
    blanusaBlock0 t = if t = 1 then blanusaBlock01 else if t = 2 then blanusaBlock02 else ⊥ := rfl

@[simp, grind =] lemma blanusaBlock0_one : blanusaBlock0 1 = blanusaBlock01 := rfl
@[simp, grind =] lemma blanusaBlock0_two : blanusaBlock0 2 = blanusaBlock02 := rfl

instance instDecidableRelBlanusaBlock0 (t : ℕ) : DecidableRel (blanusaBlock0 t).Adj := fun u v ↦ by
  unfold blanusaBlock0; split_ifs <;> infer_instance

/-- The `10` internal edges of the `8`-vertex link block $L$: cycle
`x(0) - 1 - y(2) - 4 - z(7) - 6 - w(5) - 3 - x(0)` and chords `1 - 6` and `3 - 4`. -/
def blanusaBlockLEdges : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(1, 2), s(2, 4), s(4, 7), s(7, 6), s(6, 5), s(5, 3), s(3, 0), s(1, 6), s(3, 4)}

/-- Construction block $L$ on `Fin 8` shared by all generalized Blanuša snarks. -/
def blanusaBlockL : SimpleGraph (Fin 8) where
  Adj u v := s(u, v) ∈ blanusaBlockLEdges
  symm := ⟨fun u v h ↦ by have hswap : s(v, u) = s(u, v) := Sym2.eq_swap; rwa [hswap]⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelBlanusaBlockL : DecidableRel blanusaBlockL.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ blanusaBlockLEdges))

lemma blanusaBlockL_adj (u v : Fin 8) :
    blanusaBlockL.Adj u v ↔ s(u, v) ∈ blanusaBlockLEdges := Iff.rfl

/-- The `16`-vertex link graph $LG_i$ on `Bool × Fin 8` (`false` indexing $L_{i - 1}$ and `true`
indexing $L_i$), formed from two copies of `blanusaBlockL` joined by edges $w_{i - 1} y_i$ and
$z_{i - 1} x_i$. -/
def blanusaLinkGraph : SimpleGraph (Bool × Fin 8) where
  Adj p q :=
    (p.1 = q.1 ∧ blanusaBlockL.Adj p.2 q.2) ∨
      s(p, q) ∈ ({s((false, blanusaW), (true, blanusaY)),
        s((false, blanusaZ), (true, blanusaX))} : Finset (Sym2 (Bool × Fin 8)))
  symm := ⟨fun p q h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h1.symm, h2.symm⟩)
    fun h' ↦ .inr (by have hswap : s(q, p) = s(p, q) := Sym2.eq_swap; rwa [hswap])⟩
  loopless := ⟨fun p h ↦ h.elim (fun ⟨_, h2⟩ ↦ blanusaBlockL.loopless.irrefl p.2 h2)
    fun h' ↦ by revert p h'; decide⟩

instance instDecidableRelBlanusaLinkGraph : DecidableRel blanusaLinkGraph.Adj := fun p q ↦
  inferInstanceAs (Decidable ((p.1 = q.1 ∧ blanusaBlockL.Adj p.2 q.2) ∨
    s(p, q) ∈ ({s((false, blanusaW), (true, blanusaY)),
      s((false, blanusaZ), (true, blanusaX))} : Finset (Sym2 (Bool × Fin 8)))))

lemma blanusaLinkGraph_adj (p q : Bool × Fin 8) :
    blanusaLinkGraph.Adj p q ↔
      (p.1 = q.1 ∧ blanusaBlockL.Adj p.2 q.2) ∨
        s(p, q) ∈ ({s((false, blanusaW), (true, blanusaY)),
          s((false, blanusaZ), (true, blanusaX))} : Finset (Sym2 (Bool × Fin 8))) := Iff.rfl

@[simp] lemma blanusaLinkGraph_adj_mk_same (b : Bool) (u v : Fin 8) :
    blanusaLinkGraph.Adj (b, u) (b, v) ↔ blanusaBlockL.Adj u v := by
  cases b <;> simp [blanusaLinkGraph_adj]

@[simp] lemma blanusaLinkGraph_adj_false_true (u v : Fin 8) :
    blanusaLinkGraph.Adj (false, u) (true, v) ↔
      (u = blanusaW ∧ v = blanusaY) ∨ (u = blanusaZ ∧ v = blanusaX) := by
  simp [blanusaLinkGraph_adj]

@[simp] lemma blanusaLinkGraph_adj_true_false (u v : Fin 8) :
    blanusaLinkGraph.Adj (true, u) (false, v) ↔
      (v = blanusaW ∧ u = blanusaY) ∨ (v = blanusaZ ∧ u = blanusaX) := by
  simp only [blanusaLinkGraph_adj, reduceCtorEq, false_and, Finset.mem_insert,
    Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq, true_and, false_or]
  tauto

end Blocks

/-! ### 3. Generalized Blanuša Snarks $B_i^t$ and Recursive Construction -/

section BlanusaSnark

/-- Vertex type `Fin 10 ⊕ (Fin i × Fin 8)` of the generalized Blanuša snark $B_i^t$, combining the
`10` vertices of $B_0^t$ (`Sum.inl`) with `i` copies $L_1, \dots, L_i$ of the `8`-vertex block $L$
(`Sum.inr (j, ·)` for `j : Fin i`). -/
abbrev BlanusaVert (i : ℕ) : Type := Fin 10 ⊕ (Fin i × Fin 8)

/-- Every generalized Blanuša vertex type `BlanusaVert i` has `8 * i + 10` vertices. -/
theorem card_blanusaVert (i : ℕ) : Fintype.card (BlanusaVert i) = 8 * i + 10 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Adjacency relation of the generalized Blanuša snark $B_i^t$ on `BlanusaVert i`: internal edges
of $B_0^t$ and each $L_{j + 1}$, initial plug-edges $c y_1, d x_1$ (`j.val = 0`), chain plug-edges
$w_{j + 1} y_{j + 2}, z_{j + 1} x_{j + 2}$ (`j₁.val + 1 = j₂.val`), and wrap-around plug-edges
$a z_i, b w_i$ (`j.val + 1 = i`). -/
def blanusaSnarkAdj (t i : ℕ) (u v : BlanusaVert i) : Prop :=
  match u, v with
  | Sum.inl x, Sum.inl y => (blanusaBlock0 t).Adj x y
  | Sum.inr (j₁, x), Sum.inr (j₂, y) =>
    (j₁ = j₂ ∧ blanusaBlockL.Adj x y) ∨
      (j₁.val + 1 = j₂.val ∧ ((x = blanusaW ∧ y = blanusaY) ∨ (x = blanusaZ ∧ y = blanusaX))) ∨
      (j₂.val + 1 = j₁.val ∧ ((y = blanusaW ∧ x = blanusaY) ∨ (y = blanusaZ ∧ x = blanusaX)))
  | Sum.inl x, Sum.inr (j, y) =>
    (j.val = 0 ∧ ((x = blanusaC ∧ y = blanusaY) ∨ (x = blanusaD ∧ y = blanusaX))) ∨
      (j.val + 1 = i ∧ ((x = blanusaA ∧ y = blanusaZ) ∨ (x = blanusaB ∧ y = blanusaW)))
  | Sum.inr (j, y), Sum.inl x =>
    (j.val = 0 ∧ ((x = blanusaC ∧ y = blanusaY) ∨ (x = blanusaD ∧ y = blanusaX))) ∨
      (j.val + 1 = i ∧ ((x = blanusaA ∧ y = blanusaZ) ∨ (x = blanusaB ∧ y = blanusaW)))

instance instDecidableRelBlanusaSnarkAdj (t i : ℕ) : DecidableRel (blanusaSnarkAdj t i) :=
  fun u v ↦ by cases u <;> cases v <;> unfold blanusaSnarkAdj <;> infer_instance

/-- The generalized Blanuša snark $B_i^t$ on `BlanusaVert i` (`t ∈ {1, 2}`, `1 ≤ i`). -/
def blanusaSnark (t i : ℕ) : SimpleGraph (BlanusaVert i) where
  Adj := blanusaSnarkAdj t i
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h.symm
    · exact h
    · exact h
    · rcases h with ⟨h1, h2⟩ | h1 | h2
      · exact .inl ⟨h1.symm, h2.symm⟩
      · exact .inr (.inr h1)
      · exact .inr (.inl h2)⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl x => exact (blanusaBlock0 t).loopless.irrefl x h
    | inr p =>
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact blanusaBlockL.loopless.irrefl p.2 h2
      · omega
      · omega⟩

instance instDecidableRelBlanusaSnark (t i : ℕ) : DecidableRel (blanusaSnark t i).Adj :=
  instDecidableRelBlanusaSnarkAdj t i

lemma blanusaSnark_adj (t i : ℕ) (u v : BlanusaVert i) :
    (blanusaSnark t i).Adj u v = blanusaSnarkAdj t i u v := rfl

@[simp, grind =] lemma blanusaSnark_adj_inl_inl (t i : ℕ) (x y : Fin 10) :
    (blanusaSnark t i).Adj (Sum.inl x) (Sum.inl y) ↔ (blanusaBlock0 t).Adj x y := Iff.rfl

@[simp, grind =] lemma blanusaSnark_adj_inr_inr (t i : ℕ) (j₁ j₂ : Fin i) (x y : Fin 8) :
    (blanusaSnark t i).Adj (Sum.inr (j₁, x)) (Sum.inr (j₂, y)) ↔
      (j₁ = j₂ ∧ blanusaBlockL.Adj x y) ∨
        (j₁.val + 1 = j₂.val ∧ ((x = blanusaW ∧ y = blanusaY) ∨ (x = blanusaZ ∧ y = blanusaX))) ∨
        (j₂.val + 1 = j₁.val ∧ ((y = blanusaW ∧ x = blanusaY) ∨ (y = blanusaZ ∧ x = blanusaX))) :=
  Iff.rfl

@[simp, grind =] lemma blanusaSnark_adj_inl_inr (t i : ℕ) (x : Fin 10) (j : Fin i) (y : Fin 8) :
    (blanusaSnark t i).Adj (Sum.inl x) (Sum.inr (j, y)) ↔
      (j.val = 0 ∧ ((x = blanusaC ∧ y = blanusaY) ∨ (x = blanusaD ∧ y = blanusaX))) ∨
        (j.val + 1 = i ∧ ((x = blanusaA ∧ y = blanusaZ) ∨ (x = blanusaB ∧ y = blanusaW))) :=
  Iff.rfl

@[simp, grind =] lemma blanusaSnark_adj_inr_inl (t i : ℕ) (j : Fin i) (y : Fin 8) (x : Fin 10) :
    (blanusaSnark t i).Adj (Sum.inr (j, y)) (Sum.inl x) ↔
      (j.val = 0 ∧ ((x = blanusaC ∧ y = blanusaY) ∨ (x = blanusaD ∧ y = blanusaX))) ∨
        (j.val + 1 = i ∧ ((x = blanusaA ∧ y = blanusaZ) ∨ (x = blanusaB ∧ y = blanusaW))) :=
  Iff.rfl

/-- Vertex embedding of $V(B_{i - 2}^t)$ into $V(B_i^t)$ when `2 ≤ i`, sending $B_0^t$ identically
and each block $L_j$ (`j : Fin (i - 2)`) to the corresponding block of $B_i^t$. -/
def blanusaPrevEmb {i : ℕ} (hi : 2 ≤ i) : BlanusaVert (i - 2) ↪ BlanusaVert i where
  toFun
    | Sum.inl x => Sum.inl x
    | Sum.inr (j, y) => Sum.inr (⟨j.val, by omega⟩, y)
  inj' u₁ u₂ h := by
    cases u₁ <;> cases u₂ <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Fin.mk.injEq, reduceCtorEq] at h ⊢
    · exact h
    · exact Prod.ext (Fin.ext h.1) h.2

@[simp] lemma blanusaPrevEmb_inl {i : ℕ} (hi : 2 ≤ i) (x : Fin 10) :
    blanusaPrevEmb hi (Sum.inl x) = Sum.inl x := rfl

@[simp] lemma blanusaPrevEmb_inr {i : ℕ} (hi : 2 ≤ i) (j : Fin (i - 2)) (y : Fin 8) :
    blanusaPrevEmb hi (Sum.inr (j, y)) = Sum.inr (⟨j.val, by omega⟩, y) := rfl

/-- Vertex embedding of the link graph $V(LG_i) = V(L_{i - 1}) \cup V(L_i)$ into $V(B_i^t)$ when
`2 ≤ i`. -/
def blanusaLinkEmb {i : ℕ} (hi : 2 ≤ i) : Bool × Fin 8 ↪ BlanusaVert i where
  toFun
    | (false, y) => Sum.inr (⟨i - 2, by omega⟩, y)
    | (true, y) => Sum.inr (⟨i - 1, by omega⟩, y)
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨b₁, y₁⟩; rcases p₂ with ⟨b₂, y₂⟩
    cases b₁ <;> cases b₂ <;> simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    · exact Prod.ext rfl h.2
    · omega
    · omega
    · exact Prod.ext rfl h.2

@[simp] lemma blanusaLinkEmb_false {i : ℕ} (hi : 2 ≤ i) (y : Fin 8) :
    blanusaLinkEmb hi (false, y) = Sum.inr (⟨i - 2, by omega⟩, y) := rfl

@[simp] lemma blanusaLinkEmb_true {i : ℕ} (hi : 2 ≤ i) (y : Fin 8) :
    blanusaLinkEmb hi (true, y) = Sum.inr (⟨i - 1, by omega⟩, y) := rfl

lemma blanusaPrevEmb_ne_blanusaLinkEmb {i : ℕ} (hi : 2 ≤ i) (a : BlanusaVert (i - 2))
    (b : Bool × Fin 8) : blanusaPrevEmb hi a ≠ blanusaLinkEmb hi b := by
  rcases a with x | ⟨j, y⟩ <;> rcases b with ⟨b₀, z⟩ <;> cases b₀ <;>
    simp only [blanusaPrevEmb_inl, blanusaPrevEmb_inr, blanusaLinkEmb_false, blanusaLinkEmb_true,
      ne_eq, reduceCtorEq, not_false_eq_true, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] <;> omega

/-- Canonical vertex-set equivalence $V(B_{i - 2}^t) \oplus V(LG_i) \simeq V(B_i^t)$ for `2 ≤ i`,
realizing rule (i) $V(B_i^t) = V(B_{i - 2}^t) \cup V(LG_i)$ as a disjoint partition. -/
def blanusaRecEquiv {i : ℕ} (hi : 2 ≤ i) :
    BlanusaVert (i - 2) ⊕ (Bool × Fin 8) ≃ BlanusaVert i where
  toFun := Sum.elim (blanusaPrevEmb hi) (blanusaLinkEmb hi)
  invFun
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr (j, y) =>
      if hj : j.val < i - 2 then Sum.inl (Sum.inr (⟨j.val, hj⟩, y))
      else if j.val = i - 2 then Sum.inr (false, y)
      else Sum.inr (true, y)
  left_inv z := by
    rcases z with (x | ⟨j, y⟩) | ⟨b, y⟩
    · rfl
    · simp [j.isLt]
    · cases b
      · simp [blanusaLinkEmb_false]
      · have h1 : ¬ i - 1 < i - 2 := by omega
        have h2 : i - 1 ≠ i - 2 := by omega
        simp [blanusaLinkEmb_true, h1, h2]
  right_inv v := by
    rcases v with x | ⟨j, y⟩
    · rfl
    · have := j.isLt
      dsimp [blanusaPrevEmb, blanusaLinkEmb]
      split_ifs with hj1 hj2
      · rfl
      · exact congrArg Sum.inr (Prod.ext (Fin.ext hj2.symm) rfl)
      · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) rfl)

@[simp] lemma blanusaRecEquiv_inl {i : ℕ} (hi : 2 ≤ i) (u : BlanusaVert (i - 2)) :
    blanusaRecEquiv hi (Sum.inl u) = blanusaPrevEmb hi u := rfl

@[simp] lemma blanusaRecEquiv_inr {i : ℕ} (hi : 2 ≤ i) (p : Bool × Fin 8) :
    blanusaRecEquiv hi (Sum.inr p) = blanusaLinkEmb hi p := rfl

/-- Removed wrap-around edge set $E_i^{\mathrm{out}} = \{a z_i, b w_i\}$ of $B_i^t$ (`1 ≤ i`). -/
def blanusaOutEdges {i : ℕ} (hi : 1 ≤ i) : Set (Sym2 (BlanusaVert i)) :=
  {s(Sum.inl blanusaA, Sum.inr (⟨i - 1, by omega⟩, blanusaZ)),
   s(Sum.inl blanusaB, Sum.inr (⟨i - 1, by omega⟩, blanusaW))}

lemma blanusaOutEdges_def {i : ℕ} (hi : 1 ≤ i) :
    blanusaOutEdges hi =
      {s(Sum.inl blanusaA, Sum.inr (⟨i - 1, by omega⟩, blanusaZ)),
       s(Sum.inl blanusaB, Sum.inr (⟨i - 1, by omega⟩, blanusaW))} := rfl

/-- Inserted connecting edge set
$E_i^{\mathrm{in}} = \{w_{i - 2} y_{i - 1}, z_{i - 2} x_{i - 1}, a z_i, b w_i\}$ of $B_i^t$
(`3 ≤ i`). -/
def blanusaInEdges {i : ℕ} (hi : 3 ≤ i) : Set (Sym2 (BlanusaVert i)) :=
  {s(Sum.inr (⟨i - 3, by omega⟩, blanusaW), Sum.inr (⟨i - 2, by omega⟩, blanusaY)),
   s(Sum.inr (⟨i - 3, by omega⟩, blanusaZ), Sum.inr (⟨i - 2, by omega⟩, blanusaX)),
   s(Sum.inl blanusaA, Sum.inr (⟨i - 1, by omega⟩, blanusaZ)),
   s(Sum.inl blanusaB, Sum.inr (⟨i - 1, by omega⟩, blanusaW))}

lemma blanusaInEdges_def {i : ℕ} (hi : 3 ≤ i) :
    blanusaInEdges hi =
      {s(Sum.inr (⟨i - 3, by omega⟩, blanusaW), Sum.inr (⟨i - 2, by omega⟩, blanusaY)),
       s(Sum.inr (⟨i - 3, by omega⟩, blanusaZ), Sum.inr (⟨i - 2, by omega⟩, blanusaX)),
       s(Sum.inl blanusaA, Sum.inr (⟨i - 1, by omega⟩, blanusaZ)),
       s(Sum.inl blanusaB, Sum.inr (⟨i - 1, by omega⟩, blanusaW))} := rfl

private lemma not_adj_map_of_forall_ne_right {α β : Type*} (G : SimpleGraph α) (f : α ↪ β)
    (u v : β) (hv : ∀ b : α, f b ≠ v) : ¬ (G.map f).Adj u v := by
  rw [map_adj]; rintro ⟨_, b, _, _, hb⟩; exact hv b hb

private lemma not_adj_map_of_forall_ne_left {α β : Type*} (G : SimpleGraph α) (f : α ↪ β)
    (u v : β) (hu : ∀ a : α, f a ≠ u) : ¬ (G.map f).Adj u v := by
  rw [map_adj]; rintro ⟨a, _, _, ha, _⟩; exact hu a ha

private lemma not_mem_blanusaInEdges_prev_prev {i : ℕ} (hi : 3 ≤ i)
    (u₀ v₀ : BlanusaVert (i - 2)) :
    s(blanusaPrevEmb (by omega) u₀, blanusaPrevEmb (by omega) v₀) ∉ blanusaInEdges hi := by
  intro h
  simp only [blanusaInEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h
  rcases u₀ with x₁ | ⟨j₁, y₁⟩ <;> rcases v₀ with x₂ | ⟨j₂, y₂⟩
  · simp at h
  · have := j₂.isLt
    rcases h with h | h | h | h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [blanusaPrevEmb_inl, blanusaPrevEmb_inr, Sum.inr.injEq, Prod.mk.injEq,
        Fin.mk.injEq, reduceCtorEq] at h1 h2 <;> omega
  · have := j₁.isLt
    rcases h with h | h | h | h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [blanusaPrevEmb_inl, blanusaPrevEmb_inr, Sum.inr.injEq, Prod.mk.injEq,
        Fin.mk.injEq, reduceCtorEq] at h1 h2 <;> omega
  · have := j₁.isLt; have := j₂.isLt
    rcases h with h | h | h | h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [blanusaPrevEmb_inr, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq,
        reduceCtorEq] at h1 h2 <;> omega

private lemma adj_blanusaPrevEmb_inl_inr_iff (t : ℕ) {i : ℕ} (hi : 3 ≤ i) (x₁ : Fin 10)
    (j₂ : Fin (i - 2)) (y₂ : Fin 8) :
    (blanusaSnark t i).Adj (blanusaPrevEmb (by omega) (Sum.inl x₁))
        (blanusaPrevEmb (by omega) (Sum.inr (j₂, y₂))) ↔
      ((blanusaSnark t (i - 2)).deleteEdges (blanusaOutEdges (by omega))).Adj
        (Sum.inl x₁) (Sum.inr (j₂, y₂)) := by
  have hj₂ := j₂.isLt
  have hne_i : j₂.val + 1 ≠ i := by omega
  rw [deleteEdges_adj, blanusaOutEdges]
  simp only [blanusaPrevEmb_inl, blanusaPrevEmb_inr, blanusaSnark_adj_inl_inr, hne_i, false_and,
    or_false, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, reduceCtorEq, and_false]
  refine ⟨fun h0 ↦ ⟨.inl h0, ?_⟩, fun ⟨h, hno⟩ ↦ ?_⟩
  · rcases h0 with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      rintro (⟨hEq, _⟩ | ⟨hEq, _⟩) <;> exact absurd hEq (by decide)
  · rcases h with h0 | ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h0
    · exact absurd (.inl ⟨rfl, Fin.ext (by dsimp; omega), rfl⟩) hno
    · exact absurd (.inr ⟨rfl, Fin.ext (by dsimp; omega), rfl⟩) hno

private lemma adj_blanusaPrevEmb_iff (t : ℕ) {i : ℕ} (hi : 3 ≤ i)
    (u₀ v₀ : BlanusaVert (i - 2)) :
    (blanusaSnark t i).Adj (blanusaPrevEmb (by omega) u₀) (blanusaPrevEmb (by omega) v₀) ↔
      ((blanusaSnark t (i - 2)).deleteEdges (blanusaOutEdges (by omega))).Adj u₀ v₀ := by
  rcases u₀ with x₁ | ⟨j₁, y₁⟩ <;> rcases v₀ with x₂ | ⟨j₂, y₂⟩
  · simp [deleteEdges_adj, blanusaOutEdges]
  · exact adj_blanusaPrevEmb_inl_inr_iff t hi x₁ j₂ y₂
  · rw [adj_comm (blanusaSnark t i),
      adj_comm ((blanusaSnark t (i - 2)).deleteEdges (blanusaOutEdges (by omega)))]
    exact adj_blanusaPrevEmb_inl_inr_iff t hi x₂ j₁ y₁
  · rw [deleteEdges_adj, blanusaOutEdges]
    simp only [blanusaPrevEmb_inr, blanusaSnark_adj_inr_inr, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
      reduceCtorEq, false_and, and_false, or_self, not_false_eq_true, and_true]

private lemma adj_blanusaPrevEmb_blanusaLinkEmb_iff (t : ℕ) {i : ℕ} (hi : 3 ≤ i)
    (u₀ : BlanusaVert (i - 2)) (p₂ : Bool × Fin 8) :
    (blanusaSnark t i).Adj (blanusaPrevEmb (by omega) u₀) (blanusaLinkEmb (by omega) p₂) ↔
      s(blanusaPrevEmb (by omega) u₀, blanusaLinkEmb (by omega) p₂) ∈ blanusaInEdges hi := by
  have hi2_ne0 : i - 2 ≠ 0 := by omega
  have hi1_ne0 : i - 1 ≠ 0 := by omega
  have hi2_succ : i - 2 + 1 ≠ i := by omega
  have hi1_succ : i - 1 + 1 = i := by omega
  have hi2_ne1 : i - 2 ≠ i - 1 := by omega
  rcases u₀ with x₁ | ⟨j₁, y₁⟩ <;> rcases p₂ with ⟨b₂, y₂⟩ <;> cases b₂
  · simp only [blanusaPrevEmb_inl, blanusaLinkEmb_false, blanusaSnark_adj_inl_inr,
      hi2_ne0, hi2_succ, hi2_ne1, false_and, or_self, blanusaInEdges, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Fin.mk.injEq, reduceCtorEq, and_false]
  · simp only [blanusaPrevEmb_inl, blanusaLinkEmb_true, blanusaSnark_adj_inl_inr,
      hi1_ne0, hi1_succ, blanusaInEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, reduceCtorEq, false_and,
      and_false, true_and, or_false, false_or]
  · have := j₁.isLt
    have hj_iff : j₁.val + 1 = i - 2 ↔ j₁.val = i - 3 := by omega
    have hj_ne : j₁.val ≠ i - 2 := by omega
    have hj_ne' : i - 2 + 1 ≠ j₁.val := by omega
    simp only [blanusaPrevEmb_inr, blanusaLinkEmb_false, blanusaSnark_adj_inr_inr,
      blanusaInEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff,
      Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq,
      hj_ne, hj_ne', hj_iff, false_and, and_false, or_false, false_or]
    tauto
  · have := j₁.isLt
    have hj_ne1 : j₁.val ≠ i - 1 := by omega
    have hj_ne2 : j₁.val + 1 ≠ i - 1 := by omega
    have hj_ne3 : i - 1 + 1 ≠ j₁.val := by omega
    have hj_ne4 : i - 1 ≠ i - 2 := by omega
    have hj_ne5 : i - 1 ≠ i - 3 := by omega
    simp only [blanusaPrevEmb_inr, blanusaLinkEmb_true, blanusaSnark_adj_inr_inr,
      blanusaInEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff,
      Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq,
      hj_ne1, hj_ne2, hj_ne3, hj_ne4, hj_ne5, false_and, and_false, or_false]

private lemma not_mem_blanusaInEdges_link_link {i : ℕ} (hi : 3 ≤ i) (p₁ p₂ : Bool × Fin 8) :
    s(blanusaLinkEmb (by omega) p₁, blanusaLinkEmb (by omega) p₂) ∉ blanusaInEdges hi := by
  rcases p₁ with ⟨b₁, y₁⟩; rcases p₂ with ⟨b₂, y₂⟩
  cases b₁ <;> cases b₂ <;> simp only [blanusaInEdges, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff, blanusaLinkEmb_false, blanusaLinkEmb_true, Sum.inr.injEq, Prod.mk.injEq,
    Fin.mk.injEq, reduceCtorEq, false_and, and_false, or_false] <;> omega

private lemma adj_blanusaLinkEmb_iff (t : ℕ) {i : ℕ} (hi : 3 ≤ i) (p₁ p₂ : Bool × Fin 8) :
    (blanusaSnark t i).Adj (blanusaLinkEmb (by omega) p₁) (blanusaLinkEmb (by omega) p₂) ↔
      blanusaLinkGraph.Adj p₁ p₂ := by
  rcases p₁ with ⟨b₁, y₁⟩; rcases p₂ with ⟨b₂, y₂⟩
  have hlt : i - 2 + 1 = i - 1 := by omega
  have hne1 : i - 2 ≠ i - 1 := by omega
  have hne2 : i - 1 + 1 ≠ i - 2 := by omega
  have hne3 : ∀ m : ℕ, ¬ m + 1 = m := by omega
  cases b₁ <;> cases b₂
  · simp only [blanusaLinkEmb_false, blanusaSnark_adj_inr_inr, blanusaLinkGraph_adj_mk_same,
      Fin.ext_iff, hne3, true_and, false_and, or_self, or_false]
  · simp only [blanusaLinkEmb_false, blanusaLinkEmb_true, blanusaSnark_adj_inr_inr,
      blanusaLinkGraph_adj_false_true, Fin.ext_iff, hne1, hlt, hne2, true_and, false_and,
      or_false, false_or]
  · simp only [blanusaLinkEmb_true, blanusaLinkEmb_false, blanusaSnark_adj_inr_inr,
      blanusaLinkGraph_adj_true_false, Fin.ext_iff, hne1.symm, hne2, hlt,
      false_and, true_and, false_or]
  · simp only [blanusaLinkEmb_true, blanusaSnark_adj_inr_inr, blanusaLinkGraph_adj_mk_same,
      Fin.ext_iff, hne3, true_and, false_and, or_self, or_false]

/-- Recursive construction characterization of $B_i^t$ for `3 ≤ i` (rule (ii)): $B_i^t$ equals the
union of $B_{i - 2}^t \setminus E_{i - 2}^{\mathrm{out}}$, the link graph $LG_i$, and the four
connecting edges $E_i^{\mathrm{in}}$. -/
theorem blanusaSnark_eq_sup_of_three_le (t : ℕ) {i : ℕ} (hi : 3 ≤ i) :
    blanusaSnark t i =
      ((blanusaSnark t (i - 2)).deleteEdges (blanusaOutEdges (by omega))).map
          (blanusaPrevEmb (by omega)) ⊔
        blanusaLinkGraph.map (blanusaLinkEmb (by omega)) ⊔
        SimpleGraph.fromEdgeSet (blanusaInEdges hi) := by
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i - 2 := by omega
  let H := ((blanusaSnark t (i - 2)).deleteEdges (blanusaOutEdges hi1)).map (blanusaPrevEmb hi2) ⊔
    blanusaLinkGraph.map (blanusaLinkEmb hi2) ⊔ SimpleGraph.fromEdgeSet (blanusaInEdges hi)
  have hquad (u' v' : BlanusaVert (i - 2) ⊕ (Bool × Fin 8)) :
      (blanusaSnark t i).Adj (blanusaRecEquiv hi2 u') (blanusaRecEquiv hi2 v') ↔
        H.Adj (blanusaRecEquiv hi2 u') (blanusaRecEquiv hi2 v') := by
    have hdisj := blanusaPrevEmb_ne_blanusaLinkEmb hi2
    have hprev_link (u₀ : BlanusaVert (i - 2)) (p₂ : Bool × Fin 8) :
        (blanusaSnark t i).Adj (blanusaPrevEmb hi2 u₀) (blanusaLinkEmb hi2 p₂) ↔
          H.Adj (blanusaPrevEmb hi2 u₀) (blanusaLinkEmb hi2 p₂) := by
      simp only [H, sup_adj, not_adj_map_of_forall_ne_right _ _ _ _ (hdisj · p₂),
        not_adj_map_of_forall_ne_left _ _ _ _ fun q ↦ (hdisj u₀ q).symm, false_or,
        fromEdgeSet_adj, ne_eq, hdisj u₀ p₂, not_false_eq_true, and_true]
      exact adj_blanusaPrevEmb_blanusaLinkEmb_iff t hi u₀ p₂
    rcases u' with u₀ | p₁ <;> rcases v' with v₀ | p₂
    · simp only [H, blanusaRecEquiv_inl, sup_adj, map_adj_apply,
        not_adj_map_of_forall_ne_left _ _ _ _ fun q ↦ (hdisj u₀ q).symm, or_false,
        fromEdgeSet_adj, not_mem_blanusaInEdges_prev_prev hi u₀ v₀, false_and]
      exact adj_blanusaPrevEmb_iff t hi u₀ v₀
    · exact hprev_link u₀ p₂
    · simp only [blanusaRecEquiv_inr, blanusaRecEquiv_inl]
      rw [adj_comm, H.adj_comm]
      exact hprev_link v₀ p₁
    · simp only [H, blanusaRecEquiv_inr, sup_adj,
        not_adj_map_of_forall_ne_left _ _ _ _ (hdisj · p₁), false_or, map_adj_apply,
        fromEdgeSet_adj, not_mem_blanusaInEdges_link_link hi p₁ p₂, false_and, or_false]
      exact adj_blanusaLinkEmb_iff t hi p₁ p₂
  ext u v
  obtain ⟨u', rfl⟩ := (blanusaRecEquiv hi2).surjective u
  obtain ⟨v', rfl⟩ := (blanusaRecEquiv hi2).surjective v
  exact hquad u' v'

end BlanusaSnark

/-! ### 4. Cubic Regularity and Connectedness -/

section RegularAndConnected

private lemma degree_blanusaBlock0_border {t : ℕ} (ht : t = 1 ∨ t = 2) :
    ((blanusaBlock0 t).degree 0 = 2) ∧ ((blanusaBlock0 t).degree 2 = 2) ∧
      ((blanusaBlock0 t).degree 8 = 2) ∧ ((blanusaBlock0 t).degree 9 = 2) ∧
      ∀ x : Fin 10, x ∉ ({0, 2, 8, 9} : Finset (Fin 10)) → (blanusaBlock0 t).degree x = 3 := by
  rcases ht with rfl | rfl <;> decide

private lemma degree_blanusaBlockL_cases :
    (blanusaBlockL.degree 0 = 2) ∧ (blanusaBlockL.degree 2 = 2) ∧
      (blanusaBlockL.degree 5 = 2) ∧ (blanusaBlockL.degree 7 = 2) ∧
      ∀ y : Fin 8, y ∉ ({0, 2, 5, 7} : Finset (Fin 8)) → blanusaBlockL.degree y = 3 := by
  decide

private lemma filter_inl_adj_inr_card (t : ℕ) {i : ℕ} (hi : 1 ≤ i) (x : Fin 10) :
    (Finset.univ.filter fun p : Fin i × Fin 8 ↦
      (blanusaSnark t i).Adj (Sum.inl x) (Sum.inr p)).card =
      if x ∈ ({0, 2, 8, 9} : Finset (Fin 10)) then 1 else 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    have hEq : (Finset.univ.filter fun p : Fin i × Fin 8 ↦
        (blanusaSnark t i).Adj (Sum.inl 0) (Sum.inr p)) = {(⟨i - 1, by omega⟩, blanusaZ)} := by
      ext ⟨j', y'⟩
      have := j'.isLt
      suffices y' = blanusaZ → (j'.val + 1 = i ↔ j' = ⟨i - 1, by omega⟩) by
        simpa [blanusaA, blanusaB, blanusaC, blanusaD]
      exact fun _ ↦ ⟨fun _ ↦ Fin.ext (by dsimp; omega),
        fun hj ↦ by have := congrArg Fin.val hj; dsimp at this; omega⟩
    rw [hEq]; rfl
  · by_cases hx2 : x = 2
    · subst hx2
      have hEq : (Finset.univ.filter fun p : Fin i × Fin 8 ↦
          (blanusaSnark t i).Adj (Sum.inl 2) (Sum.inr p)) = {(⟨i - 1, by omega⟩, blanusaW)} := by
        ext ⟨j', y'⟩
        have := j'.isLt
        suffices y' = blanusaW → (j'.val + 1 = i ↔ j' = ⟨i - 1, by omega⟩) by
          simpa [blanusaA, blanusaB, blanusaC, blanusaD]
        exact fun _ ↦ ⟨fun _ ↦ Fin.ext (by dsimp; omega),
          fun hj ↦ by have := congrArg Fin.val hj; dsimp at this; omega⟩
      rw [hEq]; rfl
    · by_cases hx8 : x = 8
      · subst hx8
        have hEq : (Finset.univ.filter fun p : Fin i × Fin 8 ↦
            (blanusaSnark t i).Adj (Sum.inl 8) (Sum.inr p)) = {(⟨0, by omega⟩, blanusaY)} := by
          ext ⟨j', y'⟩
          suffices y' = blanusaY → (j'.val = 0 ↔ j' = ⟨0, by omega⟩) by
            simpa [blanusaA, blanusaB, blanusaC, blanusaD]
          exact fun _ ↦ ⟨fun hj ↦ Fin.ext hj, fun hj ↦ congrArg Fin.val hj⟩
        rw [hEq]; rfl
      · by_cases hx9 : x = 9
        · subst hx9
          have hEq : (Finset.univ.filter fun p : Fin i × Fin 8 ↦
              (blanusaSnark t i).Adj (Sum.inl 9) (Sum.inr p)) = {(⟨0, by omega⟩, blanusaX)} := by
            ext ⟨j', y'⟩
            suffices y' = blanusaX → (j'.val = 0 ↔ j' = ⟨0, by omega⟩) by
              simpa [blanusaA, blanusaB, blanusaC, blanusaD]
            exact fun _ ↦ ⟨fun hj ↦ Fin.ext hj, fun hj ↦ congrArg Fin.val hj⟩
          rw [hEq]; rfl
        · have hnot : x ∉ ({0, 2, 8, 9} : Finset (Fin 10)) := by simp [hx0, hx2, hx8, hx9]
          have hEq : (Finset.univ.filter fun p : Fin i × Fin 8 ↦
              (blanusaSnark t i).Adj (Sum.inl x) (Sum.inr p)) = ∅ := by
            ext ⟨j', y'⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, blanusaSnark_adj_inl_inr,
              Finset.notMem_empty, iff_false]
            rintro (⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩)
            exacts [hx8 rfl, hx9 rfl, hx0 rfl, hx2 rfl]
          simp [hEq, hnot]

private def blanusaBlockLExtNeighbor {i : ℕ} (j : Fin i) (y : Fin 8) : Option (BlanusaVert i) :=
  if y = 0 then
    if hj0 : j.val = 0 then some (Sum.inl blanusaD)
    else some (Sum.inr (⟨j.val - 1, by have := j.isLt; omega⟩, blanusaZ))
  else if y = 2 then
    if hj0 : j.val = 0 then some (Sum.inl blanusaC)
    else some (Sum.inr (⟨j.val - 1, by have := j.isLt; omega⟩, blanusaW))
  else if y = 5 then
    if hji : j.val + 1 = i then some (Sum.inl blanusaB)
    else some (Sum.inr (⟨j.val + 1, by have := j.isLt; omega⟩, blanusaY))
  else if y = 7 then
    if hji : j.val + 1 = i then some (Sum.inl blanusaA)
    else some (Sum.inr (⟨j.val + 1, by have := j.isLt; omega⟩, blanusaX))
  else none

private lemma adj_inr_inl_iff_ext (t : ℕ) {i : ℕ} (j : Fin i) (y : Fin 8) (x : Fin 10) :
    (blanusaSnark t i).Adj (Sum.inr (j, y)) (Sum.inl x) ↔
      blanusaBlockLExtNeighbor j y = some (Sum.inl x) := by
  fin_cases y <;>
    dsimp [blanusaBlockLExtNeighbor, blanusaA, blanusaB, blanusaC, blanusaD, blanusaX, blanusaY,
      blanusaW, blanusaZ] <;>
    (try split_ifs) <;>
    simp [blanusaA, blanusaB, blanusaC, blanusaD, blanusaX, blanusaY, blanusaW, blanusaZ, *,
      @eq_comm (Fin 10)]

private lemma adj_inr_inr_ne_iff_ext (t : ℕ) {i : ℕ} {j j' : Fin i} (hsame : j ≠ j')
    (y z : Fin 8) :
    (blanusaSnark t i).Adj (Sum.inr (j, y)) (Sum.inr (j', z)) ↔
      blanusaBlockLExtNeighbor j y = some (Sum.inr (j', z)) := by
  have hj_lt : j.val < i := j.isLt
  have hj'_lt : j'.val < i := j'.isLt
  have hj_ne_i : i ≠ j'.val := by omega
  fin_cases y
  · by_cases hj0 : j.val = 0
    · simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame, hj0]
    · have hiff : j'.val + 1 = j.val ↔ (⟨j.val - 1, by omega⟩ : Fin i) = j' := by
        rw [Fin.ext_iff]; dsimp; omega
      simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame, hj0, hiff,
        eq_comm]
  · simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame]
  · by_cases hj0 : j.val = 0
    · simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame, hj0]
    · have hiff : j'.val + 1 = j.val ↔ (⟨j.val - 1, by omega⟩ : Fin i) = j' := by
        rw [Fin.ext_iff]; dsimp; omega
      simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame, hj0, hiff,
        eq_comm]
  · simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame]
  · simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame]
  · by_cases hji : j.val + 1 = i
    · simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame, hji, hj_ne_i]
    · have hiff : j.val + 1 = j'.val ↔ (⟨j.val + 1, by omega⟩ : Fin i) = j' := by
        rw [Fin.ext_iff]
      simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame, hji, hiff,
        eq_comm]
  · simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame]
  · by_cases hji : j.val + 1 = i
    · simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame, hji, hj_ne_i]
    · have hiff : j.val + 1 = j'.val ↔ (⟨j.val + 1, by omega⟩ : Fin i) = j' := by
        rw [Fin.ext_iff]
      simp [blanusaBlockLExtNeighbor, blanusaX, blanusaY, blanusaW, blanusaZ, hsame, hji, hiff,
        eq_comm]

private lemma blanusaBlockLExtNeighbor_ne_same {i : ℕ} (j : Fin i) (y z : Fin 8) :
    blanusaBlockLExtNeighbor j y ≠ some (Sum.inr (j, z)) := by
  have hj_lt := j.isLt
  have hsub : ∀ h : 0 < j.val, (⟨j.val - 1, by omega⟩ : Fin i) ≠ j := fun h hEq ↦ by
    have := congrArg Fin.val hEq; dsimp at this; omega
  have hadd : ∀ h : j.val + 1 < i, (⟨j.val + 1, h⟩ : Fin i) ≠ j := fun h hEq ↦ by
    have := congrArg Fin.val hEq; dsimp at this; omega
  fin_cases y <;> dsimp [blanusaBlockLExtNeighbor]
  · split_ifs
    · simp
    · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, not_and]
      exact fun h ↦ absurd h (hsub (by omega))
  · simp
  · split_ifs
    · simp
    · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, not_and]
      exact fun h ↦ absurd h (hsub (by omega))
  · simp
  · simp
  · split_ifs
    · simp
    · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, not_and]
      exact fun h ↦ absurd h (hadd (by omega))
  · simp
  · split_ifs
    · simp
    · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, not_and]
      exact fun h ↦ absurd h (hadd (by omega))

private lemma adj_inr_iff_internal_or_ext (t : ℕ) {i : ℕ} (j : Fin i) (y : Fin 8)
    (v : BlanusaVert i) :
    (blanusaSnark t i).Adj (Sum.inr (j, y)) v ↔
      (∃ z : Fin 8, blanusaBlockL.Adj y z ∧ v = Sum.inr (j, z)) ∨
        blanusaBlockLExtNeighbor j y = some v := by
  rcases v with x | ⟨j', z⟩
  · simp only [reduceCtorEq, and_false, exists_false, false_or]
    exact adj_inr_inl_iff_ext t j y x
  · by_cases hsame : j = j'
    · subst hsame
      rw [or_iff_left (blanusaBlockLExtNeighbor_ne_same j y z)]
      simp only [blanusaSnark_adj_inr_inr, true_and, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨fun h ↦ h.elim (fun hL ↦ ⟨z, hL, rfl⟩)
          fun h' ↦ by rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega,
        fun ⟨z', hL, hz⟩ ↦ .inl (hz ▸ hL)⟩
    · have hno_int : ¬ ∃ z' : Fin 8, blanusaBlockL.Adj y z' ∧
          (Sum.inr (j', z) : BlanusaVert i) = Sum.inr (j, z') := by
        rintro ⟨_, _, hEq⟩; exact hsame (Prod.mk.inj (Sum.inr.inj hEq)).1.symm
      rw [or_iff_right hno_int]
      exact adj_inr_inr_ne_iff_ext t hsame y z

/-- For `t ∈ {1, 2}` and `1 ≤ i`, the generalized Blanuša snark $B_i^t$ is `3`-regular. -/
theorem isRegularOfDegree_blanusaSnark {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 1 ≤ i) :
    (blanusaSnark t i).IsRegularOfDegree 3 := by
  have ⟨hd0, hd2, hd8, hd9, hdint⟩ := degree_blanusaBlock0_border ht
  have ⟨hl0, hl2, hl5, hl7, hlint⟩ := degree_blanusaBlockL_cases
  rintro (x | ⟨j, y⟩)
  · rw [← card_neighborFinset_eq_degree]
    have hsplit : (blanusaSnark t i).neighborFinset (Sum.inl x) =
        ((blanusaBlock0 t).neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ.filter fun p : Fin i × Fin 8 ↦
            (blanusaSnark t i).Adj (Sum.inl x) (Sum.inr p)).map
              ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (z | p) <;> simp
    have hdisj : Disjoint
        (((blanusaBlock0 t).neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter fun p : Fin i × Fin 8 ↦
          (blanusaSnark t i).Adj (Sum.inl x) (Sum.inr p)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      simp [Finset.disjoint_left]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      card_neighborFinset_eq_degree, filter_inl_adj_inr_card t hi x]
    by_cases hx : x ∈ ({0, 2, 8, 9} : Finset (Fin 10))
    · simp only [hx, ↓reduceIte]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    · simp only [hx, ↓reduceIte, add_zero]
      exact hdint x hx
  · rw [← card_neighborFinset_eq_degree]
    let internalN : Finset (BlanusaVert i) :=
      (blanusaBlockL.neighborFinset y).map
        ⟨fun z ↦ Sum.inr (j, z), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
    have hcard_int : internalN.card = blanusaBlockL.degree y := by
      rw [Finset.card_map, card_neighborFinset_eq_degree]
    cases hopt : blanusaBlockLExtNeighbor j y with
    | none =>
      have hEq : (blanusaSnark t i).neighborFinset (Sum.inr (j, y)) = internalN := by
        ext v; simp only [mem_neighborFinset, adj_inr_iff_internal_or_ext, hopt, reduceCtorEq,
          or_false, internalN, Finset.mem_map]
        exact ⟨fun ⟨z, hz, hv⟩ ↦ ⟨z, hz, hv.symm⟩, fun ⟨z, hz, hv⟩ ↦ ⟨z, hz, hv.symm⟩⟩
      have hy_not : y ∉ ({0, 2, 5, 7} : Finset (Fin 8)) := by
        fin_cases y <;> dsimp [blanusaBlockLExtNeighbor] at hopt <;>
          (try split_ifs at hopt) <;> decide
      rw [hEq, hcard_int, hlint y hy_not]
    | some w =>
      have hw_not : w ∉ internalN := by
        simp only [internalN, Finset.mem_map, mem_neighborFinset]
        rintro ⟨z, _, rfl⟩
        exact blanusaBlockLExtNeighbor_ne_same j y z hopt
      have hEq : (blanusaSnark t i).neighborFinset (Sum.inr (j, y)) = insert w internalN := by
        ext v; simp only [mem_neighborFinset, adj_inr_iff_internal_or_ext, hopt, Option.some.injEq,
          Finset.mem_insert, internalN, Finset.mem_map]
        refine ⟨fun h ↦ h.elim (fun ⟨z, hz, hv⟩ ↦ .inr ⟨z, hz, hv.symm⟩) (.inl ∘ Eq.symm),
          fun h ↦ h.elim (.inr ∘ Eq.symm) fun ⟨z, hz, hv⟩ ↦ .inl ⟨z, hz, hv.symm⟩⟩
      have hdeg2 : blanusaBlockL.degree y = 2 := by
        by_cases hy0 : y = 0; · exact hy0 ▸ hl0
        by_cases hy2 : y = 2; · exact hy2 ▸ hl2
        by_cases hy5 : y = 5; · exact hy5 ▸ hl5
        by_cases hy7 : y = 7; · exact hy7 ▸ hl7
        simp [blanusaBlockLExtNeighbor, hy0, hy2, hy5, hy7] at hopt
      rw [hEq, Finset.card_insert_of_notMem hw_not, hcard_int, hdeg2]

/-- For `t ∈ {1, 2}` and `1 ≤ i`, the maximum degree of $B_i^t$ is `3`. -/
theorem maxDegree_blanusaSnark {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 1 ≤ i) :
    (blanusaSnark t i).maxDegree = 3 := by
  have _ : Nonempty (BlanusaVert i) := ⟨Sum.inl blanusaA⟩
  exact (isRegularOfDegree_blanusaSnark ht hi).maxDegree_eq

private lemma reachable_blanusaBlock0 {t : ℕ} (ht : t = 1 ∨ t = 2) (x : Fin 10) :
    (blanusaBlock0 t).Reachable x blanusaA := by
  rcases ht with rfl | rfl
  · have h01 : blanusaBlock01.Adj 1 0 := by decide
    have h12 : blanusaBlock01.Adj 2 1 := by decide
    have h24 : blanusaBlock01.Adj 4 2 := by decide
    have h47 : blanusaBlock01.Adj 7 4 := by decide
    have h76 : blanusaBlock01.Adj 6 7 := by decide
    have h65 : blanusaBlock01.Adj 5 6 := by decide
    have h30 : blanusaBlock01.Adj 3 0 := by decide
    have h97 : blanusaBlock01.Adj 9 7 := by decide
    have h85 : blanusaBlock01.Adj 8 5 := by decide
    have r1 := h01.reachable
    have r2 := h12.reachable.trans r1
    have r4 := h24.reachable.trans r2
    have r7 := h47.reachable.trans r4
    have r6 := h76.reachable.trans r7
    have r5 := h65.reachable.trans r6
    fin_cases x
    exacts [Reachable.refl _, r1, r2, h30.reachable, r4, r5, r6, r7,
      h85.reachable.trans r5, h97.reachable.trans r7]
  · have h01 : blanusaBlock02.Adj 1 0 := by decide
    have h12 : blanusaBlock02.Adj 2 1 := by decide
    have h24 : blanusaBlock02.Adj 4 2 := by decide
    have h49 : blanusaBlock02.Adj 9 4 := by decide
    have h95 : blanusaBlock02.Adj 5 9 := by decide
    have h30 : blanusaBlock02.Adj 3 0 := by decide
    have h83 : blanusaBlock02.Adj 8 3 := by decide
    have h63 : blanusaBlock02.Adj 6 3 := by decide
    have h71 : blanusaBlock02.Adj 7 1 := by decide
    have r1 := h01.reachable
    have r2 := h12.reachable.trans r1
    have r4 := h24.reachable.trans r2
    have r9 := h49.reachable.trans r4
    have r3 := h30.reachable
    fin_cases x
    exacts [Reachable.refl _, r1, r2, r3, r4, h95.reachable.trans r9, h63.reachable.trans r3,
      h71.reachable.trans r1, h83.reachable.trans r3, r9]

private lemma reachable_blanusaBlockL (y : Fin 8) :
    blanusaBlockL.Reachable y blanusaX := by
  have h10 : blanusaBlockL.Adj 1 0 := by decide
  have h21 : blanusaBlockL.Adj 2 1 := by decide
  have h42 : blanusaBlockL.Adj 4 2 := by decide
  have h74 : blanusaBlockL.Adj 7 4 := by decide
  have h61 : blanusaBlockL.Adj 6 1 := by decide
  have h30 : blanusaBlockL.Adj 3 0 := by decide
  have h53 : blanusaBlockL.Adj 5 3 := by decide
  have r1 := h10.reachable
  have r2 := h21.reachable.trans r1
  have r4 := h42.reachable.trans r2
  have r3 := h30.reachable
  fin_cases y
  exacts [Reachable.refl _, r1, r2, r3, r4, h53.reachable.trans r3, h61.reachable.trans r1,
    h74.reachable.trans r4]

/-- For `t ∈ {1, 2}` and `1 ≤ i`, the generalized Blanuša snark $B_i^t$ is connected. -/
theorem connected_blanusaSnark {t i : ℕ} (ht : t = 1 ∨ t = 2) (hi : 1 ≤ i) :
    (blanusaSnark t i).Connected := by
  let v₀ : BlanusaVert i := Sum.inr (⟨0, hi⟩, blanusaX)
  have _ : Nonempty (BlanusaVert i) := ⟨v₀⟩
  have hinl : ∀ x : Fin 10, (blanusaSnark t i).Reachable (Sum.inl x) (Sum.inl blanusaA) := by
    intro x
    obtain ⟨w⟩ := reachable_blanusaBlock0 ht x
    exact ⟨w.map ⟨Sum.inl, fun h ↦ h⟩⟩
  have hv₀ : (blanusaSnark t i).Reachable v₀ (Sum.inl blanusaA) :=
    (blanusaSnark_adj_inr_inl t i _ _ _ |>.mpr (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩)).reachable.trans
      (hinl blanusaD)
  have hinr_step : ∀ m : ℕ, (hm : m < i) → ∀ y : Fin 8,
      (blanusaSnark t i).Reachable (Sum.inr (⟨m, hm⟩, y)) v₀ := by
    intro m
    induction m with
    | zero =>
      intro hm y
      obtain ⟨w⟩ := reachable_blanusaBlockL y
      have hEq : (⟨0, hm⟩ : Fin i) = ⟨0, hi⟩ := rfl
      rw [hEq]
      exact ⟨w.map ⟨fun z ↦ Sum.inr (⟨0, hi⟩, z),
        fun h ↦ blanusaSnark_adj_inr_inr t i _ _ _ _ |>.mpr (.inl ⟨rfl, h⟩)⟩⟩
    | succ m ih =>
      intro hm y
      obtain ⟨w⟩ := reachable_blanusaBlockL y
      have hL : (blanusaSnark t i).Reachable (Sum.inr (⟨m + 1, hm⟩, y))
          (Sum.inr (⟨m + 1, hm⟩, blanusaX)) :=
        ⟨w.map ⟨fun z ↦ Sum.inr (⟨m + 1, hm⟩, z),
          fun h ↦ blanusaSnark_adj_inr_inr t i _ _ _ _ |>.mpr (.inl ⟨rfl, h⟩)⟩⟩
      have hZX : (blanusaSnark t i).Adj (Sum.inr (⟨m + 1, hm⟩, blanusaX))
          (Sum.inr (⟨m, by omega⟩, blanusaZ)) :=
        blanusaSnark_adj_inr_inr t i _ _ _ _ |>.mpr (.inr (.inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩))
      exact hL.trans (hZX.reachable.trans (ih (by omega) blanusaZ))
  have hreach : ∀ v : BlanusaVert i, (blanusaSnark t i).Reachable v v₀ := by
    rintro (x | ⟨⟨m, hm⟩, y⟩)
    · exact (hinl x).trans hv₀.symm
    · exact hinr_step m hm y
  exact Connected.mk fun u v ↦ (hreach u).trans (hreach v).symm

end RegularAndConnected

end Papers.arxiv_2406_11688
